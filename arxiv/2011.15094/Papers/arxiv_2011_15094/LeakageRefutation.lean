module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Bergamaschi, "Simulated Quantum
   Annealing is Efficient on the Spike Hamiltonian", arXiv:2011.15094,
   https://arxiv.org/abs/2011.15094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15094.BinomialBounds
public import Papers.arxiv_2011_15094.Defs
public import Papers.arxiv_2011_15094.SpikeTimeMoments
public import Papers.arxiv_2011_15094.SpinCorrelations
public import Papers.arxiv_2011_15094.TransferMatrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of the Leakage Probability Claim (Lemma 4.1)

This module proves that **Lemma 4.1** (`\label{leakageprob}`, `main.tex:142-144, 297-299`) of
`arXiv:2011.15094` is irreparably false across the entire new polynomial-gap parameter regime
`α, η ≥ 0`, `α + η > 1/2`, `α + 2 η ≤ 1` targeted by the paper:

- `tiltedPMF_var_avgHamming_le`: exact spin-independence variance bound
  `𝔼[(H̄ - n p_L)^2] ≤ n` for the time-averaged Hamming weight `H̄(x) = (1/L) ∑ i, |x_i|`.
- `partitionFn_ratio_le_of_tilt`: upper bound on the partition-function ratio
  `spikelessPartitionFn / spikePartitionFn ≤ 2 exp (β δ (n (p_{L,δ} - p_{L,0}) + 2 √n))`
  via field tilting (`s ↦ s - δ` at fixed `ω = trotterOmega L β s`), Chernoff lower-tail control
  of `Bin(n, p_{L,δ})`, spin-independent Chebyshev concentration of `H̄`, and Jensen's inequality.
- `refute_leakage_probability`: across all `α, η ≥ 0` with `1/2 < α + η` and `α + 2 η ≤ 1`,
  near the critical interpolation point `sCrit = 4 - 2 √3`, for **every** fixed threshold
  `θ > 0` we have `lim_{n → ∞} \tilde{π}_n(Ω_{θ, n}) = 1` (rather than `≤ e^(-Ω(n))`).
- `refute_leakage_probability_neg`: explicit negation of
  `∃ θ > 0, ∃ c > 0, ∀ᶠ n, \tilde{π}(Ω_θ) ≤ e^(-c n)`.
- `standing_hypotheses_nonvacuous`: unconditional joint-hypothesis non-vacuity witness at
  `α = 7/10`, `η = 1/10`, `β(n) = n^(13/10)`, `L(n) = ⌈n^2 β(n)^(3/2)⌉ + 1`, `s(n) = sCrit`.
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators Real
open Filter Topology

/-! ### Spin-Independent Variance of Time-Averaged Hamming Weight and Partition-Function Ratio -/

private theorem pmfExpect_add {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pmfExpect μ (fun x ↦ f x + g x) = pmfExpect μ f + pmfExpect μ g := by
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum, pmfExpect_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

private theorem pmfExpect_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ ↦ c) = c := by
  rw [pmfExpect_eq_sum, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal μ, one_mul]

private theorem pmfExpect_mul_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun x ↦ c * f x) = c * pmfExpect μ f := by
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

private theorem pmfProb_union_le {α : Type*} [Fintype α] (μ : PMF α) (S T : Set α) :
    pmfProb μ (S ∪ T) ≤ pmfProb μ S + pmfProb μ T := by
  classical
  rw [pmfProb_eq_sum, pmfProb_eq_sum, pmfProb_eq_sum]
  have hsub : Finset.univ.filter (· ∈ S ∪ T) ⊆
      Finset.univ.filter (· ∈ S) ∪ Finset.univ.filter (· ∈ T) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
      Finset.mem_union] at hx ⊢
    exact hx
  calc ∑ x ∈ Finset.univ.filter (· ∈ S ∪ T), (μ x).toReal
      ≤ ∑ x ∈ Finset.univ.filter (· ∈ S) ∪ Finset.univ.filter (· ∈ T), (μ x).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
    _ ≤ (∑ x ∈ Finset.univ.filter (· ∈ S), (μ x).toReal) +
          ∑ x ∈ Finset.univ.filter (· ∈ T), (μ x).toReal := by
        have hu := Finset.sum_union_inter (s₁ := Finset.univ.filter (· ∈ S))
          (s₂ := Finset.univ.filter (· ∈ T)) (f := fun x ↦ (μ x).toReal)
        have hi : 0 ≤ ∑ x ∈ Finset.univ.filter (· ∈ S) ∩ Finset.univ.filter (· ∈ T),
            (μ x).toReal := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        linarith

private theorem pmfProb_inter_ge {α : Type*} [Fintype α] (μ : PMF α) (S T : Set α) :
    pmfProb μ S + pmfProb μ T - 1 ≤ pmfProb μ (S ∩ T) := by
  have hc : (S ∩ T)ᶜ = Sᶜ ∪ Tᶜ := Set.compl_inter S T
  have h1 : pmfProb μ (S ∩ T)ᶜ ≤ pmfProb μ Sᶜ + pmfProb μ Tᶜ := by
    rw [hc]; exact pmfProb_union_le μ Sᶜ Tᶜ
  rw [pmfProb_compl, pmfProb_compl, pmfProb_compl] at h1
  linarith

private theorem pmfProb_ge_markov {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    pmfProb μ {x | t ≤ f x} ≤ pmfExpect μ f / t := by
  classical
  rw [le_div_iff₀ ht, pmfProb_eq_sum, pmfExpect_eq_sum, Finset.sum_mul]
  calc ∑ x ∈ Finset.univ.filter (· ∈ {x | t ≤ f x}), (μ x).toReal * t
      ≤ ∑ x ∈ Finset.univ.filter (· ∈ {x | t ≤ f x}), (μ x).toReal * f x :=
        Finset.sum_le_sum fun x hx ↦ by
          have hfx : t ≤ f x := (Finset.mem_filter.mp hx).2
          exact mul_le_mul_of_nonneg_left hfx ENNReal.toReal_nonneg
    _ ≤ ∑ x : α, (μ x).toReal * f x :=
        Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hf x)

/-- Exact spin-independence variance bound for the time-averaged Hamming weight
`H̄(x) = (1/L) ∑ i, |x_i|` under `tiltedPMF`: `𝔼[(H̄ - n p_L)^2] ≤ n`. -/
theorem tiltedPMF_var_avgHamming_le {n L : ℕ} (hL : 0 < L) {a ω : ℝ}
    (ha : 0 < a) (hω : 0 < ω) :
    pmfExpect (tiltedPMF n L ha hω)
        (fun x ↦
          ((∑ i : Fin L, (hammingWeight (x i) : ℝ)) / (L : ℝ) -
            (n : ℝ) * tmPFinite L a ω) ^ 2) ≤ (n : ℝ) := by
  classical
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let pL := tmPFinite L a ω
  let h : (Fin L → Bool) → ℝ :=
    fun y ↦ (∑ i : Fin L, if y i = true then (1 : ℝ) else 0) / (L : ℝ)
  let g : (Fin L → Bool) → ℝ := fun y ↦ h y - pL
  -- Single-spin mean of h equals pL, so single-spin mean of g equals 0
  have hmean1 :
      ∑ y : Fin L → Bool, (singleSpinWeight a ω y / singleSpinZ L a ω) * h y = pL := by
    dsimp only [h]
    simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hslice : ∀ i : Fin L,
        ∑ y : Fin L → Bool,
            (singleSpinWeight a ω y / singleSpinZ L a ω) * (if y i = true then (1 : ℝ) else 0) =
          pL := by
      intro i
      have h1 :
          ∑ y : Fin L → Bool,
              (singleSpinWeight a ω y / singleSpinZ L a ω) * (if y i = true then (1 : ℝ) else 0) =
            (∑ y ∈ Finset.univ.filter (fun y : Fin L → Bool ↦ y i = true),
                singleSpinWeight a ω y) / singleSpinZ L a ω := by
        rw [Finset.sum_div, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> ring
      rw [h1, singleSpin_slice_prob hL ha hω i true, bernProb_true]
    simp_rw [hslice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hL_pos.ne']
  have hsum1 : ∑ y : Fin L → Bool, singleSpinWeight a ω y / singleSpinZ L a ω = 1 := by
    rw [← Finset.sum_div, ← singleSpinZ_eq_sum, div_self (singleSpinZ_pos L ha hω).ne']
  have hmean_g :
      ∑ y : Fin L → Bool, (singleSpinWeight a ω y / singleSpinZ L a ω) * g y = 0 := by
    dsimp only [g]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul, hmean1, sub_self]
  have hsq_g :
      ∑ y : Fin L → Bool, (singleSpinWeight a ω y / singleSpinZ L a ω) * g y ^ 2 ≤ 1 := by
    have hpL_mem := tmPFinite_mem_Ioo (L := L) ha hω
    have hg_le1 : ∀ y : Fin L → Bool, g y ^ 2 ≤ 1 := by
      intro y
      have hh0 : 0 ≤ h y := by
        dsimp only [h]
        exact div_nonneg (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num) hL_pos.le
      have hh1 : h y ≤ 1 := by
        dsimp only [h]
        rw [div_le_one hL_pos]
        calc ∑ i : Fin L, (if y i = true then (1 : ℝ) else 0)
            ≤ ∑ _i : Fin L, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
          _ = (L : ℝ) := by simp
      have habs : |g y| ≤ 1 := by
        dsimp only [g]; rw [abs_le]; constructor <;> linarith [hpL_mem.1, hpL_mem.2]
      have hsq : |g y| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using hsq
    calc ∑ y : Fin L → Bool, (singleSpinWeight a ω y / singleSpinZ L a ω) * g y ^ 2
        ≤ ∑ y : Fin L → Bool, (singleSpinWeight a ω y / singleSpinZ L a ω) * 1 :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hg_le1 y)
              (div_nonneg (singleSpinWeight_pos ha hω y).le (singleSpinZ_pos L ha hω).le)
      _ = 1 := by simp [hsum1]
  -- Rewrite H̄(x) - n * pL = ∑ j : Fin n, g (fun i ↦ x i j)
  have hdecomp : ∀ x : Fin L → Fin n → Bool,
      (∑ i : Fin L, (hammingWeight (x i) : ℝ)) / (L : ℝ) - (n : ℝ) * pL =
        ∑ j : Fin n, g (fun i ↦ x i j) := by
    intro x
    have hH : (∑ i : Fin L, (hammingWeight (x i) : ℝ)) / (L : ℝ) =
        ∑ j : Fin n, h (fun i ↦ x i j) := by
      dsimp only [h]
      rw [← Finset.sum_div]
      congr 1
      simp_rw [hammingWeight_eq_sum]
      exact Finset.sum_comm
    rw [hH]
    dsimp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [pmfExpect_eq_sum]
  dsimp only [pL] at hdecomp
  simp_rw [hdecomp, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j1 : Fin n,
      ∑ x : Fin L → Fin n → Bool, ∑ j2 : Fin n,
          (tiltedPMF n L ha hω x).toReal * (g (fun i ↦ x i j1) * g (fun i ↦ x i j2)) =
        ∑ j2 : Fin n, ∑ x : Fin L → Fin n → Bool,
          (tiltedPMF n L ha hω x).toReal * (g (fun i ↦ x i j1) * g (fun i ↦ x i j2)) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hinner]
  -- Compute each pair covariance using spin-by-spin factorization
  have hpair : ∀ j1 j2 : Fin n,
      ∑ x : Fin L → Fin n → Bool,
          (tiltedPMF n L ha hω x).toReal * (g (fun i ↦ x i j1) * g (fun i ↦ x i j2)) =
        if j1 = j2 then
          ∑ y : Fin L → Bool, (singleSpinWeight a ω y / singleSpinZ L a ω) * g y ^ 2
        else 0 := by
    intro j1 j2
    simp_rw [tiltedPMF_apply_toReal_eq_prod]
    let e : (Fin L → Fin n → Bool) ≃ (Fin n → Fin L → Bool) := Equiv.piComm (fun _ _ ↦ Bool)
    rw [Fintype.sum_equiv e
      (fun x ↦ (∏ j : Fin n, (singleSpinWeight a ω (fun i ↦ x i j) / singleSpinZ L a ω)) *
        (g (fun i ↦ x i j1) * g (fun i ↦ x i j2)))
      (fun Y ↦ (∏ j : Fin n, (singleSpinWeight a ω (Y j) / singleSpinZ L a ω)) *
        (g (Y j1) * g (Y j2))) (fun _ ↦ rfl)]
    by_cases hjeq : j1 = j2
    · subst hjeq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hfac : ∀ Y : Fin n → Fin L → Bool,
          (∏ j : Fin n, (singleSpinWeight a ω (Y j) / singleSpinZ L a ω)) *
              (g (Y j1) * g (Y j1)) =
            ∏ j : Fin n,
              (singleSpinWeight a ω (Y j) / singleSpinZ L a ω) *
                (if j = j1 then g (Y j) ^ 2 else 1) := by
        intro Y
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single j1]
        · simp [sq]
        · intro j _ hne; simp [hne]
        · intro hj; exact absurd (Finset.mem_univ j1) hj
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun j : Fin n ↦ fun y : Fin L → Bool ↦
        (singleSpinWeight a ω y / singleSpinZ L a ω) * (if j = j1 then g y ^ 2 else 1))]
      rw [Finset.prod_eq_single j1]
      · simp
      · intro j _ hne; simp [hne, hsum1]
      · intro hj; exact absurd (Finset.mem_univ j1) hj
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjeq)]
      have hfac : ∀ Y : Fin n → Fin L → Bool,
          (∏ j : Fin n, (singleSpinWeight a ω (Y j) / singleSpinZ L a ω)) *
              (g (Y j1) * g (Y j2)) =
            ∏ j : Fin n,
              (singleSpinWeight a ω (Y j) / singleSpinZ L a ω) *
                (if j = j1 then g (Y j) else if j = j2 then g (Y j) else 1) := by
        intro Y
        rw [Finset.prod_mul_distrib]
        congr 1
        have hpair_prod :
            ∏ j : Fin n, (if j = j1 then g (Y j) else if j = j2 then g (Y j) else 1) =
              ∏ j ∈ ({j1, j2} : Finset (Fin n)),
                (if j = j1 then g (Y j) else if j = j2 then g (Y j) else 1) := by
          refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
          intro j _ hjnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
          simp [hjnot.1, hjnot.2]
        rw [hpair_prod, Finset.prod_pair hjeq]
        simp [Ne.symm hjeq]
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun j : Fin n ↦ fun y : Fin L → Bool ↦
        (singleSpinWeight a ω y / singleSpinZ L a ω) *
          (if j = j1 then g y else if j = j2 then g y else 1))]
      exact Finset.prod_eq_zero (Finset.mem_univ j1) (by simp [hmean_g])
  simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc ∑ _j1 : Fin n, ∑ y : Fin L → Bool, (singleSpinWeight a ω y / singleSpinZ L a ω) * g y ^ 2
      ≤ ∑ _j1 : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hsq_g
    _ = (n : ℝ) := by simp

/-- **Tilted-distribution partition-function ratio upper bound**:
for any tilt `δ > 0` such that the single-slice spike probability under `tiltedPMF` at
`(tmField L β (s - δ), trotterOmega L β s)` is at most `1 / (4 L)`, we have
`spikelessPartitionFn / spikePartitionFn ≤ 2 * exp (β * δ * (n * (p_{L,δ} - p_{L,0}) + 2 * √n))`.
-/
theorem partitionFn_ratio_le_of_tilt {n L : ℕ} (hn : 1 ≤ n) (hL : 0 < L)
    {α η β s δ : ℝ} (hβ : 0 < β) (hs1 : s < 1) (hδ : 0 < δ)
    (hspike_small :
      binomSpikeProb n η (tmPFinite L (tmField L β (s - δ)) (trotterOmega L β s)) ≤
        1 / (4 * (L : ℝ))) :
    spikelessPartitionFn n L β s / spikePartitionFn n L α η β s ≤
      2 * Real.exp
        (β * δ *
          ((n : ℝ) *
              (tmPFinite L (tmField L β (s - δ)) (trotterOmega L β s) -
                tmPFinite L (tmField L β s) (trotterOmega L β s)) +
            2 * Real.sqrt (n : ℝ))) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let a0 := tmField L β s
  let a1 := tmField L β (s - δ)
  let ω := trotterOmega L β s
  have ha0 : 0 < a0 := tmField_pos L β s
  have ha1 : 0 < a1 := tmField_pos L β (s - δ)
  have hω : 0 < ω := trotterOmega_pos hL hβ hs1
  let μ0 := tiltedPMF n L ha0 hω
  let μ1 := tiltedPMF n L ha1 hω
  let p0 := tmPFinite L a0 ω
  let p1 := tmPFinite L a1 ω
  let Hbar : (Fin L → Fin n → Bool) → ℝ :=
    fun x ↦ (∑ i : Fin L, (hammingWeight (x i) : ℝ)) / (L : ℝ)
  -- Step 1: Under μ1, ℙ[ST = 0] ≥ 3/4 via Markov on ST and 𝔼[ST] = L * binomSpikeProb ≤ 1/4
  have hST_zero : (3 / 4 : ℝ) ≤ pmfProb μ1 {x | spikeTime n L η x = 0} := by
    have hmarkov : pmfProb μ1 {x | (1 : ℝ) ≤ (spikeTime n L η x : ℝ)} ≤
        pmfExpect μ1 (fun x ↦ (spikeTime n L η x : ℝ)) / 1 :=
      pmfProb_ge_markov μ1 (fun x ↦ (spikeTime n L η x : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
        zero_lt_one
    rw [div_one, tiltedPMF_expect_spikeTime hL ha1 hω η] at hmarkov
    have hexp_le : (L : ℝ) * binomSpikeProb n η p1 ≤ 1 / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hspike_small hL_pos.le
      have h2 : (L : ℝ) * (1 / (4 * (L : ℝ))) = 1 / 4 := by field_simp [hL_pos.ne']
      linarith
    have hcompl_eq : {x : Fin L → Fin n → Bool | spikeTime n L η x = 0}ᶜ =
        {x : Fin L → Fin n → Bool | (1 : ℝ) ≤ (spikeTime n L η x : ℝ)} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · intro hne
        have h1 : 1 ≤ spikeTime n L η x := Nat.one_le_iff_ne_zero.mpr hne
        exact_mod_cast h1
      · intro h1 hz
        rw [hz, Nat.cast_zero] at h1
        linarith
    have h1 := pmfProb_compl μ1 {x | spikeTime n L η x = 0}
    rw [hcompl_eq] at h1
    linarith
  -- Step 2: Under μ1, ℙ[H̄ ≤ n p1 + 2 √n] ≥ 3/4 via Chebyshev and Var(H̄) ≤ n
  have hH_conc : (3 / 4 : ℝ) ≤ pmfProb μ1 {x | Hbar x ≤ (n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ)} := by
    have h4n : (0 : ℝ) < 4 * (n : ℝ) := by positivity
    have hcheb :
        pmfProb μ1 {x | 4 * (n : ℝ) ≤ (Hbar x - (n : ℝ) * p1) ^ 2} ≤
          pmfExpect μ1 (fun x ↦ (Hbar x - (n : ℝ) * p1) ^ 2) / (4 * (n : ℝ)) :=
      pmfProb_ge_markov μ1 (fun x ↦ (Hbar x - (n : ℝ) * p1) ^ 2) (fun _ ↦ sq_nonneg _) h4n
    have hvar : pmfExpect μ1 (fun x ↦ (Hbar x - (n : ℝ) * p1) ^ 2) ≤ (n : ℝ) :=
      tiltedPMF_var_avgHamming_le hL ha1 hω
    have hprob_bad : pmfProb μ1 {x | 4 * (n : ℝ) ≤ (Hbar x - (n : ℝ) * p1) ^ 2} ≤ 1 / 4 := by
      have h1 : pmfExpect μ1 (fun x ↦ (Hbar x - (n : ℝ) * p1) ^ 2) / (4 * (n : ℝ)) ≤
          (n : ℝ) / (4 * (n : ℝ)) := div_le_div_of_nonneg_right hvar h4n.le
      have h2 : (n : ℝ) / (4 * (n : ℝ)) = 1 / 4 := by field_simp [hn_pos.ne']
      linarith
    have hsub : {x : Fin L → Fin n → Bool | Hbar x ≤ (n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ)}ᶜ ⊆
        {x : Fin L → Fin n → Bool | 4 * (n : ℝ) ≤ (Hbar x - (n : ℝ) * p1) ^ 2} := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
      have hdiff : 2 * Real.sqrt (n : ℝ) < Hbar x - (n : ℝ) * p1 := by linarith
      have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (Hbar x - (n : ℝ) * p1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff.le 2
      have h4 : (2 * Real.sqrt (n : ℝ)) ^ 2 = 4 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
      linarith
    have h1 := pmfProb_compl μ1 {x | Hbar x ≤ (n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ)}
    have h2 := pmfProb_mono μ1 hsub
    linarith
  -- Step 3: Intersect the two events: E has μ1-probability ≥ 1/2
  let E : Set (Fin L → Fin n → Bool) :=
    {x | spikeTime n L η x = 0} ∩ {x | Hbar x ≤ (n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ)}
  have hE_prob : (1 / 2 : ℝ) ≤ pmfProb μ1 E := by
    have h := pmfProb_inter_ge μ1 {x | spikeTime n L η x = 0}
      {x | Hbar x ≤ (n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ)}
    exact le_trans (by linarith) h
  -- Step 4: Lower bound Z / Z_δ ≥ (1/2) * exp (-β δ (n p1 + 2 √n))
  have hZ1_pos : 0 < tiltedPartitionFn n L a1 ω := tiltedPartitionFn_pos n L ha1 hω
  have hsw_pos : ∀ x : Fin L → Fin n → Bool, 0 < spikeWeight n L α η β s x := by
    intro x
    rw [spikeWeight_eq_spikelessWeight_mul, spikelessWeight_eq_tiltedWeight hL β s x]
    exact mul_pos (tiltedWeight_pos n L ha0 hω x) (Real.exp_pos _)
  have hZ_div_Z1 :
      (1 / 2 : ℝ) * Real.exp (-(β * δ * ((n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ)))) ≤
        spikePartitionFn n L α η β s / tiltedPartitionFn n L a1 ω := by
    rw [spikePartitionFn_eq_sum, Finset.sum_div]
    have hsub_sum :
        ∑ x ∈ Finset.univ.filter (· ∈ E), spikeWeight n L α η β s x / tiltedPartitionFn n L a1 ω ≤
          ∑ x : Fin L → Fin n → Bool, spikeWeight n L α η β s x / tiltedPartitionFn n L a1 ω :=
      Finset.sum_le_univ_sum_of_nonneg fun x ↦ div_nonneg (hsw_pos x).le hZ1_pos.le
    refine le_trans ?_ hsub_sum
    have hterm : ∀ x ∈ Finset.univ.filter (· ∈ E),
        (μ1 x).toReal * Real.exp (-(β * δ * ((n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ)))) ≤
          spikeWeight n L α η β s x / tiltedPartitionFn n L a1 ω := by
      intro x hx
      obtain ⟨hst0, hHle⟩ :
          spikeTime n L η x = 0 ∧ Hbar x ≤ (n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ) :=
        (Finset.mem_filter.mp hx).2
      rw [spikeWeight_eq_spikelessWeight_mul, hst0, Nat.cast_zero, mul_zero, Real.exp_zero,
        mul_one, spikelessWeight_eq_tiltedWeight hL β s x,
        tiltedWeight_ratio_same_omega (δ := δ) hL, mul_div_right_comm, tiltedPMF_apply_toReal]
      have harg_eq : -(β * δ / (L : ℝ)) * ∑ i : Fin L, (hammingWeight (x i) : ℝ) =
          -(β * δ * Hbar x) := by
        dsimp only [Hbar]; ring
      rw [harg_eq]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (div_nonneg (tiltedWeight_pos n L ha1 hω x).le hZ1_pos.le)
      nlinarith [mul_pos hβ hδ]
    calc (1 / 2 : ℝ) * Real.exp (-(β * δ * ((n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ))))
        ≤ pmfProb μ1 E * Real.exp (-(β * δ * ((n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right hE_prob (Real.exp_pos _).le
      _ = ∑ x ∈ Finset.univ.filter (· ∈ E),
            (μ1 x).toReal * Real.exp (-(β * δ * ((n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ)))) := by
          rw [pmfProb_eq_sum, Finset.sum_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter (· ∈ E),
            spikeWeight n L α η β s x / tiltedPartitionFn n L a1 ω :=
          Finset.sum_le_sum hterm
  -- Step 5: Lower bound Z_δ / Z̃ ≥ exp (β δ n p0) via Jensen (1 + t ≤ exp t)
  have hZ0_pos : 0 < tiltedPartitionFn n L a0 ω := tiltedPartitionFn_pos n L ha0 hω
  have hZ1_sum :
      tiltedPartitionFn n L a1 ω = ∑ x : Fin L → Fin n → Bool, tiltedWeight n L a1 ω x := by
    have h1 : (∑ x : Fin L → Fin n → Bool, (μ1 x).toReal) = 1 :=
      Cslib.Probability.PMF.sum_toReal μ1
    dsimp only [μ1] at h1
    simp_rw [tiltedPMF_apply_toReal] at h1
    rw [← Finset.sum_div, div_eq_one_iff_eq hZ1_pos.ne'] at h1
    exact h1.symm
  have hZ1_div_Z0 :
      Real.exp (β * δ * ((n : ℝ) * p0)) ≤
        tiltedPartitionFn n L a1 ω / tiltedPartitionFn n L a0 ω := by
    have hrew : tiltedPartitionFn n L a1 ω / tiltedPartitionFn n L a0 ω =
        pmfExpect μ0 (fun x ↦ Real.exp (β * δ * Hbar x)) := by
      rw [pmfExpect_eq_sum, hZ1_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [tiltedPMF_apply_toReal]
      have hrat := tiltedWeight_ratio_same_omega (n := n) (β := β) (s := s) (δ := δ) (ω := ω) hL x
      have harg : -(β * δ / (L : ℝ)) * ∑ i : Fin L, (hammingWeight (x i) : ℝ) =
          -(β * δ * Hbar x) := by dsimp only [Hbar]; ring
      rw [harg, Real.exp_neg] at hrat
      have hmul :
          tiltedWeight n L a0 ω x * Real.exp (β * δ * Hbar x) = tiltedWeight n L a1 ω x := by
        rw [hrat, mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
      rw [← hmul, mul_div_right_comm]
    rw [hrew]
    have hjensen : ∀ x : Fin L → Fin n → Bool,
        Real.exp (β * δ * ((n : ℝ) * p0)) * (1 + β * δ * (Hbar x - (n : ℝ) * p0)) ≤
          Real.exp (β * δ * Hbar x) := by
      intro x
      have h1 := Real.add_one_le_exp (β * δ * (Hbar x - (n : ℝ) * p0))
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (β * δ * ((n : ℝ) * p0))).le
      have hadd : Real.exp (β * δ * ((n : ℝ) * p0)) * Real.exp (β * δ * (Hbar x - (n : ℝ) * p0)) =
          Real.exp (β * δ * Hbar x) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hmean0 : pmfExpect μ0 Hbar = (n : ℝ) * p0 := tiltedPMF_expect_avgHamming hL ha0 hω
    have hlin : pmfExpect μ0 (fun x ↦ 1 + β * δ * (Hbar x - (n : ℝ) * p0)) = 1 := by
      have hrew2 : (fun x ↦ 1 + β * δ * (Hbar x - (n : ℝ) * p0)) =
          (fun x ↦ (1 - β * δ * ((n : ℝ) * p0)) + β * δ * Hbar x) := by
        funext x; ring
      rw [hrew2, pmfExpect_add, pmfExpect_const, pmfExpect_mul_const, hmean0]
      ring
    calc Real.exp (β * δ * ((n : ℝ) * p0))
        = Real.exp (β * δ * ((n : ℝ) * p0)) *
            pmfExpect μ0 (fun x ↦ 1 + β * δ * (Hbar x - (n : ℝ) * p0)) := by rw [hlin, mul_one]
      _ = pmfExpect μ0
            (fun x ↦ Real.exp (β * δ * ((n : ℝ) * p0)) * (1 + β * δ * (Hbar x - (n : ℝ) * p0))) :=
          (pmfExpect_mul_const μ0 _ _).symm
      _ ≤ pmfExpect μ0 (fun x ↦ Real.exp (β * δ * Hbar x)) := by
          rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
          exact Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hjensen x) ENNReal.toReal_nonneg
  -- Step 6: Combine Steps 4 and 5 and invert
  have hZ_pos : 0 < spikePartitionFn n L α η β s := by
    rw [spikePartitionFn_eq_sum]
    exact Finset.sum_pos (fun x _ ↦ hsw_pos x) Finset.univ_nonempty
  have hprod :
      (1 / 2 : ℝ) * Real.exp (-(β * δ * ((n : ℝ) * (p1 - p0) + 2 * Real.sqrt (n : ℝ)))) ≤
        spikePartitionFn n L α η β s / spikelessPartitionFn n L β s := by
    rw [spikelessPartitionFn_eq_tiltedPartitionFn hL β s]
    have hid : spikePartitionFn n L α η β s / tiltedPartitionFn n L a0 ω =
        (spikePartitionFn n L α η β s / tiltedPartitionFn n L a1 ω) *
          (tiltedPartitionFn n L a1 ω / tiltedPartitionFn n L a0 ω) := by
      field_simp [hZ1_pos.ne', hZ0_pos.ne']
    rw [hid]
    have hexp_mul :
        (1 / 2 : ℝ) * Real.exp (-(β * δ * ((n : ℝ) * (p1 - p0) + 2 * Real.sqrt (n : ℝ)))) =
          ((1 / 2 : ℝ) * Real.exp (-(β * δ * ((n : ℝ) * p1 + 2 * Real.sqrt (n : ℝ))))) *
            Real.exp (β * δ * ((n : ℝ) * p0)) := by
      conv_rhs => rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hexp_mul]
    exact mul_le_mul hZ_div_Z1 hZ1_div_Z0 (Real.exp_pos _).le (div_nonneg hZ_pos.le hZ1_pos.le)
  have hZt_pos : 0 < spikelessPartitionFn n L β s := by
    rw [spikelessPartitionFn_eq_tiltedPartitionFn hL β s]; exact hZ0_pos
  have hinv := inv_anti₀ (by positivity) hprod
  rw [inv_div] at hinv
  have hinv_rhs :
      ((1 / 2 : ℝ) * Real.exp (-(β * δ * ((n : ℝ) * (p1 - p0) + 2 * Real.sqrt (n : ℝ)))))⁻¹ =
        2 * Real.exp (β * δ * ((n : ℝ) * (p1 - p0) + 2 * Real.sqrt (n : ℝ))) := by
    rw [mul_inv, Real.exp_neg, inv_inv]
    norm_num
  rwa [hinv_rhs] at hinv

/-! ### Main Refutation of Lemma 4.1 (`\label{leakageprob}`, `main.tex:142-144, 297-299`) -/

private theorem var_spikeTime_ratio_small {n L : ℕ} {η β s ε : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs1 : s < 1) (hβL : β ≤ (L : ℝ))
    (hε : 0 < ε)
    (hmean_pos : 0 < binomSpikeProb n η (tmPFinite L (tmField L β s) (trotterOmega L β s)))
    (g0 : ℕ) (hg1 : 1 ≤ g0) (hgL : g0 ≤ L)
    (hshift :
      (3 * (n : ℝ) * tmRatio (tmField L β s) (trotterOmega L β s) ^ L +
          ((4 * g0 : ℕ) : ℝ) / (L : ℝ)) ≤
        (ε / 16) * binomSpikeProb n η (tmPFinite L (tmField L β s) (trotterOmega L β s)))
    (htail :
      (n : ℝ) * (8 * Real.exp (-(β * (g0 : ℝ) / (8 * (L : ℝ)))) + Real.exp (-(β / 8))) ≤
        (ε / 4) * binomSpikeProb n η (tmPFinite L (tmField L β s) (trotterOmega L β s)) ^ 2)
    (hε1 : ε ≤ 1) :
    pmfProb (spikelessPMF n L hL hβ hs1)
        {x | (L : ℝ) * binomSpikeProb n η (tmPFinite L (tmField L β s) (trotterOmega L β s)) / 2 ≤
          (spikeTime n L η x : ℝ)} ≥ 1 - 4 * ε := by
  classical
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let μ := spikelessPMF n L hL hβ hs1
  let a := tmField L β s
  let ω := trotterOmega L β s
  have ha : 0 < a := tmField_pos L β s
  have hω : 0 < ω := trotterOmega_pos hL hβ hs1
  let qL := binomSpikeProb n η (tmPFinite L a ω)
  let qInf := binomSpikeProb n η (tmPInf a ω)
  let M := (L : ℝ) * qL
  have hM_pos : 0 < M := mul_pos hL_pos hmean_pos
  -- Step 1: Compare qInf and qL via k = 1 correlation bound: qInf ≤ qL + 3 n r^L
  have hqInf_le : qInf ≤ qL + 3 * (n : ℝ) * tmRatio a ω ^ L := by
    let t0 : Fin 1 → Fin L := fun _ ↦ ⟨0, hL⟩
    have ht0 : StrictMono t0 := fun i j h ↦ by
      fin_cases i; fin_cases j; exact absurd h (lt_irrefl _)
    have hgap0 : cycGap t0 0 = L := by rw [cycGap_eq]; simp [t0]
    have hdist := tiltedPMF_k_slice_spikeRegion_dist_le (n := n) Nat.zero_lt_one hL ha hω η ht0
    have hprob_eq : pmfProb (tiltedPMF n L ha hω) {x | ∀ r : Fin 1, x (t0 r) ∈ spikeRegion n η} =
        qL := by
      have hset : {x : Fin L → Fin n → Bool | ∀ r : Fin 1, x (t0 r) ∈ spikeRegion n η} =
          {x : Fin L → Fin n → Bool | x ⟨0, hL⟩ ∈ spikeRegion n η} := by
        ext x; simp [t0]
      rw [hset]
      exact tiltedPMF_single_slice_spikeRegion hL ha hω η ⟨0, hL⟩
    rw [hprob_eq, pow_one, Fin.sum_univ_one, hgap0] at hdist
    have hlo := (abs_le.mp hdist).1
    have hrhs : (n : ℝ) * ((2 : ℝ) ^ 1 * tmRatio a ω ^ L + tmRatio a ω ^ L) =
        3 * (n : ℝ) * tmRatio a ω ^ L := by ring
    linarith only [hlo, hrhs]
  -- Step 2: Second moment upper bound from spikeless_spikeTime_moment_le (m = 2)
  have hmom2 := spikeless_spikeTime_moment_le (n := n) hL (by norm_num : 0 < 2) hg1 hgL
    hβ hs0 hs1 hβL (η := η)
  have hbase_le : (L : ℝ) * qInf + ((2 * 2 * g0 : ℕ) : ℝ) ≤ (1 + ε / 16) * M := by
    have h4g : ((2 * 2 * g0 : ℕ) : ℝ) = (L : ℝ) * (((4 * g0 : ℕ) : ℝ) / (L : ℝ)) := by
      have hnat : 2 * 2 * g0 = 4 * g0 := by ring
      rw [hnat]; field_simp [hL_pos.ne']
    rw [h4g]
    have h1 := mul_le_mul_of_nonneg_left hqInf_le hL_pos.le
    have h2 := mul_le_mul_of_nonneg_left hshift hL_pos.le
    dsimp only [M]; linarith only [h1, h2]
  have hbase_nonneg : 0 ≤ (L : ℝ) * qInf + ((2 * 2 * g0 : ℕ) : ℝ) := by
    have hq0 :=
      binomSpikeProb_nonneg (tmPInf_pos ha hω).le (tmPInf_lt_one ha hω).le (n := n) (η := η)
    positivity
  have hsq_main : ((L : ℝ) * qInf + ((2 * 2 * g0 : ℕ) : ℝ)) ^ 2 ≤ (1 + ε / 2) * M ^ 2 := by
    have h1 : ((L : ℝ) * qInf + ((2 * 2 * g0 : ℕ) : ℝ)) ^ 2 ≤ ((1 + ε / 16) * M) ^ 2 :=
      pow_le_pow_left₀ hbase_nonneg hbase_le 2
    have h2 : (1 + ε / 16) ^ 2 ≤ 1 + ε / 2 := by nlinarith only [hε, hε1]
    rw [mul_pow] at h1
    nlinarith only [h1, h2, sq_nonneg M]
  have htail_2 :
      (L : ℝ) ^ 2 * (n : ℝ) *
          ((2 : ℝ) ^ 2 * (2 : ℝ) * Real.exp (-(β * (g0 : ℝ) / (8 * (L : ℝ)))) +
            Real.exp (-(β / 8))) ≤ (ε / 4) * M ^ 2 := by
    have h8 : (2 : ℝ) ^ 2 * (2 : ℝ) = 8 := by norm_num
    rw [h8]
    have hmul := mul_le_mul_of_nonneg_left htail (sq_nonneg (L : ℝ))
    have hlhs : (L : ℝ) ^ 2 * ((n : ℝ) *
        (8 * Real.exp (-(β * (g0 : ℝ) / (8 * (L : ℝ)))) + Real.exp (-(β / 8)))) =
      (L : ℝ) ^ 2 * (n : ℝ) *
        (8 * Real.exp (-(β * (g0 : ℝ) / (8 * (L : ℝ)))) + Real.exp (-(β / 8))) := by ring
    have hrhs : (L : ℝ) ^ 2 * ((ε / 4) * qL ^ 2) = (ε / 4) * M ^ 2 := by dsimp only [M]; ring
    linarith only [hmul, hlhs, hrhs]
  have hE2 : pmfExpect μ (fun x ↦ (spikeTime n L η x : ℝ) ^ 2) ≤ (1 + ε) * M ^ 2 := by
    have h2' : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2'] at hmom2
    nlinarith only [hmom2, hsq_main, htail_2, hε, sq_nonneg M]
  -- Step 3: Variance = 𝔼[ST^2] - M^2 ≤ ε M^2 and Chebyshev
  have hE1 : pmfExpect μ (fun x ↦ (spikeTime n L η x : ℝ)) = M := by
    dsimp only [μ]; rw [spikelessPMF_eq_tiltedPMF hL hβ hs1]
    exact tiltedPMF_expect_spikeTime hL ha hω η
  have hvar : pmfExpect μ (fun x ↦ ((spikeTime n L η x : ℝ) - M) ^ 2) ≤ ε * M ^ 2 := by
    have hexp :
        pmfExpect μ (fun x ↦ ((spikeTime n L η x : ℝ) - M) ^ 2) =
          pmfExpect μ (fun x ↦ (spikeTime n L η x : ℝ) ^ 2) - M ^ 2 := by
      have hrew : (fun x ↦ ((spikeTime n L η x : ℝ) - M) ^ 2) =
          (fun x ↦ (spikeTime n L η x : ℝ) ^ 2 + ((-2 * M) * (spikeTime n L η x : ℝ) + M ^ 2)) := by
        funext x; ring
      rw [hrew, pmfExpect_add, pmfExpect_add, pmfExpect_mul_const, pmfExpect_const, hE1]
      ring
    linarith only [hexp, hE2]
  have hcheb :
      pmfProb μ {x | (M / 2) ^ 2 ≤ ((spikeTime n L η x : ℝ) - M) ^ 2} ≤
        pmfExpect μ (fun x ↦ ((spikeTime n L η x : ℝ) - M) ^ 2) / (M / 2) ^ 2 :=
    pmfProb_ge_markov μ (fun x ↦ ((spikeTime n L η x : ℝ) - M) ^ 2) (fun _ ↦ sq_nonneg _)
      (by positivity)
  have hprob_bad : pmfProb μ {x | (M / 2) ^ 2 ≤ ((spikeTime n L η x : ℝ) - M) ^ 2} ≤ 4 * ε := by
    have hdiv : pmfExpect μ (fun x ↦ ((spikeTime n L η x : ℝ) - M) ^ 2) / (M / 2) ^ 2 ≤
        (ε * M ^ 2) / (M / 2) ^ 2 := div_le_div_of_nonneg_right hvar (by positivity)
    have hsimp : (ε * M ^ 2) / (M / 2) ^ 2 = 4 * ε := by field_simp [hM_pos.ne']; ring
    linarith only [hcheb, hdiv, hsimp]
  have hsub : {x : Fin L → Fin n → Bool | M / 2 ≤ (spikeTime n L η x : ℝ)}ᶜ ⊆
      {x : Fin L → Fin n → Bool | (M / 2) ^ 2 ≤ ((spikeTime n L η x : ℝ) - M) ^ 2} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    have h1 : M / 2 ≤ M - (spikeTime n L η x : ℝ) := by linarith
    have h2 : (M / 2) ^ 2 ≤ (M - (spikeTime n L η x : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (M - (spikeTime n L η x : ℝ)) ^ 2 = ((spikeTime n L η x : ℝ) - M) ^ 2 := by ring
    linarith only [h2, h3]
  have hcompl := pmfProb_compl μ {x | M / 2 ≤ (spikeTime n L η x : ℝ)}
  have hmono := pmfProb_mono μ hsub
  linarith only [hcompl, hmono, hprob_bad]

private theorem rpow_div_log_tendsto {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ / Real.log (n : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ γ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ γ) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) / (n : ℝ) ^ γ := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
      (Real.rpow_pos_of_pos hn_pos γ)
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 hpos)
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  simp [inv_div]

/-- **Refutation of Lemma 4.1 (`\label{leakageprob}`, `main.tex:142-144, 297-299`)**:
In the entire polynomial-gap parameter regime `α, η ≥ 0`, `1/2 < α + η`, `α + 2 η ≤ 1`, along
any polynomial Trotterization `L n ≤ C_L n^K` with `β n ≥ c_β n^(1/2 + α + η)`,
`β n / L n ≤ 1 / (200 √n)`, and `|s n - sCrit| ≤ 1 / (200 √n)` (where `sCrit = 4 - 2 √3`),
for **every** threshold `θ > 0` the leakage probability tends to `1`:
`Tendsto (fun n ↦ pmfProb (spikelessPMF ...) (omegaTheta ... θ)) atTop (𝓝 1)`. -/
theorem refute_leakage_probability {α η cβ CL : ℝ} {Kdeg : ℕ}
    (hη0 : 0 ≤ η) (hαη_gt : 1 / 2 < α + η) (hα2η : α + 2 * η ≤ 1)
    (hcβ : 0 < cβ)
    {L : ℕ → ℕ} {β s : ℕ → ℝ}
    (hL_pos : ∀ n, 0 < L n) (hβ_pos : ∀ n, 0 < β n)
    (hs0 : ∀ n, 0 ≤ s n) (hs1 : ∀ n, s n < 1)
    (hβ_lo : ∀ᶠ n : ℕ in atTop, cβ * (n : ℝ) ^ (1 / 2 + α + η) ≤ β n)
    (hβL_small : ∀ᶠ n : ℕ in atTop, β n / (L n : ℝ) ≤ 1 / (200 * Real.sqrt (n : ℝ)))
    (hL_poly : ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≤ CL * (n : ℝ) ^ Kdeg)
    (hs_crit : ∀ᶠ n : ℕ in atTop, |s n - sCrit| ≤ 1 / (200 * Real.sqrt (n : ℝ)))
    {θ : ℝ} (hθ : 0 < θ) :
    Tendsto
      (fun n : ℕ ↦
        pmfProb (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
          (omegaTheta (spikePMF n (L n) α η (hL_pos n) (hβ_pos n) (hs1 n))
            (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n)) θ))
      atTop (𝓝 1) := by
  have hη_lt : η < 1 / 2 := by linarith
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  -- Bound log (4 * L n) ≤ Clog * log n eventually
  let Clog : ℝ := (Kdeg : ℝ) + 2
  have hClog_pos : 0 < Clog := by dsimp only [Clog]; positivity
  have hlog4L : ∀ᶠ n : ℕ in atTop, Real.log (4 * (L n : ℝ)) ≤ Clog * Real.log (n : ℝ) := by
    have h4CL : ∀ᶠ n : ℕ in atTop, 4 * CL ≤ (n : ℝ) ^ (2 : ℝ) := by
      have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp hnat
      exact ht.eventually (eventually_ge_atTop (4 * CL))
    filter_upwards [hL_poly, h4CL, eventually_ge_atTop 2] with n hLn h4C hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL_r : (0 : ℝ) < (L n : ℝ) := Nat.cast_pos.mpr (hL_pos n)
    have h1 : 4 * (L n : ℝ) ≤ (n : ℝ) ^ Clog := by
      calc 4 * (L n : ℝ) ≤ 4 * (CL * (n : ℝ) ^ Kdeg) := by linarith
        _ = (4 * CL) * (n : ℝ) ^ (Kdeg : ℝ) := by rw [Real.rpow_natCast]; ring
        _ ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (Kdeg : ℝ) :=
            mul_le_mul_of_nonneg_right h4C (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ Clog := by rw [← Real.rpow_add hn_pos]; dsimp only [Clog]; congr 1; ring
    calc Real.log (4 * (L n : ℝ)) ≤ Real.log ((n : ℝ) ^ Clog) :=
          Real.log_le_log (by positivity) h1
      _ = Clog * Real.log (n : ℝ) := Real.log_rpow hn_pos Clog
  -- Use Metric.tendsto_nhds: for any ε0 > 0, eventually the probability is in [1 - ε0, 1]
  rw [Metric.tendsto_nhds]
  intro ε0 hε0
  let ε : ℝ := min (ε0 / 8) 1
  have hε_pos : 0 < ε := lt_min (by linarith) zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  -- Asymptotic conditions on n
  have hβ_div_nlog : Tendsto (fun n : ℕ ↦ β n / ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ)))
      atTop atTop := by
    have hbase : Tendsto (fun n : ℕ ↦ cβ * ((n : ℝ) ^ (α + 2 * η) / Real.log (n : ℝ)))
        atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hcβ).mpr (rpow_div_log_tendsto (by linarith))
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [hβ_lo, eventually_ge_atTop 2] with n hβn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpow_mul : (n : ℝ) ^ (α + 2 * η) * (n : ℝ) ^ (1 / 2 - η) = (n : ℝ) ^ (1 / 2 + α + η) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hn_pos _) hlog_pos)]
    have hrew : cβ * ((n : ℝ) ^ (α + 2 * η) / Real.log (n : ℝ)) *
          ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ)) =
        cβ * (n : ℝ) ^ (1 / 2 + α + η) := by
      rw [← hpow_mul]; field_simp [hlog_pos.ne']
    linarith only [hβn, hrew]
  have hβ_div_log : Tendsto (fun n : ℕ ↦ β n / Real.log (n : ℝ)) atTop atTop := by
    have hbase : Tendsto (fun n : ℕ ↦ cβ * ((n : ℝ) ^ (1 / 2 + α + η) / Real.log (n : ℝ)))
        atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hcβ).mpr (rpow_div_log_tendsto (by linarith))
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [hβ_lo, eventually_ge_atTop 2] with n hβn hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [le_div_iff₀ hlog_pos]
    have hrew : cβ * ((n : ℝ) ^ (1 / 2 + α + η) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
        cβ * (n : ℝ) ^ (1 / 2 + α + η) := by field_simp [hlog_pos.ne']
    linarith only [hβn, hrew]
  have hgap_log : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α + η - 1 / 2) / Real.log (n : ℝ))
      atTop atTop := rpow_div_log_tendsto (by linarith)
  have hlog_div_n : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    have h := rpow_div_log_tendsto zero_lt_one
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Real.rpow_one]
  -- Collect all eventually-true bounds
  have hev_n64 : ∀ᶠ n : ℕ in atTop, 64 ≤ n := eventually_ge_atTop 64
  have hev_log4 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog_top.eventually (eventually_ge_atTop 4)
  have hev_n_log : ∀ᶠ n : ℕ in atTop, (5120 : ℝ) ^ 2 * Clog ≤ (n : ℝ) / Real.log (n : ℝ) :=
    hlog_div_n.eventually (eventually_ge_atTop ((5120 : ℝ) ^ 2 * Clog))
  have hev_β_log : ∀ᶠ n : ℕ in atTop, (160 : ℝ) ≤ β n / Real.log (n : ℝ) :=
    hβ_div_log.eventually (eventually_ge_atTop 160)
  have hev_β_nlog : ∀ᶠ n : ℕ in atTop, (1280000 / ε : ℝ) ≤
      β n / ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ)) :=
    hβ_div_nlog.eventually (eventually_ge_atTop (1280000 / ε))
  have hev_gap : ∀ᶠ n : ℕ in atTop,
      (2000000000 * Clog : ℝ) ≤ (n : ℝ) ^ (α + η - 1 / 2) / Real.log (n : ℝ) :=
    hgap_log.eventually (eventually_ge_atTop (2000000000 * Clog))
  have hev_eps : ∀ᶠ n : ℕ in atTop, (160000 / ε : ℝ) ≤ (n : ℝ) :=
    hnat.eventually (eventually_ge_atTop (160000 / ε))
  have hev_θ : ∀ᶠ n : ℕ in atTop, Real.log (2 / θ) ≤ β n := by
    have hβ_top : Tendsto β atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ cβ * (n : ℝ) ^ (1 / 2 + α + η)) atTop atTop :=
        (tendsto_const_mul_atTop_of_pos hcβ).mpr
          ((tendsto_rpow_atTop (by linarith)).comp hnat)
      exact tendsto_atTop_mono' atTop hβ_lo h1
    exact hβ_top.eventually (eventually_ge_atTop (Real.log (2 / θ)))
  have hev_sqrt_eta : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 - η) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - η)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp hnat
    exact h1.eventually (eventually_ge_atTop 2)
  filter_upwards [hβ_lo, hβL_small, hs_crit, hlog4L, hev_n64, hev_log4, hev_n_log,
    hev_β_log, hev_β_nlog, hev_gap, hev_eps, hev_θ, hev_sqrt_eta] with
    n hβn hβLn hscrit hlog4Ln hn64 hlog4 hnlog hβlog hβnlog hgap hneps hβθ hsqeta
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsqn_ge8 : (8 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_num; exact_mod_cast hn64
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := by linarith only [hsqn_ge8]
  have hL_r : (0 : ℝ) < (L n : ℝ) := Nat.cast_pos.mpr (hL_pos n)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog4]
  -- Basic parameter bounds at this n
  have hβL_100 : β n / (L n : ℝ) ≤ 1 / 100 := by
    have h1 : 1 / (200 * Real.sqrt (n : ℝ)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hsqn_ge8]
    linarith only [hβLn, h1]
  have hβL_le : β n ≤ (L n : ℝ) := by
    have : β n / (L n : ℝ) ≤ 1 := by linarith only [hβL_100]
    rwa [div_le_one hL_r] at this
  have hsc_100 : |s n - sCrit| ≤ 1 / 100 := by
    have h1 : 1 / (200 * Real.sqrt (n : ℝ)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hsqn_ge8]
    linarith only [hscrit, h1]
  have hs_lo : (49 / 100 : ℝ) < s n := by
    linarith only [sCrit_bounds.1, (abs_le.mp hsc_100).1]
  have hβ_ge_160 : 160 * Real.log (n : ℝ) ≤ β n := (le_div_iff₀ hlog_pos).mp hβlog
  have hlog4L_ge1 : (1 : ℝ) ≤ Real.log (4 * (L n : ℝ)) := by
    have h4L : Real.exp 1 ≤ 4 * (L n : ℝ) := by
      have hL1 : (1 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast hL_pos n
      linarith only [Real.exp_one_lt_d9, hL1]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h4L
  -- Decay rate r0^L ≤ exp (-β/8) ≤ n^(-20) and r1^L ≤ exp (-β/16) ≤ n^(-10)
  have hexp_β8 : Real.exp (-(β n / 8)) ≤ (n : ℝ) ^ (-(20 : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    linarith only [hβ_ge_160]
  have hexp_β16 : Real.exp (-(β n / 16)) ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    linarith only [hβ_ge_160]
  have hn_neg10 : (n : ℝ) ^ (-(10 : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hn_neg20 : (n : ℝ) ^ (-(20 : ℝ)) ≤ 1 / (n : ℝ) ^ 4 := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  -- Step A: Tilt parameter δ = 512 * √(log (4 L n) / n)
  let δ : ℝ := 512 * Real.sqrt (Real.log (4 * (L n : ℝ)) / (n : ℝ))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith only [hlog4L_ge1]) hn_pos))
  have hδ_le : δ ≤ 1 / 10 := by
    dsimp only [δ]
    have h1 : (5120 : ℝ) ^ 2 * Clog * Real.log (n : ℝ) ≤ (n : ℝ) :=
      (le_div_iff₀ hlog_pos).mp hnlog
    have h2 : Real.log (4 * (L n : ℝ)) / (n : ℝ) ≤ (1 / 5120 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hn_pos]
      have h3 : (5120 : ℝ) ^ 2 * Real.log (4 * (L n : ℝ)) ≤ (n : ℝ) := by
        nlinarith only [hlog4Ln, h1]
      linarith only [h3]
    have hsq := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 5120)] at hsq
    linarith only [hsq]
  -- Step B: Bound single-slice spike probability under tiltedPMF at s - δ by 1 / (4 L n)
  let a0 := tmField (L n) (β n) (s n)
  let a1 := tmField (L n) (β n) (s n - δ)
  let ω := trotterOmega (L n) (β n) (s n)
  have ha0 : 0 < a0 := tmField_pos (L n) (β n) (s n)
  have ha1 : 0 < a1 := tmField_pos (L n) (β n) (s n - δ)
  have ha1_le1 : a1 ≤ 1 := tmField_le_one (hβ_pos n).le (by linarith only [hs_lo, hδ_le])
  have hω : 0 < ω := trotterOmega_pos (hL_pos n) (hβ_pos n) (hs1 n)
  have hp1_ge : 1 / 4 + 6 * Real.sqrt (Real.log (4 * (L n : ℝ)) / (n : ℝ)) +
      (n : ℝ) ^ η / (2 * (n : ℝ)) ≤ tmPFinite (L n) a1 ω := by
    have htil := tmPInf_tilted_ge (hL_pos n) (hβ_pos n) hsc_100 hδ_pos hδ_le hβL_100
    have hfin := (tmPFinite_sub_tmPInf (L := L n) ha1 ha1_le1 hω).1
    have hsq_ge : 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt (Real.log (4 * (L n : ℝ)) / (n : ℝ)) := by
      rw [Real.sqrt_div (by linarith only [hlog4L_ge1])]
      have h1 : (1 : ℝ) ≤ Real.sqrt (Real.log (4 * (L n : ℝ))) := by
        rw [Real.le_sqrt zero_le_one (by linarith only [hlog4L_ge1])]
        linarith only [hlog4L_ge1]
      exact div_le_div_of_nonneg_right h1 hsqn_pos.le
    have hwin_eta : (n : ℝ) ^ η / (2 * (n : ℝ)) ≤ 1 / Real.sqrt (n : ℝ) := by
      have h1 : (n : ℝ) ^ η ≤ Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hn1 hη_lt.le
      have h2 : (n : ℝ) ^ η / (2 * (n : ℝ)) ≤ Real.sqrt (n : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [h1, hn_pos, hsqn_pos]
      have h3 : Real.sqrt (n : ℝ) / (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
        field_simp [hn_pos.ne', hsqn_pos.ne']; exact Real.sq_sqrt hn_pos.le
      linarith only [h2, h3]
    have herr_le : 5 * |s n - sCrit| + 6 * (β n / (L n : ℝ)) ≤ 1 / Real.sqrt (n : ℝ) := by
      have h1 : 11 / (200 * Real.sqrt (n : ℝ)) ≤ 1 / Real.sqrt (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hsqn_pos]; linarith only [hsqn_pos]
      have h2 : 5 * (1 / (200 * Real.sqrt (n : ℝ))) + 6 * (1 / (200 * Real.sqrt (n : ℝ))) =
          11 / (200 * Real.sqrt (n : ℝ)) := by ring
      linarith only [hscrit, hβLn, h1, h2]
    have hδ64 : (1 / 64 : ℝ) * δ = 8 * Real.sqrt (Real.log (4 * (L n : ℝ)) / (n : ℝ)) := by
      dsimp only [δ]; ring
    linarith only [htil, hfin, hsq_ge, hwin_eta, herr_le, hδ64]
  have hspike_small : binomSpikeProb n η (tmPFinite (L n) a1 ω) ≤ 1 / (4 * (L n : ℝ)) := by
    have hp1_mem := tmPFinite_mem_Ioo (L := L n) ha1 hω
    have hgap_n :
        6 * Real.sqrt ((n : ℝ) * Real.log (4 * (L n : ℝ))) ≤
          tmPFinite (L n) a1 ω * (n : ℝ) - ((n : ℝ) / 4 + (n : ℝ) ^ η / 2) := by
      have hmul := mul_le_mul_of_nonneg_right hp1_ge hn_pos.le
      have hsq_mul : Real.sqrt (Real.log (4 * (L n : ℝ)) / (n : ℝ)) * (n : ℝ) =
          Real.sqrt ((n : ℝ) * Real.log (4 * (L n : ℝ))) := by
        rw [Real.sqrt_div (by linarith only [hlog4L_ge1]), Real.sqrt_mul hn_pos.le]
        have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [hsqn_pos.ne']
        nlinarith only [hsq]
      have heta_mul : ((n : ℝ) ^ η / (2 * (n : ℝ))) * (n : ℝ) = (n : ℝ) ^ η / 2 := by
        field_simp [hn_pos.ne']
      linarith only [hmul, hsq_mul, heta_mul]
    have habove : (n : ℝ) / 4 + (n : ℝ) ^ η / 2 ≤ tmPFinite (L n) a1 ω * (n : ℝ) := by
      have : 0 ≤ 6 * Real.sqrt ((n : ℝ) * Real.log (4 * (L n : ℝ))) := by positivity
      linarith only [hgap_n, this]
    refine (binomSpikeProb_le_exp_of_gt (by omega : 1 ≤ n)
      hp1_mem.1.le hp1_mem.2.le habove).trans ?_
    have hsq_gap :
        36 * ((n : ℝ) * Real.log (4 * (L n : ℝ))) ≤
          (tmPFinite (L n) a1 ω * (n : ℝ) - ((n : ℝ) / 4 + (n : ℝ) ^ η / 2)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hgap_n 2
      have h2 : (6 * Real.sqrt ((n : ℝ) * Real.log (4 * (L n : ℝ)))) ^ 2 =
          36 * ((n : ℝ) * Real.log (4 * (L n : ℝ))) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      linarith only [h1, h2]
    have harg : Real.log (4 * (L n : ℝ)) ≤
        (tmPFinite (L n) a1 ω * (n : ℝ) - ((n : ℝ) / 4 + (n : ℝ) ^ η / 2)) ^ 2 / (4 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hsq_gap, hn_pos, hlog4L_ge1]
    calc Real.exp (-((tmPFinite (L n) a1 ω * (n : ℝ) - ((n : ℝ) / 4 + (n : ℝ) ^ η / 2)) ^ 2 /
            (4 * (n : ℝ))))
        ≤ Real.exp (-Real.log (4 * (L n : ℝ))) := Real.exp_le_exp.mpr (by linarith only [harg])
      _ = 1 / (4 * (L n : ℝ)) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  -- Step C: Apply tilted partition-function ratio bound
  have hZratio_raw :=
    partitionFn_ratio_le_of_tilt (α := α) (by omega : 1 ≤ n) (hL_pos n) (hβ_pos n) (hs1 n)
      hδ_pos hspike_small
  have hr1_L : tmRatio a1 ω ^ L n ≤ 1 / (n : ℝ) ^ 2 := by
    have hr1_le : tmRatio a1 ω ≤ Real.exp (-(β n * (1 - δ) / (8 * (L n : ℝ)))) :=
      tmRatio_tilted_le_exp (hL_pos n) (hβ_pos n) (by linarith only [hs_lo, hδ_le]) (hs1 n)
        hδ_pos.le hβL_le
    have hr1_pow : tmRatio a1 ω ^ L n ≤ Real.exp (-(β n / 16)) := by
      calc tmRatio a1 ω ^ L n
          ≤ Real.exp (-(β n * (1 - δ) / (8 * (L n : ℝ)))) ^ L n :=
            pow_le_pow_left₀ (tmRatio_pos ha1 hω).le hr1_le (L n)
        _ = Real.exp (-(β n * (1 - δ) / 8)) := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp [hL_r.ne']
        _ ≤ Real.exp (-(β n / 16)) := Real.exp_le_exp.mpr (by nlinarith only [hβ_pos n, hδ_le])
    exact hr1_pow.trans (hexp_β16.trans hn_neg10)
  have hZratio :
      spikelessPartitionFn n (L n) (β n) (s n) / spikePartitionFn n (L n) α η (β n) (s n) ≤
        2 * Real.exp (6000000 * β n * Real.log (4 * (L n : ℝ))) := by
    refine hZratio_raw.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have ha0_le1 : a0 ≤ 1 := tmField_le_one (hβ_pos n).le (hs0 n)
    have hdiff_p : tmPFinite (L n) a1 ω - tmPFinite (L n) a0 ω ≤ 20 * δ + 1 / (n : ℝ) ^ 2 := by
      have h1 := (tmPFinite_sub_tmPInf (L := L n) ha1 ha1_le1 hω).2
      have h0 := (tmPFinite_sub_tmPInf (L := L n) ha0 ha0_le1 hω).1
      have hlip := tmPInf_tilted_sub_le (hL_pos n) (hβ_pos n) hsc_100 hδ_pos.le hδ_le hβL_100
      linarith only [h1, h0, hlip, hr1_L]
    have hδ_sq : (n : ℝ) * δ ^ 2 = (512 : ℝ) ^ 2 * Real.log (4 * (L n : ℝ)) := by
      dsimp only [δ]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith only [hlog4L_ge1]) hn_pos.le)]
      field_simp [hn_pos.ne']
    have hδ_sqrt : Real.sqrt (n : ℝ) * δ = 512 * Real.sqrt (Real.log (4 * (L n : ℝ))) := by
      dsimp only [δ]
      rw [Real.sqrt_div (by linarith only [hlog4L_ge1])]
      field_simp [hsqn_pos.ne']
    have hsqrt_log_le : Real.sqrt (Real.log (4 * (L n : ℝ))) ≤ Real.log (4 * (L n : ℝ)) := by
      rw [Real.sqrt_le_left (by linarith only [hlog4L_ge1])]
      nlinarith only [hlog4L_ge1]
    have hn_inv : (n : ℝ) * (1 / (n : ℝ) ^ 2) ≤ Real.sqrt (n : ℝ) := by
      have h1 : (n : ℝ) * (1 / (n : ℝ) ^ 2) = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      rw [h1]
      have h2 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn1
      linarith only [h2, hsqn_ge8]
    have hinner :
        δ * ((n : ℝ) * (tmPFinite (L n) a1 ω - tmPFinite (L n) a0 ω) + 2 * Real.sqrt (n : ℝ)) ≤
          6000000 * Real.log (4 * (L n : ℝ)) := by
      have h1 : (n : ℝ) * (tmPFinite (L n) a1 ω - tmPFinite (L n) a0 ω) + 2 * Real.sqrt (n : ℝ) ≤
          20 * ((n : ℝ) * δ) + 3 * Real.sqrt (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hdiff_p hn_pos.le
        linarith only [hmul, hn_inv]
      have h2 := mul_le_mul_of_nonneg_left h1 hδ_pos.le
      nlinarith only [h2, hδ_sq, hδ_sqrt, hsqrt_log_le, hlog4L_ge1]
    have hmulβ := mul_le_mul_of_nonneg_left hinner (hβ_pos n).le
    linarith only [hmulβ]
  -- Step D: Lower bound 𝔼[ST] and concentrate ST ≥ 𝔼[ST] / 2 with prob ≥ 1 - 4 ε
  have hr0_L : tmRatio a0 ω ^ L n ≤ 1 / (n : ℝ) ^ 4 := by
    have hr0_le := tmRatio_spikeless_le_exp (hL_pos n) (hβ_pos n) (hs0 n) (hs1 n) hβL_le
    have hpow : tmRatio a0 ω ^ L n ≤ Real.exp (-(β n / 8)) := by
      calc tmRatio a0 ω ^ L n
          ≤ Real.exp (-(β n / (8 * (L n : ℝ)))) ^ L n :=
            pow_le_pow_left₀ (tmRatio_pos ha0 hω).le hr0_le (L n)
        _ = Real.exp (-(β n / 8)) := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp [hL_r.ne']
    exact hpow.trans (hexp_β8.trans hn_neg20)
  have hp0_near : |tmPFinite (L n) a0 ω - 1 / 4| ≤ 1 / (8 * Real.sqrt (n : ℝ)) := by
    have h1 := tmPInf_near_quarter (s := s n) (hL_pos n) (hβ_pos n) (by linarith only [hsc_100])
      (by linarith only [hβL_100])
    have ha0_le1 : a0 ≤ 1 := tmField_le_one (hβ_pos n).le (hs0 n)
    have hfin := tmPFinite_sub_tmPInf (L := L n) ha0 ha0_le1 hω
    have htri := abs_sub_le (tmPFinite (L n) a0 ω) (tmPInf a0 ω) (1 / 4)
    have habs_fin : |tmPFinite (L n) a0 ω - tmPInf a0 ω| ≤ 1 / (n : ℝ) ^ 4 := by
      rw [abs_of_nonneg hfin.1]; exact hfin.2.trans hr0_L
    have hinv4 : 1 / (n : ℝ) ^ 4 ≤ 1 / (40 * Real.sqrt (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left hn_pos.le]; nlinarith only [hn1]
      have hn64_r : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn64_r]
      have hn4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
        have hpow : (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
        nlinarith only [hpow, hn2, hn64_r]
      nlinarith only [hsq, hn64_r, hn2, hn4]
    have hsum : 10 * (1 / (200 * Real.sqrt (n : ℝ)) + 1 / (200 * Real.sqrt (n : ℝ))) +
        1 / (40 * Real.sqrt (n : ℝ)) = 1 / (8 * Real.sqrt (n : ℝ)) := by ring
    linarith only [htri, h1, habs_fin, hinv4, hscrit, hβLn, hsum]
  have hwin_half : (n : ℝ) ^ η ≤ Real.sqrt (n : ℝ) / 2 := by
    have hmul : (n : ℝ) ^ η * (n : ℝ) ^ (1 / 2 - η) = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; congr 1; ring
    have hpos_eta : 0 < (n : ℝ) ^ η := Real.rpow_pos_of_pos hn_pos η
    nlinarith only [hmul, hsqeta, hpos_eta]
  have hqL_ge : (1 / 40 : ℝ) * (n : ℝ) ^ (η - 1 / 2) ≤ binomSpikeProb n η (tmPFinite (L n) a0 ω) :=
    binomSpikeProb_ge_of_near_quarter hn64 hη0 hwin_half hp0_near
  have hqL_pos : 0 < binomSpikeProb n η (tmPFinite (L n) a0 ω) :=
    lt_of_lt_of_le (by positivity) hqL_ge
  -- Choose g0 = ⌈(8 L n / β n) * (10 log n)⌉ for variance concentration
  let gReal : ℝ := (8 * (L n : ℝ) / β n) * (10 * Real.log (n : ℝ))
  have hgReal_pos : 0 < gReal := by
    dsimp only [gReal]; have := hβ_pos n; positivity
  let g0 : ℕ := Nat.ceil gReal
  have hg0_ge : gReal ≤ (g0 : ℝ) := Nat.le_ceil gReal
  have hg0_lt : (g0 : ℝ) < gReal + 1 := Nat.ceil_lt_add_one hgReal_pos.le
  have hg0_1 : 1 ≤ g0 := Nat.one_le_iff_ne_zero.mpr fun hz ↦ by
    have h0 : (g0 : ℝ) = 0 := by exact_mod_cast hz
    linarith only [h0, hg0_ge, hgReal_pos]
  have hgReal_le_half : gReal ≤ (L n : ℝ) / 2 := by
    dsimp only [gReal]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (hβ_pos n) (by norm_num)]
    nlinarith only [hβ_ge_160, hL_r]
  have hg0_le : g0 ≤ L n := by
    have hLn_ge2 : (2 : ℝ) ≤ (L n : ℝ) := by
      have : (2 : ℝ) ≤ β n := by linarith only [hβ_ge_160, hlog4]
      linarith only [this, hβL_le]
    have : (g0 : ℝ) ≤ (L n : ℝ) := by linarith only [hg0_lt, hgReal_le_half, hLn_ge2]
    exact_mod_cast this
  have hrpow_inv : (n : ℝ) ^ (1 / 2 - η) * (n : ℝ) ^ (η - 1 / 2) = 1 := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hshift :
      (3 * (n : ℝ) * tmRatio a0 ω ^ L n + ((4 * g0 : ℕ) : ℝ) / (L n : ℝ)) ≤
        (ε / 16) * binomSpikeProb n η (tmPFinite (L n) a0 ω) := by
    have hterm1 : 3 * (n : ℝ) * tmRatio a0 ω ^ L n ≤ (ε / 1280) * (n : ℝ) ^ (η - 1 / 2) := by
      have h1 : 3 * (n : ℝ) * tmRatio a0 ω ^ L n ≤ 3 / (n : ℝ) ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left hr0_L (by positivity : 0 ≤ 3 * (n : ℝ))
        have hre : 3 * (n : ℝ) * (1 / (n : ℝ) ^ 4) = 3 / (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']
        linarith only [hm, hre]
      have h2 : 3 / (n : ℝ) ^ 3 ≤ (ε / 1280) * (n : ℝ) ^ (η - 1 / 2) := by
        have hne : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (η - 1 / 2) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hη0])
        have h3 : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        have h4 : 1 / (n : ℝ) ≤ (n : ℝ) ^ (η - 1 / 2) := by
          rw [one_div, ← Real.rpow_neg_one]; linarith only [hne, h3]
        have h5 : 3 / (n : ℝ) ^ 2 ≤ ε / 1280 := by
          have h6 : 160000 / ε ≤ (n : ℝ) := hneps
          rw [div_le_iff₀ hε_pos] at h6
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [h6, hn1, hε_pos]
        have h6 : 3 / (n : ℝ) ^ 3 = (3 / (n : ℝ) ^ 2) * (1 / (n : ℝ)) := by ring
        rw [h6]
        exact mul_le_mul h5 h4 (by positivity) (by positivity)
      linarith only [h1, h2]
    have hterm2 : ((4 * g0 : ℕ) : ℝ) / (L n : ℝ) ≤ (ε / 1280) * (n : ℝ) ^ (η - 1 / 2) := by
      have hg0_le2 : (g0 : ℝ) ≤ 2 * gReal := by
        have h1 : 1 ≤ gReal := by
          dsimp only [gReal]
          have hLβ : 1 ≤ (L n : ℝ) / β n := (one_le_div (hβ_pos n)).mpr hβL_le
          have hre : (8 * (L n : ℝ) / β n) * (10 * Real.log (n : ℝ)) =
              80 * ((L n : ℝ) / β n) * Real.log (n : ℝ) := by ring
          rw [hre]; nlinarith only [hLβ, hlog4]
        linarith only [hg0_lt, h1]
      have hdiv_g : ((4 * g0 : ℕ) : ℝ) / (L n : ℝ) ≤ 640 * Real.log (n : ℝ) / β n := by
        push_cast
        have h1 : 4 * (g0 : ℝ) ≤ 8 * gReal := by linarith only [hg0_le2]
        have h2 : 8 * gReal / (L n : ℝ) = 640 * Real.log (n : ℝ) / β n := by
          dsimp only [gReal]; field_simp [hL_r.ne', (hβ_pos n).ne']; ring
        have h3 := div_le_div_of_nonneg_right h1 hL_r.le
        linarith only [h2, h3]
      refine hdiv_g.trans ?_
      rw [div_le_iff₀ (hβ_pos n)]
      have hβ_big : (1280000 / ε) * ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ)) ≤ β n :=
        (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hn_pos _) hlog_pos)).mp hβnlog
      have hmul := mul_le_mul_of_nonneg_left hβ_big
        (mul_nonneg (by positivity : (0 : ℝ) ≤ ε / 1280)
          (Real.rpow_pos_of_pos hn_pos (η - 1 / 2)).le)
      have hlhs :
          (ε / 1280) * (n : ℝ) ^ (η - 1 / 2) *
            ((1280000 / ε) * ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ))) =
          1000 * Real.log (n : ℝ) := by
        calc (ε / 1280) * (n : ℝ) ^ (η - 1 / 2) *
              ((1280000 / ε) * ((n : ℝ) ^ (1 / 2 - η) * Real.log (n : ℝ)))
            = (ε / ε) * ((n : ℝ) ^ (1 / 2 - η) * (n : ℝ) ^ (η - 1 / 2)) *
                (1000 * Real.log (n : ℝ)) := by ring
          _ = 1000 * Real.log (n : ℝ) := by rw [div_self hε_pos.ne', hrpow_inv, one_mul, one_mul]
      linarith only [hmul, hlhs, hlog_pos]
    have hq_mul : (ε / 640) * (n : ℝ) ^ (η - 1 / 2) ≤
        (ε / 16) * binomSpikeProb n η (tmPFinite (L n) a0 ω) := by
      have hm := mul_le_mul_of_nonneg_left hqL_ge (by positivity : (0 : ℝ) ≤ ε / 16)
      linarith only [hm]
    linarith only [hterm1, hterm2, hq_mul]
  have htail :
      (n : ℝ) * (8 * Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) + Real.exp (-(β n / 8))) ≤
        (ε / 4) * binomSpikeProb n η (tmPFinite (L n) a0 ω) ^ 2 := by
    have hexp_g : Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 10 * Real.log (n : ℝ) ≤ β n * (g0 : ℝ) / (8 * (L n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : gReal * β n = 8 * (L n : ℝ) * (10 * Real.log (n : ℝ)) := by
          dsimp only [gReal]; field_simp [(hβ_pos n).ne']
        nlinarith only [hg0_ge, hmul, hβ_pos n]
      linarith only [h1]
    have hsum9 : (n : ℝ) * (8 * Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) +
        Real.exp (-(β n / 8))) ≤ 9 / (n : ℝ) ^ 9 := by
      have h20_10 : (n : ℝ) ^ (-(20 : ℝ)) ≤ (n : ℝ) ^ (-(10 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h1 : 8 * Real.exp (-(β n * (g0 : ℝ) / (8 * (L n : ℝ)))) + Real.exp (-(β n / 8)) ≤
          9 * (n : ℝ) ^ (-(10 : ℝ)) := by linarith only [hexp_g, hexp_β8, h20_10]
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      have h3 : (n : ℝ) * (9 * (n : ℝ) ^ (-(10 : ℝ))) = 9 / (n : ℝ) ^ 9 := by
        rw [Real.rpow_neg hn_pos.le, show ((10 : ℝ)) = ((10 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        field_simp [hn_pos.ne']
      linarith only [h2, h3]
    have hq_sq :
        (1 / 1600 : ℝ) * (1 / (n : ℝ)) ≤ binomSpikeProb n η (tmPFinite (L n) a0 ω) ^ 2 := by
      have h1 : ((1 / 40 : ℝ) * (n : ℝ) ^ (η - 1 / 2)) ^ 2 ≤
          binomSpikeProb n η (tmPFinite (L n) a0 ω) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hqL_ge 2
      have h2 : (1 / (n : ℝ)) ≤ ((n : ℝ) ^ (η - 1 / 2)) ^ 2 := by
        rw [one_div, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg_one]
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        push_cast; linarith only [hη0]
      rw [mul_pow] at h1
      nlinarith only [h1, h2]
    have hcmp : 9 / (n : ℝ) ^ 9 ≤ (ε / 4) * ((1 / 1600 : ℝ) * (1 / (n : ℝ))) := by
      have h1 : 160000 / ε ≤ (n : ℝ) := hneps
      rw [div_le_iff₀ hε_pos] at h1
      have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 9 := pow_le_pow_right₀ hn1 (by norm_num)
      have h3 : 9 / (n : ℝ) ^ 9 ≤ 9 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
      have h4 : 9 / (n : ℝ) ^ 2 ≤ (ε / 6400) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith only [h1, hn_pos, hε_pos]
      have h5 : (ε / 4) * ((1 / 1600 : ℝ) * (1 / (n : ℝ))) = (ε / 6400) / (n : ℝ) := by ring
      linarith only [h3, h4, h5]
    have hmul_q := mul_le_mul_of_nonneg_left hq_sq (by positivity : (0 : ℝ) ≤ ε / 4)
    linarith only [hsum9, hcmp, hmul_q]
  have hconc := var_spikeTime_ratio_small (hL_pos n) (hβ_pos n) (hs0 n) (hs1 n) hβL_le
    hε_pos hqL_pos g0 hg0_1 hg0_le hshift htail hε1
  -- Step E: Every x with ST(x) ≥ (L n) * qL / 2 belongs to omegaTheta ... θ
  have hsub_omega :
      {x : Fin (L n) → Fin n → Bool |
          (L n : ℝ) * binomSpikeProb n η (tmPFinite (L n) a0 ω) / 2 ≤
            (spikeTime n (L n) η x : ℝ)} ⊆
        omegaTheta (spikePMF n (L n) α η (hL_pos n) (hβ_pos n) (hs1 n))
          (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n)) θ := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rw [mem_omegaTheta_iff]
    have hpt_pos : 0 < (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n) x).toReal := by
      rw [spikelessPMF_eq_tiltedPMF (hL_pos n) (hβ_pos n) (hs1 n), tiltedPMF_apply_toReal]
      exact div_pos (tiltedWeight_pos n (L n) ha0 hω x) (tiltedPartitionFn_pos n (L n) ha0 hω)
    rw [← div_lt_iff₀ hpt_pos, spikePMF_div_spikelessPMF]
    have hst_ge : (1 / 80 : ℝ) * (L n : ℝ) * (n : ℝ) ^ (η - 1 / 2) ≤
        (spikeTime n (L n) η x : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hqL_ge hL_r.le
      linarith only [hx, hm]
    have hcoef_pos : 0 < β n * s n * (n : ℝ) ^ α / (L n : ℝ) := by
      have := hβ_pos n; have := Real.rpow_pos_of_pos hn_pos α; positivity
    have hpen : (1 / 200 : ℝ) * β n * (n : ℝ) ^ (α + η - 1 / 2) ≤
        (β n * s n * (n : ℝ) ^ α / (L n : ℝ)) * (spikeTime n (L n) η x : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hst_ge hcoef_pos.le
      have h2 : (β n * s n * (n : ℝ) ^ α / (L n : ℝ)) *
            ((1 / 80 : ℝ) * (L n : ℝ) * (n : ℝ) ^ (η - 1 / 2)) =
          (s n / 80) * β n * (n : ℝ) ^ (α + η - 1 / 2) := by
        have hadd : (n : ℝ) ^ α * (n : ℝ) ^ (η - 1 / 2) = (n : ℝ) ^ (α + η - 1 / 2) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hre : (β n * s n * (n : ℝ) ^ α / (L n : ℝ)) *
              ((1 / 80 : ℝ) * (L n : ℝ) * (n : ℝ) ^ (η - 1 / 2)) =
            (s n / 80) * β n * ((n : ℝ) ^ α * (n : ℝ) ^ (η - 1 / 2)) := by
          field_simp [hL_r.ne']
        rw [hre, hadd]
      have h3 : (1 / 200 : ℝ) ≤ s n / 80 := by linarith only [hs_lo]
      have h4 : 0 < β n * (n : ℝ) ^ (α + η - 1 / 2) :=
        mul_pos (hβ_pos n) (Real.rpow_pos_of_pos hn_pos _)
      nlinarith only [h1, h2, h3, h4]
    have hexp_bound :
        (spikelessPartitionFn n (L n) (β n) (s n) / spikePartitionFn n (L n) α η (β n) (s n)) *
            Real.exp (-(β n * s n * (n : ℝ) ^ α / (L n : ℝ)) * (spikeTime n (L n) η x : ℝ)) ≤
          2 * Real.exp
            (6000000 * β n * Real.log (4 * (L n : ℝ)) -
              (1 / 200 : ℝ) * β n * (n : ℝ) ^ (α + η - 1 / 2)) := by
      have hneg : -(β n * s n * (n : ℝ) ^ α / (L n : ℝ)) * (spikeTime n (L n) η x : ℝ) ≤
          -((1 / 200 : ℝ) * β n * (n : ℝ) ^ (α + η - 1 / 2)) := by linarith only [hpen]
      have hmul := mul_le_mul hZratio (Real.exp_le_exp.mpr hneg) (Real.exp_pos _).le (by positivity)
      rw [mul_assoc (2 : ℝ), ← Real.exp_add] at hmul
      have hsub : 6000000 * β n * Real.log (4 * (L n : ℝ)) +
            -((1 / 200 : ℝ) * β n * (n : ℝ) ^ (α + η - 1 / 2)) =
          6000000 * β n * Real.log (4 * (L n : ℝ)) -
            (1 / 200 : ℝ) * β n * (n : ℝ) ^ (α + η - 1 / 2) := by ring
      rwa [hsub] at hmul
    refine lt_of_le_of_lt hexp_bound ?_
    have hgap_mul : 2000000000 * Clog * Real.log (n : ℝ) ≤ (n : ℝ) ^ (α + η - 1 / 2) :=
      (le_div_iff₀ hlog_pos).mp hgap
    have hexp_lt :
        6000000 * β n * Real.log (4 * (L n : ℝ)) -
            (1 / 200 : ℝ) * β n * (n : ℝ) ^ (α + η - 1 / 2) < -Real.log (2 / θ) := by
      have h1 : 6000000 * Real.log (4 * (L n : ℝ)) ≤ 6000000 * (Clog * Real.log (n : ℝ)) := by
        linarith only [hlog4Ln]
      have h2 : 10000000 * (Clog * Real.log (n : ℝ)) ≤
          (1 / 200 : ℝ) * (n : ℝ) ^ (α + η - 1 / 2) := by
        linarith only [hgap_mul]
      have hClog_ge2 : (2 : ℝ) ≤ Clog := by
        dsimp only [Clog]
        have : (0 : ℝ) ≤ (Kdeg : ℝ) := Nat.cast_nonneg Kdeg
        linarith only [this]
      have hprod_ge : (2 : ℝ) ≤ 4000000 * (Clog * Real.log (n : ℝ)) := by
        nlinarith only [hClog_ge2, hlog4]
      have hdiff_le :
          6000000 * Real.log (4 * (L n : ℝ)) - (1 / 200 : ℝ) * (n : ℝ) ^ (α + η - 1 / 2) ≤ -2 := by
        linarith only [h1, h2, hprod_ge]
      have hmul := mul_le_mul_of_nonneg_left hdiff_le (hβ_pos n).le
      have hrew :
          β n * (6000000 * Real.log (4 * (L n : ℝ)) - (1 / 200 : ℝ) * (n : ℝ) ^ (α + η - 1 / 2)) =
            6000000 * β n * Real.log (4 * (L n : ℝ)) -
              (1 / 200 : ℝ) * β n * (n : ℝ) ^ (α + η - 1 / 2) := by ring
      linarith only [hmul, hrew, hβ_pos n, hβθ]
    have hlt_exp :
        Real.exp (6000000 * β n * Real.log (4 * (L n : ℝ)) -
            (1 / 200 : ℝ) * β n * (n : ℝ) ^ (α + η - 1 / 2)) < Real.exp (-Real.log (2 / θ)) :=
      Real.exp_lt_exp.mpr hexp_lt
    have hrhs : 2 * Real.exp (-Real.log (2 / θ)) = θ := by
      rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hθ)]
      field_simp [hθ.ne']
    nlinarith only [hlt_exp, hrhs]
  have hprob_ge : 1 - 4 * ε ≤
      pmfProb (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
        (omegaTheta (spikePMF n (L n) α η (hL_pos n) (hβ_pos n) (hs1 n))
          (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n)) θ) :=
    hconc.trans (pmfProb_mono _ hsub_omega)
  have hprob_le :
      pmfProb (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
        (omegaTheta (spikePMF n (L n) α η (hL_pos n) (hβ_pos n) (hs1 n))
          (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n)) θ) ≤ 1 :=
    pmfProb_le_one _ _
  rw [Real.dist_eq, abs_lt]
  have h4ε : 4 * ε < ε0 := by
    have : ε ≤ ε0 / 8 := min_le_left _ _
    linarith only [this, hε0]
  constructor <;> linarith only [hprob_ge, hprob_le, h4ε, hε0]

/-- Direct logical negation of Lemma 4.1: there is no constant threshold
`θ > 0` and decay rate `c > 0` with `\tilde{\pi}_n(Ω_{θ, n}) ≤ exp (-c n)` eventually. -/
theorem refute_leakage_probability_neg {α η cβ CL : ℝ} {Kdeg : ℕ}
    (hη0 : 0 ≤ η) (hαη_gt : 1 / 2 < α + η) (hα2η : α + 2 * η ≤ 1)
    (hcβ : 0 < cβ)
    {L : ℕ → ℕ} {β s : ℕ → ℝ}
    (hL_pos : ∀ n, 0 < L n) (hβ_pos : ∀ n, 0 < β n)
    (hs0 : ∀ n, 0 ≤ s n) (hs1 : ∀ n, s n < 1)
    (hβ_lo : ∀ᶠ n : ℕ in atTop, cβ * (n : ℝ) ^ (1 / 2 + α + η) ≤ β n)
    (hβL_small : ∀ᶠ n : ℕ in atTop, β n / (L n : ℝ) ≤ 1 / (200 * Real.sqrt (n : ℝ)))
    (hL_poly : ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≤ CL * (n : ℝ) ^ Kdeg)
    (hs_crit : ∀ᶠ n : ℕ in atTop, |s n - sCrit| ≤ 1 / (200 * Real.sqrt (n : ℝ))) :
    ¬ ∃ θ : ℝ, 0 < θ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop,
        pmfProb (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
          (omegaTheta (spikePMF n (L n) α η (hL_pos n) (hβ_pos n) (hs1 n))
            (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n)) θ) ≤
          Real.exp (-c * (n : ℝ)) := by
  rintro ⟨θ, hθ, c, hc, hle⟩
  have ht1 := refute_leakage_probability hη0 hαη_gt hα2η hcβ hL_pos hβ_pos hs0 hs1
    hβ_lo hβL_small hL_poly hs_crit hθ
  have hge_half : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) <
        pmfProb (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
          (omegaTheta (spikePMF n (L n) α η (hL_pos n) (hβ_pos n) (hs1 n))
            (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n)) θ) :=
    ht1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hexp_small : ∀ᶠ n : ℕ in atTop, Real.exp (-c * (n : ℝ)) < 1 / 2 := by
    have ht0 : Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n : ℕ ↦ -(c * (n : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_natCast_atTop_atTop)
      exact (Real.tendsto_exp_atBot.comp hneg).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [neg_mul]
    exact ht0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n, h1, h2, h3⟩ := (hle.and (hge_half.and hexp_small)).exists
  linarith only [h1, h2, h3]

/-! ### Standing-Hypothesis Joint Non-Vacuity Witness -/

/-- **Unconditional joint non-vacuity witness** for the standing hypotheses of
`refute_leakage_probability` (and `refute_leakage_probability_neg`), instantiated at
`α = 7/10`, `η = 1/10`, `β(n) = max 1 (n^(13/10))`, `L(n) = ⌈n^2 β(n)^(3/2)⌉ + 1`,
`s(n) = sCrit = 4 - 2 √3`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (α η cβ CL : ℝ) (Kdeg : ℕ) (L : ℕ → ℕ) (β s : ℕ → ℝ)
      (hL_pos : ∀ n, 0 < L n) (hβ_pos : ∀ n, 0 < β n) (hs1 : ∀ n, s n < 1),
      (∀ n, 0 ≤ s n) ∧
      0 ≤ α ∧ 0 ≤ η ∧ 1 / 2 < α + η ∧ α + 2 * η ≤ 1 ∧ 0 < cβ ∧ 0 < CL ∧
      (∀ᶠ n : ℕ in atTop, cβ * (n : ℝ) ^ (1 / 2 + α + η) ≤ β n) ∧
      (∀ᶠ n : ℕ in atTop, β n / (L n : ℝ) ≤ 1 / (200 * Real.sqrt (n : ℝ))) ∧
      (∀ᶠ n : ℕ in atTop, (L n : ℝ) ≤ CL * (n : ℝ) ^ Kdeg) ∧
      (∀ᶠ n : ℕ in atTop, |s n - sCrit| ≤ 1 / (200 * Real.sqrt (n : ℝ))) ∧
      (∀ θ : ℝ, 0 < θ →
        Tendsto
          (fun n : ℕ ↦
            pmfProb (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n))
              (omegaTheta (spikePMF n (L n) α η (hL_pos n) (hβ_pos n) (hs1 n))
                (spikelessPMF n (L n) (hL_pos n) (hβ_pos n) (hs1 n)) θ))
          atTop (𝓝 1)) := by
  let α : ℝ := 7 / 10
  let η : ℝ := 1 / 10
  let β : ℕ → ℝ := fun n ↦ max 1 ((n : ℝ) ^ (13 / 10 : ℝ))
  let L : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ 2 * (β n) ^ (3 / 2 : ℝ)) + 1
  let s : ℕ → ℝ := fun _ ↦ sCrit
  have hL_pos : ∀ n, 0 < L n := fun n ↦ Nat.succ_pos _
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs0 : ∀ n, 0 ≤ s n := fun _ ↦ by linarith only [sCrit_bounds.1]
  have hs1 : ∀ n, s n < 1 := fun _ ↦ by linarith only [sCrit_bounds.2]
  have hβ_lo : ∀ᶠ n : ℕ in atTop, (1 : ℝ) * (n : ℝ) ^ (1 / 2 + α + η) ≤ β n := by
    filter_upwards with n
    have hexp : (1 / 2 + α + η : ℝ) = 13 / 10 := by dsimp only [α, η]; norm_num
    rw [one_mul, hexp]
    exact le_max_right _ _
  have hβL_small : ∀ᶠ n : ℕ in atTop, β n / (L n : ℝ) ≤ 1 / (200 * Real.sqrt (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 200] with n hn200
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200
    have hL_r : (0 : ℝ) < (L n : ℝ) := Nat.cast_pos.mpr (hL_pos n)
    have hβ1 : 1 ≤ β n := le_max_left _ _
    have hβ_pow : β n ≤ (β n) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (β n)]
      exact Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
    have hLn_ge : (n : ℝ) ^ 2 * β n ≤ (L n : ℝ) := by
      have h1 : (n : ℝ) ^ 2 * (β n) ^ (3 / 2 : ℝ) ≤ (L n : ℝ) := by
        dsimp only [L]; push_cast
        linarith only [Nat.le_ceil ((n : ℝ) ^ 2 * (β n) ^ (3 / 2 : ℝ))]
      nlinarith only [h1, hβ_pow, sq_nonneg (n : ℝ)]
    have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_left hn_pos.le]; nlinarith only [hn_ge200]
    have h200 : 200 * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hsq_le, hn_ge200]
    rw [div_le_div_iff₀ hL_r (by positivity)]
    nlinarith only [hLn_ge, h200, hβ_pos n]
  have hL_poly : ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≤ (3 : ℝ) * (n : ℝ) ^ 4 := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hβ_eq : β n = (n : ℝ) ^ (13 / 10 : ℝ) :=
      max_eq_right (Real.one_le_rpow hn1 (by norm_num))
    have hβ32 : (β n) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [hβ_eq, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hceil_lt : (L n : ℝ) ≤ (n : ℝ) ^ 2 * (β n) ^ (3 / 2 : ℝ) + 2 := by
      dsimp only [L]; push_cast
      have hnn : 0 ≤ (n : ℝ) ^ 2 * (β n) ^ (3 / 2 : ℝ) := by
        have := hβ_pos n; positivity
      linarith only [Nat.ceil_lt_add_one hnn]
    have hprod : (n : ℝ) ^ 2 * (β n) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 4 := by
      have hm := mul_le_mul_of_nonneg_left hβ32 (sq_nonneg (n : ℝ))
      linarith only [hm, show (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 4 by ring]
    have h1n4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
    linarith only [hceil_lt, hprod, h1n4]
  have hs_crit : ∀ᶠ n : ℕ in atTop, |s n - sCrit| ≤ 1 / (200 * Real.sqrt (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    dsimp only [s]; simp only [sub_self, abs_zero]
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  refine ⟨α, η, 1, 3, 4, L, β, s, hL_pos, hβ_pos, hs1, hs0,
    by dsimp only [α]; norm_num, by dsimp only [η]; norm_num,
    by dsimp only [α, η]; norm_num, by dsimp only [α, η]; norm_num,
    zero_lt_one, by norm_num, hβ_lo, hβL_small, hL_poly, hs_crit, ?_⟩
  intro θ hθ
  exact refute_leakage_probability (by dsimp only [η]; norm_num)
    (by dsimp only [α, η]; norm_num) (by dsimp only [α, η]; norm_num) zero_lt_one
    hL_pos hβ_pos hs0 hs1 hβ_lo hβL_small hL_poly hs_crit hθ

end Papers.arxiv_2011_15094
