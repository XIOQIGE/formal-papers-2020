module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Alexander Kliesch, Robert
   Koenig, Eugene Tang, "Hybrid quantum-classical algorithms for approximate graph coloring",
   arXiv:2011.13420, https://arxiv.org/abs/2011.13420, DOI:
   https://doi.org/10.22331/q-2022-03-30-678. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13420.Locality
public import Papers.arxiv_2011_13420.TreeNeighborhoods
public import Papers.arxiv_2011_13420.MaxKCutConcentration
public import Papers.arxiv_2011_13420.ClassicalSim
public import Papers.arxiv_2011_13420.AngleOptimization
public import Papers.arxiv_2011_13420.RQAOA
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Typicality, QAOA Obstruction (Lemma 3.4 & Theorem 3.1), and Non-Degenerate Witnesses

Self-contained proofs of Lemma 3.4 (`lem:typical_kcut`, `main.tex:617-649`) and Theorem 3.1
(`thm:kcut_bound`, `main.tex:532-538`), together with non-degenerate joint-hypothesis witnesses,
all unconditionally under standard Lean axioms:

- **Lemma 3.4 (`lem_typical_kcut`)**: existence of a $T$-typical $d$-regular graph `G` with
  `MC_k(G) < 𝔼[MC_k] + n^{B'}` for all `B ∈ (A', 1)`, `B' ∈ (1 - B + A', 1)`, and large `n`.
- **Theorem 3.1 (`thm_kcut_bound`)**: for fixed `d ≥ 3`, `k ≥ 2`, and `p < (1/2) log_d (2m)`,
  almost every `G ∈ G^{bi}_{2m,d}` satisfies `α_p^{MC_k}(G) < (1 - 1/k) + o_d(1) + o_n(1)`.
- Concrete non-degenerate joint-hypothesis witnesses (`K_{3,3}` in `BipartiteRegularGraph 6 3`,
  nonempty ensembles satisfying Theorem 3.3, and a degree-4 `anglePoly` witness).
-/

public section

namespace Papers.arxiv_2011_13420

open SimpleGraph Filter Topology
open scoped BigOperators

/-! ### Lemma 3.4 (`lem:typical_kcut`) and Theorem 3.1 (`thm:kcut_bound`) -/

/-- **Lemma 3.4 (`lem:typical_kcut`, `main.tex:617-649`)**:
for any fixed degree `d ≥ 3`, `k : ℕ`, `A ∈ (0, 1)`, let `A' ∈ (A, 1)` be given by Lemma 3.2;
then for every `B ∈ (A', 1)` and `B' ∈ (1 - B + A', 1)`, for all sufficiently large `n` with
`2 ∣ n * d` and all `p` with `(d - 1)^(2p) < n^A`, there exists a $T$-typical $d$-regular graph
`G : RegularGraph n d` with `MC_k(G) < 𝔼_{H ∈ G_{n,d}}[MC_k(H)] + n^{B'}`. -/
theorem lem_typical_kcut {d k : ℕ} (hd : 3 ≤ d) {A : ℝ}
    (hA0 : 0 < A) (hA1 : A < 1) :
    ∃ A' ∈ Set.Ioo A 1,
      ∀ B ∈ Set.Ioo A' 1, ∀ B' ∈ Set.Ioo (1 - B + A') 1,
        ∃ N₀ : ℕ, ∀ (n p : ℕ), N₀ ≤ n → 2 ∣ n * d →
          ((d - 1 : ℕ) : ℝ) ^ (2 * p) < (n : ℝ) ^ A →
          ∃ G : RegularGraph n d,
            IsTTypical G.1 p d B ∧
            (maxKCut G.1 k : ℝ) <
              uniformExpect (fun H : RegularGraph n d ↦ (maxKCut H.1 k : ℝ)) + (n : ℝ) ^ B' := by
  classical
  obtain ⟨A', hA'_mem, C, hC_pos, htree⟩ := lem_tree_regular hd hA0 hA1
  refine ⟨A', hA'_mem, fun B hB B' hB' ↦ ?_⟩
  have hδ : 0 < (B' - 1) - (A' - B) := by linarith [hB'.1]
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((B' - 1) - (A' - B))) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop.mp htend (C * (d : ℝ) + 1)).exists_forall_of_atTop
  refine ⟨max (48 * d) (max 1 N₁), fun n p hn heven hpow ↦ ?_⟩
  have hn48 : 48 * d ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (RegularGraph n d) := nonempty_regularGraph hd1 hn48 heven
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  -- Step 1: `Pr[¬ IsTTypical] ≤ C * n^{A' - B}`.
  have hprob_nt : uniformProb (fun G : RegularGraph n d ↦ ¬ IsTTypical G.1 p d B) ≤
      C * (n : ℝ) ^ (A' - B) := (htree n p hn48 heven hpow).2 B hB
  -- Step 2: `Pr[MC_k(G) ≥ E + n^{B'}] ≤ 1 - (1 / d) * n^{B' - 1}`.
  set E : ℝ := uniformExpect (fun H : RegularGraph n d ↦ (maxKCut H.1 k : ℝ))
  have hE_le : E ≤ ((n * d : ℝ) / 2) := by
    dsimp only [E]
    rw [uniformExpect_eq]
    have hcard_pos : (0 : ℝ) < (Fintype.card (RegularGraph n d) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_iff₀ hcard_pos]
    calc ∑ H : RegularGraph n d, (maxKCut H.1 k : ℝ)
        ≤ ∑ _H : RegularGraph n d, ((n * d : ℝ) / 2) := by
          refine Finset.sum_le_sum fun H _ ↦ ?_
          have h1 : (maxKCut H.1 k : ℝ) ≤ (H.1.edgeFinset.card : ℝ) := by
            exact_mod_cast maxKCut_le_card_edgeFinset H.1 k
          have h2 : (2 : ℝ) * (H.1.edgeFinset.card : ℝ) = (n : ℝ) * (d : ℝ) := by
            exact_mod_cast two_mul_card_edgeFinset_of_isRegularOfDegree H.1
              ((isDRegular_iff H.1 d).mp H.2)
          linarith
      _ = ((n * d : ℝ) / 2) * (Fintype.card (RegularGraph n d) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    rw [uniformExpect_eq]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hnB'_pos : 0 < (n : ℝ) ^ B' := Real.rpow_pos_of_pos hn_pos B'
  have hnB'_le_n : (n : ℝ) ^ B' ≤ (n : ℝ) := by
    calc (n : ℝ) ^ B' ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hB'.2.le
      _ = (n : ℝ) := Real.rpow_one _
  have hEn_le : E + (n : ℝ) ^ B' ≤ (n : ℝ) * (d : ℝ) := by
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hprob_mc :
      uniformProb (fun G : RegularGraph n d ↦ E + (n : ℝ) ^ B' ≤ (maxKCut G.1 k : ℝ)) ≤
        1 - (1 / (d : ℝ)) * (n : ℝ) ^ (B' - 1) := by
    have hmark := uniformProb_ge_le_expect_div
      (f := fun G : RegularGraph n d ↦ (maxKCut G.1 k : ℝ))
      (fun _ ↦ Nat.cast_nonneg _) (by linarith : 0 < E + (n : ℝ) ^ B')
    have hsplit : E / (E + (n : ℝ) ^ B') = 1 - (n : ℝ) ^ B' / (E + (n : ℝ) ^ B') := by
      have hpos : E + (n : ℝ) ^ B' ≠ 0 := by linarith
      field_simp [hpos]; ring
    have hfrac_ge : (1 / (d : ℝ)) * (n : ℝ) ^ (B' - 1) ≤ (n : ℝ) ^ B' / (E + (n : ℝ) ^ B') := by
      have hr : (n : ℝ) ^ (B' - 1) = (n : ℝ) ^ B' / (n : ℝ) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one]
      rw [hr]
      have hlhs : (1 / (d : ℝ)) * ((n : ℝ) ^ B' / (n : ℝ)) =
          (n : ℝ) ^ B' / ((n : ℝ) * (d : ℝ)) := by ring
      rw [hlhs]
      exact div_le_div_of_nonneg_left hnB'_pos.le (by linarith) hEn_le
    linarith
  -- Step 3: Compare exponents `C * n^{A' - B} < (1 / d) * n^{B' - 1}` and apply union bound.
  have hlt_prob : C * (n : ℝ) ^ (A' - B) < (1 / (d : ℝ)) * (n : ℝ) ^ (B' - 1) := by
    have hbig : C * (d : ℝ) < (n : ℝ) ^ ((B' - 1) - (A' - B)) := by linarith [hN₁ n hnN1]
    have hsub : (n : ℝ) ^ ((B' - 1) - (A' - B)) = (n : ℝ) ^ (B' - 1) / (n : ℝ) ^ (A' - B) :=
      Real.rpow_sub hn_pos _ _
    rw [hsub, lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)] at hbig
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hd_pos]
    linarith
  have hnot_lt1 :
      uniformProb (fun G : RegularGraph n d ↦
        ¬ (IsTTypical G.1 p d B ∧ (maxKCut G.1 k : ℝ) < E + (n : ℝ) ^ B')) < 1 := by
    have hmono :
        uniformProb (fun G : RegularGraph n d ↦
          ¬ (IsTTypical G.1 p d B ∧ (maxKCut G.1 k : ℝ) < E + (n : ℝ) ^ B')) ≤
        uniformProb (fun G : RegularGraph n d ↦
          ¬ IsTTypical G.1 p d B ∨ E + (n : ℝ) ^ B' ≤ (maxKCut G.1 k : ℝ)) := by
      refine uniformProb_mono fun G h ↦ ?_
      by_cases ht : IsTTypical G.1 p d B
      · right; exact le_of_not_gt fun hlt ↦ h ⟨ht, hlt⟩
      · exact Or.inl ht
    have hor := uniformProb_or_le
      (fun G : RegularGraph n d ↦ ¬ IsTTypical G.1 p d B)
      (fun G : RegularGraph n d ↦ E + (n : ℝ) ^ B' ≤ (maxKCut G.1 k : ℝ))
    linarith
  exact exists_of_uniformProb_not_lt_one hnot_lt1

/-- Logarithmic level bound implies `(d - 1)^(2p) < n^A` with `A = log (d - 1) / log d ∈ (0, 1)`. -/
private theorem pow_pred_lt_rpow_of_lt_half_log {d n p : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n)
    (hp : (p : ℝ) < (1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (d : ℝ))) :
    ((d - 1 : ℕ) : ℝ) ^ (2 * p) <
      (n : ℝ) ^ (Real.log ((d - 1 : ℕ) : ℝ) / Real.log (d : ℝ)) := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd1_gt1 : (1 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < d - 1 by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  have hlogd1_pos : 0 < Real.log ((d - 1 : ℕ) : ℝ) := Real.log_pos hd1_gt1
  have h1 : (2 * (p : ℝ)) * Real.log (d : ℝ) < Real.log (n : ℝ) := by
    have h2 : 2 * (p : ℝ) < Real.log (n : ℝ) / Real.log (d : ℝ) := by linarith
    exact (lt_div_iff₀ hlogd_pos).mp h2
  have h2 : ((2 * p : ℕ) : ℝ) * Real.log ((d - 1 : ℕ) : ℝ) <
      Real.log (n : ℝ) * (Real.log ((d - 1 : ℕ) : ℝ) / Real.log (d : ℝ)) := by
    push_cast
    have hmul := mul_lt_mul_of_pos_right h1 (div_pos hlogd1_pos hlogd_pos)
    have hlhs : 2 * (p : ℝ) * Real.log (d : ℝ) * (Real.log ((d - 1 : ℕ) : ℝ) / Real.log (d : ℝ)) =
        2 * (p : ℝ) * Real.log ((d - 1 : ℕ) : ℝ) := by
      field_simp [hlogd_pos.ne']
    rwa [hlhs] at hmul
  rw [Real.rpow_def_of_pos hn_pos]
  conv_lhs =>
    rw [← Real.exp_log (show (0 : ℝ) < ((d - 1 : ℕ) : ℝ) by linarith), ← Real.exp_nat_mul]
  exact Real.exp_lt_exp.mpr h2

/-- **Theorem 3.1 (`thm:kcut_bound`, `main.tex:532-538`)**:
there exist a universal degree threshold `ζ = 3` and a vanishing function `f(d) = 1600 / √d`
(`f(d) → 0` as `d → ∞`, representing `o_d(1)`) such that for every fixed degree `d ≥ ζ`, every
`k ≥ 2`, and every error tolerances `ε > 0` (`o_n(1)`) and `δ > 0` (`o(1)`), there exists `M₀`
such that for all `m ≥ M₀` (`n = 2m`) and all QAOA levels `p < (1 / 2) log_d (2m)`,
`Pr_{G ∈ G^{bi}_{2m, d}}[α_p^{MC_k}(G) ≥ (1 - 1/k) + f(d) + ε] ≤ δ`. -/
theorem thm_kcut_bound :
    ∃ ζ : ℕ, 0 < ζ ∧
      ∃ f : ℕ → ℝ, Tendsto f atTop (nhds 0) ∧
        ∀ (d : ℕ), ζ ≤ d → ∀ (k : ℕ) (hk : 2 ≤ k),
          ∀ (ε δ : ℝ), 0 < ε → 0 < δ →
            ∃ M₀ : ℕ, ∀ (m p : ℕ), M₀ ≤ m →
              (p : ℝ) < (1 / 2 : ℝ) * (Real.log ((2 * m : ℕ) : ℝ) / Real.log (d : ℝ)) →
              have : NeZero k := ⟨by omega⟩
              uniformProb (fun G : BipartiteRegularGraph (2 * m) d ↦
                (1 - 1 / (k : ℝ)) + f d + ε ≤ qaoaApproxRatio p G.1 k) ≤ δ := by
  refine ⟨3, by omega, fun d ↦ 1600 / Real.sqrt (d : ℝ), ?_, ?_⟩
  · -- `1600 / √d → 0` as `d → ∞`.
    have hsqrt : Tendsto (fun d : ℕ ↦ Real.sqrt (d : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
        |>.congr fun d ↦ (Real.sqrt_eq_rpow (d : ℝ)).symm
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt)
  · intro d hd k hk ε δ hε hδ
    have : NeZero k := ⟨by omega⟩
    let A : ℝ := Real.log ((d - 1 : ℕ) : ℝ) / Real.log (d : ℝ)
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    have hd1_gt1 : (1 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < d - 1 by omega)
    have hd1_lt : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (show d - 1 < d by omega)
    have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
    have hlogd1_pos : 0 < Real.log ((d - 1 : ℕ) : ℝ) := Real.log_pos hd1_gt1
    have hA0 : 0 < A := div_pos hlogd1_pos hlogd_pos
    have hA1 : A < 1 := (div_lt_one hlogd_pos).mpr (Real.log_lt_log (by linarith) hd1_lt)
    -- Obtain `A'` from both `lem_typical_kcut` and `lem_tree_bipartite`.
    obtain ⟨A'₁, hA'₁_mem, htyp_kcut⟩ := lem_typical_kcut (k := k) hd hA0 hA1
    obtain ⟨A'₂, hA'₂_mem, C_bip, hCbip_pos, htree_bip⟩ := lem_tree_bipartite hd hA0 hA1
    let A' : ℝ := max A'₁ A'₂
    have hA'_lt1 : A' < 1 := max_lt hA'₁_mem.2 hA'₂_mem.2
    let B : ℝ := (A' + 1) / 2
    have hA'ltB : A' < B := by dsimp [B]; linarith
    have hB_gt1 : A'₁ < B := lt_of_le_of_lt (le_max_left A'₁ A'₂) hA'ltB
    have hB_gt2 : A'₂ < B := lt_of_le_of_lt (le_max_right A'₁ A'₂) hA'ltB
    have hB_lt1 : B < 1 := by dsimp [B]; linarith
    let B' : ℝ := (1 - B + A'₁ + 1) / 2
    have hB'_mem : B' ∈ Set.Ioo (1 - B + A'₁) 1 :=
      ⟨by dsimp [B']; linarith, by dsimp [B']; linarith⟩
    obtain ⟨N_typ, hN_typ⟩ := htyp_kcut B ⟨hB_gt1, hB_lt1⟩ B' hB'_mem
    -- Asymptotic thresholds for the `o_n(1)` energy slack and `o(1)` failure probability.
    let exp_max : ℝ := max B B'
    have hexp_lt1 : exp_max < 1 := max_lt hB_lt1 hB'_mem.2
    have h1_sub_pos : 0 < 1 - exp_max := by linarith
    have hB_sub_pos : 0 < B - A'₂ := by linarith
    have h2m_atTop : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have ht1 : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) ^ (1 - exp_max)) atTop atTop :=
      (tendsto_rpow_atTop h1_sub_pos).comp (tendsto_natCast_atTop_atTop.comp h2m_atTop)
    have ht2 : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) ^ (B - A'₂)) atTop atTop :=
      (tendsto_rpow_atTop hB_sub_pos).comp (tendsto_natCast_atTop_atTop.comp h2m_atTop)
    obtain ⟨M₁, hM₁⟩ := (Filter.tendsto_atTop.mp ht1 (8 / ε + 1)).exists_forall_of_atTop
    obtain ⟨M₂, hM₂⟩ := (Filter.tendsto_atTop.mp ht2 (C_bip / δ + 1)).exists_forall_of_atTop
    let M_exp : ℕ := Nat.ceil (12 * Real.exp (2 * (d : ℝ) ^ 2))
    let M₀ : ℕ := max (max (max (24 * d) (d + d ^ 2)) (max N_typ M_exp)) (max M₁ M₂)
    refine ⟨M₀, fun m p hm hp ↦ ?_⟩
    have hm24 : 24 * d ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _)) hm
    have hm_d2 : d + d ^ 2 ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_left _ _)) hm
    have hm_Ntyp : N_typ ≤ 2 * m := by
      have : N_typ ≤ m := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_left _ _)) hm
      omega
    have hm_exp : 12 * Real.exp (2 * (d : ℝ) ^ 2) ≤ (m : ℝ) := by
      have hceil : M_exp ≤ m := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_left _ _)) hm
      have hceilR : (M_exp : ℝ) ≤ (m : ℝ) := by exact_mod_cast hceil
      exact (Nat.le_ceil _).trans hceilR
    have hm1 : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hm2 : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have hm16 : 16 * d ≤ m := by omega
    have h2m_48 : 48 * d ≤ 2 * m := by omega
    have h2m_d2 : d + d ^ 2 ≤ 7 * (2 * m) := by omega
    have heven : 2 ∣ (2 * m) * d := ⟨m * d, by ring⟩
    have hpow : ((d - 1 : ℕ) : ℝ) ^ (2 * p) < ((2 * m : ℕ) : ℝ) ^ A :=
      pow_pred_lt_rpow_of_lt_half_log hd (by omega) hp
    -- Step 1: Pick a $T$-typical $d$-regular comparison graph `G_*` from Lemma 3.4.
    obtain ⟨G_star, hGstar_typ, hGstar_mc⟩ := hN_typ (2 * m) p hm_Ntyp heven hpow
    -- Step 2: Every $T$-typical bipartite graph `G` satisfies the approximation ratio bound.
    have htyp_ok : ∀ G : BipartiteRegularGraph (2 * m) d,
        IsTTypical G.1 p d B →
          qaoaApproxRatio p G.1 k < (1 - 1 / (k : ℝ)) + 1600 / Real.sqrt (d : ℝ) + ε := by
      intro G hG_typ
      have hdiff := abs_maxQaoaEnergy_sub_lt_of_isTTypical p d (by omega) B G.1 G_star.1
        G.2.1 G_star.2 hG_typ hGstar_typ (k := k)
      have hG_le_star : maxQaoaEnergy p G.1 k < maxQaoaEnergy p G_star.1 k +
          2 * ((2 * m : ℕ) : ℝ) ^ B := by linarith [(abs_lt.mp hdiff).2]
      have hstar_le_mc : maxQaoaEnergy p G_star.1 k ≤ (maxKCut G_star.1 k : ℝ) :=
        maxQaoaEnergy_le_maxKCut G_star.1
      have hE_ub := expect_maxKCut_le (n := 2 * m) hk hd h2m_48 h2m_d2 heven
      have hmax_lt : maxQaoaEnergy p G.1 k <
          (1 - 1 / (k : ℝ)) * (((2 * m : ℕ) * d : ℝ) / 2) +
            800 * ((2 * m : ℕ) : ℝ) * Real.sqrt (d : ℝ) + 1 +
            ((2 * m : ℕ) : ℝ) ^ B' + 2 * ((2 * m : ℕ) : ℝ) ^ B := by
        linarith
      classical
      have hmc_bip : (maxKCut G.1 k : ℝ) = (((2 * m : ℕ) * d : ℝ) / 2) :=
        maxKCut_of_isRegularOfDegree_isBipartite G.1 hk ((isDRegular_iff G.1 d).mp G.2.1) G.2.2
      have hmd_pos : (0 : ℝ) < (((2 * m : ℕ) * d : ℝ) / 2) := by
        have hm_pos : 0 < m := by omega
        positivity
      rw [qaoaApproxRatio_eq_div, hmc_bip, div_lt_iff₀ hmd_pos]
      have h2m_ge1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
      have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by linarith
      have hB_le : ((2 * m : ℕ) : ℝ) ^ B ≤ ((2 * m : ℕ) : ℝ) ^ exp_max :=
        Real.rpow_le_rpow_of_exponent_le h2m_ge1 (le_max_left _ _)
      have hB'_le : ((2 * m : ℕ) : ℝ) ^ B' ≤ ((2 * m : ℕ) : ℝ) ^ exp_max :=
        Real.rpow_le_rpow_of_exponent_le h2m_ge1 (le_max_right _ _)
      have h1_le : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ exp_max := by
        calc (1 : ℝ) = ((2 * m : ℕ) : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
          _ ≤ ((2 * m : ℕ) : ℝ) ^ exp_max :=
              Real.rpow_le_rpow_of_exponent_le h2m_ge1 (le_trans (le_trans hA0.le hA'₁_mem.1.le)
                (le_trans hB_gt1.le (le_max_left _ _)))
      have hslack : 1 + ((2 * m : ℕ) : ℝ) ^ B' + 2 * ((2 * m : ℕ) : ℝ) ^ B ≤
          ε * (((2 * m : ℕ) * d : ℝ) / 2) := by
        have hbig : 8 / ε ≤ ((2 * m : ℕ) : ℝ) ^ (1 - exp_max) := by linarith [hM₁ m hm1]
        have hrsub : ((2 * m : ℕ) : ℝ) ^ (1 - exp_max) =
            ((2 * m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) ^ exp_max := by
          rw [Real.rpow_sub h2m_pos, Real.rpow_one]
        rw [hrsub, div_le_div_iff₀ hε (Real.rpow_pos_of_pos h2m_pos _)] at hbig
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have h4 : 4 * ((2 * m : ℕ) : ℝ) ^ exp_max ≤ ε * (((2 * m : ℕ) * d : ℝ) / 2) := by
          nlinarith
        linarith
      have hsd_sq : (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg d)).symm
      have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hmid : (1600 / Real.sqrt (d : ℝ)) * (((2 * m : ℕ) * d : ℝ) / 2) =
          800 * ((2 * m : ℕ) : ℝ) * Real.sqrt (d : ℝ) := by
        calc (1600 / Real.sqrt (d : ℝ)) * (((2 * m : ℕ) * d : ℝ) / 2)
            = (1600 / Real.sqrt (d : ℝ)) * (((2 * m : ℕ) : ℝ) * (Real.sqrt (d : ℝ) *
                Real.sqrt (d : ℝ)) / 2) := by rw [← hsd_sq]
          _ = 800 * ((2 * m : ℕ) : ℝ) * Real.sqrt (d : ℝ) := by field_simp [hsd_ne]; ring
      linarith
    -- Step 3: Bound failure probability via `lem_tree_bipartite`.
    have hprob_le :
        uniformProb (fun G : BipartiteRegularGraph (2 * m) d ↦
          (1 - 1 / (k : ℝ)) + 1600 / Real.sqrt (d : ℝ) + ε ≤ qaoaApproxRatio p G.1 k) ≤
        uniformProb (fun G : BipartiteRegularGraph (2 * m) d ↦ ¬ IsTTypical G.1 p d B) := by
      refine uniformProb_mono fun G hge ht ↦ not_lt_of_ge hge (htyp_ok G ht)
    have hbip := (htree_bip m p hm16 hm_exp hpow).2 B ⟨hB_gt2, hB_lt1⟩
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsmall : C_bip * ((2 * m : ℕ) : ℝ) ^ (A'₂ - B) ≤ δ := by
      have hbig : C_bip / δ ≤ ((2 * m : ℕ) : ℝ) ^ (B - A'₂) := by linarith [hM₂ m hm2]
      have hneg : ((2 * m : ℕ) : ℝ) ^ (A'₂ - B) = (((2 * m : ℕ) : ℝ) ^ (B - A'₂))⁻¹ := by
        rw [← Real.rpow_neg h2m_pos.le]; congr 1; ring
      rw [hneg, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos h2m_pos _)]
      rwa [div_le_iff₀ hδ, mul_comm] at hbig
    exact hprob_le.trans (hbip.trans hsmall)

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

/-- The complete bipartite graph `K_{3,3}` on `Fin 6` (a non-degenerate `3`-regular bipartite graph
with `6` vertices and `9` edges). -/
def completeBipartite33 : SimpleGraph (Fin 6) where
  Adj u v := (u.1 < 3 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 < 3)
  symm := ⟨by intro u v h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩;
    exact Or.inl ⟨h2, h1⟩]⟩
  loopless := ⟨by intro u h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- `K_{3,3}` is `3`-regular, bipartite, and has `maxKCut K_{3,3} 3 = 9`, providing an explicit
non-degenerate member of both `BipartiteRegularGraph 6 3` and `RegularGraph 6 3`. -/
theorem witness_K33_bipartite_regular :
    IsDRegular completeBipartite33 3 ∧ completeBipartite33.IsBipartite ∧
      maxKCut completeBipartite33 3 = 9 := by
  classical
  have hreg : completeBipartite33.IsRegularOfDegree 3 := by
    intro v
    have hfilt : (completeBipartite33.neighborFinset v) =
        Finset.univ.filter (fun w : Fin 6 ↦ (v.1 < 3 ∧ 3 ≤ w.1) ∨ (3 ≤ v.1 ∧ w.1 < 3)) := by
      ext w
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ ⟨Finset.mem_univ w, h⟩, fun h ↦ h.2⟩
    rw [SimpleGraph.degree, hfilt]
    fin_cases v <;> decide
  have hbip : completeBipartite33.IsBipartite := by
    refine ⟨⟨fun x : Fin 6 ↦ if x.1 < 3 then (0 : Fin 2) else 1, ?_⟩⟩
    intro x y hadj
    rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hy' : ¬ y.1 < 3 := by omega
      simp [hx, hy']
    · have hx' : ¬ x.1 < 3 := by omega
      simp [hx', hy]
  have hmc : maxKCut completeBipartite33 3 = 9 := by
    rw [maxKCut_eq_card_edgeFinset_of_isBipartite completeBipartite33 (by omega) hbip]
    have h2 := two_mul_card_edgeFinset_of_isRegularOfDegree completeBipartite33 hreg
    omega
  exact ⟨(isDRegular_iff completeBipartite33 3).mpr hreg, hbip, hmc⟩

/-- Non-degenerate ensemble non-vacuity: `RegularGraph 144 3` and `BipartiteRegularGraph 96 3`
are both nonempty, and the hypotheses of `thm_sdp_maxKCut` and `expect_maxKCut_le` are jointly
satisfied at `(n, d, k) = (144, 3, 3)`. -/
theorem witness_ensembles_nonempty :
    Nonempty (RegularGraph 144 3) ∧ Nonempty (BipartiteRegularGraph 96 3) ∧
      (2 ≤ (3 : ℕ) ∧ 3 ≤ (3 : ℕ) ∧ 48 * 3 ≤ (144 : ℕ) ∧ 3 + 3 ^ 2 ≤ 7 * 144 ∧ 2 ∣ 144 * 3) :=
  ⟨nonempty_regularGraph (by omega) (by omega) ⟨216, by norm_num⟩,
   nonempty_bipartiteRegularGraph (m := 48) (by omega) (by omega),
   by norm_num⟩

/-- Non-degenerate Appendix A witness: for `g = fun a ↦ if a = 2 then 0 else 1` (`ZMod 3 → ℂ`)
and `z = 1`, `angleObjectiveF2 g 1 = 2`, `(anglePoly g 2).eval 1 = 0`, and `natDegree ≤ 4`. -/
theorem witness_anglePoly_nondegenerate :
    let g : ZMod 3 → ℂ := fun a ↦ if a = 2 then 0 else 1
    angleObjectiveF2 g 1 = 2 ∧ (anglePoly g 2).eval 1 = 0 ∧
      (anglePoly g 2).natDegree ≤ 4 := by
  intro g
  have h0 : g 0 = 1 := by simp [g, show (0 : ZMod 3) ≠ 2 by decide]
  have h1 : g 1 = 1 := by simp [g, show (1 : ZMod 3) ≠ 2 by decide]
  have h2 : g 2 = 0 := by simp [g]
  have hroot : (anglePoly g 2).eval 1 = 0 := by
    rw [anglePoly_eval_unit_circle g 2 (by simp), h0, h1, h2]
    norm_num
  have hle : (g 0 * (1 : ℂ)).re ≤ 2 := by
    rw [h0]; norm_num
  have hval : angleObjectiveF2 g 1 = 2 :=
    (angleObjectiveF2_eq_iff_anglePoly_eval_eq_zero g 2 (by simp)).mpr ⟨hroot, hle⟩
  exact ⟨hval, hroot, anglePoly_natDegree_le_four g 2⟩

end Papers.arxiv_2011_13420

end
