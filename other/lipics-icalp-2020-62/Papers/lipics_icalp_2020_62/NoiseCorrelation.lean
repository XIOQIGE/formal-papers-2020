module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami and Sai Sandeep,
   "$\boldsymbol{d}$-To-1 Hardness of Coloring $\mathbf{3}$-Colorable Graphs with $O(1)$ Colors",
   lipics-icalp-2020-62, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.62. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_62.Fourier
public import Papers.lipics_icalp_2020_62.MarkovChain
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
import CslibFrontier.Foundations.Probability.SmoothTests
import Papers.lipics_icalp_2020_62.Borell
import Papers.lipics_icalp_2020_62.GaussianOU
import Papers.lipics_icalp_2020_62.Invariance
import Papers.lipics_icalp_2020_62.VecBonami

/-!
# Theorem 7: Dinur–Mossel–Regev Noise-Correlation Theorem

This module proves **Theorem 7** (`dinur_mossel_regev_theorem`): for any symmetric Markov chain `T`
on a finite alphabet `A` with spectral radius `r(T) < 1` and any `ε > 0`, there exist `δ > 0` and
`k ≥ 1` such that every pair `f, g : (ι → A) → [0, 1]` with `E[f] ≥ ε`, `E[g] ≥ ε`, and
`⟨f, T^{⊗ι} g⟩ = 0` shares a coordinate `i : ι` with `I_i^{≤k}(f) ≥ δ` and `I_i^{≤k}(g) ≥ δ`.

## Main results

* `Papers.lipics_icalp_2020_62.dinur_mossel_regev_theorem`: **Theorem 7**.
-/

public section

open MeasureTheory ProbabilityTheory Finset Matrix Real
open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_62

/-- Bernoulli lower bound `1 - n * t ≤ (1 - t) ^ n` for `t ≤ 1`. -/
private theorem one_sub_mul_le_one_sub_pow {t : ℝ} (ht1 : t ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hmul : (1 - (n : ℝ) * t) * (1 - t) ≤ (1 - t) ^ n * (1 - t) :=
      mul_le_mul_of_nonneg_right ih h1t
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg t)]

/-- Existence of a positive natural power below any positive threshold for `0 ≤ r < 1`. -/
private theorem exists_pow_le_of_lt_one {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ r ^ n ≤ ε := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hr1
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  calc r ^ (m + 1) = r ^ m * r := pow_succ r m
    _ ≤ r ^ m * 1 := mul_le_mul_of_nonneg_left hr1.le (pow_nonneg hr0 m)
    _ = r ^ m := mul_one _
    _ ≤ ε := hm.le

private theorem sum_fourierCoeff_sq_le_one {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A)
    {u : (ι → A) → ℝ} (hu : ∀ y, u y ∈ Set.Icc 0 1) :
    ∑ x : ι → A, fourierCoeff B u x ^ 2 ≤ 1 := by
  have hp : ∑ x : ι → A, fourierCoeff B u x ^ 2 = innerFin u u := by
    rw [parseval B u u]; simp_rw [sq]
  rw [hp, innerFin_eq_expectFin]
  calc expectFin (fun y => u y * u y) ≤ expectFin (fun _ : ι → A => (1 : ℝ)) :=
        expectFin_mono fun y => by
          have h0 := (hu y).1; have h1 := (hu y).2; nlinarith
    _ = 1 := expectFin_const 1

private theorem abs_prod_lam_le_pow {ι A : Type*} [Fintype ι] [DecidableEq A] [Zero A]
    {lam : A → ℝ} {ρ : ℝ} (hlam0 : lam 0 = 1) (hlam_le : ∀ a, a ≠ 0 → |lam a| ≤ ρ)
    (x : ι → A) : |∏ i : ι, lam (x i)| ≤ ρ ^ tupleDeg x := by
  rw [Finset.abs_prod]
  calc ∏ i : ι, |lam (x i)|
      = ∏ i ∈ tupleSupp x, |lam (x i)| := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hxi : x i = 0 := by
          by_contra hne; exact hi (mem_tupleSupp.mpr hne)
        rw [hxi, hlam0, abs_one]
    _ ≤ ∏ _i ∈ tupleSupp x, ρ :=
        Finset.prod_le_prod₀
          (fun _ _ => abs_nonneg _) (fun i hi => hlam_le (x i) (mem_tupleSupp.mp hi))
    _ = ρ ^ tupleDeg x := by rw [Finset.prod_const, tupleDeg_eq_card_tupleSupp]

private theorem sum_abs_fourierCoeff_mul_le_one {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A)
    {f g : (ι → A) → ℝ} (hf : ∀ y, f y ∈ Set.Icc 0 1) (hg : ∀ y, g y ∈ Set.Icc 0 1)
    (s : Finset (ι → A)) :
    ∑ x ∈ s, |fourierCoeff B f x| * |fourierCoeff B g x| ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun x => |fourierCoeff B f x|)
    (fun x => |fourierCoeff B g x|)
  simp_rw [sq_abs] at hcs
  have h1 : ∑ x ∈ s, fourierCoeff B f x ^ 2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _).trans (sum_fourierCoeff_sq_le_one B hf)
  have h2 : ∑ x ∈ s, fourierCoeff B g x ^ 2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _).trans (sum_fourierCoeff_sq_le_one B hg)
  have hnn : 0 ≤ ∑ x ∈ s, |fourierCoeff B f x| * |fourierCoeff B g x| :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine (pow_le_pow_iff_left₀ hnn zero_le_one two_ne_zero).1 ?_
  calc (∑ x ∈ s, |fourierCoeff B f x| * |fourierCoeff B g x|) ^ 2
      ≤ (∑ x ∈ s, fourierCoeff B f x ^ 2) * ∑ x ∈ s, fourierCoeff B g x ^ 2 := hcs
    _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
    _ = 1 ^ 2 := by norm_num

/-- Step 1 helper: depolarizing noise perturbs `⟨f, T^{⊗ι} g⟩` by at most `(1 - γ^(2m)) + ρ^m`. -/
private theorem abs_innerFin_depolOp_sub_le {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A)
    {T : Matrix A A ℝ} {lam : A → ℝ} {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hT_symm : Tᵀ = T) (hlam0 : lam 0 = 1)
    (hT_eig : ∀ a, T *ᵥ B.α a = lam a • B.α a) (hlam_le : ∀ a, a ≠ 0 → |lam a| ≤ ρ)
    {f g : (ι → A) → ℝ} (hf : ∀ y, f y ∈ Set.Icc 0 1) (hg : ∀ y, g y ∈ Set.Icc 0 1) (m : ℕ) :
    |innerFin (depolOp γ f) (markovTensorOp T (depolOp γ g)) -
      innerFin f (markovTensorOp T g)| ≤ (1 - γ ^ (2 * m)) + ρ ^ m := by
  have hdiff : innerFin (depolOp γ f) (markovTensorOp T (depolOp γ g)) -
      innerFin f (markovTensorOp T g) =
      ∑ x : ι → A, (∏ i : ι, lam (x i)) * (γ ^ (2 * tupleDeg x) - 1) *
        fourierCoeff B f x * fourierCoeff B g x := by
    rw [innerFin_markovTensorOp B hT_symm hT_eig (depolOp γ f) (depolOp γ g),
      innerFin_markovTensorOp B hT_symm hT_eig f g, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [fourierCoeff_depolOp, fourierCoeff_depolOp,
      show γ ^ (2 * tupleDeg x) = γ ^ tupleDeg x * γ ^ tupleDeg x by rw [two_mul, pow_add]]
    ring
  rw [hdiff]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → A))
    (fun x => tupleDeg x ≤ m)
    (fun x => (∏ i : ι, lam (x i)) * (γ ^ (2 * tupleDeg x) - 1) *
      fourierCoeff B f x * fourierCoeff B g x)).symm
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · calc |∑ x : ι → A with tupleDeg x ≤ m, _|
        ≤ ∑ x : ι → A with tupleDeg x ≤ m,
            |(∏ i : ι, lam (x i)) * (γ ^ (2 * tupleDeg x) - 1) *
              fourierCoeff B f x * fourierCoeff B g x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : ι → A with tupleDeg x ≤ m,
            (1 - γ ^ (2 * m)) * (|fourierCoeff B f x| * |fourierCoeff B g x|) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hdeg : tupleDeg x ≤ m := (Finset.mem_filter.mp hx).2
          have hlam1 : |∏ i : ι, lam (x i)| ≤ 1 :=
            (abs_prod_lam_le_pow hlam0 hlam_le x).trans (pow_le_one₀ hρ0 hρ1)
          have hpow_le : γ ^ (2 * m) ≤ γ ^ (2 * tupleDeg x) :=
            pow_le_pow_of_le_one hγ0 hγ1 (Nat.mul_le_mul_left 2 hdeg)
          have hpow_le1 : γ ^ (2 * tupleDeg x) ≤ 1 := pow_le_one₀ hγ0 hγ1
          have hgam : |γ ^ (2 * tupleDeg x) - 1| ≤ 1 - γ ^ (2 * m) := by
            rw [abs_of_nonpos (by linarith)]; linarith
          calc |(∏ i : ι, lam (x i)) * (γ ^ (2 * tupleDeg x) - 1) *
                  fourierCoeff B f x * fourierCoeff B g x|
              = |∏ i : ι, lam (x i)| * |γ ^ (2 * tupleDeg x) - 1| *
                  (|fourierCoeff B f x| * |fourierCoeff B g x|) := by
                simp only [abs_mul]; ring
            _ ≤ 1 * (1 - γ ^ (2 * m)) * (|fourierCoeff B f x| * |fourierCoeff B g x|) := by
                gcongr
            _ = (1 - γ ^ (2 * m)) * (|fourierCoeff B f x| * |fourierCoeff B g x|) := by ring
      _ = (1 - γ ^ (2 * m)) * ∑ x : ι → A with tupleDeg x ≤ m,
            |fourierCoeff B f x| * |fourierCoeff B g x| := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - γ ^ (2 * m)) * 1 :=
          mul_le_mul_of_nonneg_left (sum_abs_fourierCoeff_mul_le_one B hf hg _)
            (sub_nonneg.mpr (pow_le_one₀ hγ0 hγ1))
      _ = 1 - γ ^ (2 * m) := mul_one _
  · calc |∑ x : ι → A with ¬tupleDeg x ≤ m, _|
        ≤ ∑ x : ι → A with ¬tupleDeg x ≤ m,
            |(∏ i : ι, lam (x i)) * (γ ^ (2 * tupleDeg x) - 1) *
              fourierCoeff B f x * fourierCoeff B g x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : ι → A with ¬tupleDeg x ≤ m,
            ρ ^ m * (|fourierCoeff B f x| * |fourierCoeff B g x|) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hdeg : m ≤ tupleDeg x :=
            Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2)
          have hlam_m : |∏ i : ι, lam (x i)| ≤ ρ ^ m :=
            (abs_prod_lam_le_pow hlam0 hlam_le x).trans (pow_le_pow_of_le_one hρ0 hρ1 hdeg)
          have hgam1 : |γ ^ (2 * tupleDeg x) - 1| ≤ 1 := by
            have hp0 : 0 ≤ γ ^ (2 * tupleDeg x) := pow_nonneg hγ0 _
            have hp1 : γ ^ (2 * tupleDeg x) ≤ 1 := pow_le_one₀ hγ0 hγ1
            rw [abs_of_nonpos (by linarith)]; linarith
          calc |(∏ i : ι, lam (x i)) * (γ ^ (2 * tupleDeg x) - 1) *
                  fourierCoeff B f x * fourierCoeff B g x|
              = |∏ i : ι, lam (x i)| * |γ ^ (2 * tupleDeg x) - 1| *
                  (|fourierCoeff B f x| * |fourierCoeff B g x|) := by
                simp only [abs_mul]; ring
            _ ≤ ρ ^ m * 1 * (|fourierCoeff B f x| * |fourierCoeff B g x|) := by gcongr
            _ = ρ ^ m * (|fourierCoeff B f x| * |fourierCoeff B g x|) := by ring
      _ = ρ ^ m * ∑ x : ι → A with ¬tupleDeg x ≤ m,
            |fourierCoeff B f x| * |fourierCoeff B g x| := (Finset.mul_sum _ _ _).symm
      _ ≤ ρ ^ m * 1 := mul_le_mul_of_nonneg_left (sum_abs_fourierCoeff_mul_le_one B hf hg _)
            (pow_nonneg hρ0 m)
      _ = ρ ^ m := mul_one _

/-- Total influence of `depolOp γ u` is bounded by `lowDegInfluence B k u i + γ ^ (2 * k)`. -/
private theorem totalInfluence_depolOp_le {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ)
    {u : (ι → A) → ℝ} (hu : ∀ y, u y ∈ Set.Icc 0 1) (i : ι) :
    totalInfluence B (depolOp γ u) i ≤ lowDegInfluence B k u i + γ ^ (2 * k) := by
  rw [totalInfluence_eq_sum, lowDegInfluence_eq_sum]
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun x : ι → A => x i ≠ 0) (fun x => tupleDeg x ≤ k)
    (fun x => fourierCoeff B (depolOp γ u) x ^ 2)).symm
  rw [hsplit]
  refine add_le_add ?_ ?_
  · rw [Finset.filter_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [fourierCoeff_depolOp, mul_pow]
    have hp : (γ ^ tupleDeg x) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg hγ0 _) (pow_le_one₀ hγ0 hγ1)
    nlinarith [sq_nonneg (fourierCoeff B u x)]
  · calc ∑ x ∈ (Finset.univ.filter fun x : ι → A => x i ≠ 0).filter (fun x => ¬tupleDeg x ≤ k),
            fourierCoeff B (depolOp γ u) x ^ 2
        ≤ ∑ x ∈ (Finset.univ.filter fun x : ι → A => x i ≠ 0).filter (fun x => ¬tupleDeg x ≤ k),
            γ ^ (2 * k) * fourierCoeff B u x ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hk_le_deg : k ≤ tupleDeg x :=
            Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2)
          rw [fourierCoeff_depolOp, mul_pow,
            show (γ ^ tupleDeg x) ^ 2 = γ ^ (2 * tupleDeg x) by rw [← pow_mul, mul_comm]]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hγ0 hγ1 (Nat.mul_le_mul_left 2 hk_le_deg)) (sq_nonneg _)
      _ = γ ^ (2 * k) * ∑ x ∈ (Finset.univ.filter fun x : ι → A => x i ≠ 0).filter
            (fun x => ¬tupleDeg x ≤ k), fourierCoeff B u x ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ γ ^ (2 * k) * 1 :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => sq_nonneg _).trans (sum_fourierCoeff_sq_le_one B hu))
            (pow_nonneg hγ0 _)
      _ = γ ^ (2 * k) := mul_one _

/-- Step 2 helper: Cauchy–Schwarz bound on Fourier terms hitting a set `U` of low-influence
coordinates. -/
private theorem sum_abs_fourierCoeff_not_disjoint_le {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A)
    {u v : (ι → A) → ℝ} (hu_l2 : ∑ x : ι → A, fourierCoeff B u x ^ 2 ≤ 1)
    {U : Finset ι} {b : ℝ} (hb : 0 ≤ b) (hU : ∑ i ∈ U, totalInfluence B v i ≤ b ^ 2) :
    ∑ x : ι → A with ¬Disjoint (tupleSupp x) U,
      |fourierCoeff B u x| * |fourierCoeff B v x| ≤ b := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ.filter fun x : ι → A => ¬Disjoint (tupleSupp x) U)
    (fun x => |fourierCoeff B u x|) (fun x => |fourierCoeff B v x|)
  simp_rw [sq_abs] at hcs
  have hv_sum : ∑ x : ι → A with ¬Disjoint (tupleSupp x) U, fourierCoeff B v x ^ 2 ≤
      ∑ i ∈ U, totalInfluence B v i := by
    have hrew : ∑ i ∈ U, totalInfluence B v i =
        ∑ x : ι → A, ((U.filter fun i => x i ≠ 0).card : ℝ) * fourierCoeff B v x ^ 2 := by
      simp_rw [totalInfluence_eq_sum]
      have hr (i : ι) : (∑ x : ι → A with x i ≠ 0, fourierCoeff B v x ^ 2) =
          ∑ x : ι → A, if x i ≠ 0 then fourierCoeff B v x ^ 2 else 0 := Finset.sum_filter _ _
      simp_rw [hr]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrew, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hnd : ¬Disjoint (tupleSupp x) U
    · simp only [eq_true hnd, ite_true]
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨i, hi1, hi2⟩ := hnd
      have hcard : (1 : ℝ) ≤ ((U.filter fun j => x j ≠ 0).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr
          ⟨i, Finset.mem_filter.mpr ⟨hi2, mem_tupleSupp.mp hi1⟩⟩
      nlinarith [sq_nonneg (fourierCoeff B v x)]
    · simp only [hnd, ite_false]
      positivity
  have hu1 : ∑ x : ι → A with ¬Disjoint (tupleSupp x) U, fourierCoeff B u x ^ 2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _).trans hu_l2
  have hnn : 0 ≤ ∑ x : ι → A with ¬Disjoint (tupleSupp x) U,
      |fourierCoeff B u x| * |fourierCoeff B v x| :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine (pow_le_pow_iff_left₀ hnn hb two_ne_zero).1 ?_
  calc (∑ x : ι → A with ¬Disjoint (tupleSupp x) U,
          |fourierCoeff B u x| * |fourierCoeff B v x|) ^ 2
      ≤ (∑ x : ι → A with ¬Disjoint (tupleSupp x) U, fourierCoeff B u x ^ 2) *
          ∑ x : ι → A with ¬Disjoint (tupleSupp x) U, fourierCoeff B v x ^ 2 := hcs
    _ ≤ 1 * b ^ 2 :=
        mul_le_mul hu1 (hv_sum.trans hU) (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
    _ = b ^ 2 := one_mul _

/-- Step 3 helper: Gaussian clipping error bound via `smoothDist01Sq` and
`vecPolyEval_invariance_C3`. -/
private theorem gauss_clip_err_le {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A] (B : OrthonormalBasisFin A)
    {d : ℕ} {h τ₁ γ η₂ : ℝ} (hh : 0 < h) (h4h2 : 4 * h ^ 2 = η₂ / 3)
    (hγ_2d : γ ^ (2 * d) ≤ η₂ / 3)
    (hinv_le : (2 / h / 3) * √(max 9 (Fintype.card A : ℝ)) *
      (√(max 16 (3 * max 9 (Fintype.card A : ℝ)))) ^ d * (d : ℝ) * √τ₁ ≤ η₂ / 3)
    {u : (ι → A) → ℝ} (hu01 : ∀ y, u y ∈ Set.Icc 0 1)
    (hU_tail : ∑ x : ι → A with d < tupleDeg x, fourierCoeff B u x ^ 2 ≤ γ ^ (2 * d))
    {cu : (ι → A) → ℝ} (hcu_def : ∀ x, cu x = if tupleDeg x ≤ d then fourierCoeff B u x else 0)
    (hcu_l2 : ∑ x : ι → A, cu x ^ 2 ≤ 1) (hcu_inf : ∀ i, vecInfluence cu i ≤ τ₁) :
    ∫ Z, dist01 (vecPolyEval cu Z) ^ 2
        ∂Measure.pi (fun _ : ι => gaussLaw {a : A // a ≠ 0}) ≤ η₂ := by
  let A₀ := {a : A // a ≠ 0}
  let R : ℝ := max 9 (Fintype.card A : ℝ)
  have hR9 : 9 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  let P_disc := Measure.pi (fun _ : ι => discLaw B)
  let γ_vec := Measure.pi (fun _ : ι => gaussLaw A₀)
  have hcu_deg (x : ι → A) (hx : d < tupleDeg x) : cu x = 0 := by
    simp [hcu_def, Nat.not_le.mpr hx]
  have hdisc_dist : ∫ Z, dist01 (vecPolyEval cu Z) ^ 2 ∂P_disc ≤ γ ^ (2 * d) := by
    rw [integral_pi_discLaw B (h := fun Z => dist01 (vecPolyEval cu Z) ^ 2)
      ((continuous_dist01.comp (continuous_vecPolyEval cu)).pow 2).measurable]
    have hsub_eq (y : ι → A) :
        vecPolyEval cu (discEmbed B y) - u y =
          -(∑ x : ι → A with d < tupleDeg x, fourierCoeff B u x * prodBasis B x y) := by
      rw [← vecPolyEval_discEmbed_fourier B u y, vecPolyEval_eq_sum, vecPolyEval_eq_sum,
        ← Finset.sum_sub_distrib]
      simp_rw [vecMonom_discEmbed]
      have hrew : ∑ x : ι → A,
          (cu x * prodBasis B x y - fourierCoeff B u x * prodBasis B x y) =
          ∑ x : ι → A with d < tupleDeg x, -(fourierCoeff B u x * prodBasis B x y) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hcu_def]
        by_cases hx : tupleDeg x ≤ d
        · simp [hx, Nat.not_lt.mpr hx]
        · simp [hx, Nat.lt_of_not_ge hx]
      rw [hrew, Finset.sum_neg_distrib]
    have hpt (y : ι → A) : dist01 (vecPolyEval cu (discEmbed B y)) ^ 2 ≤
        (vecPolyEval cu (discEmbed B y) - u y) ^ 2 := by
      have h1 : dist01 (vecPolyEval cu (discEmbed B y)) ≤
          |vecPolyEval cu (discEmbed B y) - u y| := dist01_le_abs_sub (hu01 y)
      calc dist01 (vecPolyEval cu (discEmbed B y)) ^ 2
          ≤ |vecPolyEval cu (discEmbed B y) - u y| ^ 2 :=
            pow_le_pow_left₀ (dist01_nonneg _) h1 2
        _ = (vecPolyEval cu (discEmbed B y) - u y) ^ 2 := sq_abs _
    have hl2_tail : expectFin (fun y : ι → A => (vecPolyEval cu (discEmbed B y) - u y) ^ 2) =
        ∑ x : ι → A with d < tupleDeg x, fourierCoeff B u x ^ 2 := by
      let w : (ι → A) → ℝ := fun y =>
        ∑ x : ι → A with d < tupleDeg x, fourierCoeff B u x * prodBasis B x y
      have heq_w : (fun y : ι → A => (vecPolyEval cu (discEmbed B y) - u y) ^ 2) =
          fun y => w y * w y := funext fun y => by rw [hsub_eq y]; ring
      rw [heq_w, ← innerFin_eq_expectFin, parseval B w w]
      have hcoeff_w (x : ι → A) : fourierCoeff B w x =
          if d < tupleDeg x then fourierCoeff B u x else 0 := by
        have hw_eq : w = fun y => ∑ z : ι → A,
            (if d < tupleDeg z then fourierCoeff B u z else 0) * prodBasis B z y := by
          funext y; simp [w, Finset.sum_filter]
        rw [hw_eq, fourierCoeff_linearComb]
      simp_rw [hcoeff_w, ← sq]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    calc expectFin (fun y => dist01 (vecPolyEval cu (discEmbed B y)) ^ 2)
        ≤ expectFin (fun y => (vecPolyEval cu (discEmbed B y) - u y) ^ 2) := expectFin_mono hpt
      _ = ∑ x : ι → A with d < tupleDeg x, fourierCoeff B u x ^ 2 := hl2_tail
      _ ≤ γ ^ (2 * d) := hU_tail
  have hinv := vecPolyEval_invariance_C3 hR0 (fun _ => discLaw B) (fun _ => gaussLaw A₀)
    (fun _ => hasVecMoments_discLaw B) (fun _ => hasVecMoments_gaussLaw hR9)
    hcu_deg hcu_l2 hcu_inf (contDiff_smoothDist01Sq h)
    (abs_iteratedDeriv_three_smoothDist01Sq_le hh)
  have hint_dist {m : ι → Measure (A₀ → ℝ)} [∀ i, IsProbabilityMeasure (m i)]
      (hm : ∀ i, HasVecMoments A₀ R (m i)) :
      Integrable (fun Z => dist01 (vecPolyEval cu Z) ^ 2) (Measure.pi m) := by
    have h4 : ∀ i a, MemLp (fun z : A₀ → ℝ => z a) 4 (m i) := fun i a => (hm i).memLp_four a
    have h2 := integrable_vecPolyEval_pow m h4 cu (j := 2) (by norm_num)
    refine h2.mono'
      ((continuous_dist01.comp (continuous_vecPolyEval cu)).pow 2).aestronglyMeasurable
      (ae_of_all _ fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : dist01 (vecPolyEval cu Z) ≤ |vecPolyEval cu Z| := by
      simpa using dist01_le_abs_sub (t := vecPolyEval cu Z) (v := 0) ⟨le_rfl, zero_le_one⟩
    calc dist01 (vecPolyEval cu Z) ^ 2 ≤ |vecPolyEval cu Z| ^ 2 :=
          pow_le_pow_left₀ (dist01_nonneg _) h1 2
      _ = vecPolyEval cu Z ^ 2 := sq_abs _
  have hint_smooth {m : ι → Measure (A₀ → ℝ)} [∀ i, IsProbabilityMeasure (m i)]
      (hm : ∀ i, HasVecMoments A₀ R (m i)) :
      Integrable (fun Z => smoothDist01Sq h (vecPolyEval cu Z)) (Measure.pi m) := by
    have h4 : ∀ i a, MemLp (fun z : A₀ → ℝ => z a) 4 (m i) := fun i a => (hm i).memLp_four a
    exact integrable_comp_of_memLp (n := 2) ((contDiff_smoothDist01Sq h).of_le (by norm_num))
      (abs_iteratedDeriv_three_smoothDist01Sq_le hh)
      ((memLp_vecPolyEval m h4 cu).mono_exponent (by norm_num))
  have hsm_gauss : ∫ Z, dist01 (vecPolyEval cu Z) ^ 2 ∂γ_vec ≤
      (∫ Z, smoothDist01Sq h (vecPolyEval cu Z) ∂γ_vec) + 2 * h ^ 2 := by
    have hsub := integral_mono (hint_dist (fun _ => hasVecMoments_gaussLaw hR9))
      ((hint_smooth (fun _ => hasVecMoments_gaussLaw hR9)).add (integrable_const (2 * h ^ 2)))
      (fun Z => by
        dsimp only [Pi.add_apply]
        have := abs_smoothDist01Sq_sub_le hh (vecPolyEval cu Z)
        linarith [(abs_le.mp this).1])
    dsimp only [Pi.add_apply] at hsub
    rw [integral_add (hint_smooth (fun _ => hasVecMoments_gaussLaw hR9)) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hsub
    exact hsub
  have hsm_disc : ∫ Z, smoothDist01Sq h (vecPolyEval cu Z) ∂P_disc ≤
      (∫ Z, dist01 (vecPolyEval cu Z) ^ 2 ∂P_disc) + 2 * h ^ 2 := by
    have hsub := integral_mono (hint_smooth (fun _ => hasVecMoments_discLaw B))
      ((hint_dist (fun _ => hasVecMoments_discLaw B)).add (integrable_const (2 * h ^ 2)))
      (fun Z => by
        dsimp only [Pi.add_apply]
        have := abs_smoothDist01Sq_sub_le hh (vecPolyEval cu Z)
        linarith [(abs_le.mp this).2])
    dsimp only [Pi.add_apply] at hsub
    rw [integral_add (hint_dist (fun _ => hasVecMoments_discLaw B)) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hsub
    exact hsub
  have hinv_dir : ∫ Z, smoothDist01Sq h (vecPolyEval cu Z) ∂γ_vec ≤
      (∫ Z, smoothDist01Sq h (vecPolyEval cu Z) ∂P_disc) + η₂ / 3 := by
    have := (abs_le.mp (hinv.trans hinv_le)).1
    linarith
  linarith

/-- Step 4 helper: Borell's inequality lower bound on clipped Gaussian multilinear polynomials. -/
private theorem borell_clipped_inner_le {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Zero A]
    {lam : A → ℝ} {ρ ε₀ η : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη_pos : 0 < η)
    (hη_le : η ≤ ε₀ / 2) (hlam0 : lam 0 = 1) (hlam_le : ∀ a, a ≠ 0 → |lam a| ≤ ρ)
    {cF cG : (ι → A) → ℝ} (hcF_l2 : ∑ x : ι → A, cF x ^ 2 ≤ 1)
    (hcF0 : ε₀ ≤ cF 0) (hcG0 : ε₀ ≤ cG 0)
    (hEP : ∫ Z, dist01 (vecPolyEval cF Z) ^ 2
      ∂Measure.pi (fun _ : ι => gaussLaw {a : A // a ≠ 0}) ≤ η ^ 2)
    (hEQ : ∫ Z, dist01 (vecPolyEval cG Z) ^ 2
      ∂Measure.pi (fun _ : ι => gaussLaw {a : A // a ≠ 0}) ≤ η ^ 2) :
    gaussianQuadrant (-ρ) (ε₀ / 2) (ε₀ / 2) ≤
      (∑ x : ι → A, (∏ i : ι, lam (x i)) * cF x * cG x) + 2 * η := by
  let A₀ := {a : A // a ≠ 0}
  let γ_vec := Measure.pi (fun _ : ι => gaussLaw A₀)
  let γ_flat := Measure.pi (fun _ : ι × A₀ => gaussianReal 0 1)
  let P_flat : (ι × A₀ → ℝ) → ℝ := fun z => vecPolyEval cF (flatToVecEquiv ι A₀ z)
  let Q_flat : (ι × A₀ → ℝ) → ℝ := fun z => vecPolyEval cG (flatToVecEquiv ι A₀ z)
  let Pc : (ι × A₀ → ℝ) → ℝ := fun z => clip01 (P_flat z)
  let Qc : (ι × A₀ → ℝ) → ℝ := fun z => clip01 (Q_flat z)
  have hmp_flat : MeasurePreserving (flatToVecEquiv ι A₀) γ_flat γ_vec :=
    measurePreserving_flatToVecEquiv ι A₀
  have hflat_cont : Continuous (flatToVecEquiv ι A₀) := by
    have heq : (⇑(flatToVecEquiv ι A₀)) = fun z i a => z (i, a) := by
      funext z i a; exact flatToVecEquiv_apply ι A₀ z i a
    rw [heq]
    exact continuous_pi fun i => continuous_pi fun a => continuous_apply (i, a)
  have hPc_cont : Continuous Pc :=
    continuous_clip01.comp ((continuous_vecPolyEval cF).comp hflat_cont)
  have hQc_cont : Continuous Qc :=
    continuous_clip01.comp ((continuous_vecPolyEval cG).comp hflat_cont)
  have hEP_flat : ∫ z, (Pc z - P_flat z) ^ 2 ∂γ_flat ≤ η ^ 2 := by
    have heq : ∫ z, (Pc z - P_flat z) ^ 2 ∂γ_flat =
        ∫ Z, dist01 (vecPolyEval cF Z) ^ 2 ∂γ_vec := by
      rw [← hmp_flat.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [Pc, P_flat, dist01_eq_abs_sub_clip01, sq_abs]
      ring
    rwa [heq]
  have hEQ_flat : ∫ z, (Qc z - Q_flat z) ^ 2 ∂γ_flat ≤ η ^ 2 := by
    have heq : ∫ z, (Qc z - Q_flat z) ^ 2 ∂γ_flat =
        ∫ Z, dist01 (vecPolyEval cG Z) ^ 2 ∂γ_vec := by
      rw [← hmp_flat.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [Qc, Q_flat, dist01_eq_abs_sub_clip01, sq_abs]
      ring
    rwa [heq]
  have hP_L2 : MemLp P_flat 2 γ_flat :=
    ((memLp_vecPolyEval (fun _ : ι => gaussLaw A₀)
      (fun _ a => (hasVecMoments_gaussLaw (le_refl 9)).memLp_four a) cF).mono_exponent
      (by norm_num)).comp_measurePreserving hmp_flat
  have hQ_L2 : MemLp Q_flat 2 γ_flat :=
    ((memLp_vecPolyEval (fun _ : ι => gaussLaw A₀)
      (fun _ a => (hasVecMoments_gaussLaw (le_refl 9)).memLp_four a) cG).mono_exponent
      (by norm_num)).comp_measurePreserving hmp_flat
  have hPc_L2 : MemLp Pc 2 γ_flat :=
    MemLp.of_bound hPc_cont.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (clip01_mem_Icc _).1]; exact (clip01_mem_Icc _).2)
  have hQc_L2 : MemLp Qc 2 γ_flat :=
    MemLp.of_bound hQc_cont.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (clip01_mem_Icc _).1]; exact (clip01_mem_Icc _).2)
  have hmean_ge {U Uc : (ι × A₀ → ℝ) → ℝ} (hU_L2 : MemLp U 2 γ_flat) (hUc_L2 : MemLp Uc 2 γ_flat)
      (hU_mean : ε₀ ≤ ∫ z, U z ∂γ_flat) (hdiff_sq : ∫ z, (Uc z - U z) ^ 2 ∂γ_flat ≤ η ^ 2) :
      ε₀ / 2 ≤ ∫ z, Uc z ∂γ_flat := by
    have hdiff_int : Integrable (fun z => Uc z - U z) γ_flat :=
      (hUc_L2.sub hU_L2).integrable one_le_two
    have hdiff_sq_int : Integrable (fun z => (Uc z - U z) ^ 2) γ_flat := by
      simpa [Real.norm_eq_abs] using (hUc_L2.sub hU_L2).integrable_norm_pow two_ne_zero
    have hcs := sq_integral_mul_le (P := γ_flat) (f := fun _ => (1 : ℝ))
      (g := fun z => Uc z - U z) (by simp) hdiff_sq_int (by simpa using hdiff_int)
    simp only [one_pow, one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hcs
    have habs : |∫ z, (Uc z - U z) ∂γ_flat| ≤ η := by
      refine (pow_le_pow_iff_left₀ (abs_nonneg _) hη_pos.le two_ne_zero).1 ?_
      rw [sq_abs]
      exact hcs.trans hdiff_sq
    rw [integral_sub (hUc_L2.integrable one_le_two) (hU_L2.integrable one_le_two)] at habs
    linarith [(abs_le.mp habs).1]
  have hEP_mean : ε₀ ≤ ∫ z, P_flat z ∂γ_flat := by
    rw [hmp_flat.integral_comp' (g := vecPolyEval cF), integral_vecPolyEval_gaussLaw]
    exact hcF0
  have hEQ_mean : ε₀ ≤ ∫ z, Q_flat z ∂γ_flat := by
    rw [hmp_flat.integral_comp' (g := vecPolyEval cG), integral_vecPolyEval_gaussLaw]
    exact hcG0
  have hEPc_ge : ε₀ / 2 ≤ ∫ z, Pc z ∂γ_flat := hmean_ge hP_L2 hPc_L2 hEP_mean hEP_flat
  have hEQc_ge : ε₀ / 2 ≤ ∫ z, Qc z ∂γ_flat := hmean_ge hQ_L2 hQc_L2 hEQ_mean hEQ_flat
  let s : ι × A₀ → ℝ := fun p => lam p.2.1
  have hs_le : ∀ p : ι × A₀, |s p| ≤ ρ := fun p => hlam_le p.2.1 p.2.2
  have hborell : gaussianQuadrant (-ρ) (ε₀ / 2) (ε₀ / 2) ≤
      ∫ p, Pc p.1 * Qc p.2 ∂correlatedGaussianPiVec s :=
    (gaussianQuadrant_mono (-ρ) hEPc_ge hEQc_ge).trans
      (gaussianQuadrant_neg_le_integral_mul hρ0 hρ1 hs_le hPc_cont.measurable hQc_cont.measurable
        (fun _ => clip01_mem_Icc _) (fun _ => clip01_mem_Icc _))
  have hmp1 : MeasurePreserving Prod.fst (correlatedGaussianPiVec s) γ_flat :=
    ⟨measurable_fst, correlatedGaussianPiVec_map_fst s⟩
  have hmp2 : MeasurePreserving Prod.snd (correlatedGaussianPiVec s) γ_flat :=
    ⟨measurable_snd, correlatedGaussianPiVec_map_snd fun p => (hs_le p).trans hρ1⟩
  have hP_corr_L2 : MemLp (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) => P_flat p.1) 2
      (correlatedGaussianPiVec s) := hP_L2.comp_measurePreserving hmp1
  have hQ_corr_L2 : MemLp (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) => Q_flat p.2) 2
      (correlatedGaussianPiVec s) := hQ_L2.comp_measurePreserving hmp2
  have hPc_corr_L2 : MemLp (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) => Pc p.1) 2
      (correlatedGaussianPiVec s) := hPc_L2.comp_measurePreserving hmp1
  have hQc_corr_L2 : MemLp (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) => Qc p.2) 2
      (correlatedGaussianPiVec s) := hQc_L2.comp_measurePreserving hmp2
  have hsplit : (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) =>
      Pc p.1 * Qc p.2 - P_flat p.1 * Q_flat p.2) =
      fun p => (Pc p.1 - P_flat p.1) * Qc p.2 + P_flat p.1 * (Qc p.2 - Q_flat p.2) :=
    funext fun p => by ring
  have ht1_int : Integrable (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) =>
      (Pc p.1 - P_flat p.1) * Qc p.2) (correlatedGaussianPiVec s) :=
    (hPc_corr_L2.sub hP_corr_L2).integrable_mul hQc_corr_L2
  have ht2_int : Integrable (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) =>
      P_flat p.1 * (Qc p.2 - Q_flat p.2)) (correlatedGaussianPiVec s) :=
    hP_corr_L2.integrable_mul (hQc_corr_L2.sub hQ_corr_L2)
  have ht1_le : ∫ p, (Pc p.1 - P_flat p.1) * Qc p.2 ∂correlatedGaussianPiVec s ≤ η := by
    have hf2 : Integrable (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) => (Pc p.1 - P_flat p.1) ^ 2)
        (correlatedGaussianPiVec s) := by
      simpa [Real.norm_eq_abs] using (hPc_corr_L2.sub hP_corr_L2).integrable_norm_pow two_ne_zero
    have hg2 : Integrable (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) => Qc p.2 ^ 2)
        (correlatedGaussianPiVec s) := by
      simpa [Real.norm_eq_abs] using hQc_corr_L2.integrable_norm_pow two_ne_zero
    have hcs := sq_integral_mul_le (P := correlatedGaussianPiVec s) hf2 hg2 ht1_int
    have hmarg1 : ∫ p, (Pc p.1 - P_flat p.1) ^ 2 ∂correlatedGaussianPiVec s =
        ∫ z, (Pc z - P_flat z) ^ 2 ∂γ_flat := by
      have h := integral_map (μ := correlatedGaussianPiVec s) hmp1.measurable.aemeasurable
        (f := fun z => (Pc z - P_flat z) ^ 2)
        ((hPc_cont.sub ((continuous_vecPolyEval cF).comp hflat_cont)).pow 2).aestronglyMeasurable
      rw [hmp1.map_eq] at h
      exact h.symm
    have hmarg2 : ∫ p, Qc p.2 ^ 2 ∂correlatedGaussianPiVec s ≤ 1 := by
      calc ∫ p, Qc p.2 ^ 2 ∂correlatedGaussianPiVec s
          ≤ ∫ _p, (1 : ℝ) ∂correlatedGaussianPiVec s :=
            integral_mono hg2 (integrable_const 1) fun p => by
              have h0 := (clip01_mem_Icc (Q_flat p.2)).1
              have h1 := (clip01_mem_Icc (Q_flat p.2)).2
              nlinarith
        _ = 1 := by simp
    have hsq_le : (∫ p, (Pc p.1 - P_flat p.1) * Qc p.2 ∂correlatedGaussianPiVec s) ^ 2 ≤ η ^ 2 := by
      calc (∫ p, (Pc p.1 - P_flat p.1) * Qc p.2 ∂correlatedGaussianPiVec s) ^ 2
          ≤ (∫ p, (Pc p.1 - P_flat p.1) ^ 2 ∂correlatedGaussianPiVec s) *
              ∫ p, Qc p.2 ^ 2 ∂correlatedGaussianPiVec s := hcs
        _ ≤ η ^ 2 * 1 := mul_le_mul (by rwa [hmarg1]) hmarg2
            (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg η)
        _ = η ^ 2 := mul_one _
    nlinarith [sq_nonneg (η - ∫ p, (Pc p.1 - P_flat p.1) * Qc p.2 ∂correlatedGaussianPiVec s)]
  have ht2_le : ∫ p, P_flat p.1 * (Qc p.2 - Q_flat p.2) ∂correlatedGaussianPiVec s ≤ η := by
    have hf2 : Integrable (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) => P_flat p.1 ^ 2)
        (correlatedGaussianPiVec s) := by
      simpa [Real.norm_eq_abs] using hP_corr_L2.integrable_norm_pow two_ne_zero
    have hg2 : Integrable (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) => (Qc p.2 - Q_flat p.2) ^ 2)
        (correlatedGaussianPiVec s) := by
      simpa [Real.norm_eq_abs] using (hQc_corr_L2.sub hQ_corr_L2).integrable_norm_pow two_ne_zero
    have hcs := sq_integral_mul_le (P := correlatedGaussianPiVec s) hf2 hg2 ht2_int
    have hmarg1 : ∫ p, P_flat p.1 ^ 2 ∂correlatedGaussianPiVec s ≤ 1 := by
      have h1 : ∫ p, P_flat p.1 ^ 2 ∂correlatedGaussianPiVec s =
          ∫ z, P_flat z ^ 2 ∂γ_flat := by
        have h := integral_map (μ := correlatedGaussianPiVec s) hmp1.measurable.aemeasurable
          (f := fun z => P_flat z ^ 2)
          (((continuous_vecPolyEval cF).comp hflat_cont).pow 2).aestronglyMeasurable
        rw [hmp1.map_eq] at h
        exact h.symm
      have h2 : ∫ z, P_flat z ^ 2 ∂γ_flat = ∫ Z, vecPolyEval cF Z ^ 2 ∂γ_vec :=
        hmp_flat.integral_comp' (g := fun Z => vecPolyEval cF Z ^ 2)
      rw [h1, h2, integral_vecPolyEval_sq (fun _ => gaussLaw A₀)
        (fun _ => hasVecMoments_gaussLaw (le_refl 9)) cF]
      exact hcF_l2
    have hmarg2 : ∫ p, (Qc p.2 - Q_flat p.2) ^ 2 ∂correlatedGaussianPiVec s =
        ∫ z, (Qc z - Q_flat z) ^ 2 ∂γ_flat := by
      have h := integral_map (μ := correlatedGaussianPiVec s) hmp2.measurable.aemeasurable
        (f := fun z => (Qc z - Q_flat z) ^ 2)
        ((hQc_cont.sub ((continuous_vecPolyEval cG).comp hflat_cont)).pow 2).aestronglyMeasurable
      rw [hmp2.map_eq] at h
      exact h.symm
    have hsq_le : (∫ p, P_flat p.1 * (Qc p.2 - Q_flat p.2) ∂correlatedGaussianPiVec s) ^ 2 ≤
        η ^ 2 := by
      calc (∫ p, P_flat p.1 * (Qc p.2 - Q_flat p.2) ∂correlatedGaussianPiVec s) ^ 2
          ≤ (∫ p, P_flat p.1 ^ 2 ∂correlatedGaussianPiVec s) *
              ∫ p, (Qc p.2 - Q_flat p.2) ^ 2 ∂correlatedGaussianPiVec s := hcs
        _ ≤ 1 * η ^ 2 := mul_le_mul hmarg1 (by rwa [hmarg2])
            (integral_nonneg fun _ => sq_nonneg _) zero_le_one
        _ = η ^ 2 := one_mul _
    nlinarith [sq_nonneg (η - ∫ p, P_flat p.1 * (Qc p.2 - Q_flat p.2) ∂correlatedGaussianPiVec s)]
  have hsub_int : ∫ p, Pc p.1 * Qc p.2 ∂correlatedGaussianPiVec s -
      ∫ p, P_flat p.1 * Q_flat p.2 ∂correlatedGaussianPiVec s =
      (∫ p, (Pc p.1 - P_flat p.1) * Qc p.2 ∂correlatedGaussianPiVec s) +
      ∫ p, P_flat p.1 * (Qc p.2 - Q_flat p.2) ∂correlatedGaussianPiVec s := by
    have hPcQc : Integrable (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) => Pc p.1 * Qc p.2)
        (correlatedGaussianPiVec s) := hPc_corr_L2.integrable_mul hQc_corr_L2
    have hPQ : Integrable (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) => P_flat p.1 * Q_flat p.2)
        (correlatedGaussianPiVec s) := hP_corr_L2.integrable_mul hQ_corr_L2
    rw [← integral_sub hPcQc hPQ, hsplit, integral_add ht1_int ht2_int]
  have hlam_abs_le_one (a : A) : |lam a| ≤ 1 := by
    by_cases ha : a = 0
    · rw [ha, hlam0, abs_one]
    · exact (hlam_le a ha).trans hρ1
  have hPQ_eq : ∫ p, P_flat p.1 * Q_flat p.2 ∂correlatedGaussianPiVec s =
      ∑ x : ι → A, (∏ i : ι, lam (x i)) * cF x * cG x := by
    have heq : (fun p : (ι × A₀ → ℝ) × (ι × A₀ → ℝ) => P_flat p.1 * Q_flat p.2) =
        fun p => vecPolyEval cF (fun i a => p.1 (i, a)) *
          vecPolyEval cG (fun i a => p.2 (i, a)) := by
      funext p
      dsimp only [P_flat, Q_flat]
      congr 1 <;> (congr 1; funext i a; exact flatToVecEquiv_apply ι A₀ _ i a)
    rw [heq]
    exact integral_correlatedGaussianPiVec_vecPolyEval hlam0 hlam_abs_le_one cF cG
  linarith

/-- **Theorem 7** (Dinur–Mossel–Regev): Let `T` be a symmetric Markov chain on a finite alphabet
`A` with distinguished `0 : A` and spectral radius `r(T) < 1`. For every `ε > 0`, there exist
`δ > 0` and `k ≥ 1` such that for every finite index set `ι`, every orthonormal basis `B` on `A`,
and every `f, g : (ι → A) → [0, 1]` with `E[f] ≥ ε`, `E[g] ≥ ε`, and `⟨f, T^{⊗ι} g⟩ = 0`, there
exists `i : ι` with `I_i^{≤k}(f) ≥ δ` and `I_i^{≤k}(g) ≥ δ`. -/
theorem dinur_mossel_regev_theorem {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
    {T : Matrix A A ℝ} (hT_symm : Tᵀ = T) (hT_ds : T ∈ doublyStochastic ℝ A)
    (hρ_lt : markovSpectralRadius T < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (k : ℕ), 0 < δ ∧ 0 < k ∧
      ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (B : OrthonormalBasisFin A)
        (f g : (ι → A) → ℝ),
        (∀ y, f y ∈ Set.Icc 0 1) → (∀ y, g y ∈ Set.Icc 0 1) →
        ε ≤ expectFin f → ε ≤ expectFin g →
        innerFin f (markovTensorOp T g) = 0 →
        ∃ i : ι, δ ≤ lowDegInfluence B k f i ∧ δ ≤ lowDegInfluence B k g i := by
  obtain ⟨B₀, lam, hlam0, hlam_le, hT_eig⟩ :=
    exists_spectral_orthonormalBasisFin hT_symm hT_ds
  set ρ := markovSpectralRadius T
  have hρ0 : 0 ≤ ρ := markovSpectralRadius_nonneg T
  have hρ1 : ρ ≤ 1 := hρ_lt.le
  set ε₀ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  set c0 := gaussianQuadrant (-ρ) (ε₀ / 2) (ε₀ / 2)
  have hc0_pos : 0 < c0 :=
    gaussianQuadrant_pos (by rw [abs_neg, abs_of_nonneg hρ0]; exact hρ_lt)
      (by linarith) (by linarith)
  set R : ℝ := max 9 (Fintype.card A : ℝ)
  set η : ℝ := min (c0 / 8) (ε₀ / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  set η₂ : ℝ := min (η ^ 2) (c0 / 4)
  have hη₂_pos : 0 < η₂ := lt_min (sq_pos_of_pos hη_pos) (by linarith)
  obtain ⟨m, _, hm_le⟩ := exists_pow_le_of_lt_one hρ0 hρ_lt (show 0 < c0 / 16 by linarith)
  set tγ : ℝ := min (1 / 2) (c0 / (16 * (2 * (m : ℝ) + 1)))
  have htγ_pos : 0 < tγ := lt_min (by norm_num) (by positivity)
  have htγ_le_half : tγ ≤ 1 / 2 := min_le_left _ _
  set γ : ℝ := 1 - tγ
  have hγ0 : 0 ≤ γ := by linarith
  have hγ_lt1 : γ < 1 := by linarith
  have hγ_sq_lt1 : γ ^ 2 < 1 := by nlinarith
  have h1γ2_pos : 0 < 1 - γ ^ 2 := sub_pos.mpr hγ_sq_lt1
  have hγ_2m : 1 - γ ^ (2 * m) ≤ c0 / 16 := by
    have hbern := one_sub_mul_le_one_sub_pow (t := tγ) (by linarith) (2 * m)
    have hmul : (2 * m : ℕ) * tγ ≤ c0 / 16 := by
      have ht2 : tγ ≤ c0 / (16 * (2 * (m : ℝ) + 1)) := min_le_right _ _
      calc ((2 * m : ℕ) : ℝ) * tγ
          ≤ (2 * (m : ℝ) + 1) * (c0 / (16 * (2 * (m : ℝ) + 1))) := by
            push_cast
            exact mul_le_mul (by linarith) ht2 htγ_pos.le (by positivity)
        _ = c0 / 16 := by field_simp
    linarith
  obtain ⟨d, _, hd_le⟩ :=
    exists_pow_le_of_lt_one (sq_nonneg γ) hγ_sq_lt1 (show 0 < η₂ / 3 by linarith)
  have hγ_2d : γ ^ (2 * d) ≤ η₂ / 3 := by
    rwa [show γ ^ (2 * d) = (γ ^ 2) ^ d by rw [← pow_mul]]
  set h : ℝ := √(η₂ / 12)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by linarith)
  have h4h2 : 4 * h ^ 2 = η₂ / 3 := by
    rw [Real.sq_sqrt (by linarith)]; ring
  set K_inv : ℝ := (2 / h) * ((1 / 3) * √R * (√(max 16 (3 * R))) ^ d * (d : ℝ)) + 1
  have hKinv_pos : 0 < K_inv := by positivity
  set τ₁ : ℝ := (η₂ / (3 * K_inv)) ^ 2
  have hτ₁_pos : 0 < τ₁ := sq_pos_of_pos (by positivity)
  have hinv_le : (2 / h / 3) * √R * (√(max 16 (3 * R))) ^ d * (d : ℝ) * √τ₁ ≤ η₂ / 3 := by
    have hsq : √τ₁ = η₂ / (3 * K_inv) := Real.sqrt_sq (by positivity)
    rw [hsq]
    have hK_le : (2 / h / 3) * √R * (√(max 16 (3 * R))) ^ d * (d : ℝ) ≤ K_inv := by
      simp only [K_inv]; ring_nf; linarith
    calc (2 / h / 3) * √R * (√(max 16 (3 * R))) ^ d * (d : ℝ) * (η₂ / (3 * K_inv))
        ≤ K_inv * (η₂ / (3 * K_inv)) := by gcongr
      _ = η₂ / 3 := by field_simp [hKinv_pos.ne']
  set τ₂ : ℝ := min τ₁ ((c0 / 16) ^ 2 * ((1 - γ ^ 2) * τ₁))
  have hτ₂_pos : 0 < τ₂ := lt_min hτ₁_pos (by positivity)
  have hτ₂_le_τ₁ : τ₂ ≤ τ₁ := min_le_left _ _
  obtain ⟨k, hk_pos, hk_le⟩ :=
    exists_pow_le_of_lt_one (sq_nonneg γ) hγ_sq_lt1 (show 0 < τ₂ / 2 by linarith)
  have hγ_2k : γ ^ (2 * k) ≤ τ₂ / 2 := by
    rwa [show γ ^ (2 * k) = (γ ^ 2) ^ k by rw [← pow_mul]]
  refine ⟨τ₂ / 2, k, by linarith, hk_pos, ?_⟩
  intro ι _ _ B f g hf01 hg01 hEf hEg horth
  suffices hB₀ : ∃ i : ι, τ₂ / 2 ≤ lowDegInfluence B₀ k f i ∧ τ₂ / 2 ≤ lowDegInfluence B₀ k g i by
    obtain ⟨i, hi1, hi2⟩ := hB₀
    exact ⟨i, by rwa [lowDegInfluence_eq_of_orthonormalBasisFin B B₀],
      by rwa [lowDegInfluence_eq_of_orthonormalBasisFin B B₀]⟩
  by_contra hno
  push Not at hno
  set f' := depolOp γ f
  set g' := depolOp γ g
  have hf'01 : ∀ y, f' y ∈ Set.Icc 0 1 := depolOp_mem_Icc hγ0 hγ_lt1.le hf01
  have hg'01 : ∀ y, g' y ∈ Set.Icc 0 1 := depolOp_mem_Icc hγ0 hγ_lt1.le hg01
  have hinner_f'g' : innerFin f' (markovTensorOp T g') ≤ c0 / 8 := by
    have habs := abs_innerFin_depolOp_sub_le B₀ hρ0 hρ1 hγ0 hγ_lt1.le hT_symm hlam0 hT_eig
      hlam_le hf01 hg01 m
    rw [horth, sub_zero] at habs
    linarith [(abs_le.mp habs).2]
  have hno_both (i : ι) : totalInfluence B₀ f' i < τ₂ ∨ totalInfluence B₀ g' i < τ₂ := by
    by_cases hf_low : τ₂ / 2 ≤ lowDegInfluence B₀ k f i
    · right; linarith [hno i hf_low, totalInfluence_depolOp_le B₀ hγ0 hγ_lt1.le k hg01 i]
    · left; push Not at hf_low
      linarith [totalInfluence_depolOp_le B₀ hγ0 hγ_lt1.le k hf01 i]
  set A_set : Finset ι := Finset.univ.filter fun i => τ₁ ≤ totalInfluence B₀ f' i
  set B_set : Finset ι := Finset.univ.filter fun i => τ₁ ≤ totalInfluence B₀ g' i
  set S : Finset ι := A_set ∪ B_set
  have hcard_bound {u : (ι → A) → ℝ} (hu : ∀ y, u y ∈ Set.Icc 0 1) :
      ((Finset.univ.filter fun i : ι => τ₁ ≤ totalInfluence B₀ (depolOp γ u) i).card : ℝ) ≤
        1 / ((1 - γ ^ 2) * τ₁) := by
    set U := Finset.univ.filter fun i : ι => τ₁ ≤ totalInfluence B₀ (depolOp γ u) i
    have hmarkov : (U.card : ℝ) * τ₁ ≤ ∑ i : ι, totalInfluence B₀ (depolOp γ u) i := by
      calc (U.card : ℝ) * τ₁ = ∑ _i ∈ U, τ₁ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ U, totalInfluence B₀ (depolOp γ u) i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : ι, totalInfluence B₀ (depolOp γ u) i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => totalInfluence_nonneg _ _ _
    have hsum := sum_totalInfluence_depolOp_le B₀ hγ0 hγ_lt1 hu
    rw [le_div_iff₀ (by positivity)]
    have h1 : (U.card : ℝ) * τ₁ * (1 - γ ^ 2) ≤ (1 / (1 - γ ^ 2)) * (1 - γ ^ 2) :=
      mul_le_mul_of_nonneg_right (hmarkov.trans hsum) h1γ2_pos.le
    rw [one_div_mul_cancel h1γ2_pos.ne'] at h1
    linarith
  set F := avgOut S f'
  set G := avgOut S g'
  have hF01 : ∀ y, F y ∈ Set.Icc 0 1 := avgOut_mem_Icc S hf'01
  have hG01 : ∀ y, G y ∈ Set.Icc 0 1 := avgOut_mem_Icc S hg'01
  have hEF : ε₀ ≤ fourierCoeff B₀ F 0 := by
    have hsupp0 : tupleSupp (0 : ι → A) = ∅ := by ext i; simp [mem_tupleSupp]
    have hdeg0 : tupleDeg (0 : ι → A) = 0 := by
      rw [tupleDeg_eq_card_tupleSupp, hsupp0, Finset.card_empty]
    change ε₀ ≤ fourierCoeff B₀ (avgOut S (depolOp γ f)) 0
    rw [fourierCoeff_avgOut]
    simp only [hsupp0, Finset.disjoint_empty_left, ite_true]
    rw [fourierCoeff_depolOp, hdeg0, pow_zero, one_mul, ← expectFin_eq_fourierCoeff_zero]
    exact (min_le_left ε 1).trans hEf
  have hEG : ε₀ ≤ fourierCoeff B₀ G 0 := by
    have hsupp0 : tupleSupp (0 : ι → A) = ∅ := by ext i; simp [mem_tupleSupp]
    have hdeg0 : tupleDeg (0 : ι → A) = 0 := by
      rw [tupleDeg_eq_card_tupleSupp, hsupp0, Finset.card_empty]
    change ε₀ ≤ fourierCoeff B₀ (avgOut S (depolOp γ g)) 0
    rw [fourierCoeff_avgOut]
    simp only [hsupp0, Finset.disjoint_empty_left, ite_true]
    rw [fourierCoeff_depolOp, hdeg0, pow_zero, one_mul, ← expectFin_eq_fourierCoeff_zero]
    exact (min_le_left ε 1).trans hEg
  have hF_inf (i : ι) : totalInfluence B₀ F i ≤ τ₁ := by
    rw [totalInfluence_eq_sum]
    by_cases hi : i ∈ S
    · have hzero : ∑ x : ι → A with x i ≠ 0, fourierCoeff B₀ F x ^ 2 = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [fourierCoeff_avgOut]
          have hnd : ¬Disjoint (tupleSupp x) S := fun hd =>
            Finset.disjoint_left.mp hd (mem_tupleSupp.mpr (Finset.mem_filter.mp hx).2) hi
          simp [hnd]
      rw [hzero]; exact hτ₁_pos.le
    · have hlt : totalInfluence B₀ f' i < τ₁ := by
        simpa [A_set] using (fun hA => hi (Finset.mem_union_left B_set hA))
      calc ∑ x : ι → A with x i ≠ 0, fourierCoeff B₀ F x ^ 2
          ≤ ∑ x : ι → A with x i ≠ 0, fourierCoeff B₀ f' x ^ 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [fourierCoeff_avgOut]; split_ifs <;> simp [sq_nonneg]
        _ = totalInfluence B₀ f' i := (totalInfluence_eq_sum B₀ f' i).symm
        _ ≤ τ₁ := hlt.le
  have hG_inf (i : ι) : totalInfluence B₀ G i ≤ τ₁ := by
    rw [totalInfluence_eq_sum]
    by_cases hi : i ∈ S
    · have hzero : ∑ x : ι → A with x i ≠ 0, fourierCoeff B₀ G x ^ 2 = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [fourierCoeff_avgOut]
          have hnd : ¬Disjoint (tupleSupp x) S := fun hd =>
            Finset.disjoint_left.mp hd (mem_tupleSupp.mpr (Finset.mem_filter.mp hx).2) hi
          simp [hnd]
      rw [hzero]; exact hτ₁_pos.le
    · have hlt : totalInfluence B₀ g' i < τ₁ := by
        simpa [B_set] using (fun hB => hi (Finset.mem_union_right A_set hB))
      calc ∑ x : ι → A with x i ≠ 0, fourierCoeff B₀ G x ^ 2
          ≤ ∑ x : ι → A with x i ≠ 0, fourierCoeff B₀ g' x ^ 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [fourierCoeff_avgOut]; split_ifs <;> simp [sq_nonneg]
        _ = totalInfluence B₀ g' i := (totalInfluence_eq_sum B₀ g' i).symm
        _ ≤ τ₁ := hlt.le
  have hinner_FG : innerFin F (markovTensorOp T G) ≤ c0 / 4 := by
    have hA_g : ∑ i ∈ A_set, totalInfluence B₀ g' i ≤ (c0 / 16) ^ 2 := by
      calc ∑ i ∈ A_set, totalInfluence B₀ g' i
          ≤ ∑ _i ∈ A_set, τ₂ := Finset.sum_le_sum fun i hi => by
            rcases hno_both i with hfl | hgl
            · exfalso; linarith [(Finset.mem_filter.mp hi).2]
            · exact hgl.le
        _ = (A_set.card : ℝ) * τ₂ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / ((1 - γ ^ 2) * τ₁)) * ((c0 / 16) ^ 2 * ((1 - γ ^ 2) * τ₁)) :=
            mul_le_mul (hcard_bound hf01) (min_le_right _ _) hτ₂_pos.le (by positivity)
        _ = (c0 / 16) ^ 2 := by field_simp [h1γ2_pos.ne', hτ₁_pos.ne']
    have hB_f : ∑ i ∈ B_set, totalInfluence B₀ f' i ≤ (c0 / 16) ^ 2 := by
      calc ∑ i ∈ B_set, totalInfluence B₀ f' i
          ≤ ∑ _i ∈ B_set, τ₂ := Finset.sum_le_sum fun i hi => by
            rcases hno_both i with hfl | hgl
            · exact hfl.le
            · exfalso; linarith [(Finset.mem_filter.mp hi).2]
        _ = (B_set.card : ℝ) * τ₂ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / ((1 - γ ^ 2) * τ₁)) * ((c0 / 16) ^ 2 * ((1 - γ ^ 2) * τ₁)) :=
            mul_le_mul (hcard_bound hg01) (min_le_right _ _) hτ₂_pos.le (by positivity)
        _ = (c0 / 16) ^ 2 := by field_simp [h1γ2_pos.ne', hτ₁_pos.ne']
    have hdiff_eq : innerFin f' (markovTensorOp T g') - innerFin F (markovTensorOp T G) =
        ∑ x : ι → A with ¬Disjoint (tupleSupp x) S,
          (∏ i : ι, lam (x i)) * fourierCoeff B₀ f' x * fourierCoeff B₀ g' x := by
      rw [innerFin_markovTensorOp B₀ hT_symm hT_eig f' g',
        innerFin_markovTensorOp B₀ hT_symm hT_eig F G, ← Finset.sum_sub_distrib,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [fourierCoeff_avgOut, fourierCoeff_avgOut]
      by_cases hd : Disjoint (tupleSupp x) S <;> simp [hd]
    have habs_diff : |innerFin f' (markovTensorOp T g') - innerFin F (markovTensorOp T G)| ≤
        c0 / 8 := by
      rw [hdiff_eq]
      calc |∑ x : ι → A with ¬Disjoint (tupleSupp x) S,
              (∏ i : ι, lam (x i)) * fourierCoeff B₀ f' x * fourierCoeff B₀ g' x|
          ≤ ∑ x : ι → A with ¬Disjoint (tupleSupp x) S,
              |fourierCoeff B₀ f' x| * |fourierCoeff B₀ g' x| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
            have hlam1 : |∏ i : ι, lam (x i)| ≤ 1 :=
              (abs_prod_lam_le_pow hlam0 hlam_le x).trans (pow_le_one₀ hρ0 hρ1)
            calc |(∏ i : ι, lam (x i)) * fourierCoeff B₀ f' x * fourierCoeff B₀ g' x|
                = |∏ i : ι, lam (x i)| * (|fourierCoeff B₀ f' x| * |fourierCoeff B₀ g' x|) := by
                  simp only [abs_mul]; ring
              _ ≤ 1 * (|fourierCoeff B₀ f' x| * |fourierCoeff B₀ g' x|) := by gcongr
              _ = |fourierCoeff B₀ f' x| * |fourierCoeff B₀ g' x| := one_mul _
        _ ≤ (∑ x : ι → A with ¬Disjoint (tupleSupp x) A_set,
              |fourierCoeff B₀ f' x| * |fourierCoeff B₀ g' x|) +
            (∑ x : ι → A with ¬Disjoint (tupleSupp x) B_set,
              |fourierCoeff B₀ g' x| * |fourierCoeff B₀ f' x|) := by
            rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hS : ¬Disjoint (tupleSupp x) S
            · simp only [eq_true hS, ite_true]
              rw [Finset.not_disjoint_iff] at hS
              obtain ⟨i, hi1, hi2⟩ := hS
              rcases Finset.mem_union.mp hi2 with hA | hB
              · have hndA : ¬Disjoint (tupleSupp x) A_set :=
                  Finset.not_disjoint_iff.mpr ⟨i, hi1, hA⟩
                simp only [eq_true hndA, ite_true]
                split_ifs <;> linarith [mul_nonneg (abs_nonneg (fourierCoeff B₀ f' x))
                  (abs_nonneg (fourierCoeff B₀ g' x))]
              · have hndB : ¬Disjoint (tupleSupp x) B_set :=
                  Finset.not_disjoint_iff.mpr ⟨i, hi1, hB⟩
                simp only [eq_true hndB, ite_true]
                have hcomm : |fourierCoeff B₀ f' x| * |fourierCoeff B₀ g' x| =
                    |fourierCoeff B₀ g' x| * |fourierCoeff B₀ f' x| := mul_comm _ _
                split_ifs <;> linarith [mul_nonneg (abs_nonneg (fourierCoeff B₀ f' x))
                  (abs_nonneg (fourierCoeff B₀ g' x))]
            · simp only [hS, ite_false]; split_ifs <;> positivity
        _ ≤ c0 / 16 + c0 / 16 := add_le_add
            (sum_abs_fourierCoeff_not_disjoint_le B₀ (sum_fourierCoeff_sq_le_one B₀ hf'01)
              (by linarith) hA_g)
            (sum_abs_fourierCoeff_not_disjoint_le B₀ (sum_fourierCoeff_sq_le_one B₀ hg'01)
              (by linarith) hB_f)
        _ = c0 / 8 := by ring
    linarith [(abs_le.mp habs_diff).1]
  set cF : (ι → A) → ℝ := fun x => if tupleDeg x ≤ d then fourierCoeff B₀ F x else 0
  set cG : (ι → A) → ℝ := fun x => if tupleDeg x ≤ d then fourierCoeff B₀ G x else 0
  have hcF_l2 : ∑ x : ι → A, cF x ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun x _ => by
      by_cases hx : tupleDeg x ≤ d <;> simp [cF, hx, sq_nonneg]).trans
      (sum_fourierCoeff_sq_le_one B₀ hF01)
  have hcG_l2 : ∑ x : ι → A, cG x ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun x _ => by
      by_cases hx : tupleDeg x ≤ d <;> simp [cG, hx, sq_nonneg]).trans
      (sum_fourierCoeff_sq_le_one B₀ hG01)
  have hcF_inf (i : ι) : vecInfluence cF i ≤ τ₁ := by
    rw [vecInfluence_eq_sum]
    exact (Finset.sum_le_sum fun x _ => by
      by_cases hx : tupleDeg x ≤ d <;> simp [cF, hx, sq_nonneg]).trans
        ((totalInfluence_eq_sum B₀ F i).symm.le.trans (hF_inf i))
  have hcG_inf (i : ι) : vecInfluence cG i ≤ τ₁ := by
    rw [vecInfluence_eq_sum]
    exact (Finset.sum_le_sum fun x _ => by
      by_cases hx : tupleDeg x ≤ d <;> simp [cG, hx, sq_nonneg]).trans
        ((totalInfluence_eq_sum B₀ G i).symm.le.trans (hG_inf i))
  have htail_bound {u : (ι → A) → ℝ} (hu : ∀ y, u y ∈ Set.Icc 0 1) :
      ∑ x : ι → A with d < tupleDeg x, fourierCoeff B₀ (avgOut S (depolOp γ u)) x ^ 2 ≤
        γ ^ (2 * d) := by
    calc ∑ x : ι → A with d < tupleDeg x, fourierCoeff B₀ (avgOut S (depolOp γ u)) x ^ 2
        ≤ ∑ x : ι → A with d < tupleDeg x, γ ^ (2 * d) * fourierCoeff B₀ u x ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hdeg : d ≤ tupleDeg x := Nat.le_of_lt (Finset.mem_filter.mp hx).2
          rw [fourierCoeff_avgOut]
          split_ifs
          · rw [fourierCoeff_depolOp, mul_pow,
              show (γ ^ tupleDeg x) ^ 2 = γ ^ (2 * tupleDeg x) by rw [← pow_mul, mul_comm]]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hγ0 hγ_lt1.le (Nat.mul_le_mul_left 2 hdeg)) (sq_nonneg _)
          · rw [zero_pow two_ne_zero]; positivity
      _ = γ ^ (2 * d) * ∑ x : ι → A with d < tupleDeg x, fourierCoeff B₀ u x ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ γ ^ (2 * d) * 1 :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => sq_nonneg _).trans (sum_fourierCoeff_sq_le_one B₀ hu))
            (pow_nonneg hγ0 _)
      _ = γ ^ (2 * d) := mul_one _
  have hF_tail := htail_bound hf01
  have hG_tail := htail_bound hg01
  have hEP : ∫ Z, dist01 (vecPolyEval cF Z) ^ 2
      ∂Measure.pi (fun _ : ι => gaussLaw {a : A // a ≠ 0}) ≤ η ^ 2 :=
    (gauss_clip_err_le B₀ hh_pos h4h2 hγ_2d hinv_le hF01 hF_tail (fun _ => rfl)
      hcF_l2 hcF_inf).trans (min_le_left _ _)
  have hEQ : ∫ Z, dist01 (vecPolyEval cG Z) ^ 2
      ∂Measure.pi (fun _ : ι => gaussLaw {a : A // a ≠ 0}) ≤ η ^ 2 :=
    (gauss_clip_err_le B₀ hh_pos h4h2 hγ_2d hinv_le hG01 hG_tail (fun _ => rfl)
      hcG_l2 hcG_inf).trans (min_le_left _ _)
  have hdeg0 : tupleDeg (0 : ι → A) = 0 := by
    rw [tupleDeg_eq_card_tupleSupp]
    have : tupleSupp (0 : ι → A) = ∅ := by ext i; simp [mem_tupleSupp]
    rw [this, Finset.card_empty]
  have hborell := borell_clipped_inner_le hρ0 hρ1 hη_pos (min_le_right _ _) hlam0 hlam_le
    hcF_l2 (by simpa [cF, hdeg0] using hEF) (by simpa [cG, hdeg0] using hEG) hEP hEQ
  have htrunc_le : ∑ x : ι → A, (∏ i : ι, lam (x i)) * cF x * cG x ≤
      innerFin F (markovTensorOp T G) + γ ^ (2 * d) := by
    rw [innerFin_markovTensorOp B₀ hT_symm hT_eig F G]
    have hdiff : (∑ x : ι → A, (∏ i : ι, lam (x i)) * cF x * cG x) -
        (∑ x : ι → A, (∏ i : ι, lam (x i)) * fourierCoeff B₀ F x * fourierCoeff B₀ G x) =
        -(∑ x : ι → A with d < tupleDeg x,
          (∏ i : ι, lam (x i)) * fourierCoeff B₀ F x * fourierCoeff B₀ G x) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : tupleDeg x ≤ d
      · simp [cF, cG, hx, Nat.not_lt.mpr hx]
      · simp [cF, cG, hx, Nat.lt_of_not_ge hx]
    have htail_cs : ∑ x : ι → A with d < tupleDeg x,
        |(∏ i : ι, lam (x i)) * fourierCoeff B₀ F x * fourierCoeff B₀ G x| ≤ γ ^ (2 * d) := by
      have hstep1 : ∑ x : ι → A with d < tupleDeg x,
          |(∏ i : ι, lam (x i)) * fourierCoeff B₀ F x * fourierCoeff B₀ G x| ≤
          ∑ x : ι → A with d < tupleDeg x, |fourierCoeff B₀ F x| * |fourierCoeff B₀ G x| := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hlam1 : |∏ i : ι, lam (x i)| ≤ 1 :=
          (abs_prod_lam_le_pow hlam0 hlam_le x).trans (pow_le_one₀ hρ0 hρ1)
        calc |(∏ i : ι, lam (x i)) * fourierCoeff B₀ F x * fourierCoeff B₀ G x|
            = |∏ i : ι, lam (x i)| * (|fourierCoeff B₀ F x| * |fourierCoeff B₀ G x|) := by
              simp only [abs_mul]; ring
          _ ≤ 1 * (|fourierCoeff B₀ F x| * |fourierCoeff B₀ G x|) := by gcongr
          _ = |fourierCoeff B₀ F x| * |fourierCoeff B₀ G x| := one_mul _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ.filter fun x : ι → A => d < tupleDeg x)
        (fun x => |fourierCoeff B₀ F x|) (fun x => |fourierCoeff B₀ G x|)
      simp_rw [sq_abs] at hcs
      have hnn : 0 ≤ ∑ x : ι → A with d < tupleDeg x,
          |fourierCoeff B₀ F x| * |fourierCoeff B₀ G x| :=
        Finset.sum_nonneg fun _ _ => by positivity
      have h2 : ∑ x : ι → A with d < tupleDeg x, |fourierCoeff B₀ F x| * |fourierCoeff B₀ G x| ≤
          γ ^ (2 * d) := by
        refine (pow_le_pow_iff_left₀ hnn (pow_nonneg hγ0 _) two_ne_zero).1 ?_
        calc (∑ x : ι → A with d < tupleDeg x, |fourierCoeff B₀ F x| * |fourierCoeff B₀ G x|) ^ 2
            ≤ (∑ x : ι → A with d < tupleDeg x, fourierCoeff B₀ F x ^ 2) *
                ∑ x : ι → A with d < tupleDeg x, fourierCoeff B₀ G x ^ 2 := hcs
          _ ≤ γ ^ (2 * d) * γ ^ (2 * d) :=
              mul_le_mul hF_tail hG_tail (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (pow_nonneg hγ0 _)
          _ = (γ ^ (2 * d)) ^ 2 := by ring
      exact hstep1.trans h2
    have habs_tail : |∑ x : ι → A with d < tupleDeg x,
        (∏ i : ι, lam (x i)) * fourierCoeff B₀ F x * fourierCoeff B₀ G x| ≤ γ ^ (2 * d) :=
      (Finset.abs_sum_le_sum_abs _ _).trans htail_cs
    linarith [(abs_le.mp habs_tail).1]
  have hη_c0 : η ≤ c0 / 8 := min_le_left _ _
  have hη₂_c0 : η₂ ≤ c0 / 4 := min_le_right _ _
  linarith

end Papers.lipics_icalp_2020_62
