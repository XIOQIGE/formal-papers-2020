module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2009_09304.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Coupon Collector Excess-Risk Lower Bound for Constrained Least Squares

This module formalizes the noiseless coupon-collector excess-risk lower bound for constrained
least squares estimators in Vaškevičius and Zhivotovskiy, *Suboptimality of constrained least
squares and improvements via non-linear predictors* (`arXiv:2009.09304v2`, *Bernoulli* 29(1),
2023) in Lean 4 under standard Lean axioms.

Even in the noiseless bounded setting where `Y = 0` almost surely (so `ω^*_b = 0` and `ξ = 0`
almost surely), drawing `n` i.i.d. covariates uniformly from `k = k(n) ≤ n ≤ d` scaled basis
vectors `{r e_1, …, r e_k}` leaves at least one basis vector unobserved with probability at least
`1 / 2` whenever `n ≤ (1 / 2) k log k`. Selecting `b e^*` along an unobserved active basis vector
`e^*` produces a valid constrained empirical risk minimizer in `ballConstraint d b` with population
risk `r^2 b^2 / k`, yielding expected excess risk at least `r^2 b^2 log n / (10 n)`.

## Main declarations

- `Papers.arxiv_2009_09304.missingCouponFinset`,
  `Papers.arxiv_2009_09304.pow_le_two_mul_card_missingCouponFinset`: finite second-moment
  coupon-collector bound proving that at least half of all `n`-tuples in `Fin n → Fin k` omit at
  least one element of `Fin k` whenever `2 ≤ k` and `n ≤ (1 / 2) k log k`.
- `Papers.arxiv_2009_09304.couponSupportSize`,
  `Papers.arxiv_2009_09304.couponSupportSize_le_of_eight_le`,
  `Papers.arxiv_2009_09304.couponSupportSize_mul_log_le`: active basis support size `k(n)` and
  asymptotic upper bound `k(n) * log n ≤ 5 * n` for `8 ≤ n`.
- `Papers.arxiv_2009_09304.couponBasisVec`, `Papers.arxiv_2009_09304.couponBasisAtom`,
  `Papers.arxiv_2009_09304.couponBasisLaw`: noiseless uniform distribution `P_r` supported on
  `{(r • e_j, 0) | j : Fin k}` together with `IsProbabilityMeasure`, `IsCovariateBounded`,
  `IsResponseBounded`, `IsOptimalPredictor`, `noiseFunc`, and exact risk evaluations.
- `Papers.arxiv_2009_09304.missingBasisSampleSet`,
  `Papers.arxiv_2009_09304.couponERMEstimator`,
  `Papers.arxiv_2009_09304.isConstrainedERM_couponERMEstimator`: explicit constrained least
  squares selector picking `b • e^*` on the missing-basis event and minimizing empirical squared
  loss on `ballConstraint d b` for every sample.
- `Papers.arxiv_2009_09304.prop_lowerbound_constructive`,
  `Papers.arxiv_2009_09304.prop_lowerbound`,
  `Papers.arxiv_2009_09304.exists_const_prop_lowerbound`,
  `Papers.arxiv_2009_09304.prop_lowerbound_of_isIIDSample`: logarithmic excess-risk lower bound
  `r^2 b^2 log n / (10 n)` on the canonical product space and on arbitrary probability spaces
  carrying an i.i.d. sample, plus `zero_erm_excess_risk_eq_zero` witnessing that another
  constrained ERM achieves zero excess risk on the same distribution and
  `prop_lowerbound_witness_eight` instantiating all hypotheses at `n = 8, d = 8, r = 1, b = 1`.

## Source correspondence

- Section 2.3 (Proposition 2.3 and preceding remark on ERM non-uniqueness):
  `prop_lowerbound`, `exists_const_prop_lowerbound`, `prop_lowerbound_of_isIIDSample`,
  `zero_erm_excess_risk_eq_zero`.
- Appendix B (Proof of Proposition 2.3): `missingCouponFinset`,
  `pow_le_two_mul_card_missingCouponFinset`, `couponSupportSize`,
  `couponSupportSize_mul_log_le`, `couponBasisLaw`, `couponERMEstimator`,
  `prop_lowerbound_constructive`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2009_09304

/-! ### 1. Finite Second-Moment Coupon-Collector Bound -/

/-- Finite set of `n`-draw index tuples `idx : Fin n → Fin k` that miss at least one coupon
`j : Fin k`. -/
def missingCouponFinset (n k : ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ.filter fun idx : Fin n → Fin k ↦ ∃ j : Fin k, ∀ i : Fin n, idx i ≠ j

/-- Definitional expansion of `missingCouponFinset`. -/
theorem missingCouponFinset_def (n k : ℕ) :
    missingCouponFinset n k =
      Finset.univ.filter fun idx : Fin n → Fin k ↦ ∃ j : Fin k, ∀ i : Fin n, idx i ≠ j := by rfl

/-- Membership in `missingCouponFinset n k` holds iff some `j : Fin k` is missed at all `n`
positions. -/
@[simp, grind =]
theorem mem_missingCouponFinset_iff {n k : ℕ} {idx : Fin n → Fin k} :
    idx ∈ missingCouponFinset n k ↔ ∃ j : Fin k, ∀ i : Fin n, idx i ≠ j := by
  simp [missingCouponFinset]

/-- Indicator variable `1` if coupon `j` is absent from `idx`, and `0` otherwise. -/
private def missedIndicator {n k : ℕ} (j : Fin k) (idx : Fin n → Fin k) : ℝ :=
  if ∀ i : Fin n, idx i ≠ j then 1 else 0

/-- Number of coupons in `Fin k` missed by `idx : Fin n → Fin k`, cast to `ℝ`. -/
private def missedCount {n k : ℕ} (idx : Fin n → Fin k) : ℝ :=
  ∑ j : Fin k, missedIndicator j idx

private theorem sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, f x ^ 2 := by
  have hnonneg : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand :
      (∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2) =
        2 * ((S.card : ℝ) * ∑ x ∈ S, f x ^ 2) - 2 * (∑ x ∈ S, f x) ^ 2 := by
    have hpt : ∀ x y : α, (f x - f y) ^ 2 = f x ^ 2 + f y ^ 2 - 2 * (f x * f y) := fun _ _ ↦ by
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private theorem sum_missedIndicator_eq {n k : ℕ} (hk : 1 ≤ k) (j : Fin k) :
    (∑ idx : Fin n → Fin k, missedIndicator j idx) = ((k : ℝ) - 1) ^ n := by
  classical
  have hfilter :
      (Finset.univ.filter fun idx : Fin n → Fin k ↦ ∀ i : Fin n, idx i ≠ j) =
        Fintype.piFinset fun _ : Fin n ↦ Finset.univ.erase j := by
    ext idx
    simp
  have hsum :
      (∑ idx : Fin n → Fin k, missedIndicator j idx) =
        ((Finset.univ.filter fun idx : Fin n → Fin k ↦ ∀ i : Fin n, idx i ≠ j).card : ℝ) := by
    simp [missedIndicator, Finset.sum_boole]
  rw [hsum, hfilter, Fintype.card_piFinset_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_sub hk, Nat.cast_one]

private theorem sum_missedCount_eq {n k : ℕ} (hk : 1 ≤ k) :
    (∑ idx : Fin n → Fin k, missedCount idx) = (k : ℝ) * ((k : ℝ) - 1) ^ n := by
  unfold missedCount
  rw [Finset.sum_comm]
  simp_rw [sum_missedIndicator_eq hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private theorem sum_missedIndicator_mul_eq_of_ne {n k : ℕ} (hk : 2 ≤ k) {j₁ j₂ : Fin k}
    (hne : j₁ ≠ j₂) :
    (∑ idx : Fin n → Fin k, missedIndicator j₁ idx * missedIndicator j₂ idx) =
      ((k : ℝ) - 2) ^ n := by
  classical
  have hpt : ∀ idx : Fin n → Fin k,
      missedIndicator j₁ idx * missedIndicator j₂ idx =
        if ∀ i : Fin n, idx i ≠ j₁ ∧ idx i ≠ j₂ then 1 else 0 := by
    intro idx
    unfold missedIndicator
    split_ifs <;> grind
  have hfilter :
      (Finset.univ.filter fun idx : Fin n → Fin k ↦ ∀ i : Fin n, idx i ≠ j₁ ∧ idx i ≠ j₂) =
        Fintype.piFinset fun _ : Fin n ↦ (Finset.univ.erase j₁).erase j₂ := by
    ext idx
    simp [and_comm]
  have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
  have hcard : ((Finset.univ.erase j₁).erase j₂).card = k - 2 := by
    rw [Finset.card_erase_of_mem hj₂_mem, Finset.card_erase_of_mem (Finset.mem_univ j₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  simp_rw [hpt]
  have hboole :
      (∑ idx : Fin n → Fin k,
          (if ∀ i : Fin n, idx i ≠ j₁ ∧ idx i ≠ j₂ then (1 : ℝ) else 0)) =
        ((Finset.univ.filter fun idx : Fin n → Fin k ↦
          ∀ i : Fin n, idx i ≠ j₁ ∧ idx i ≠ j₂).card : ℝ) := by
    simp [Finset.sum_boole]
  rw [hboole, hfilter, Fintype.card_piFinset_const, hcard, Nat.cast_pow, Nat.cast_sub hk]
  norm_num

private theorem pow_mul_sum_missedCount_sq_le {n k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ n * (∑ idx : Fin n → Fin k, missedCount idx ^ 2) ≤
      (k : ℝ) ^ n * ((k : ℝ) * ((k : ℝ) - 1) ^ n) + ((k : ℝ) * ((k : ℝ) - 1) ^ n) ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hexpand : ∀ idx : Fin n → Fin k,
      missedCount idx ^ 2 =
        ∑ j₁ : Fin k, ∑ j₂ : Fin k, missedIndicator j₁ idx * missedIndicator j₂ idx := by
    intro idx
    unfold missedCount
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap :
      (∑ j₁ : Fin k, ∑ idx : Fin n → Fin k, ∑ j₂ : Fin k,
          missedIndicator j₁ idx * missedIndicator j₂ idx) =
        ∑ j₁ : Fin k, ∑ j₂ : Fin k, ∑ idx : Fin n → Fin k,
          missedIndicator j₁ idx * missedIndicator j₂ idx :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  have hpair : ∀ j₁ j₂ : Fin k,
      (k : ℝ) ^ n * (∑ idx : Fin n → Fin k, missedIndicator j₁ idx * missedIndicator j₂ idx) ≤
        (if j₁ = j₂ then (k : ℝ) ^ n * ((k : ℝ) - 1) ^ n else 0) +
          ((k : ℝ) - 1) ^ (2 * n) := by
    intro j₁ j₂
    by_cases hjeq : j₁ = j₂
    · subst hjeq
      have hsq : ∀ idx : Fin n → Fin k,
          missedIndicator j₁ idx * missedIndicator j₁ idx = missedIndicator j₁ idx := by
        intro idx; unfold missedIndicator; split_ifs <;> ring
      simp_rw [hsq, sum_missedIndicator_eq hk1 j₁]
      have hnn : 0 ≤ ((k : ℝ) - 1) ^ (2 * n) := pow_nonneg (by norm_cast; omega) _
      simp [hnn]
    · rw [sum_missedIndicator_mul_eq_of_ne hk hjeq]
      simp only [hjeq, ↓reduceIte, zero_add, ← mul_pow]
      have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hbase_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
      have hbase_le : (k : ℝ) * ((k : ℝ) - 2) ≤ ((k : ℝ) - 1) ^ 2 := by nlinarith
      calc ((k : ℝ) * ((k : ℝ) - 2)) ^ n
          ≤ (((k : ℝ) - 1) ^ 2) ^ n := pow_le_pow_left₀ hbase_nn hbase_le n
        _ = ((k : ℝ) - 1) ^ (2 * n) := by rw [← pow_mul]
  have hsum_le :
      (∑ j₁ : Fin k, (k : ℝ) ^ n *
          ∑ j₂ : Fin k, ∑ idx : Fin n → Fin k, missedIndicator j₁ idx * missedIndicator j₂ idx) ≤
        ∑ j₁ : Fin k, ∑ j₂ : Fin k,
          ((if j₁ = j₂ then (k : ℝ) ^ n * ((k : ℝ) - 1) ^ n else 0) +
            ((k : ℝ) - 1) ^ (2 * n)) := by
    refine Finset.sum_le_sum fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j₂ _ ↦ hpair j₁ j₂
  refine hsum_le.trans_eq ?_
  simp_rw [Finset.sum_add_distrib]
  have hdiag :
      (∑ x : Fin k, ∑ y : Fin k,
          if x = y then (k : ℝ) ^ n * ((k : ℝ) - 1) ^ n else 0) =
        (k : ℝ) * ((k : ℝ) ^ n * ((k : ℝ) - 1) ^ n) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hoff :
      (∑ _ : Fin k, ∑ _ : Fin k, ((k : ℝ) - 1) ^ (2 * n)) =
        ((k : ℝ) * ((k : ℝ) - 1) ^ n) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, ← pow_mul]
    ring
  rw [hdiag, hoff]
  ring

private theorem pow_le_mul_sub_one_pow {n k : ℕ} (hk : 2 ≤ k)
    (hn : (n : ℝ) ≤ ((k : ℝ) - 1) * Real.log k) :
    (k : ℝ) ^ n ≤ (k : ℝ) * ((k : ℝ) - 1) ^ n := by
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hstep : (k : ℝ) / ((k : ℝ) - 1) ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
    have heq : (k : ℝ) / ((k : ℝ) - 1) = 1 / ((k : ℝ) - 1) + 1 := by
      field_simp
      ring
    rw [heq]
    exact Real.add_one_le_exp (1 / ((k : ℝ) - 1))
  have hpow :
      ((k : ℝ) / ((k : ℝ) - 1)) ^ n ≤ (k : ℝ) := by
    calc ((k : ℝ) / ((k : ℝ) - 1)) ^ n
        ≤ (Real.exp (1 / ((k : ℝ) - 1))) ^ n :=
          pow_le_pow_left₀ (div_nonneg hk_pos.le hk1_pos.le) hstep n
      _ = Real.exp ((n : ℝ) / ((k : ℝ) - 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (Real.log k) :=
          Real.exp_le_exp.mpr ((div_le_iff₀' hk1_pos).mpr hn)
      _ = (k : ℝ) := Real.exp_log hk_pos
  have hkm1_pow_pos : 0 < ((k : ℝ) - 1) ^ n := pow_pos hk1_pos n
  rw [div_pow, div_le_iff₀ hkm1_pow_pos] at hpow
  exact hpow

/-- **Second-moment coupon-collector lower bound**: whenever `2 ≤ k` and
`(n : ℝ) ≤ (1 / 2) * k * log k`, at least half of all `k ^ n` tuples in `Fin n → Fin k` miss at
least one element of `Fin k`. -/
theorem pow_le_two_mul_card_missingCouponFinset {n k : ℕ} (hk : 2 ≤ k)
    (hn : (n : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) * Real.log k) :
    k ^ n ≤ 2 * (missingCouponFinset n k).card := by
  have hk1 : 1 ≤ k := by omega
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hn' : (n : ℝ) ≤ ((k : ℝ) - 1) * Real.log k := by
    have hhalf : (1 / 2 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith
    exact hn.trans (mul_le_mul_of_nonneg_right hhalf hlog_nn)
  let S₁ : ℝ := ∑ idx : Fin n → Fin k, missedCount idx
  let S₂ : ℝ := ∑ idx : Fin n → Fin k, missedCount idx ^ 2
  have hS₁_eq : S₁ = (k : ℝ) * ((k : ℝ) - 1) ^ n := sum_missedCount_eq hk1
  have hkn_le_S₁ : (k : ℝ) ^ n ≤ S₁ := by
    rw [hS₁_eq]
    exact pow_le_mul_sub_one_pow hk hn'
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le (pow_pos (by linarith) n) hkn_le_S₁
  have hS₁_restrict : S₁ = ∑ idx ∈ missingCouponFinset n k, missedCount idx := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnotMem ↦ ?_
    rw [mem_missingCouponFinset_iff] at hnotMem
    push Not at hnotMem
    unfold missedCount missedIndicator
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨i, hi⟩ := hnotMem j
    have hfalse : ¬ ∀ i : Fin n, idx i ≠ j := fun hall ↦ hall i hi
    simp [hfalse]
  have hcs : S₁ ^ 2 ≤ ((missingCouponFinset n k).card : ℝ) * S₂ := by
    calc S₁ ^ 2
        = (∑ idx ∈ missingCouponFinset n k, missedCount idx) ^ 2 := by rw [hS₁_restrict]
      _ ≤ ((missingCouponFinset n k).card : ℝ) *
            ∑ idx ∈ missingCouponFinset n k, missedCount idx ^ 2 :=
          sq_sum_le_card_mul_sum_sq _ _
      _ ≤ ((missingCouponFinset n k).card : ℝ) * S₂ := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hS₂_le : (k : ℝ) ^ n * S₂ ≤ 2 * S₁ ^ 2 := by
    have hraw := pow_mul_sum_missedCount_sq_le (n := n) hk
    change (k : ℝ) ^ n * S₂ ≤ (k : ℝ) ^ n * ((k : ℝ) * ((k : ℝ) - 1) ^ n) +
      ((k : ℝ) * ((k : ℝ) - 1) ^ n) ^ 2 at hraw
    rw [← hS₁_eq] at hraw
    have hmul : (k : ℝ) ^ n * S₁ ≤ S₁ * S₁ := mul_le_mul_of_nonneg_right hkn_le_S₁ hS₁_pos.le
    nlinarith
  have hfinal_real : (k : ℝ) ^ n ≤ 2 * ((missingCouponFinset n k).card : ℝ) := by
    have h1 : (k : ℝ) ^ n * S₁ ^ 2 ≤
        ((missingCouponFinset n k).card : ℝ) * ((k : ℝ) ^ n * S₂) := by
      have := mul_le_mul_of_nonneg_left hcs (pow_nonneg (by linarith : (0 : ℝ) ≤ k) n)
      linarith
    have h2 : ((missingCouponFinset n k).card : ℝ) * ((k : ℝ) ^ n * S₂) ≤
        (2 * ((missingCouponFinset n k).card : ℝ)) * S₁ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hS₂_le (Nat.cast_nonneg (missingCouponFinset n k).card)
      linarith
    have hS₁_sq_pos : 0 < S₁ ^ 2 := sq_pos_of_pos hS₁_pos
    exact le_of_mul_le_mul_right (h1.trans h2) hS₁_sq_pos
  exact_mod_cast hfinal_real

/-! ### 2. Active Basis Support Size `couponSupportSize` and Logarithmic Scaling -/

private theorem two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
  rw [h8, Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9]

private theorem le_half_mul_log_self_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log n := by
  have hlog : (2 : ℝ) ≤ Real.log n :=
    two_lt_log_eight.le.trans (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Existence of an integer `k ≥ 2` satisfying `(n : ℝ) ≤ (1 / 2) * k * log k`. -/
theorem exists_couponSupportSize (n : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ (n : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) * Real.log k := by
  refine ⟨max n 8, le_trans (by decide : 2 ≤ 8) (le_max_right n 8), ?_⟩
  have h1 : (n : ℝ) ≤ (max n 8 : ℕ) := by exact_mod_cast le_max_left n 8
  exact h1.trans (le_half_mul_log_self_of_eight_le (le_max_right n 8))

/-- Active basis support size `k(n)`: the least integer `k ≥ 2` satisfying
`(n : ℝ) ≤ (1 / 2) * k * log k`. -/
def couponSupportSize (n : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_couponSupportSize n)

/-- Definitional characterization of `couponSupportSize` via `Nat.find`. -/
theorem couponSupportSize_def (n : ℕ) :
    couponSupportSize n =
      @Nat.find _ (Classical.decPred _) (exists_couponSupportSize n) := by rfl

/-- `couponSupportSize n` is always at least `2`. -/
theorem two_le_couponSupportSize (n : ℕ) : 2 ≤ couponSupportSize n := by
  rw [couponSupportSize_def]
  exact (@Nat.find_spec _ (Classical.decPred _) (exists_couponSupportSize n)).1

/-- `couponSupportSize n` is strictly positive for all `n`. -/
theorem couponSupportSize_pos (n : ℕ) : 0 < couponSupportSize n :=
  lt_of_lt_of_le Nat.zero_lt_two (two_le_couponSupportSize n)

instance neZero_couponSupportSize (n : ℕ) : NeZero (couponSupportSize n) :=
  ⟨(couponSupportSize_pos n).ne'⟩

/-- `couponSupportSize n` satisfies `(n : ℝ) ≤ (1 / 2) * k * log k`. -/
theorem le_half_couponSupportSize_mul_log (n : ℕ) :
    (n : ℝ) ≤ (1 / 2 : ℝ) * (couponSupportSize n : ℝ) * Real.log (couponSupportSize n) := by
  rw [couponSupportSize_def]
  exact (@Nat.find_spec _ (Classical.decPred _) (exists_couponSupportSize n)).2

/-- For every `n ≥ 1`, `3 ≤ couponSupportSize n`. -/
theorem three_le_couponSupportSize {n : ℕ} (hn : 1 ≤ n) : 3 ≤ couponSupportSize n := by
  have hk2 := two_le_couponSupportSize n
  by_contra hlt
  have hkeq : couponSupportSize n = 2 := by omega
  have hspec := le_half_couponSupportSize_mul_log n
  rw [hkeq] at hspec
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [Real.log_two_lt_d9]

/-- Minimality property: for every `n ≥ 1`, `k = couponSupportSize n` satisfies
`(1 / 2) * (k - 1) * log (k - 1) < n`. -/
theorem half_pred_couponSupportSize_mul_log_lt {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * ((couponSupportSize n - 1 : ℕ) : ℝ) *
      Real.log ((couponSupportSize n - 1 : ℕ) : ℝ) < (n : ℝ) := by
  have hk3 := three_le_couponSupportSize hn
  have hlt : couponSupportSize n - 1 < couponSupportSize n := by omega
  have hlt' : couponSupportSize n - 1 <
      @Nat.find _ (Classical.decPred _) (exists_couponSupportSize n) := by
    rwa [← couponSupportSize_def]
  have hmin := @Nat.find_min _ (Classical.decPred _) (exists_couponSupportSize n) _ hlt'
  push Not at hmin
  exact hmin (by omega)

/-- For every `n ≥ 8`, `couponSupportSize n ≤ n`. -/
theorem couponSupportSize_le_self {n : ℕ} (hn : 8 ≤ n) : couponSupportSize n ≤ n := by
  rw [couponSupportSize_def]
  exact @Nat.find_min' _ (Classical.decPred _) (exists_couponSupportSize n) n
    ⟨by omega, le_half_mul_log_self_of_eight_le hn⟩

/-- For every `8 ≤ n` and `n ≤ d`, `couponSupportSize n ≤ d`. -/
theorem couponSupportSize_le_of_eight_le {n d : ℕ} (hn : 8 ≤ n) (hnd : n ≤ d) :
    couponSupportSize n ≤ d :=
  (couponSupportSize_le_self hn).trans hnd

/-- Exact evaluation `couponSupportSize 8 = 8` for the `n = 8` benchmark witness. -/
theorem couponSupportSize_eight : couponSupportSize 8 = 8 := by
  apply le_antisymm (couponSupportSize_le_self (le_rfl))
  by_contra hlt
  push Not at hlt
  have hk7 : couponSupportSize 8 ≤ 7 := by omega
  have hk2 : 2 ≤ couponSupportSize 8 := two_le_couponSupportSize 8
  have hspec := le_half_couponSupportSize_mul_log 8
  have hk_pos : (0 : ℝ) < (couponSupportSize 8 : ℝ) := by exact_mod_cast couponSupportSize_pos 8
  have hlog_le : Real.log (couponSupportSize 8) ≤ Real.log 8 :=
    Real.log_le_log hk_pos (by exact_mod_cast hk7.trans (by decide : 7 ≤ 8))
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have hk_real : (couponSupportSize 8 : ℝ) ≤ 7 := by exact_mod_cast hk7
  have hk1 : 1 ≤ couponSupportSize 8 := by omega
  have hlog_nn : 0 ≤ Real.log (couponSupportSize 8) :=
    Real.log_nonneg (by exact_mod_cast hk1)
  have hprod :
      (1 / 2 : ℝ) * (couponSupportSize 8 : ℝ) * Real.log (couponSupportSize 8) ≤
        (7 / 2 : ℝ) * (3 * Real.log 2) := by
    calc (1 / 2 : ℝ) * (couponSupportSize 8 : ℝ) * Real.log (couponSupportSize 8)
        ≤ (1 / 2 : ℝ) * 7 * Real.log (couponSupportSize 8) := by nlinarith
      _ ≤ (7 / 2 : ℝ) * Real.log 8 := by nlinarith
      _ = (7 / 2 : ℝ) * (3 * Real.log 2) := by rw [hlog8]
  linarith [Real.log_two_lt_d9]

/-- Upper bound `couponSupportSize n * log n ≤ 5 * n` for all `n ≥ 8`. -/
theorem couponSupportSize_mul_log_le {n : ℕ} (hn : 8 ≤ n) :
    (couponSupportSize n : ℝ) * Real.log n ≤ 5 * (n : ℝ) := by
  let k := couponSupportSize n
  have hn1 : 1 ≤ n := by omega
  have hk3 : 3 ≤ k := three_le_couponSupportSize hn1
  have hk1 : 1 ≤ k := by omega
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hlog_k_nn : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hlog_k_le : Real.log k ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos hk_pos
  have hhalf_k_le : (1 / 2 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hn_le_sq : (n : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by
    calc (n : ℝ)
        ≤ (1 / 2 : ℝ) * (k : ℝ) * Real.log k := le_half_couponSupportSize_mul_log n
      _ ≤ ((k : ℝ) - 1) * ((k : ℝ) - 1) :=
          mul_le_mul hhalf_k_le hlog_k_le hlog_k_nn (by linarith)
      _ = ((k : ℝ) - 1) ^ 2 := by ring
  have hlog_n_le : Real.log n ≤ 2 * Real.log ((k : ℝ) - 1) := by
    calc Real.log n
        ≤ Real.log (((k : ℝ) - 1) ^ 2) := Real.log_le_log hn_pos hn_le_sq
      _ = 2 * Real.log ((k : ℝ) - 1) := by rw [Real.log_pow]; norm_num
  have hmin := half_pred_couponSupportSize_mul_log_lt hn1
  change (1 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) < (n : ℝ) at hmin
  rw [hkm1_cast] at hmin
  have h4n : ((k : ℝ) - 1) * Real.log n ≤ 4 * (n : ℝ) := by
    have hmul : (1 / 4 : ℝ) * ((k : ℝ) - 1) * Real.log n ≤
        (1 / 2 : ℝ) * ((k : ℝ) - 1) * Real.log ((k : ℝ) - 1) := by
      have := mul_le_mul_of_nonneg_left hlog_n_le (by linarith : 0 ≤ (1 / 4 : ℝ) * ((k : ℝ) - 1))
      linarith
    linarith
  have hlog_le_n : Real.log n ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  change (k : ℝ) * Real.log n ≤ 5 * (n : ℝ)
  nlinarith

/-! ### 3. Noiseless Uniform Basis Regression Law `couponBasisLaw` -/

/-- The `j`-th standard Euclidean basis vector embedded into `EuclideanSpace ℝ (Fin d)` along
`hkd : k ≤ d`. -/
def couponBasisVec {d k : ℕ} (hkd : k ≤ d) (j : Fin k) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single (Fin.castLE hkd j) (1 : ℝ)

/-- Definitional expansion of `couponBasisVec`. -/
theorem couponBasisVec_def {d k : ℕ} (hkd : k ≤ d) (j : Fin k) :
    couponBasisVec hkd j = EuclideanSpace.single (Fin.castLE hkd j) (1 : ℝ) := by rfl

/-- Coordinate evaluation of `couponBasisVec hkd j`. -/
@[simp, grind =]
theorem couponBasisVec_apply {d k : ℕ} (hkd : k ≤ d) (j : Fin k) (m : Fin d) :
    (couponBasisVec hkd j).ofLp m = if m = Fin.castLE hkd j then 1 else 0 := by
  simp [couponBasisVec, PiLp.single_apply]

/-- Unit Euclidean norm of `couponBasisVec hkd j`. -/
@[simp, grind =]
theorem norm_couponBasisVec {d k : ℕ} (hkd : k ≤ d) (j : Fin k) :
    ‖couponBasisVec hkd j‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 (Fin.castLE hkd j)

/-- Inner product `⟪couponBasisVec hkd j, v⟫_ℝ` extracts coordinate `Fin.castLE hkd j`. -/
@[simp, grind =]
theorem inner_couponBasisVec_left {d k : ℕ} (hkd : k ≤ d) (j : Fin k)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪couponBasisVec hkd j, v⟫_ℝ = v.ofLp (Fin.castLE hkd j) := by
  simp [couponBasisVec, EuclideanSpace.inner_single_left]

/-- Inner product `⟪v, couponBasisVec hkd j⟫_ℝ` extracts coordinate `Fin.castLE hkd j`. -/
@[simp, grind =]
theorem inner_couponBasisVec_right {d k : ℕ} (hkd : k ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin k) :
    ⟪v, couponBasisVec hkd j⟫_ℝ = v.ofLp (Fin.castLE hkd j) := by
  simp [couponBasisVec, EuclideanSpace.inner_single_right]

/-- Orthonormality of `couponBasisVec hkd`. -/
theorem inner_couponBasisVec {d k : ℕ} (hkd : k ≤ d) (j₁ j₂ : Fin k) :
    ⟪couponBasisVec hkd j₁, couponBasisVec hkd j₂⟫_ℝ = if j₁ = j₂ then 1 else 0 := by
  rw [inner_couponBasisVec_left, couponBasisVec_apply]
  simp [Fin.castLE_inj]

/-- Scaling `couponBasisVec hkd j` by `b ≥ 0` lies in `ballConstraint d b`. -/
theorem smul_couponBasisVec_mem_ballConstraint {d k : ℕ} (hkd : k ≤ d) {b : ℝ} (hb : 0 ≤ b)
    (j : Fin k) : b • couponBasisVec hkd j ∈ ballConstraint d b := by
  rw [mem_ballConstraint_iff, norm_smul, Real.norm_of_nonneg hb, norm_couponBasisVec, mul_one]

/-- Support atom `(r • couponBasisVec hkd j, 0)` of the noiseless uniform basis distribution. -/
def couponBasisAtom {d k : ℕ} (hkd : k ≤ d) (r : ℝ) (j : Fin k) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  (r • couponBasisVec hkd j, 0)

/-- Definitional expansion of `couponBasisAtom`. -/
theorem couponBasisAtom_def {d k : ℕ} (hkd : k ≤ d) (r : ℝ) (j : Fin k) :
    couponBasisAtom hkd r j = (r • couponBasisVec hkd j, 0) := by rfl

/-- First coordinate of `couponBasisAtom`. -/
@[simp, grind =]
theorem couponBasisAtom_fst {d k : ℕ} (hkd : k ≤ d) (r : ℝ) (j : Fin k) :
    (couponBasisAtom hkd r j).1 = r • couponBasisVec hkd j := by rfl

/-- Second coordinate of `couponBasisAtom`. -/
@[simp, grind =]
theorem couponBasisAtom_snd {d k : ℕ} (hkd : k ≤ d) (r : ℝ) (j : Fin k) :
    (couponBasisAtom hkd r j).2 = 0 := by rfl

/-- Uniform distribution `P_r` on the `k` noiseless scaled basis pairs
`{(r • e_j, 0) | j : Fin k}` in `EuclideanSpace ℝ (Fin d) × ℝ`. -/
def couponBasisLaw {d k : ℕ} (hkd : k ≤ d) (r : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (k : ℝ≥0∞)⁻¹ • ∑ j : Fin k, Measure.dirac (couponBasisAtom hkd r j)

/-- Definitional expansion of `couponBasisLaw`. -/
theorem couponBasisLaw_def {d k : ℕ} (hkd : k ≤ d) (r : ℝ) :
    couponBasisLaw hkd r =
      (k : ℝ≥0∞)⁻¹ • ∑ j : Fin k, Measure.dirac (couponBasisAtom hkd r j) := by rfl

/-- Whenever `k > 0` (`[NeZero k]`), `couponBasisLaw hkd r` is a probability measure. -/
instance isProbabilityMeasure_couponBasisLaw {d k : ℕ} [NeZero k] (hkd : k ≤ d) (r : ℝ) :
    IsProbabilityMeasure (couponBasisLaw hkd r) where
  measure_univ := by
    have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    simp [couponBasisLaw, ENNReal.inv_mul_cancel hk0 hktop]

/-- Exact Bochner integral formula under `couponBasisLaw hkd r`. -/
theorem integral_couponBasisLaw {d k : ℕ} (hkd : k ≤ d) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    (∫ z, f z ∂couponBasisLaw hkd r) = (k : ℝ)⁻¹ * ∑ j : Fin k, f (couponBasisAtom hkd r j) := by
  rw [couponBasisLaw_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure (fun j _ ↦ integrable_dirac (by simp))]
  exact Finset.sum_congr rfl fun j _ ↦ integral_dirac f (couponBasisAtom hkd r j)

/-- Any property holding at all `k` atoms `couponBasisAtom hkd r j` holds `couponBasisLaw`-almost
everywhere. -/
theorem ae_couponBasisLaw_of_forall {d k : ℕ} (hkd : k ≤ d) (r : ℝ)
    {p : EuclideanSpace ℝ (Fin d) × ℝ → Prop}
    (hp : ∀ j : Fin k, p (couponBasisAtom hkd r j)) :
    ∀ᵐ z ∂couponBasisLaw hkd r, p z := by
  rw [ae_iff, couponBasisLaw_def, smul_apply, sum_apply]
  have hsum : (∑ j : Fin k, Measure.dirac (couponBasisAtom hkd r j) {z | ¬ p z}) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : couponBasisAtom hkd r j ∉ {z | ¬ p z} := by simp [hp j]
    rw [Measure.dirac_apply, Set.indicator_of_notMem hnot]
  rw [hsum, smul_zero]

/-- Under `couponBasisLaw hkd r`, the response `z.2` vanishes almost surely. -/
theorem ae_snd_eq_zero_couponBasisLaw {d k : ℕ} (hkd : k ≤ d) (r : ℝ) :
    ∀ᵐ z ∂couponBasisLaw hkd r, z.2 = 0 :=
  ae_couponBasisLaw_of_forall hkd r fun _ ↦ rfl

/-- `couponBasisLaw hkd r` satisfies `IsCovariateBounded _ r` whenever `0 ≤ r`. -/
theorem isCovariateBounded_couponBasisLaw {d k : ℕ} (hkd : k ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    IsCovariateBounded (couponBasisLaw hkd r) r := by
  refine ⟨hr, ae_couponBasisLaw_of_forall hkd r fun j ↦ ?_⟩
  rw [couponBasisAtom_fst, norm_smul, Real.norm_of_nonneg hr, norm_couponBasisVec, mul_one]

/-- `couponBasisLaw hkd r` satisfies `IsResponseBounded _ 0`. -/
theorem isResponseBounded_zero_couponBasisLaw {d k : ℕ} (hkd : k ≤ d) (r : ℝ) :
    IsResponseBounded (couponBasisLaw hkd r) 0 :=
  ⟨le_rfl, ae_couponBasisLaw_of_forall hkd r fun _ ↦ by simp⟩

/-- `couponBasisLaw hkd r` satisfies `IsBoundedRegressionLaw _ r 0` whenever `0 ≤ r`. -/
theorem isBoundedRegressionLaw_couponBasisLaw {d k : ℕ} (hkd : k ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    IsBoundedRegressionLaw (couponBasisLaw hkd r) r 0 :=
  ⟨isCovariateBounded_couponBasisLaw hkd hr, isResponseBounded_zero_couponBasisLaw hkd r⟩

/-- `couponBasisLaw hkd r` has square-integrable response for `[NeZero k]`. -/
theorem hasSquareIntegrableResponse_couponBasisLaw {d k : ℕ} [NeZero k] (hkd : k ≤ d) (r : ℝ) :
    HasSquareIntegrableResponse (couponBasisLaw hkd r) :=
  (isResponseBounded_zero_couponBasisLaw hkd r).hasSquareIntegrableResponse

/-- Closed-form population risk of any `ω` under `couponBasisLaw hkd r`. -/
theorem risk_couponBasisLaw {d k : ℕ} (hkd : k ≤ d) (r : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    risk (couponBasisLaw hkd r) ω =
      (k : ℝ)⁻¹ * ∑ j : Fin k, (r * ω.ofLp (Fin.castLE hkd j)) ^ 2 := by
  rw [risk_def, integral_couponBasisLaw]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [couponBasisAtom_fst, couponBasisAtom_snd, real_inner_smul_right, inner_couponBasisVec_right]
  ring

/-- Continuity of `risk (couponBasisLaw hkd r)`. -/
theorem continuous_risk_couponBasisLaw {d k : ℕ} (hkd : k ≤ d) (r : ℝ) :
    Continuous (risk (couponBasisLaw hkd r)) := by
  have hfun : risk (couponBasisLaw hkd r) =
      fun ω : EuclideanSpace ℝ (Fin d) ↦
        (k : ℝ)⁻¹ * ∑ j : Fin k, (r * (EuclideanSpace.proj (Fin.castLE hkd j) ω)) ^ 2 := by
    ext ω
    rw [risk_couponBasisLaw]
    rfl
  rw [hfun]
  fun_prop

/-- At `ω = 0`, `risk (couponBasisLaw hkd r) 0 = 0`. -/
theorem risk_couponBasisLaw_zero {d k : ℕ} (hkd : k ≤ d) (r : ℝ) :
    risk (couponBasisLaw hkd r) 0 = 0 := by
  rw [risk_couponBasisLaw]
  simp

/-- `0` is an unconstrained optimal predictor for `couponBasisLaw hkd r`. -/
theorem isUnconstrainedOptimalPredictor_zero_couponBasisLaw {d k : ℕ} (hkd : k ≤ d) (r : ℝ) :
    IsUnconstrainedOptimalPredictor (couponBasisLaw hkd r) 0 := by
  intro ω
  rw [risk_couponBasisLaw_zero]
  exact risk_nonneg _ ω

/-- `0` is a constrained optimal predictor on `ballConstraint d b` for `couponBasisLaw hkd r`
whenever `0 ≤ b`. -/
theorem isOptimalPredictor_zero_couponBasisLaw {d k : ℕ} (hkd : k ≤ d) (r : ℝ) {b : ℝ}
    (hb : 0 ≤ b) : IsOptimalPredictor (couponBasisLaw hkd r) b 0 :=
  (isUnconstrainedOptimalPredictor_zero_couponBasisLaw hkd r).isOptimalPredictor
    (zero_mem_ballConstraint hb)

/-- Constrained minimum risk under `couponBasisLaw hkd r` vanishes whenever `0 ≤ b`. -/
@[simp, grind =]
theorem constrainedMinRisk_couponBasisLaw {d k : ℕ} (hkd : k ≤ d) (r : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    constrainedMinRisk (couponBasisLaw hkd r) b = 0 := by
  rw [← (isOptimalPredictor_zero_couponBasisLaw hkd r hb).risk_eq_constrainedMinRisk,
    risk_couponBasisLaw_zero]

/-- Any constrained optimal predictor `ωStar` for `couponBasisLaw hkd r` (`0 ≤ b`) has zero risk
and satisfies `noiseFunc ωStar = 0` almost surely. -/
theorem IsOptimalPredictor.ae_noiseFunc_eq_zero_couponBasisLaw {d k : ℕ} [NeZero k] (hkd : k ≤ d)
    {r b : ℝ} {ωStar : EuclideanSpace ℝ (Fin d)} (hb : 0 ≤ b)
    (hOpt : IsOptimalPredictor (couponBasisLaw hkd r) b ωStar) :
    ∀ᵐ z ∂couponBasisLaw hkd r, noiseFunc ωStar z = 0 := by
  have hrisk0 : risk (couponBasisLaw hkd r) ωStar = 0 := by
    rw [hOpt.risk_eq_constrainedMinRisk, constrainedMinRisk_couponBasisLaw hkd r hb]
  rw [risk_couponBasisLaw] at hrisk0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have hsum0 : (∑ j : Fin k, (r * ωStar.ofLp (Fin.castLE hkd j)) ^ 2) = 0 := by
    rcases mul_eq_zero.mp hrisk0 with hinv | hsum
    · exact absurd hinv (inv_ne_zero hk_pos.ne')
    · exact hsum
  have hall0 : ∀ j : Fin k, r * ωStar.ofLp (Fin.castLE hkd j) = 0 := by
    intro j
    have hsq0 : (r * ωStar.ofLp (Fin.castLE hkd j)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hsq0
  refine ae_couponBasisLaw_of_forall hkd r fun j ↦ ?_
  rw [noiseFunc_apply, couponBasisAtom_fst, couponBasisAtom_snd, real_inner_smul_right,
    inner_couponBasisVec_right, hall0 j, sub_zero]

/-- At `ωStar = 0`, `noiseFunc 0` vanishes almost surely under `couponBasisLaw hkd r`. -/
theorem ae_noiseFunc_zero_couponBasisLaw {d k : ℕ} (hkd : k ≤ d) (r : ℝ) :
    ∀ᵐ z ∂couponBasisLaw hkd r, noiseFunc 0 z = 0 :=
  ae_couponBasisLaw_of_forall hkd r fun _ ↦ by simp

/-- Population risk of `b • couponBasisVec hkd j₀` under `couponBasisLaw hkd r` equals
`r ^ 2 * b ^ 2 / k`. -/
@[simp, grind =]
theorem risk_couponBasisLaw_smul_basis {d k : ℕ} (hkd : k ≤ d) (r b : ℝ) (j₀ : Fin k) :
    risk (couponBasisLaw hkd r) (b • couponBasisVec hkd j₀) = r ^ 2 * b ^ 2 / (k : ℝ) := by
  rw [risk_couponBasisLaw]
  have hsum :
      (∑ j : Fin k, (r * (b • couponBasisVec hkd j₀).ofLp (Fin.castLE hkd j)) ^ 2) =
        r ^ 2 * b ^ 2 := by
    have hterm : ∀ j : Fin k,
        (r * (b • couponBasisVec hkd j₀).ofLp (Fin.castLE hkd j)) ^ 2 =
          if j = j₀ then r ^ 2 * b ^ 2 else 0 := by
      intro j
      rw [PiLp.smul_apply, smul_eq_mul, couponBasisVec_apply]
      simp only [Fin.castLE_inj]
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  rw [hsum, inv_mul_eq_div]

/-! ### 4. Measurable Constrained ERM Selector `couponERMEstimator` -/

/-- Sample event `{s | ∀ i, (s i).2 = 0}` where all observed responses vanish. -/
def zeroResponseSampleSet (d n : ℕ) : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  {s | ∀ i : Fin n, (s i).2 = 0}

/-- Definitional expansion of `zeroResponseSampleSet`. -/
theorem zeroResponseSampleSet_def (d n : ℕ) :
    zeroResponseSampleSet d n = {s | ∀ i : Fin n, (s i).2 = 0} := by rfl

/-- Membership in `zeroResponseSampleSet d n`. -/
@[simp, grind =]
theorem mem_zeroResponseSampleSet_iff {d n : ℕ} {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ} :
    s ∈ zeroResponseSampleSet d n ↔ ∀ i : Fin n, (s i).2 = 0 := by rfl

/-- Borel measurability of `zeroResponseSampleSet d n`. -/
theorem measurableSet_zeroResponseSampleSet (d n : ℕ) :
    MeasurableSet (zeroResponseSampleSet d n) := by
  have heq : zeroResponseSampleSet d n =
      ⋂ i : Fin n, (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ (s i).2) ⁻¹' {0} := by
    ext s; simp [zeroResponseSampleSet]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_singleton.measurableSet).preimage
      (continuous_snd.comp (continuous_apply i)).measurable

private def orthogSampleSet {d k : ℕ} (n : ℕ) (hkd : k ≤ d) (j : Fin k) :
    Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  {s | ∀ i : Fin n, ⟪couponBasisVec hkd j, (s i).1⟫_ℝ = 0}

private theorem measurableSet_orthogSampleSet {d k : ℕ} (n : ℕ) (hkd : k ≤ d) (j : Fin k) :
    MeasurableSet (orthogSampleSet n hkd j) := by
  have heq : orthogSampleSet n hkd j =
      ⋂ i : Fin n,
        (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          ⟪couponBasisVec hkd j, (s i).1⟫_ℝ) ⁻¹' {0} := by
    ext s; simp [orthogSampleSet]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ (isClosed_singleton.measurableSet).preimage ?_
  exact (continuous_const.inner (continuous_fst.comp (continuous_apply i))).measurable

/-- Sample event on which all observed responses vanish and at least one of the first `k` standard
basis vectors is orthogonal to every observed covariate. -/
def missingBasisSampleSet {d n k : ℕ} (hkd : k ≤ d) :
    Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  {s | (∀ i : Fin n, (s i).2 = 0) ∧
    ∃ j : Fin k, ∀ i : Fin n, ⟪couponBasisVec hkd j, (s i).1⟫_ℝ = 0}

/-- Definitional expansion of `missingBasisSampleSet`. -/
theorem missingBasisSampleSet_def {d n k : ℕ} (hkd : k ≤ d) :
    missingBasisSampleSet (n := n) hkd =
      {s | (∀ i : Fin n, (s i).2 = 0) ∧
        ∃ j : Fin k, ∀ i : Fin n, ⟪couponBasisVec hkd j, (s i).1⟫_ℝ = 0} := by rfl

/-- Membership in `missingBasisSampleSet hkd`. -/
@[simp, grind =]
theorem mem_missingBasisSampleSet_iff {d n k : ℕ} {hkd : k ≤ d}
    {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ} :
    s ∈ missingBasisSampleSet hkd ↔
      (∀ i : Fin n, (s i).2 = 0) ∧
        ∃ j : Fin k, ∀ i : Fin n, ⟪couponBasisVec hkd j, (s i).1⟫_ℝ = 0 := by rfl

/-- Borel measurability of `missingBasisSampleSet hkd`. -/
theorem measurableSet_missingBasisSampleSet {d n k : ℕ} (hkd : k ≤ d) :
    MeasurableSet (missingBasisSampleSet (n := n) hkd) := by
  have heq : missingBasisSampleSet (n := n) hkd =
      zeroResponseSampleSet d n ∩ ⋃ j : Fin k, orthogSampleSet n hkd j := by
    ext s; simp [missingBasisSampleSet, zeroResponseSampleSet, orthogSampleSet]
  rw [heq]
  exact (measurableSet_zeroResponseSampleSet d n).inter
    (MeasurableSet.iUnion fun j ↦ measurableSet_orthogSampleSet n hkd j)

private def firstMissingEvent {d k : ℕ} (n : ℕ) (hkd : k ≤ d) (j : Fin k) :
    Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  zeroResponseSampleSet d n ∩ orthogSampleSet n hkd j ∩
    ⋂ (m : Fin k) (_ : m < j), (orthogSampleSet n hkd m)ᶜ

private theorem measurableSet_firstMissingEvent {d k : ℕ} (n : ℕ) (hkd : k ≤ d) (j : Fin k) :
    MeasurableSet (firstMissingEvent n hkd j) :=
  ((measurableSet_zeroResponseSampleSet d n).inter (measurableSet_orthogSampleSet n hkd j)).inter
    (MeasurableSet.biInter (Set.to_countable _) fun m _ ↦
      (measurableSet_orthogSampleSet n hkd m).compl)

private def firstMissingIndex {d n k : ℕ} (hkd : k ≤ d)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (h : ∃ j : Fin k, ∀ i : Fin n, ⟪couponBasisVec hkd j, (s i).1⟫_ℝ = 0) : Fin k := by
  classical exact Fin.find (fun j : Fin k ↦ ∀ i : Fin n, ⟪couponBasisVec hkd j, (s i).1⟫_ℝ = 0) h

private def couponERMCore {d k : ℕ} (n : ℕ) (hkd : k ≤ d) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hs : s ∈ missingBasisSampleSet hkd then
    b • couponBasisVec hkd (firstMissingIndex hkd s hs.2)
  else
    0

private theorem couponERMCore_eq_sum_indicator {d k : ℕ} (n : ℕ) (hkd : k ≤ d) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    couponERMCore n hkd b s =
      ∑ j : Fin k,
        (firstMissingEvent n hkd j).indicator (fun _ ↦ b • couponBasisVec hkd j) s := by
  classical
  by_cases hs : s ∈ missingBasisSampleSet hkd
  · have hcore : couponERMCore n hkd b s =
        b • couponBasisVec hkd (firstMissingIndex hkd s hs.2) := by
      unfold couponERMCore; simp [hs]
    rw [hcore]
    let jStar := firstMissingIndex hkd s hs.2
    have hspec : s ∈ orthogSampleSet n hkd jStar :=
      Fin.find_spec (p := fun j : Fin k ↦ ∀ i : Fin n, ⟪couponBasisVec hkd j, (s i).1⟫_ℝ = 0) hs.2
    have hmin : ∀ m : Fin k, m < jStar → s ∉ orthogSampleSet n hkd m := fun m hm ↦
      Fin.find_min (p := fun j : Fin k ↦ ∀ i : Fin n, ⟪couponBasisVec hkd j, (s i).1⟫_ℝ = 0)
        hs.2 hm
    have hmemStar : s ∈ firstMissingEvent n hkd jStar := by
      refine ⟨⟨hs.1, hspec⟩, Set.mem_iInter₂.mpr fun m hm ↦ hmin m hm⟩
    symm
    rw [Finset.sum_eq_single jStar]
    · exact Set.indicator_of_mem hmemStar _
    · intro j _ hjne
      refine Set.indicator_of_notMem (fun hjmem ↦ ?_) _
      rcases lt_trichotomy j jStar with hjlt | hjeq | hjgt
      · exact hmin j hjlt hjmem.1.2
      · exact hjne hjeq
      · have hnot : s ∉ orthogSampleSet n hkd jStar := Set.mem_iInter₂.mp hjmem.2 jStar hjgt
        exact hnot hspec
    · intro hnotMem
      exact absurd (Finset.mem_univ jStar) hnotMem
  · have hcore : couponERMCore n hkd b s = 0 := by unfold couponERMCore; simp [hs]
    rw [hcore]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun hjmem ↦ hs ?_) _
    exact ⟨hjmem.1.1, j, hjmem.1.2⟩

private theorem measurable_couponERMCore {d k : ℕ} (n : ℕ) (hkd : k ≤ d) (b : ℝ) :
    Measurable (couponERMCore n hkd b) := by
  have heq : couponERMCore n hkd b =
      fun s ↦ ∑ j : Fin k,
        (firstMissingEvent n hkd j).indicator (fun _ ↦ b • couponBasisVec hkd j) s :=
    funext fun s ↦ couponERMCore_eq_sum_indicator n hkd b s
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.indicator (measurableSet_firstMissingEvent n hkd j)

/-- Explicit constrained least squares estimator for the coupon-collector lower bound:
on `missingBasisSampleSet hkd`, returns `b • e_{j^*}` where `j^*` is the first unobserved basis
direction; on the remaining zero-response samples, returns `0`; and off `zeroResponseSampleSet`
(which has measure zero under `couponBasisLaw`), selects a constrained ERM in `ballConstraint d b`
when `0 ≤ b` (and `0` otherwise). -/
def couponERMEstimator {d n k : ℕ} (hkd : k ≤ d) (b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if s ∈ zeroResponseSampleSet d n then
    couponERMCore n hkd b s
  else if hb : 0 ≤ b then
    (exists_isConstrainedERM (sampleCovariates s) (sampleResponses s) hb).choose
  else
    0

/-- On `missingBasisSampleSet hkd`, `couponERMEstimator hkd b s` equals `b • couponBasisVec hkd j`
for an active basis direction `j : Fin k` orthogonal to all sample covariates. -/
theorem exists_basis_eq_couponERMEstimator_of_mem_missingBasisSampleSet {d n k : ℕ}
    (hkd : k ≤ d) (b : ℝ) {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ}
    (hs : s ∈ missingBasisSampleSet hkd) :
    ∃ j : Fin k, (∀ i : Fin n, ⟪couponBasisVec hkd j, (s i).1⟫_ℝ = 0) ∧
      couponERMEstimator hkd b s = b • couponBasisVec hkd j := by
  have hs0 : s ∈ zeroResponseSampleSet d n := hs.1
  let jStar := firstMissingIndex hkd s hs.2
  have horth : ∀ i : Fin n, ⟪couponBasisVec hkd jStar, (s i).1⟫_ℝ = 0 :=
    Fin.find_spec (p := fun j : Fin k ↦ ∀ i : Fin n, ⟪couponBasisVec hkd j, (s i).1⟫_ℝ = 0) hs.2
  refine ⟨jStar, horth, ?_⟩
  unfold couponERMEstimator couponERMCore
  simp [hs0, hs, jStar]

/-- On zero-response samples outside `missingBasisSampleSet hkd`, `couponERMEstimator hkd b s`
vanishes. -/
theorem couponERMEstimator_eq_zero_of_notMem_missingBasisSampleSet {d n k : ℕ}
    (hkd : k ≤ d) (b : ℝ) {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ}
    (hs0 : s ∈ zeroResponseSampleSet d n) (hnot : s ∉ missingBasisSampleSet hkd) :
    couponERMEstimator hkd b s = 0 := by
  unfold couponERMEstimator couponERMCore
  simp [hs0, hnot]

/-- On `missingBasisSampleSet hkd`, `risk (couponBasisLaw hkd r) (couponERMEstimator hkd b s)`
equals `r ^ 2 * b ^ 2 / k`. -/
theorem risk_couponERMEstimator_of_mem_missingBasisSampleSet {d n k : ℕ} (hkd : k ≤ d)
    (r b : ℝ) {s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ} (hs : s ∈ missingBasisSampleSet hkd) :
    risk (couponBasisLaw hkd r) (couponERMEstimator hkd b s) = r ^ 2 * b ^ 2 / (k : ℝ) := by
  obtain ⟨j, -, hval⟩ := exists_basis_eq_couponERMEstimator_of_mem_missingBasisSampleSet hkd b hs
  rw [hval, risk_couponBasisLaw_smul_basis]

/-- For every `0 ≤ b` and every sample `s`, `couponERMEstimator hkd b s` is a constrained least
squares estimator (`IsConstrainedERM`) over `ballConstraint d b`. -/
theorem isConstrainedERM_couponERMEstimator {d n k : ℕ} (hkd : k ≤ d) {b : ℝ} (hb : 0 ≤ b)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (couponERMEstimator hkd b s) := by
  classical
  unfold couponERMEstimator
  by_cases hs0 : s ∈ zeroResponseSampleSet d n
  · simp only [hs0, ↓reduceIte]
    unfold couponERMCore
    by_cases hmiss : s ∈ missingBasisSampleSet hkd
    · simp only [hmiss, ↓reduceDIte]
      let jStar := firstMissingIndex hkd s hmiss.2
      have horth : ∀ i : Fin n, ⟪couponBasisVec hkd jStar, (s i).1⟫_ℝ = 0 :=
        Fin.find_spec (p := fun j : Fin k ↦ ∀ i : Fin n, ⟪couponBasisVec hkd j, (s i).1⟫_ℝ = 0)
          hmiss.2
      refine ⟨smul_couponBasisVec_mem_ballConstraint hkd hb jStar, fun ω _ ↦ ?_⟩
      have hloss0 :
          empiricalSumSqLoss (sampleCovariates s) (sampleResponses s)
            (b • couponBasisVec hkd jStar) = 0 := by
        rw [empiricalSumSqLoss_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [sampleResponses_apply, sampleCovariates_apply, hs0 i, real_inner_smul_left, horth i]
        ring
      rw [hloss0]
      exact empiricalSumSqLoss_nonneg _ _ ω
    · simp only [hmiss, ↓reduceDIte]
      refine ⟨zero_mem_ballConstraint hb, fun ω _ ↦ ?_⟩
      have hloss0 : empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) 0 = 0 := by
        rw [empiricalSumSqLoss_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [sampleResponses_apply, hs0 i, inner_zero_left]
        ring
      rw [hloss0]
      exact empiricalSumSqLoss_nonneg _ _ ω
  · simp only [hs0, hb, ↓reduceIte, ↓reduceDIte]
    exact (exists_isConstrainedERM (sampleCovariates s) (sampleResponses s) hb).choose_spec

/-! ### 5. Product-Measure Coupon Probability and Excess-Risk Lower Bound -/

private def uniformFinMeasure (k : ℕ) : Measure (Fin k) :=
  (k : ℝ≥0∞)⁻¹ • ∑ j : Fin k, Measure.dirac j

private instance isProbabilityMeasure_uniformFinMeasure (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (uniformFinMeasure k) where
  measure_univ := by
    have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    simp [uniformFinMeasure, ENNReal.inv_mul_cancel hk0 hktop]

private theorem measurePreserving_couponBasisAtom {d k : ℕ} (hkd : k ≤ d) (r : ℝ) :
    MeasurePreserving (couponBasisAtom hkd r) (uniformFinMeasure k) (couponBasisLaw hkd r) where
  measurable := Measurable.of_discrete
  map_eq := by
    ext s hs
    rw [Measure.map_apply Measurable.of_discrete hs, uniformFinMeasure, couponBasisLaw_def,
      smul_apply, smul_apply, sum_apply, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Measure.dirac_apply' _ hs]
    rfl

private theorem uniformFinMeasure_singleton {k : ℕ} (j : Fin k) :
    uniformFinMeasure k {j} = (k : ℝ≥0∞)⁻¹ := by
  simp [uniformFinMeasure]

private theorem pi_uniformFinMeasure_singleton {n k : ℕ} [NeZero k] (idx : Fin n → Fin k) :
    (Measure.pi fun _ : Fin n ↦ uniformFinMeasure k) {idx} = ((k : ℝ≥0∞)⁻¹) ^ n := by
  have hset : ({idx} : Set (Fin n → Fin k)) =
      Set.univ.pi fun i : Fin n ↦ ({idx i} : Set (Fin k)) := by
    ext x
    simp [funext_iff]
  rw [hset, Measure.pi_pi]
  simp [uniformFinMeasure_singleton]

private theorem ae_mem_zeroResponseSampleSet_pi {d n k : ℕ} [NeZero k] (hkd : k ≤ d) (r : ℝ) :
    ∀ᵐ s ∂(Measure.pi fun _ : Fin n ↦ couponBasisLaw hkd r), s ∈ zeroResponseSampleSet d n := by
  rw [eventually_congr (Eventually.of_forall fun s ↦ mem_zeroResponseSampleSet_iff), ae_all_iff]
  intro i
  have hnull : couponBasisLaw hkd r {z : EuclideanSpace ℝ (Fin d) × ℝ | z.2 ≠ 0} = 0 := by
    simpa [ae_iff] using ae_snd_eq_zero_couponBasisLaw hkd r
  rw [ae_iff]
  exact Measure.pi_eval_preimage_null (fun _ : Fin n ↦ couponBasisLaw hkd r) hnull

private theorem risk_couponERMCore_le {d n k : ℕ} [NeZero k] (hkd : k ≤ d) (r b : ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    ‖risk (couponBasisLaw hkd r) (couponERMCore n hkd b s)‖ ≤ r ^ 2 * b ^ 2 := by
  rw [Real.norm_of_nonneg (risk_nonneg _ _)]
  classical
  unfold couponERMCore
  split_ifs with hs
  · rw [risk_couponBasisLaw_smul_basis]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
    exact div_le_self (by positivity) hk1
  · rw [risk_couponBasisLaw_zero]
    positivity

private theorem integrable_risk_couponERMCore {d n k : ℕ} [NeZero k] (hkd : k ≤ d) (r b : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {φ : Ω → Fin n → EuclideanSpace ℝ (Fin d) × ℝ} (hφ : AEMeasurable φ μ) :
    Integrable (fun ω₀ ↦ risk (couponBasisLaw hkd r) (couponERMCore n hkd b (φ ω₀))) μ := by
  have hmeas :
      Measurable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        risk (couponBasisLaw hkd r) (couponERMCore n hkd b s)) :=
    (continuous_risk_couponBasisLaw hkd r).measurable.comp (measurable_couponERMCore n hkd b)
  exact Integrable.of_bound (hmeas.aestronglyMeasurable.comp_aemeasurable hφ) (r ^ 2 * b ^ 2)
    (Eventually.of_forall fun ω₀ ↦ risk_couponERMCore_le hkd r b (φ ω₀))

/-- Integrability of `s ↦ risk (couponBasisLaw hkd r) (couponERMEstimator hkd b s)` under the
i.i.d. product measure `Measure.pi (fun _ : Fin n ↦ couponBasisLaw hkd r)`. -/
theorem integrable_risk_couponERMEstimator_pi {d n k : ℕ} [NeZero k] (hkd : k ≤ d) (r b : ℝ) :
    Integrable (fun s ↦ risk (couponBasisLaw hkd r) (couponERMEstimator hkd b s))
      (Measure.pi fun _ : Fin n ↦ couponBasisLaw hkd r) := by
  refine (integrable_risk_couponERMCore hkd r b _ aemeasurable_id).congr ?_
  filter_upwards [ae_mem_zeroResponseSampleSet_pi hkd r] with s hs
  unfold couponERMEstimator
  simp [hs]

/-- Under `Measure.pi (fun _ : Fin n ↦ couponBasisLaw hkd r)`, `missingBasisSampleSet hkd` has
probability at least `1 / 2` whenever `2 ≤ k` and `(n : ℝ) ≤ (1 / 2) * k * log k`. -/
theorem half_le_prob_missingBasisSampleSet {d n k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (hn : (n : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) * Real.log k) (r : ℝ) :
    (1 / 2 : ℝ) ≤
      (Measure.pi fun _ : Fin n ↦ couponBasisLaw hkd r).real (missingBasisSampleSet hkd) := by
  have hk_ne : NeZero k := ⟨by omega⟩
  let Φ : (Fin n → Fin k) → (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    fun idx i ↦ couponBasisAtom hkd r (idx i)
  have hmp : MeasurePreserving Φ
      (Measure.pi fun _ : Fin n ↦ uniformFinMeasure k)
      (Measure.pi fun _ : Fin n ↦ couponBasisLaw hkd r) :=
    measurePreserving_pi (fun _ : Fin n ↦ uniformFinMeasure k)
      (fun _ : Fin n ↦ couponBasisLaw hkd r) (fun _ ↦ measurePreserving_couponBasisAtom hkd r)
  have hsub :
      (missingCouponFinset n k : Set (Fin n → Fin k)) ⊆ Φ ⁻¹' missingBasisSampleSet hkd := by
    intro idx hidx
    rw [Finset.mem_coe, mem_missingCouponFinset_iff] at hidx
    obtain ⟨j, hj⟩ := hidx
    refine ⟨fun _ ↦ rfl, j, fun i ↦ ?_⟩
    change ⟪couponBasisVec hkd j, r • couponBasisVec hkd (idx i)⟫_ℝ = 0
    rw [real_inner_smul_right, inner_couponBasisVec hkd j (idx i)]
    have hne : j ≠ idx i := (hj i).symm
    simp [hne]
  have hpre :
      (Measure.pi fun _ : Fin n ↦ uniformFinMeasure k).real (Φ ⁻¹' missingBasisSampleSet hkd) =
        (Measure.pi fun _ : Fin n ↦ couponBasisLaw hkd r).real (missingBasisSampleSet hkd) :=
    hmp.measureReal_preimage (measurableSet_missingBasisSampleSet hkd).nullMeasurableSet
  rw [← hpre]
  refine le_trans ?_ (measureReal_mono hsub)
  have hfincard :
      (Measure.pi fun _ : Fin n ↦ uniformFinMeasure k).real
          (missingCouponFinset n k : Set (Fin n → Fin k)) =
        ((missingCouponFinset n k).card : ℝ) / (k : ℝ) ^ n := by
    have hint :
        (∫ _ in (missingCouponFinset n k : Set (Fin n → Fin k)), (1 : ℝ)
            ∂(Measure.pi fun _ : Fin n ↦ uniformFinMeasure k)) =
          ∑ idx ∈ missingCouponFinset n k,
            (Measure.pi fun _ : Fin n ↦ uniformFinMeasure k).real {idx} • (1 : ℝ) :=
      setIntegral_finset (missingCouponFinset n k) integrableOn_const
    rw [setIntegral_const, smul_eq_mul, mul_one] at hint
    rw [hint]
    have hsingle : ∀ idx : Fin n → Fin k,
        (Measure.pi fun _ : Fin n ↦ uniformFinMeasure k).real {idx} • (1 : ℝ) =
          ((k : ℝ) ^ n)⁻¹ := by
      intro idx
      rw [smul_eq_mul, mul_one, measureReal_def, pi_uniformFinMeasure_singleton, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow]
    simp_rw [hsingle, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hfincard]
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < k)) n
  rw [div_le_div_iff₀ (by positivity) hk_pos]
  have hcard := pow_le_two_mul_card_missingCouponFinset hk hn
  have hcard_real : (k : ℝ) ^ n ≤ 2 * ((missingCouponFinset n k).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- Expected population risk of `couponERMEstimator hkd b` under `couponBasisLaw hkd r` is at least
`r ^ 2 * b ^ 2 / (2 * k)` whenever `2 ≤ k` and `(n : ℝ) ≤ (1 / 2) * k * log k`. -/
theorem half_div_k_le_integral_risk_couponERMEstimator {d n k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d)
    (hn : (n : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) * Real.log k) (r b : ℝ) :
    r ^ 2 * b ^ 2 / (2 * (k : ℝ)) ≤
      ∫ s, risk (couponBasisLaw hkd r) (couponERMEstimator hkd b s)
        ∂(Measure.pi fun _ : Fin n ↦ couponBasisLaw hkd r) := by
  have hk_ne : NeZero k := ⟨by omega⟩
  let μ_pi := Measure.pi fun _ : Fin n ↦ couponBasisLaw hkd r
  have hae :
      (fun s ↦ risk (couponBasisLaw hkd r) (couponERMCore n hkd b s)) =ᵐ[μ_pi]
        fun s ↦ risk (couponBasisLaw hkd r) (couponERMEstimator hkd b s) := by
    filter_upwards [ae_mem_zeroResponseSampleSet_pi hkd r] with s hs
    unfold couponERMEstimator
    simp [hs]
  rw [← integral_congr_ae hae]
  have hmeas_miss := measurableSet_missingBasisSampleSet (n := n) hkd
  have hind_int :
      Integrable
        ((missingBasisSampleSet hkd).indicator fun _ ↦ r ^ 2 * b ^ 2 / (k : ℝ)) μ_pi :=
    (integrable_const _).indicator hmeas_miss
  have hcore_int :
      Integrable (fun s ↦ risk (couponBasisLaw hkd r) (couponERMCore n hkd b s)) μ_pi :=
    integrable_risk_couponERMCore hkd r b μ_pi aemeasurable_id
  have hpt : ∀ s,
      (missingBasisSampleSet hkd).indicator (fun _ ↦ r ^ 2 * b ^ 2 / (k : ℝ)) s ≤
        risk (couponBasisLaw hkd r) (couponERMCore n hkd b s) := by
    intro s
    by_cases hs : s ∈ missingBasisSampleSet hkd
    · rw [Set.indicator_of_mem hs]
      have hcore : couponERMCore n hkd b s =
          b • couponBasisVec hkd (firstMissingIndex hkd s hs.2) := by
        unfold couponERMCore; simp [hs]
      rw [hcore, risk_couponBasisLaw_smul_basis]
    · rw [Set.indicator_of_notMem hs]
      exact risk_nonneg _ _
  have hint_le := integral_mono hind_int hcore_int hpt
  rw [integral_indicator hmeas_miss, setIntegral_const, smul_eq_mul] at hint_le
  have hprob := half_le_prob_missingBasisSampleSet hk hkd hn r
  have hval_nn : 0 ≤ r ^ 2 * b ^ 2 / (k : ℝ) := by positivity
  calc r ^ 2 * b ^ 2 / (2 * (k : ℝ))
      = (1 / 2 : ℝ) * (r ^ 2 * b ^ 2 / (k : ℝ)) := by ring
    _ ≤ μ_pi.real (missingBasisSampleSet hkd) * (r ^ 2 * b ^ 2 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hprob hval_nn
    _ ≤ ∫ s, risk (couponBasisLaw hkd r) (couponERMCore n hkd b s) ∂μ_pi := hint_le

/-! ### 6. Main Excess-Risk Lower Bound Theorems and Non-Vacuity Witness -/

/-- Constructive form of the coupon-collector lower bound: for `8 ≤ n ≤ d`, `0 ≤ r`, `0 ≤ b`,
and `k = couponSupportSize n`, the noiseless distribution `P_r = couponBasisLaw hkd r` and
constrained least squares estimator `couponERMEstimator hkd b` incur expected excess risk at least
`r ^ 2 * b ^ 2 * log n / (10 * n)` relative to any constrained optimal predictor `ωStar`. -/
theorem prop_lowerbound_constructive {n d : ℕ} (hn : 8 ≤ n) (hnd : n ≤ d) {r b : ℝ}
    (hb : 0 ≤ b) {ωStar : EuclideanSpace ℝ (Fin d)}
    (hOpt : IsOptimalPredictor (couponBasisLaw (couponSupportSize_le_of_eight_le hn hnd) r) b
      ωStar) :
    r ^ 2 * b ^ 2 * Real.log n / (10 * (n : ℝ)) ≤
      (∫ s, risk (couponBasisLaw (couponSupportSize_le_of_eight_le hn hnd) r)
          (couponERMEstimator (couponSupportSize_le_of_eight_le hn hnd) b s)
        ∂(Measure.pi fun _ : Fin n ↦
          couponBasisLaw (couponSupportSize_le_of_eight_le hn hnd) r)) -
        risk (couponBasisLaw (couponSupportSize_le_of_eight_le hn hnd) r) ωStar := by
  let hkd := couponSupportSize_le_of_eight_le hn hnd
  have hrisk_star : risk (couponBasisLaw hkd r) ωStar = 0 := by
    rw [hOpt.risk_eq_constrainedMinRisk, constrainedMinRisk_couponBasisLaw hkd r hb]
  rw [hrisk_star, sub_zero]
  refine le_trans ?_
    (half_div_k_le_integral_risk_couponERMEstimator (two_le_couponSupportSize n) hkd
      (le_half_couponSupportSize_mul_log n) r b)
  have hk_pos : (0 : ℝ) < (couponSupportSize n : ℝ) :=
    Nat.cast_pos.mpr (couponSupportSize_pos n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hk_bound := couponSupportSize_mul_log_le hn
  have hrb_nn : 0 ≤ r ^ 2 * b ^ 2 := by positivity
  nlinarith

/-- **Coupon-collector excess-risk lower bound for constrained least squares**: for every sample
size `n ≥ 8`, dimension `d ≥ n`, covariate bound `r > 0`, and ball radius `b > 0`, there exist a
probability distribution `P_r` on `EuclideanSpace ℝ (Fin d) × ℝ` with `‖X‖ ≤ r` almost surely,
noiseless zero response (`Y = 0` and `ξ = 0` almost surely), a constrained optimal predictor
`ωStar`, and a constrained least squares estimator `ωHat` over `ballConstraint d b` whose expected
excess risk is at least `r ^ 2 * b ^ 2 * log n / (10 * n)`. -/
theorem prop_lowerbound {n d : ℕ} (hn : 8 ≤ n) (hnd : n ≤ d) {r b : ℝ}
    (hr : 0 < r) (hb : 0 < b) :
    ∃ (P_r : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
      (_ : IsProbabilityMeasure P_r)
      (ωStar : EuclideanSpace ℝ (Fin d))
      (ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)),
      IsCovariateBounded P_r r ∧
      IsResponseBounded P_r 0 ∧
      HasSquareIntegrableResponse P_r ∧
      IsOptimalPredictor P_r b ωStar ∧
      (∀ᵐ z ∂P_r, noiseFunc ωStar z = 0) ∧
      (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) ∧
      Integrable (fun s ↦ risk P_r (ωHat s)) (Measure.pi fun _ : Fin n ↦ P_r) ∧
      r ^ 2 * b ^ 2 * Real.log n / (10 * (n : ℝ)) ≤
        (∫ s, risk P_r (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P_r)) - risk P_r ωStar := by
  let hkd := couponSupportSize_le_of_eight_le hn hnd
  let P_r := couponBasisLaw hkd r
  refine ⟨P_r, inferInstance, 0, couponERMEstimator hkd b,
    isCovariateBounded_couponBasisLaw hkd hr.le,
    isResponseBounded_zero_couponBasisLaw hkd r,
    hasSquareIntegrableResponse_couponBasisLaw hkd r,
    isOptimalPredictor_zero_couponBasisLaw hkd r hb.le,
    ae_noiseFunc_zero_couponBasisLaw hkd r,
    isConstrainedERM_couponERMEstimator hkd hb.le,
    integrable_risk_couponERMEstimator_pi hkd r b,
    prop_lowerbound_constructive hn hnd hb.le
      (isOptimalPredictor_zero_couponBasisLaw hkd r hb.le)⟩

/-- Asymptotic-constant formulation of the coupon-collector lower bound (`≳ r^2 b^2 log n / n`
for all sufficiently large `n` and `d ≥ n`), witnessed by `N₀ = 8` and `c = 1 / 10`. -/
theorem exists_const_prop_lowerbound :
    ∃ (N₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ {n d : ℕ}, N₀ ≤ n → n ≤ d → ∀ {r b : ℝ}, 0 < r → 0 < b →
        ∃ (P_r : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
          (_ : IsProbabilityMeasure P_r)
          (ωStar : EuclideanSpace ℝ (Fin d))
          (ωHat : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)),
          IsCovariateBounded P_r r ∧
          IsResponseBounded P_r 0 ∧
          HasSquareIntegrableResponse P_r ∧
          IsOptimalPredictor P_r b ωStar ∧
          (∀ᵐ z ∂P_r, noiseFunc ωStar z = 0) ∧
          (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat s)) ∧
          Integrable (fun s ↦ risk P_r (ωHat s)) (Measure.pi fun _ : Fin n ↦ P_r) ∧
          c * (r ^ 2 * b ^ 2 * Real.log n / (n : ℝ)) ≤
            (∫ s, risk P_r (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P_r)) - risk P_r ωStar := by
  refine ⟨8, 1 / 10, by positivity, ?_⟩
  intro n d hn hnd r b hr hb
  obtain ⟨P_r, hProb, ωStar, ωHat, hCov, hResp, hSq, hOpt, hNoise, hERM, hInt, hBound⟩ :=
    prop_lowerbound hn hnd hr hb
  refine ⟨P_r, hProb, ωStar, ωHat, hCov, hResp, hSq, hOpt, hNoise, hERM, hInt, ?_⟩
  calc (1 / 10 : ℝ) * (r ^ 2 * b ^ 2 * Real.log n / (n : ℝ))
      = r ^ 2 * b ^ 2 * Real.log n / (10 * (n : ℝ)) := by ring
    _ ≤ (∫ s, risk P_r (ωHat s) ∂(Measure.pi fun _ : Fin n ↦ P_r)) - risk P_r ωStar := hBound

/-- Transfer of the coupon-collector lower bound from the canonical product space to any
probability space `(Ω, μ)` carrying an i.i.d. sample `(X, Y)` drawn from
`couponBasisLaw (couponSupportSize_le_of_eight_le hn hnd) r`. -/
theorem prop_lowerbound_of_isIIDSample {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n d : ℕ} (hn : 8 ≤ n) (hnd : n ≤ d) {r b : ℝ} (hb : 0 ≤ b)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    (hIID : IsIIDSample μ (couponBasisLaw (couponSupportSize_le_of_eight_le hn hnd) r) X Y)
    {ωStar : EuclideanSpace ℝ (Fin d)}
    (hOpt : IsOptimalPredictor (couponBasisLaw (couponSupportSize_le_of_eight_le hn hnd) r) b
      ωStar) :
    (∀ ω₀ : Ω, IsConstrainedERM (fun i ↦ X i ω₀) (fun i ↦ Y i ω₀) b
        (couponERMEstimator (couponSupportSize_le_of_eight_le hn hnd) b
          (bundleSample X Y ω₀))) ∧
      Integrable (fun ω₀ : Ω ↦
        risk (couponBasisLaw (couponSupportSize_le_of_eight_le hn hnd) r)
          (couponERMEstimator (couponSupportSize_le_of_eight_le hn hnd) b
            (bundleSample X Y ω₀))) μ ∧
      r ^ 2 * b ^ 2 * Real.log n / (10 * (n : ℝ)) ≤
        (∫ ω₀ : Ω,
            risk (couponBasisLaw (couponSupportSize_le_of_eight_le hn hnd) r)
              (couponERMEstimator (couponSupportSize_le_of_eight_le hn hnd) b
                (bundleSample X Y ω₀)) ∂μ) -
          risk (couponBasisLaw (couponSupportSize_le_of_eight_le hn hnd) r) ωStar := by
  let hkd := couponSupportSize_le_of_eight_le hn hnd
  let P_r := couponBasisLaw hkd r
  let μ_pi := Measure.pi fun _ : Fin n ↦ P_r
  have hLaw : HasLaw (bundleSample X Y) μ_pi μ := hIID.hasLaw_bundleSample
  have hae_zero : ∀ᵐ ω₀ : Ω ∂μ, bundleSample X Y ω₀ ∈ zeroResponseSampleSet d n := by
    rw [ae_iff]
    change μ (bundleSample X Y ⁻¹' (zeroResponseSampleSet d n)ᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable hLaw.aemeasurable
      (measurableSet_zeroResponseSampleSet d n).compl, hLaw.map_eq]
    exact ae_iff.mp (ae_mem_zeroResponseSampleSet_pi hkd r)
  have hae_eq :
      (fun ω₀ : Ω ↦ risk P_r (couponERMCore n hkd b (bundleSample X Y ω₀))) =ᵐ[μ]
        fun ω₀ : Ω ↦ risk P_r (couponERMEstimator hkd b (bundleSample X Y ω₀)) := by
    filter_upwards [hae_zero] with ω₀ hω₀
    unfold couponERMEstimator
    simp [hω₀]
  have hcore_meas :
      Measurable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        risk P_r (couponERMCore n hkd b s)) :=
    (continuous_risk_couponBasisLaw hkd r).measurable.comp (measurable_couponERMCore n hkd b)
  have hint_Ω :
      Integrable (fun ω₀ : Ω ↦ risk P_r (couponERMEstimator hkd b (bundleSample X Y ω₀))) μ :=
    (integrable_risk_couponERMCore hkd r b μ hLaw.aemeasurable).congr hae_eq
  have hint_eq :
      (∫ ω₀ : Ω, risk P_r (couponERMEstimator hkd b (bundleSample X Y ω₀)) ∂μ) =
        ∫ s, risk P_r (couponERMEstimator hkd b s) ∂μ_pi := by
    rw [← integral_congr_ae hae_eq]
    have hmap := integral_map hLaw.aemeasurable
      (hcore_meas.aestronglyMeasurable (μ := Measure.map (bundleSample X Y) μ))
    rw [hLaw.map_eq] at hmap
    rw [← hmap]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_zeroResponseSampleSet_pi hkd r] with s hs
    unfold couponERMEstimator
    simp [hs]
  refine ⟨fun ω₀ ↦ isConstrainedERM_couponERMEstimator hkd hb (bundleSample X Y ω₀), hint_Ω, ?_⟩
  rw [hint_eq]
  exact prop_lowerbound_constructive hn hnd hb hOpt

/-- Companion ERM non-uniqueness theorem: on the same noiseless distribution `couponBasisLaw hkd r`
(`0 ≤ b`), there exists another constrained least squares estimator `ωHat₀` (agreeing with `0` on
`zeroResponseSampleSet d n`) that satisfies `IsConstrainedERM` for every sample `s` yet incurs zero
expected excess risk. -/
theorem zero_erm_excess_risk_eq_zero {d n k : ℕ} [NeZero k] (hkd : k ≤ d) (r : ℝ) {b : ℝ}
    (hb : 0 ≤ b) :
    ∃ ωHat₀ : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d),
      (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat₀ s)) ∧
      Integrable (fun s ↦ risk (couponBasisLaw hkd r) (ωHat₀ s))
        (Measure.pi fun _ : Fin n ↦ couponBasisLaw hkd r) ∧
      (∫ s, risk (couponBasisLaw hkd r) (ωHat₀ s)
          ∂(Measure.pi fun _ : Fin n ↦ couponBasisLaw hkd r)) -
        risk (couponBasisLaw hkd r) 0 = 0 := by
  classical
  let ωHat₀ : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ if s ∈ zeroResponseSampleSet d n then 0
      else (exists_isConstrainedERM (sampleCovariates s) (sampleResponses s) hb).choose
  have hERM : ∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) b (ωHat₀ s) := by
    intro s
    unfold ωHat₀
    by_cases hs : s ∈ zeroResponseSampleSet d n
    · simp only [hs, ↓reduceIte]
      refine ⟨zero_mem_ballConstraint hb, fun ω _ ↦ ?_⟩
      have hloss0 : empiricalSumSqLoss (sampleCovariates s) (sampleResponses s) 0 = 0 := by
        rw [empiricalSumSqLoss_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [sampleResponses_apply, hs i, inner_zero_left]
        ring
      rw [hloss0]
      exact empiricalSumSqLoss_nonneg _ _ ω
    · simp only [hs, ↓reduceIte]
      exact (exists_isConstrainedERM (sampleCovariates s) (sampleResponses s) hb).choose_spec
  have hae :
      (fun _ : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ (0 : ℝ)) =ᵐ[Measure.pi fun _ : Fin n ↦
        couponBasisLaw hkd r]
      fun s ↦ risk (couponBasisLaw hkd r) (ωHat₀ s) := by
    filter_upwards [ae_mem_zeroResponseSampleSet_pi hkd r] with s hs
    have h0 : ωHat₀ s = 0 := by unfold ωHat₀; simp [hs]
    rw [h0, risk_couponBasisLaw_zero]
  refine ⟨ωHat₀, hERM, (integrable_const (0 : ℝ)).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_zero, risk_couponBasisLaw_zero, sub_zero]

/-- Concrete intended-domain non-vacuity witness at `n = 8, d = 8, r = 1, b = 1`: exhibits a
probability law `P` on `EuclideanSpace ℝ (Fin 8) × ℝ` with `IsBoundedRegressionLaw P 1 0`,
`IsOptimalPredictor P 1 0`, `∀ᵐ z ∂P, noiseFunc 0 z = 0`, and an everywhere-valid constrained ERM
`ωHat` whose expected excess risk is strictly positive and at least `log 8 / 80`. -/
theorem prop_lowerbound_witness_eight :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 8) × ℝ))
      (_ : IsProbabilityMeasure P)
      (ωHat : (Fin 8 → EuclideanSpace ℝ (Fin 8) × ℝ) → EuclideanSpace ℝ (Fin 8)),
      IsBoundedRegressionLaw P 1 0 ∧
      HasSquareIntegrableResponse P ∧
      IsOptimalPredictor P 1 0 ∧
      (∀ᵐ z ∂P, noiseFunc 0 z = 0) ∧
      (∀ s, IsConstrainedERM (sampleCovariates s) (sampleResponses s) 1 (ωHat s)) ∧
      Integrable (fun s ↦ risk P (ωHat s)) (Measure.pi fun _ : Fin 8 ↦ P) ∧
      0 < Real.log 8 / 80 ∧
      Real.log 8 / 80 ≤
        (∫ s, risk P (ωHat s) ∂(Measure.pi fun _ : Fin 8 ↦ P)) - risk P 0 := by
  obtain ⟨P, hProb, ωStar, ωHat, hCov, hResp, hSq, hOpt, hNoise, hERM, hInt, hBound⟩ :=
    prop_lowerbound (n := 8) (d := 8) le_rfl le_rfl zero_lt_one zero_lt_one
  have h0_opt : IsOptimalPredictor P 1 0 := by
    refine ⟨zero_mem_ballConstraint zero_le_one, fun ω _ ↦ ?_⟩
    have hrisk0 : risk P 0 ≤ 0 ^ 2 := risk_zero_le_sq_of_isResponseBounded hResp
    exact (le_antisymm (by linarith) (risk_nonneg P 0)).trans_le (risk_nonneg P ω)
  have hStar : risk P ωStar = risk P 0 := by
    rw [hOpt.risk_eq_constrainedMinRisk, h0_opt.risk_eq_constrainedMinRisk]
  have h0_noise : ∀ᵐ z ∂P, noiseFunc 0 z = 0 := by
    filter_upwards [hResp.2] with z hz
    have hz0 : z.2 = 0 := abs_nonpos_iff.mp hz
    simp [hz0]
  refine ⟨P, hProb, ωHat, ⟨hCov, hResp⟩, hSq, h0_opt, h0_noise, hERM, hInt, ?_, ?_⟩
  · have := two_lt_log_eight
    linarith
  · rw [← hStar]
    norm_num at hBound
    exact hBound

end Papers.arxiv_2009_09304
