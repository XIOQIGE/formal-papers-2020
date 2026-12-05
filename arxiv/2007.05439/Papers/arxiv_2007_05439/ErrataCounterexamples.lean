module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Murugusundaramoorthy and Saurabh Porwal,
   "Univalent functions with positive coefficients involving Touchard polynomials",
   arXiv:2007.05439 (v1), https://arxiv.org/abs/2007.05439. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_05439.Basic
public import Papers.arxiv_2007_05439.DixitPal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Counterexamples to Statement Discrepancies in `arXiv:2007.05439v1`

Self-contained Lean counterexamples on genuine analytic carriers
(`Papers.arxiv_2007_05439.IsPositiveCoeffAnalytic`, `Complex.IsSchlicht`,
`Complex.IsDixitPalClass`, `Papers.arxiv_2007_05439.touchardSeries`,
`Papers.arxiv_2007_05439.touchardOp`, `Papers.arxiv_2007_05439.touchardIntegralOp`,
`Papers.arxiv_2007_05439.poissonMoment`) witnessing each mathematical discrepancy in
`main.tex` (`arXiv:2007.05439v1`).

## Main declarations

- `Papers.arxiv_2007_05439.erratum_lemma2_1_not_isSchlicht`: counterexample (`α = 4/3`, `λ = 1/5`,
  `f(z) = z + (5/6) z^2`) showing Lemma 2.1 (Equation (2.9)) fails for
  `4 / (3 + λ) < α ≤ 4 / 3` due to failure of univalence (`¬ IsSchlicht f`).
- `Papers.arxiv_2007_05439.erratum_lemma2_2_not_isSchlicht`,
  `Papers.arxiv_2007_05439.erratum_lemma2_2_isSchlicht_not_convexMixed`: counterexamples
  (`α = 4/3, λ = 1/3` with `z + (3/4) z^2`, and `α = 4/3, λ = 1/4` with univalent `z + (1/2) z^2`)
  showing Lemma 2.2 (Equation (2.10)) fails for `(3 + λ) / (2 * (1 + λ)) < α ≤ 4 / 3`.
- `Papers.arxiv_2007_05439.erratum_extraneous_exp_thm3_1_and_4_4`,
  `Papers.arxiv_2007_05439.erratum_extraneous_exp_thm3_2`,
  `Papers.arxiv_2007_05439.erratum_extraneous_exp_thm4_3`: counterexamples
  (`l = 1, m = 10, λ = 0, α = 4/3`) refuting the `l ≥ 1` branches of Equations (3.15), (3.17),
  and (4.2) (Theorems 3.1, 3.2, 4.3, and 4.4) because `poissonMoment` already includes the factor
  `e^{-m}`.
- `Papers.arxiv_2007_05439.erratum_l_zero_thm3_1_and_3_2_not_isSchlicht`,
  `Papers.arxiv_2007_05439.erratum_l_zero_thm3_1_and_4_4_analytic_gt`: counterexamples
  (`l = 0, m = 40, λ = 9/10, α = 4/3`) showing Theorems 3.1, 3.2, and 4.4 also fail even at `l = 0`
  without the sharp upper bounds on `α` (via both non-univalence of `touchardSeries 0 40` from
  Banach's fixed-point theorem and explicit violation of Equations (1.7)–(1.8) at
  `73/80 + (π/40) i`).
- `Papers.arxiv_2007_05439.erratum_thm4_3_missing_positive_coeff`,
  `Papers.arxiv_2007_05439.erratum_thm4_3_only_if_fails`: counterexamples
  (`l = 0, m = 1, λ = 0, α = 4/3`) showing Theorem 4.3 (Equation (4.2)) fails both the sufficiency
  direction without `f ∈ IsPositiveCoeffAnalytic` and the necessity (`→`) direction even for
  `f = id ∈ IsDixitPalClass τ A B ∩ IsPositiveCoeffAnalytic`.

## Source correspondence

In `main.tex` (`arXiv:2007.05439v1`):

- Section 2, Lemma 2.1, Equation (2.9):
  `Papers.arxiv_2007_05439.erratum_lemma2_1_not_isSchlicht`.
- Section 2, Lemma 2.2, Equation (2.10):
  `Papers.arxiv_2007_05439.erratum_lemma2_2_not_isSchlicht`,
  `Papers.arxiv_2007_05439.erratum_lemma2_2_isSchlicht_not_convexMixed`.
- Section 3, Theorem 3.1, Equation (3.15):
  `Papers.arxiv_2007_05439.erratum_extraneous_exp_thm3_1_and_4_4`,
  `Papers.arxiv_2007_05439.erratum_l_zero_thm3_1_and_3_2_not_isSchlicht`,
  `Papers.arxiv_2007_05439.erratum_l_zero_thm3_1_and_4_4_analytic_gt`.
- Section 3, Theorem 3.2, Equation (3.17):
  `Papers.arxiv_2007_05439.erratum_extraneous_exp_thm3_2`,
  `Papers.arxiv_2007_05439.erratum_l_zero_thm3_1_and_3_2_not_isSchlicht`.
- Section 4, Theorem 4.3, Equation (4.2):
  `Papers.arxiv_2007_05439.erratum_extraneous_exp_thm4_3`,
  `Papers.arxiv_2007_05439.erratum_thm4_3_missing_positive_coeff`,
  `Papers.arxiv_2007_05439.erratum_thm4_3_only_if_fails`.
- Section 4, Theorem 4.4:
  `Papers.arxiv_2007_05439.erratum_extraneous_exp_thm3_1_and_4_4`,
  `Papers.arxiv_2007_05439.erratum_l_zero_thm3_1_and_4_4_analytic_gt`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full documentation of all discrepancies and their
repaired counterparts in `Subclasses.lean` and `MainResults.lean`.
-/

public section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2007_05439

/-! ### Private helpers for quadratics, Touchard derivatives, and real exponential bounds -/

section Helpers

private lemma hasDerivAt_quad (a₂ : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w + (a₂ : ℂ) * w ^ 2) (1 + 2 * (a₂ : ℂ) * z) z := by
  have h1 := hasDerivAt_id' z
  have h2 := ((hasDerivAt_pow 2 z).const_mul (a₂ : ℂ))
  exact (h1.fun_add h2).congr_deriv (by ring)

private lemma deriv_quad (a₂ : ℝ) (z : ℂ) :
    deriv (fun w : ℂ ↦ w + (a₂ : ℂ) * w ^ 2) z = 1 + 2 * (a₂ : ℂ) * z :=
  (hasDerivAt_quad a₂ z).deriv

private lemma hasDerivAt_deriv_quad (a₂ : ℝ) (z : ℂ) :
    HasDerivAt (deriv (fun w : ℂ ↦ w + (a₂ : ℂ) * w ^ 2)) (2 * (a₂ : ℂ)) z := by
  rw [show deriv (fun w : ℂ ↦ w + (a₂ : ℂ) * w ^ 2) = fun w ↦ 1 + 2 * (a₂ : ℂ) * w from
    funext (deriv_quad a₂)]
  simpa using (((hasDerivAt_id' z).const_mul (2 * (a₂ : ℂ))).const_add 1)

private lemma deriv_deriv_quad (a₂ : ℝ) (z : ℂ) :
    deriv (deriv (fun w : ℂ ↦ w + (a₂ : ℂ) * w ^ 2)) z = 2 * (a₂ : ℂ) :=
  (hasDerivAt_deriv_quad a₂ z).deriv

private lemma taylorCoeffZero_quad_add_two (a₂ : ℝ) (k : ℕ) :
    taylorCoeffZero (fun w : ℂ ↦ w + (a₂ : ℂ) * w ^ 2) (k + 2) =
      if k = 0 then (a₂ : ℂ) else 0 := by
  let c : ℕ → ℂ := fun n ↦ match n with | 1 => 1 | 2 => (a₂ : ℂ) | _ => 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c n * z ^ n) (z + (a₂ : ℂ) * z ^ 2) := fun z _ ↦ by
    have hfin : HasSum (fun n : ℕ ↦ c n * z ^ n) (∑ n ∈ Finset.range 3, c n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp (Finset.mem_range.not.mp hn))
        simp [c]
    simpa [Finset.sum_range_succ, c] using hfin
  have hc := taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 2)
  rcases k with _ | k
  · simpa [c] using hc
  · simpa [c] using hc

private lemma isPositiveCoeffAnalytic_quad {a₂ : ℝ} (ha : 0 ≤ a₂) :
    IsPositiveCoeffAnalytic (fun w : ℂ ↦ w + (a₂ : ℂ) * w ^ 2) := by
  refine isPositiveCoeffAnalytic_iff_exists_hasSum.mpr
    ⟨fun k ↦ if k = 0 then a₂ else 0, fun k ↦ by dsimp only; split_ifs <;> linarith,
      fun z _ ↦ ?_⟩
  have hs : HasSum (fun k : ℕ ↦ ((if k = 0 then a₂ else 0 : ℝ) : ℂ) * z ^ (k + 2))
      ((a₂ : ℂ) * z ^ (0 + 2)) :=
    hasSum_single 0 fun k hk ↦ by simp [hk]
  simpa [add_sub_cancel_left] using hs

private lemma tsum_quad_coeff_abs_le {a₂ : ℝ} (ha : 0 ≤ a₂) (w : ℕ → ℝ) (hw : w 0 * a₂ ≤ 1 / 3) :
    (∑' k : ℕ, w k * |(taylorCoeffZero (fun z : ℂ ↦ z + (a₂ : ℂ) * z ^ 2) (k + 2)).re|) ≤
      1 / 3 := by
  have hterm : ∀ k : ℕ,
      w k * |(taylorCoeffZero (fun z : ℂ ↦ z + (a₂ : ℂ) * z ^ 2) (k + 2)).re| =
        if k = 0 then w 0 * a₂ else 0 := fun k ↦ by
    rw [taylorCoeffZero_quad_add_two a₂ k]
    rcases k with _ | k
    · simp [abs_of_nonneg ha]
    · simp
  simp_rw [hterm, tsum_ite_eq]
  exact hw

private lemma tsum_quad_coeff_re_le {a₂ : ℝ} (w : ℕ → ℝ) (hw : w 0 * a₂ ≤ 1 / 3) :
    (∑' k : ℕ, w k * (taylorCoeffZero (fun z : ℂ ↦ z + (a₂ : ℂ) * z ^ 2) (k + 2)).re) ≤
      1 / 3 := by
  have hterm : ∀ k : ℕ,
      w k * (taylorCoeffZero (fun z : ℂ ↦ z + (a₂ : ℂ) * z ^ 2) (k + 2)).re =
        if k = 0 then w 0 * a₂ else 0 := fun k ↦ by
    rw [taylorCoeffZero_quad_add_two a₂ k]
    rcases k with _ | k
    · simp
    · simp
  simp_rw [hterm, tsum_ite_eq]
  exact hw

private lemma exp_neg_mul_c1_zero_eq (m lam α : ℝ) :
    Real.exp (-m) * ((1 - α * lam) * (m * Real.exp m) + (1 - α) * (Real.exp m - 1)) =
      (1 - α * lam) * m + (1 - α) * (1 - Real.exp (-m)) := by
  have hexp_mul : Real.exp (-m) * Real.exp m = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-m) * ((1 - α * lam) * (m * Real.exp m) + (1 - α) * (Real.exp m - 1))
      = (1 - α * lam) * m * (Real.exp (-m) * Real.exp m) +
          (1 - α) * (Real.exp (-m) * Real.exp m - Real.exp (-m)) := by ring
    _ = (1 - α * lam) * m + (1 - α) * (1 - Real.exp (-m)) := by rw [hexp_mul]; ring

private lemma deriv_touchardIntegralOp_of_ne_zero (l : ℕ) (m : ℝ) {z : ℂ} (hz : z ≠ 0) :
    deriv (touchardIntegralOp l m) z = touchardSeries l m z / z := by
  rw [← mul_deriv_touchardIntegralOp l m z, mul_div_cancel_left₀ _ hz]

private lemma deriv_add_mul_deriv_deriv_touchardIntegralOp (l : ℕ) (m : ℝ) (z : ℂ) :
    deriv (touchardIntegralOp l m) z + z * deriv (deriv (touchardIntegralOp l m)) z =
      deriv (touchardSeries l m) z := by
  have hL_diff : Differentiable ℂ (deriv (touchardIntegralOp l m)) := by
    rw [← differentiableOn_univ]
    exact (differentiable_touchardIntegralOp l m).differentiableOn.deriv isOpen_univ
  have hmul : HasDerivAt (fun w : ℂ ↦ w * deriv (touchardIntegralOp l m) w)
      (1 * deriv (touchardIntegralOp l m) z + z * deriv (deriv (touchardIntegralOp l m)) z) z :=
    (hasDerivAt_id' z).fun_mul hL_diff.differentiableAt.hasDerivAt
  have heq : (fun w : ℂ ↦ w * deriv (touchardIntegralOp l m) w) = touchardSeries l m :=
    funext (mul_deriv_touchardIntegralOp l m)
  rw [heq] at hmul
  simpa [one_mul] using hmul.deriv.symm

private lemma hasDerivAt_touchardSeries_zero_order (m : ℝ) (z : ℂ) :
    HasDerivAt (touchardSeries 0 m)
      (1 + ((Complex.exp ((m : ℂ) * z) - 1) + (m : ℂ) * z * Complex.exp ((m : ℂ) * z)) *
        (Real.exp (-m) : ℂ)) z := by
  have heq : touchardSeries 0 m = fun w : ℂ ↦
      w + w * (Complex.exp ((m : ℂ) * w) - 1) * (Real.exp (-m) : ℂ) :=
    funext (touchardSeries_zero_order m)
  rw [heq]
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp ((m : ℂ) * w) - 1)
      (Complex.exp ((m : ℂ) * z) * (m : ℂ)) z := by
    simpa using (((hasDerivAt_id' z).const_mul (m : ℂ)).cexp).sub_const 1
  have hprod : HasDerivAt (fun w : ℂ ↦ w * (Complex.exp ((m : ℂ) * w) - 1))
      (1 * (Complex.exp ((m : ℂ) * z) - 1) + z * (Complex.exp ((m : ℂ) * z) * (m : ℂ))) z :=
    (hasDerivAt_id' z).fun_mul hexp
  have hfull := (hasDerivAt_id' z).fun_add (hprod.mul_const (Real.exp (-m) : ℂ))
  exact hfull.congr_deriv (by ring)

private lemma deriv_touchardSeries_zero_order (m : ℝ) (z : ℂ) :
    deriv (touchardSeries 0 m) z =
      1 + ((Complex.exp ((m : ℂ) * z) - 1) + (m : ℂ) * z * Complex.exp ((m : ℂ) * z)) *
        (Real.exp (-m) : ℂ) :=
  (hasDerivAt_touchardSeries_zero_order m z).deriv

private lemma hasDerivAt_touchardSeries_one_order (m : ℝ) (z : ℂ) :
    HasDerivAt (touchardSeries 1 m)
      (1 + ((m : ℂ) * (2 * z) + (m : ℂ) ^ 2 * z ^ 2) * Complex.exp ((m : ℂ) * z) *
        (Real.exp (-m) : ℂ)) z := by
  have heq : touchardSeries 1 m = fun w : ℂ ↦
      w + (m : ℂ) * w ^ 2 * Complex.exp ((m : ℂ) * w) * (Real.exp (-m) : ℂ) :=
    funext (touchardSeries_one_order m)
  rw [heq]
  have h1 : HasDerivAt (fun w : ℂ ↦ (m : ℂ) * w ^ 2) ((m : ℂ) * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul (m : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp ((m : ℂ) * w))
      (Complex.exp ((m : ℂ) * z) * (m : ℂ)) z := by
    simpa using ((hasDerivAt_id' z).const_mul (m : ℂ)).cexp
  have hprod := (h1.fun_mul h2).mul_const (Real.exp (-m) : ℂ)
  exact ((hasDerivAt_id' z).fun_add hprod).congr_deriv (by ring)

private lemma deriv_touchardSeries_one_order (m : ℝ) (z : ℂ) :
    deriv (touchardSeries 1 m) z =
      1 + ((m : ℂ) * (2 * z) + (m : ℂ) ^ 2 * z ^ 2) * Complex.exp ((m : ℂ) * z) *
        (Real.exp (-m) : ℂ) :=
  (hasDerivAt_touchardSeries_one_order m z).deriv

private lemma deriv_deriv_touchardSeries_one_order (m : ℝ) (z : ℂ) :
    deriv (deriv (touchardSeries 1 m)) z =
      (2 * (m : ℂ) + 4 * (m : ℂ) ^ 2 * z + (m : ℂ) ^ 3 * z ^ 2) * Complex.exp ((m : ℂ) * z) *
        (Real.exp (-m) : ℂ) := by
  have heq : deriv (touchardSeries 1 m) = fun w : ℂ ↦
      1 + ((m : ℂ) * (2 * w) + (m : ℂ) ^ 2 * w ^ 2) * Complex.exp ((m : ℂ) * w) *
        (Real.exp (-m) : ℂ) :=
    funext (deriv_touchardSeries_one_order m)
  rw [heq]
  have h1 : HasDerivAt (fun w : ℂ ↦ (m : ℂ) * (2 * w) + (m : ℂ) ^ 2 * w ^ 2)
      (2 * (m : ℂ) + (m : ℂ) ^ 2 * (2 * z)) z := by
    have ha : HasDerivAt (fun w : ℂ ↦ (m : ℂ) * (2 * w)) ((m : ℂ) * 2) z := by
      simpa using ((hasDerivAt_id' z).const_mul 2).const_mul (m : ℂ)
    have hb : HasDerivAt (fun w : ℂ ↦ (m : ℂ) ^ 2 * w ^ 2) ((m : ℂ) ^ 2 * (2 * z)) z := by
      simpa using (hasDerivAt_pow 2 z).const_mul ((m : ℂ) ^ 2)
    exact (ha.fun_add hb).congr_deriv (by ring)
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp ((m : ℂ) * w))
      (Complex.exp ((m : ℂ) * z) * (m : ℂ)) z := by
    simpa using ((hasDerivAt_id' z).const_mul (m : ℂ)).cexp
  have hfull := (hasDerivAt_const z (1 : ℂ)).fun_add
    ((h1.fun_mul h2).mul_const (Real.exp (-m) : ℂ))
  exact (hfull.congr_deriv (by ring)).deriv

private lemma exp_ten_gt_20000 : (20000 : ℝ) < Real.exp 10 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h10 : (2.7 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hexp : (Real.exp 1) ^ 10 = Real.exp 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp] at h10
  linarith [show (20000 : ℝ) < (2.7 : ℝ) ^ 10 by norm_num]

private lemma exp_forty_gt_10_pow_12 : (10 ^ 12 : ℝ) < Real.exp 40 := by
  have h40 : (2 : ℝ) ^ 40 < (Real.exp 1) ^ 40 :=
    pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
  have hexp : (Real.exp 1) ^ 40 = Real.exp 40 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp] at h40
  linarith [show (10 ^ 12 : ℝ) < (2 : ℝ) ^ 40 by norm_num]

private lemma exp_neg_seven_halves_bounds :
    (1 / 33.12 : ℝ) < Real.exp (-7 / 2) ∧ Real.exp (-7 / 2) < (1 / 33.11 : ℝ) := by
  have ht_pos : 0 < Real.exp (-7 / 2) := Real.exp_pos _
  have hsq : Real.exp (-7 / 2) ^ 2 = (Real.exp 7)⁻¹ := by
    rw [sq, ← Real.exp_add, ← Real.exp_neg]; ring_nf
  have he7_eq : Real.exp 7 = (Real.exp 1) ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlo7 : (2.7182818283 : ℝ) ^ 7 < Real.exp 7 := by
    rw [he7_eq]
    exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have hhi7 : Real.exp 7 < (2.7182818286 : ℝ) ^ 7 := by
    rw [he7_eq]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have h3311 : (33.11 : ℝ) ^ 2 < Real.exp 7 := by
    linarith [show (33.11 : ℝ) ^ 2 < (2.7182818283 : ℝ) ^ 7 by norm_num]
  have h3312 : Real.exp 7 < (33.12 : ℝ) ^ 2 := by
    linarith [show (2.7182818286 : ℝ) ^ 7 < (33.12 : ℝ) ^ 2 by norm_num]
  have hsq_lo : (1 / 33.12 : ℝ) ^ 2 < Real.exp (-7 / 2) ^ 2 := by
    rw [hsq, one_div, inv_pow]
    exact inv_strictAnti₀ (Real.exp_pos 7) h3312
  have hsq_hi : Real.exp (-7 / 2) ^ 2 < (1 / 33.11 : ℝ) ^ 2 := by
    rw [hsq, one_div, inv_pow]
    exact inv_strictAnti₀ (by norm_num) h3311
  exact ⟨by nlinarith, by nlinarith⟩

end Helpers

/-! ### Discrepancy 1: Lemmas 2.1 and 2.2 (Equations (2.9) and (2.10)) -/

section Lemma2Errata

/-- **Discrepancy 1a (Lemma 2.1, Equation (2.9), `arXiv:2007.05439v1`).**
For `α = 4/3`, `λ = 1/5`, and `f(z) = z + (5/6) z^2`, the standing bounds `1 < α ≤ 4/3` and
`0 ≤ λ < 1` hold, `f ∈ IsPositiveCoeffAnalytic`, and the coefficient series in Equation (2.9)
equals `1/3 = α - 1 ≤ α - 1`, yet `f` fails injectivity on `Metric.ball 0 1`
(`f (-1/2) = f (-7/10)`), so `¬ IsSchlicht f`. -/
theorem erratum_lemma2_1_not_isSchlicht :
    let α : ℝ := 4 / 3
    let lam : ℝ := 1 / 5
    let f : ℂ → ℂ := fun z ↦ z + (5 / 6 : ℂ) * z ^ 2
    (1 < α ∧ α ≤ 4 / 3 ∧ 0 ≤ lam ∧ lam < 1) ∧
      IsPositiveCoeffAnalytic f ∧
      (∑' k : ℕ, ((k + 2 : ℝ) - (1 + (k + 2 : ℝ) * lam - lam) * α) *
        |(taylorCoeffZero f (k + 2)).re|) ≤ α - 1 ∧
      ¬ IsSchlicht f := by
  intro α lam f
  have hf_eq : f = fun w : ℂ ↦ w + ((5 / 6 : ℝ) : ℂ) * w ^ 2 := by
    ext w; dsimp [f]; push_cast; rfl
  refine ⟨by norm_num [α, lam], ?_, ?_, ?_⟩
  · rw [hf_eq]; exact isPositiveCoeffAnalytic_quad (a₂ := 5 / 6) (by norm_num)
  · rw [hf_eq]
    exact (tsum_quad_coeff_abs_le (a₂ := 5 / 6) (by norm_num)
      (fun k ↦ (k + 2 : ℝ) - (1 + (k + 2 : ℝ) * lam - lam) * α)
      (by norm_num [α, lam])).trans (by norm_num [α])
  · intro hf
    have h1 : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have h2 : (-7 / 10 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have heq : f (-1 / 2) = f (-7 / 10) := by dsimp [f]; norm_num
    exact (by norm_num : (-1 / 2 : ℂ) ≠ -7 / 10) (hf.injOn h1 h2 heq)

/-- **Discrepancy 1b (Lemma 2.2, Equation (2.10), `arXiv:2007.05439v1`), part 1.**
For `α = 4/3`, `λ = 1/3`, and `f(z) = z + (3/4) z^2`, `f ∈ IsPositiveCoeffAnalytic` and the
coefficient series in Equation (2.10) equals `1/3 = α - 1`, yet `¬ IsSchlicht f`, the mixed
denominator `f'(z) + λ z f''(z)` vanishes at `z = -1/2 ∈ B(0, 1)`, and the real part of
`(f'(z) + z f''(z)) / (f'(z) + λ z f''(z))` exceeds `4/3` at `z = -3/5 ∈ B(0, 1)`. -/
theorem erratum_lemma2_2_not_isSchlicht :
    let α : ℝ := 4 / 3
    let lam : ℝ := 1 / 3
    let f : ℂ → ℂ := fun z ↦ z + (3 / 4 : ℂ) * z ^ 2
    (1 < α ∧ α ≤ 4 / 3 ∧ 0 ≤ lam ∧ lam < 1) ∧
      IsPositiveCoeffAnalytic f ∧
      (∑' k : ℕ, (k + 2 : ℝ) * ((k + 2 : ℝ) - (1 + (k + 2 : ℝ) * lam - lam) * α) *
        (taylorCoeffZero f (k + 2)).re) ≤ α - 1 ∧
      ¬ IsSchlicht f ∧
      (∃ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + (lam : ℂ) * z * deriv (deriv f) z = 0) ∧
      (∃ z ∈ Metric.ball (0 : ℂ) 1,
        deriv f z + (lam : ℂ) * z * deriv (deriv f) z ≠ 0 ∧
        α < ((deriv f z + z * deriv (deriv f) z) /
          (deriv f z + (lam : ℂ) * z * deriv (deriv f) z)).re) := by
  intro α lam f
  have hf_eq : f = fun w : ℂ ↦ w + ((3 / 4 : ℝ) : ℂ) * w ^ 2 := by
    ext w; dsimp [f]; push_cast; rfl
  refine ⟨by norm_num [α, lam], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_eq]; exact isPositiveCoeffAnalytic_quad (a₂ := 3 / 4) (by norm_num)
  · rw [hf_eq]
    exact (tsum_quad_coeff_re_le (a₂ := 3 / 4)
      (fun k ↦ (k + 2 : ℝ) * ((k + 2 : ℝ) - (1 + (k + 2 : ℝ) * lam - lam) * α))
      (by norm_num [α, lam])).trans (by norm_num [α])
  · intro hf
    have h1 : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have h2 : (-5 / 6 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have heq : f (-1 / 2) = f (-5 / 6) := by dsimp [f]; norm_num
    exact (by norm_num : (-1 / 2 : ℂ) ≠ -5 / 6) (hf.injOn h1 h2 heq)
  · refine ⟨-1 / 2, by rw [mem_ball_zero_iff]; norm_num, ?_⟩
    rw [hf_eq, deriv_quad, deriv_deriv_quad]
    dsimp [lam]; push_cast; norm_num
  · refine ⟨-3 / 5, by rw [mem_ball_zero_iff]; norm_num, ?_⟩
    rw [hf_eq, deriv_quad, deriv_deriv_quad]
    dsimp [α, lam]; push_cast; norm_num

/-- **Discrepancy 1b (Lemma 2.2, Equation (2.10), `arXiv:2007.05439v1`), part 2.**
Even for univalent `f(z) = z + (1/2) z^2 ∈ IsSchlicht ∩ IsPositiveCoeffAnalytic`, at `α = 4/3`
and `λ = 1/4` (so `(3 + λ) / (2 * (1 + λ)) = 13/10 < 4/3`), Equation (2.10) evaluates to
`1/3 = α - 1`, yet `f'(z) + λ z f''(z)` vanishes at `z = -4/5 ∈ B(0, 1)` and the real part of
`(f'(z) + z f''(z)) / (f'(z) + λ z f''(z))` equals `32/5 > 4/3` at `z = -9/10 ∈ B(0, 1)`. -/
theorem erratum_lemma2_2_isSchlicht_not_convexMixed :
    let α : ℝ := 4 / 3
    let lam : ℝ := 1 / 4
    let f : ℂ → ℂ := fun z ↦ z + (1 / 2 : ℂ) * z ^ 2
    (1 < α ∧ α ≤ 4 / 3 ∧ 0 ≤ lam ∧ lam < 1) ∧
      IsPositiveCoeffAnalytic f ∧
      IsSchlicht f ∧
      (∑' k : ℕ, (k + 2 : ℝ) * ((k + 2 : ℝ) - (1 + (k + 2 : ℝ) * lam - lam) * α) *
        (taylorCoeffZero f (k + 2)).re) ≤ α - 1 ∧
      (∃ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + (lam : ℂ) * z * deriv (deriv f) z = 0) ∧
      (∃ z ∈ Metric.ball (0 : ℂ) 1,
        deriv f z + (lam : ℂ) * z * deriv (deriv f) z ≠ 0 ∧
        α < ((deriv f z + z * deriv (deriv f) z) /
          (deriv f z + (lam : ℂ) * z * deriv (deriv f) z)).re) := by
  intro α lam f
  have hf_eq : f = fun w : ℂ ↦ w + ((1 / 2 : ℝ) : ℂ) * w ^ 2 := by
    ext w; dsimp [f]; push_cast; rfl
  have hpos : IsPositiveCoeffAnalytic f := by
    rw [hf_eq]; exact isPositiveCoeffAnalytic_quad (a₂ := 1 / 2) (by norm_num)
  refine ⟨by norm_num [α, lam], hpos, ?_, ?_, ?_, ?_⟩
  · rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn]
    refine ⟨hpos.isNormalizedAnalytic, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
    by_contra hne
    have hsub : (z₁ - z₂) * (1 + (1 / 2 : ℂ) * (z₁ + z₂)) = 0 := by
      dsimp [f] at heq
      linear_combination heq
    have hfac : 1 + (1 / 2 : ℂ) * (z₁ + z₂) = 0 :=
      (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    have hnorm : ‖(1 / 2 : ℂ) * (z₁ + z₂)‖ = 1 := by
      have h' : (1 / 2 : ℂ) * (z₁ + z₂) = -1 := by linear_combination hfac
      rw [h', norm_neg, norm_one]
    have hlt : ‖(1 / 2 : ℂ) * (z₁ + z₂)‖ < 1 := by
      rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
      have h1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
      have h2 : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
      linarith [norm_add_le z₁ z₂]
    linarith
  · rw [hf_eq]
    exact (tsum_quad_coeff_re_le (a₂ := 1 / 2)
      (fun k ↦ (k + 2 : ℝ) * ((k + 2 : ℝ) - (1 + (k + 2 : ℝ) * lam - lam) * α))
      (by norm_num [α, lam])).trans (by norm_num [α])
  · refine ⟨-4 / 5, by rw [mem_ball_zero_iff]; norm_num, ?_⟩
    rw [hf_eq, deriv_quad, deriv_deriv_quad]
    dsimp [lam]; push_cast; norm_num
  · refine ⟨-9 / 10, by rw [mem_ball_zero_iff]; norm_num, ?_⟩
    rw [hf_eq, deriv_quad, deriv_deriv_quad]
    dsimp [α, lam]; push_cast; norm_num

end Lemma2Errata

/-! ### Discrepancy 2a: Extraneous $e^{-m}$ factor for $\ell \ge 1$ (Theorems 3.1, 3.2, 4.3, 4.4) -/

section ExtraneousExpErrata

private lemma exp_ten_nine_tenths_eq :
    Complex.exp (((10 : ℝ) : ℂ) * (9 / 10 : ℂ)) * (Real.exp (-10) : ℂ) = (Real.exp (-1) : ℂ) := by
  have hz' : ((10 : ℝ) : ℂ) * (9 / 10 : ℂ) = ((9 : ℝ) : ℂ) := by norm_num
  rw [hz', ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
  norm_num

private lemma touchardSeries_one_ten_nine_tenths_re_gt :
    let z : ℂ := 9 / 10
    z ∈ Metric.ball (0 : ℂ) 1 ∧
      touchardSeries 1 10 z ≠ 0 ∧
      (4 / 3 : ℝ) < (z * deriv (touchardSeries 1 10) z / touchardSeries 1 10 z).re := by
  intro z
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [z]
  have hexp_eq := exp_ten_nine_tenths_eq
  have hphi : touchardSeries 1 10 z = ((9 / 10 + 81 / 10 * Real.exp (-1) : ℝ) : ℂ) := by
    rw [touchardSeries_one_order]
    have hl : ((10 : ℝ) : ℂ) * z ^ 2 * Complex.exp (((10 : ℝ) : ℂ) * z) * (Real.exp (-10) : ℂ) =
        ((10 : ℝ) : ℂ) * z ^ 2 * (Complex.exp (((10 : ℝ) : ℂ) * z) * (Real.exp (-10) : ℂ)) := by
      ring
    rw [hl, hexp_eq]
    dsimp [z]; push_cast; ring
  have hdphi : deriv (touchardSeries 1 10) z =
      ((1 + (18 + 81) * Real.exp (-1) : ℝ) : ℂ) := by
    rw [deriv_touchardSeries_one_order]
    have hl : (((10 : ℝ) : ℂ) * (2 * z) + ((10 : ℝ) : ℂ) ^ 2 * z ^ 2) *
        Complex.exp (((10 : ℝ) : ℂ) * z) * (Real.exp (-10) : ℂ) =
        (((10 : ℝ) : ℂ) * (2 * z) + ((10 : ℝ) : ℂ) ^ 2 * z ^ 2) *
          (Complex.exp (((10 : ℝ) : ℂ) * z) * (Real.exp (-10) : ℂ)) := by ring
    rw [hl, hexp_eq]
    dsimp [z]; push_cast; ring
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he_gt : (0.36 : ℝ) < Real.exp (-1) := lt_trans (by norm_num) Real.exp_neg_one_gt_d9
  have hden_pos : (0 : ℝ) < 9 / 10 + 81 / 10 * Real.exp (-1) := by positivity
  have hden_ne : touchardSeries 1 10 z ≠ 0 := by
    rw [hphi]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  refine ⟨hz, hden_ne, ?_⟩
  rw [hphi, hdphi]
  have hnum_eq : z * ((1 + (18 + 81) * Real.exp (-1) : ℝ) : ℂ) /
      ((9 / 10 + 81 / 10 * Real.exp (-1) : ℝ) : ℂ) =
      (((9 / 10) * (1 + 99 * Real.exp (-1)) / (9 / 10 + 81 / 10 * Real.exp (-1)) : ℝ) : ℂ) := by
    dsimp [z]; push_cast; ring
  rw [hnum_eq, Complex.ofReal_re, lt_div_iff₀ hden_pos]
  linarith

/-- **Discrepancy 2a (Theorems 3.1 and 4.4, `arXiv:2007.05439v1`).**
With `l = 1`, `m = 10`, `λ = 0`, `α = 4/3`, the `l ≥ 1` branch of Equation (3.15) (with the
extraneous `e^{-m}` factor) holds, yet both `touchardSeries 1 10` violates Equation (1.7) and
`touchardIntegralOp 1 10` violates Equation (1.8) at `z = 9/10 ∈ B(0, 1)`. -/
theorem erratum_extraneous_exp_thm3_1_and_4_4 :
    let l : ℕ := 1
    let m : ℝ := 10
    let lam : ℝ := 0
    let α : ℝ := 4 / 3
    let z : ℂ := 9 / 10
    (1 ≤ l ∧ 0 < m ∧ 1 < α ∧ α ≤ 4 / 3 ∧ 0 ≤ lam ∧ lam < 1) ∧
      Real.exp (-m) *
        ((1 - α * lam) * poissonMoment (l + 1) m +
          (1 - α) * poissonMoment l m) ≤ α - 1 ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      ((1 - (lam : ℂ)) * touchardSeries l m z +
        (lam : ℂ) * z * deriv (touchardSeries l m) z ≠ 0 ∧
        α < (z * deriv (touchardSeries l m) z /
          ((1 - (lam : ℂ)) * touchardSeries l m z +
            (lam : ℂ) * z * deriv (touchardSeries l m) z)).re) ∧
      (deriv (touchardIntegralOp l m) z +
        (lam : ℂ) * z * deriv (deriv (touchardIntegralOp l m)) z ≠ 0 ∧
        α < ((deriv (touchardIntegralOp l m) z +
          z * deriv (deriv (touchardIntegralOp l m)) z) /
          (deriv (touchardIntegralOp l m) z +
            (lam : ℂ) * z * deriv (deriv (touchardIntegralOp l m)) z)).re) := by
  intro l m lam α z
  obtain ⟨hz, hden, hgt⟩ := touchardSeries_one_ten_nine_tenths_re_gt
  refine ⟨by norm_num [l, m, lam, α], ?_, hz, ?_, ?_⟩
  · dsimp [l, m, lam, α]
    rw [poissonMoment_two, poissonMoment_one, Real.exp_neg]
    have hinner : (1 - 4 / 3 * (0 : ℝ)) * (10 ^ 2 + 10) + (1 - 4 / 3) * 10 = 320 / 3 := by
      norm_num
    rw [hinner, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos 10)]
    linarith [exp_ten_gt_20000]
  · simpa [l, m, lam, α, z] using And.intro hden hgt
  · have hz_ne : z ≠ 0 := by dsimp [z]; norm_num
    have h1 := deriv_touchardIntegralOp_of_ne_zero 1 10 hz_ne
    have h2 := deriv_add_mul_deriv_deriv_touchardIntegralOp 1 10 z
    have hd_ne : deriv (touchardIntegralOp 1 10) z ≠ 0 := by
      rw [h1]; exact div_ne_zero hden hz_ne
    have hratio : (deriv (touchardIntegralOp 1 10) z +
        z * deriv (deriv (touchardIntegralOp 1 10)) z) /
        deriv (touchardIntegralOp 1 10) z =
        z * deriv (touchardSeries 1 10) z / touchardSeries 1 10 z := by
      rw [h2, h1, div_div_eq_mul_div, mul_comm (deriv (touchardSeries 1 10) z) z]
    simpa [l, m, lam, α, z, hratio] using And.intro hd_ne hgt

/-- **Discrepancy 2a (Theorem 3.2, Equation (3.17), `arXiv:2007.05439v1`).**
With `l = 1`, `m = 10`, `λ = 0`, `α = 4/3`, the `l ≥ 1` branch of Equation (3.17) (with the
extraneous `e^{-m}` factor) holds, yet `touchardSeries 1 10` violates Equation (1.8) at
`z = 9/10 ∈ B(0, 1)`. -/
theorem erratum_extraneous_exp_thm3_2 :
    let l : ℕ := 1
    let m : ℝ := 10
    let lam : ℝ := 0
    let α : ℝ := 4 / 3
    let z : ℂ := 9 / 10
    (1 ≤ l ∧ 0 < m ∧ 1 < α ∧ α ≤ 4 / 3 ∧ 0 ≤ lam ∧ lam < 1) ∧
      Real.exp (-m) *
        ((1 - α * lam) * poissonMoment (l + 2) m +
          (2 - α * lam - α) * poissonMoment (l + 1) m +
          (1 - α) * poissonMoment l m) ≤ α - 1 ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      deriv (touchardSeries l m) z +
        (lam : ℂ) * z * deriv (deriv (touchardSeries l m)) z ≠ 0 ∧
      α < ((deriv (touchardSeries l m) z + z * deriv (deriv (touchardSeries l m)) z) /
        (deriv (touchardSeries l m) z +
          (lam : ℂ) * z * deriv (deriv (touchardSeries l m)) z)).re := by
  intro l m lam α z
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [z]
  refine ⟨by norm_num [l, m, lam, α], ?_, hz, ?_⟩
  · dsimp [l, m, lam, α]
    rw [poissonMoment_three, poissonMoment_two, poissonMoment_one, Real.exp_neg]
    have hinner : (1 - 4 / 3 * (0 : ℝ)) * (10 ^ 3 + 3 * 10 ^ 2 + 10) +
        (2 - 4 / 3 * 0 - 4 / 3) * (10 ^ 2 + 10) + (1 - 4 / 3) * 10 = 1380 := by norm_num
    rw [hinner, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos 10)]
    linarith [exp_ten_gt_20000]
  · have hexp_eq := exp_ten_nine_tenths_eq
    have hd1 : deriv (touchardSeries 1 10) z = ((1 + 99 * Real.exp (-1) : ℝ) : ℂ) := by
      rw [deriv_touchardSeries_one_order]
      have hl : (((10 : ℝ) : ℂ) * (2 * z) + ((10 : ℝ) : ℂ) ^ 2 * z ^ 2) *
          Complex.exp (((10 : ℝ) : ℂ) * z) * (Real.exp (-10) : ℂ) =
          (((10 : ℝ) : ℂ) * (2 * z) + ((10 : ℝ) : ℂ) ^ 2 * z ^ 2) *
            (Complex.exp (((10 : ℝ) : ℂ) * z) * (Real.exp (-10) : ℂ)) := by ring
      rw [hl, hexp_eq]
      dsimp [z]; push_cast; ring
    have hd2 : deriv (deriv (touchardSeries 1 10)) z =
        ((1190 * Real.exp (-1) : ℝ) : ℂ) := by
      rw [deriv_deriv_touchardSeries_one_order]
      have hl : (2 * ((10 : ℝ) : ℂ) + 4 * ((10 : ℝ) : ℂ) ^ 2 * z +
          ((10 : ℝ) : ℂ) ^ 3 * z ^ 2) *
          Complex.exp (((10 : ℝ) : ℂ) * z) * (Real.exp (-10) : ℂ) =
          (2 * ((10 : ℝ) : ℂ) + 4 * ((10 : ℝ) : ℂ) ^ 2 * z +
            ((10 : ℝ) : ℂ) ^ 3 * z ^ 2) *
            (Complex.exp (((10 : ℝ) : ℂ) * z) * (Real.exp (-10) : ℂ)) := by ring
      rw [hl, hexp_eq]
      dsimp [z]; push_cast; ring
    have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have he_gt : (0.36 : ℝ) < Real.exp (-1) := lt_trans (by norm_num) Real.exp_neg_one_gt_d9
    have hden_pos : (0 : ℝ) < 1 + 99 * Real.exp (-1) := by positivity
    have hden_ne : deriv (touchardSeries 1 10) z +
        (lam : ℂ) * z * deriv (deriv (touchardSeries 1 10)) z ≠ 0 := by
      rw [hd1]
      simpa [lam] using Complex.ofReal_ne_zero.mpr hden_pos.ne'
    refine ⟨hden_ne, ?_⟩
    have hdiv : (deriv (touchardSeries l m) z + z * deriv (deriv (touchardSeries l m)) z) /
        (deriv (touchardSeries l m) z +
          (lam : ℂ) * z * deriv (deriv (touchardSeries l m)) z) =
        (((1 + 1170 * Real.exp (-1)) / (1 + 99 * Real.exp (-1)) : ℝ) : ℂ) := by
      dsimp [l, m, lam]
      rw [hd1, hd2]
      dsimp [z]; push_cast; ring
    rw [hdiv, Complex.ofReal_re]
    dsimp [α]
    rw [lt_div_iff₀ hden_pos]
    linarith

/-- **Discrepancy 2a (Theorem 4.3, Equation (4.2), `arXiv:2007.05439v1`).**
For `f(z) = -Complex.log (1 - z) ∈ IsDixitPalClass 1 1 (-1)`, with `l = 1, m = 10, λ = 0, α = 4/3`,
the `l ≥ 1` branch of Equation (4.2) holds, `touchardOp 1 10 f` agrees with
`touchardIntegralOp 1 10` on `Metric.ball 0 1`, yet `touchardOp 1 10 f` violates Equation (1.8) at
`z = 9/10 ∈ B(0, 1)`. -/
theorem erratum_extraneous_exp_thm4_3 :
    let τ : ℂ := 1
    let A : ℝ := 1
    let B : ℝ := -1
    let l : ℕ := 1
    let m : ℝ := 10
    let lam : ℝ := 0
    let α : ℝ := 4 / 3
    let f : ℂ → ℂ := fun z ↦ -Complex.log (1 - z)
    let z : ℂ := 9 / 10
    (τ ≠ 0 ∧ -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧ 1 ≤ l ∧ 0 < m ∧
        1 < α ∧ α ≤ 4 / 3 ∧ 0 ≤ lam ∧ lam < 1) ∧
      IsDixitPalClass τ A B f ∧
      (A - B) * ‖τ‖ * Real.exp (-m) *
        ((1 - α * lam) * poissonMoment (l + 1) m +
          (1 - α) * poissonMoment l m) ≤ α - 1 ∧
      Set.EqOn (touchardOp l m f) (touchardIntegralOp l m) (Metric.ball 0 1) ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      deriv (touchardOp l m f) z +
        (lam : ℂ) * z * deriv (deriv (touchardOp l m f)) z ≠ 0 ∧
      α < ((deriv (touchardOp l m f) z + z * deriv (deriv (touchardOp l m f)) z) /
        (deriv (touchardOp l m f) z +
          (lam : ℂ) * z * deriv (deriv (touchardOp l m f)) z)).re := by
  intro τ A B l m lam α f z
  have hf_hd : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (1 / (1 - w)) w := fun w hw ↦ by
    have hslit : 1 - w ∈ slitPlane :=
      one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne hw)
    have hsub : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) w := by
      simpa using (hasDerivAt_id' w).const_sub (1 : ℂ)
    exact ((hsub.clog hslit).neg).congr_deriv (by
      have hne : 1 - w ≠ 0 := slitPlane_ne_zero hslit
      field_simp [hne])
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := fun w hw ↦
    (hf_hd w hw).differentiableAt.differentiableWithinAt
  have hf_norm : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr
      ⟨hf_diff, by simp [f], by simpa using (hf_hd 0 (mem_ball_self one_pos)).deriv⟩
  have hf_dp : IsDixitPalClass τ A B f := by
    rw [show τ = 1 from rfl, show A = 1 from rfl, show B = -(1 : ℝ) from rfl,
      isDixitPalClass_padmanabhan_iff zero_lt_one le_rfl]
    refine ⟨hf_norm, fun w hw ↦ ?_⟩
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w : 1 - w ≠ 0 :=
      slitPlane_ne_zero (one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne hw))
    have h2w_pos : 1 < ‖2 - w‖ := by
      have htri := norm_sub_norm_le (2 : ℂ) w
      rw [norm_ofNat] at htri
      linarith
    have h2w : 2 - w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [(hf_hd w hw).deriv]
    have hadd_eq : 1 / (1 - w) + 1 = (2 - w) / (1 - w) := by
      field_simp; ring
    have hdiv_eq : (1 / (1 - w) - 1) / (1 / (1 - w) + 1) = w / (2 - w) := by
      have hsub_eq : 1 / (1 - w) - 1 = w / (1 - w) := by field_simp; ring
      rw [hadd_eq, hsub_eq, div_div_div_cancel_right₀ h1w]
    rw [hadd_eq]
    refine ⟨div_ne_zero h2w h1w, ?_⟩
    rw [← hadd_eq, hdiv_eq, norm_div, div_lt_one (by linarith)]
    linarith
  have hf_coeff : ∀ k : ℕ, taylorCoeffZero f (k + 2) = 1 / ((k + 2 : ℕ) : ℂ) := fun k ↦ by
    let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else 1 / (n : ℂ)
    have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * w ^ n) (f w) :=
      fun w hw ↦ by
        have hw' : ‖-w‖ < 1 := by rw [norm_neg]; exact mem_ball_zero_iff.mp hw
        have hlog := (Complex.hasSum_taylorSeries_log hw').neg
        rw [← sub_eq_add_neg] at hlog
        refine hlog.congr_fun fun n ↦ ?_
        rcases n with _ | n
        · simp [c]
        · simp only [c, Nat.succ_ne_zero, ↓reduceIte, one_div]
          rw [neg_pow w (n + 1)]
          have hpow : (-1 : ℂ) ^ (n + 1 + 1) * (-1 : ℂ) ^ (n + 1) = -1 := by
            rw [← pow_add, show n + 1 + 1 + (n + 1) = 2 * (n + 1) + 1 by omega,
              pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
          calc ((n + 1 : ℕ) : ℂ)⁻¹ * w ^ (n + 1)
              = -((-1 : ℂ) * w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) := by ring
            _ = -(((-1 : ℂ) ^ (n + 1 + 1) * (-1 : ℂ) ^ (n + 1)) * w ^ (n + 1) /
                  ((n + 1 : ℕ) : ℂ)) := by rw [hpow]
            _ = -((-1 : ℂ) ^ (n + 1 + 1) * ((-1 : ℂ) ^ (n + 1) * w ^ (n + 1)) /
                  ((n + 1 : ℕ) : ℂ)) := by ring
    simpa [c] using taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 2)
  have heqOn : Set.EqOn (touchardOp l m f) (touchardIntegralOp l m) (Metric.ball 0 1) :=
    fun w hw ↦ by
      have h1 := hasSum_touchardOp_sub l m hf_norm hw
      have h2 := hasSum_touchardIntegralOp_sub l m w
      have heq_fun :
          (fun k : ℕ ↦
            ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) *
              Real.exp (-m) : ℝ) : ℂ) * taylorCoeffZero f (k + 2) * w ^ (k + 2)) =
          (fun k : ℕ ↦
            ((((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) /
              (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) * Real.exp (-m) : ℝ) : ℂ) *
              w ^ (k + 2)) := by
        ext k
        rw [hf_coeff k]
        push_cast
        field_simp
      rw [heq_fun] at h1
      exact sub_left_inj.mp (h1.unique h2)
  have hex := erratum_extraneous_exp_thm3_1_and_4_4
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := hex.2.2.1
  have hL := hex.2.2.2.2
  refine ⟨by norm_num [τ, A, B, l, m, α, lam], hf_dp, ?_, heqOn, hz, ?_⟩
  · dsimp [τ, A, B, l, m, lam, α]
    rw [norm_one, poissonMoment_two, poissonMoment_one, Real.exp_neg]
    have hinner : (1 - (-1 : ℝ)) * 1 * ((1 - 4 / 3 * (0 : ℝ)) * (10 ^ 2 + 10) +
        (1 - 4 / 3) * 10) = 640 / 3 := by norm_num
    have hmul_eq : (1 - (-1 : ℝ)) * 1 * (Real.exp 10)⁻¹ *
        ((1 - 4 / 3 * (0 : ℝ)) * (10 ^ 2 + 10) + (1 - 4 / 3) * 10) =
        (640 / 3 : ℝ) / Real.exp 10 := by
      rw [mul_assoc _ (Real.exp 10)⁻¹ _, mul_comm (Real.exp 10)⁻¹ _, ← mul_assoc, hinner,
        ← div_eq_mul_inv]
    rw [hmul_eq, div_le_iff₀ (Real.exp_pos 10)]
    linarith [exp_ten_gt_20000]
  · have hev : touchardOp l m f =ᶠ[𝓝 z] touchardIntegralOp l m :=
      heqOn.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hd1 : deriv (touchardOp l m f) z = deriv (touchardIntegralOp l m) z := hev.deriv_eq
    have hev_d : deriv (touchardOp l m f) =ᶠ[𝓝 z] deriv (touchardIntegralOp l m) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (heqOn.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
    have hd2 : deriv (deriv (touchardOp l m f)) z =
        deriv (deriv (touchardIntegralOp l m)) z := hev_d.deriv_eq
    rw [hd1, hd2]
    exact hL

end ExtraneousExpErrata

/-! ### Discrepancy 2b: Upper bounds on $\alpha$ even at $\ell = 0$ (Theorems 3.1, 3.2, 4.4) -/

section LZeroUpperBoundErrata

private lemma c_forty_bounds :
    (1 - 1 / (10 ^ 12 : ℝ) < 1 - Real.exp (-40)) ∧
      (1 - Real.exp (-40) < 1) ∧
      (0 < 1 - Real.exp (-40)) := by
  have he_pos : 0 < Real.exp (-40) := Real.exp_pos (-40)
  have he_lt : Real.exp (-40) < 1 / (10 ^ 12 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 40) (by norm_num)]
    linarith [exp_forty_gt_10_pow_12]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma touchardSeries_zero_forty_deriv_zero_exists :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, deriv (touchardSeries 0 40) z = 0 := by
  let c : ℝ := 1 - Real.exp (-40)
  obtain ⟨hc_gt, hc_lt, hc_pos⟩ := c_forty_bounds
  have hlog36_eq : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by
    have hmul : (36 : ℝ) = 2 ^ 2 * 3 ^ 2 := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog36_lo : (3.5835 : ℝ) < Real.log 36 := by
    rw [hlog36_eq]; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hlog36_hi : Real.log 36 < (3.5836 : ℝ) := by
    rw [hlog36_eq]; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  let zc : ℂ := ((1 - Real.log 36 / 40 : ℝ) : ℂ) + ((Real.pi / 40 : ℝ) : ℂ) * I
  let r : ℝ := 1 / 40
  let s : Set ℂ := Metric.closedBall zc r
  let T : ℂ → ℂ := fun z ↦
    1 + (Complex.log ((c : ℂ) / (1 + (40 : ℂ) * z)) + (Real.pi : ℂ) * I) / (40 : ℂ)
  have hzc_re : zc.re = 1 - Real.log 36 / 40 := by
    simp only [zc, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hzc_im : zc.im = Real.pi / 40 := by
    simp only [zc, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    ring
  have hr_eq : r = 1 / 40 := rfl
  have hs_sub : s ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    have hd : ‖z - zc‖ ≤ 1 / 40 := by simpa [hr_eq] using mem_closedBall_iff_norm.mp hz
    have hre_diff : |z.re - zc.re| ≤ 1 / 40 := (Complex.abs_re_le_norm (z - zc)).trans hd
    have him_diff : |z.im - zc.im| ≤ 1 / 40 := (Complex.abs_im_le_norm (z - zc)).trans hd
    have hz_re_lo : (0.885 : ℝ) < z.re := by linarith [(abs_le.mp hre_diff).1, hzc_re]
    have hz_re_hi : z.re < (0.936 : ℝ) := by linarith [(abs_le.mp hre_diff).2, hzc_re]
    have hz_im_lo : (-0.126 : ℝ) < z.im := by
      linarith [(abs_le.mp him_diff).1, hzc_im, Real.pi_gt_three]
    have hz_im_hi : z.im < (0.126 : ℝ) := by
      linarith [(abs_le.mp him_diff).2, hzc_im, Real.pi_lt_four]
    rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' one_pos, one_pow, Complex.normSq_apply]
    nlinarith
  have hs_re : ∀ z ∈ s, (36.4 : ℝ) < (1 + (40 : ℂ) * z).re := fun z hz ↦ by
    have hd : ‖z - zc‖ ≤ 1 / 40 := by simpa [hr_eq] using mem_closedBall_iff_norm.mp hz
    have hre_diff : |z.re - zc.re| ≤ 1 / 40 := (Complex.abs_re_le_norm (z - zc)).trans hd
    have hz_re_lo : (0.885 : ℝ) < z.re := by linarith [(abs_le.mp hre_diff).1, hzc_re]
    have h140 : (1 + (40 : ℂ) * z).re = 1 + 40 * z.re := by
      rw [Complex.add_re, Complex.one_re, Complex.mul_re, show (40 : ℂ).re = 40 from rfl,
        show (40 : ℂ).im = 0 from rfl]
      ring
    rw [h140]
    linarith
  have hs_slit : ∀ z ∈ s, (c : ℂ) / (1 + (40 : ℂ) * z) ∈ Complex.slitPlane := fun z hz ↦ by
    have hre := hs_re z hz
    have hw_ne : 1 + (40 : ℂ) * z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; linarith
    have hns_pos : 0 < Complex.normSq (1 + (40 : ℂ) * z) := Complex.normSq_pos.mpr hw_ne
    have hquot_re : 0 < ((c : ℂ) / (1 + (40 : ℂ) * z)).re := by
      rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      exact div_pos (mul_pos hc_pos (by linarith)) hns_pos
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hquot_re)
  have hT_deriv : ∀ z ∈ s, HasDerivAt T (-1 / (1 + (40 : ℂ) * z)) z := fun z hz ↦ by
    have hre := hs_re z hz
    have hw_ne : 1 + (40 : ℂ) * z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; linarith
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hd_lin : HasDerivAt (fun w : ℂ ↦ 1 + (40 : ℂ) * w) 40 z := by
      simpa using ((hasDerivAt_id' z).const_mul (40 : ℂ)).const_add 1
    have hd_div : HasDerivAt (fun w : ℂ ↦ (c : ℂ) / (1 + (40 : ℂ) * w))
        (-(c : ℂ) * 40 / (1 + (40 : ℂ) * z) ^ 2) z := by
      simpa using (hasDerivAt_const z (c : ℂ)).fun_div hd_lin hw_ne
    have hd_log := hd_div.clog (hs_slit z hz)
    have hd_T := (hasDerivAt_const z (1 : ℂ)).fun_add
      ((hd_log.add_const ((Real.pi : ℂ) * I)).div_const (40 : ℂ))
    refine hd_T.congr_deriv ?_
    field_simp [hc_ne, hw_ne]
    ring
  let K : ℝ≥0 := ⟨1 / 36, by norm_num⟩
  have hK_lt : K < 1 := by change (1 / 36 : ℝ) < 1; norm_num
  have hT_lip : LipschitzOnWith K T s := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_closedBall zc r)
      (fun z hz ↦ (hT_deriv z hz).hasDerivWithinAt) fun z hz ↦ ?_
    rw [← NNReal.coe_le_coe]
    change ‖-1 / (1 + (40 : ℂ) * z)‖ ≤ (1 / 36 : ℝ)
    have hnorm36 : (36 : ℝ) ≤ ‖1 + (40 : ℂ) * z‖ :=
      (by linarith [hs_re z hz] : (36 : ℝ) ≤ (1 + (40 : ℂ) * z).re).trans (Complex.re_le_norm _)
    rw [norm_div, norm_neg, norm_one, one_div, inv_le_comm₀ (by linarith) (by norm_num),
      one_div, inv_inv]
    exact hnorm36
  have hzc_mem : zc ∈ s := mem_closedBall_self (by norm_num [r])
  have hTzc_norm : ‖T zc - zc‖ ≤ 3 / 800 := by
    have hw_ne : 1 + (40 : ℂ) * zc ≠ 0 := by
      have hre := hs_re zc hzc_mem
      intro h0; rw [h0, Complex.zero_re] at hre; linarith
    have hq_ne : (c : ℂ) / (1 + (40 : ℂ) * zc) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne') hw_ne
    have hlog_add : (Real.log 36 : ℂ) + Complex.log ((c : ℂ) / (1 + (40 : ℂ) * zc)) =
        Complex.log ((36 : ℂ) * ((c : ℂ) / (1 + (40 : ℂ) * zc))) := by
      simpa using (Complex.log_ofReal_mul (show (0 : ℝ) < 36 by norm_num) hq_ne).symm
    have hdiff_eq : T zc - zc =
        Complex.log ((36 : ℂ) * ((c : ℂ) / (1 + (40 : ℂ) * zc))) / (40 : ℂ) := by
      have hzc_eq : zc = 1 + (-(Real.log 36 : ℂ) + (Real.pi : ℂ) * I) / (40 : ℂ) := by
        dsimp [zc]; push_cast; ring
      calc T zc - zc
          = (Complex.log ((c : ℂ) / (1 + (40 : ℂ) * zc)) + (Real.pi : ℂ) * I) / (40 : ℂ) -
              (-(Real.log 36 : ℂ) + (Real.pi : ℂ) * I) / (40 : ℂ) := by
              nth_rw 2 [hzc_eq]; dsimp [T]; ring
        _ = ((Real.log 36 : ℂ) + Complex.log ((c : ℂ) / (1 + (40 : ℂ) * zc))) / (40 : ℂ) := by
              ring
        _ = Complex.log ((36 : ℂ) * ((c : ℂ) / (1 + (40 : ℂ) * zc))) / (40 : ℂ) := by
              rw [hlog_add]
    let w : ℂ := (36 : ℂ) * ((c : ℂ) / (1 + (40 : ℂ) * zc)) - 1
    have hw_eq : (36 : ℂ) * ((c : ℂ) / (1 + (40 : ℂ) * zc)) = 1 + w := by dsimp [w]; ring
    have hw_num : w = (((36 * c : ℝ) : ℂ) - (1 + (40 : ℂ) * zc)) / (1 + (40 : ℂ) * zc) := by
      dsimp [w]; field_simp [hw_ne]; push_cast; ring
    have hnum_sq : Complex.normSq (((36 * c : ℝ) : ℂ) - (1 + (40 : ℂ) * zc)) < (3.5 : ℝ) ^ 2 := by
      have hre_num : (((36 * c : ℝ) : ℂ) - (1 + (40 : ℂ) * zc)).re =
          36 * c - (41 - Real.log 36) := by
        rw [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.one_re, Complex.mul_re,
          show (40 : ℂ).re = 40 from rfl, show (40 : ℂ).im = 0 from rfl, hzc_re]
        ring
      have him_num : (((36 * c : ℝ) : ℂ) - (1 + (40 : ℂ) * zc)).im = -Real.pi := by
        rw [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im,
          show (40 : ℂ).re = 40 from rfl, show (40 : ℂ).im = 0 from rfl, hzc_im]
        ring
      have hre_abs : |36 * c - (41 - Real.log 36)| < 1.42 := by
        rw [abs_lt]; constructor <;> linarith
      have him_abs : |-Real.pi| < 3.15 := by
        rw [abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_d2]
      rw [Complex.normSq_apply, hre_num, him_num]
      nlinarith [sq_abs (36 * c - (41 - Real.log 36)), sq_abs (-Real.pi),
        abs_nonneg (36 * c - (41 - Real.log 36)), abs_nonneg (-Real.pi)]
    have hnum_lt : ‖((36 * c : ℝ) : ℂ) - (1 + (40 : ℂ) * zc)‖ < 3.5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.5), Complex.norm_def]
      exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) hnum_sq
    have hden_gt : (35 : ℝ) < ‖1 + (40 : ℂ) * zc‖ :=
      lt_of_lt_of_le (by linarith [hs_re zc hzc_mem]) (Complex.re_le_norm _)
    have hw_lt : ‖w‖ ≤ 1 / 10 := by
      rw [hw_num, norm_div, div_le_iff₀ (by linarith)]
      linarith
    have hlog_le : ‖Complex.log (1 + w)‖ ≤ 3 / 20 := by
      have hbd := Complex.norm_log_one_add_half_le_self (hw_lt.trans (by norm_num))
      linarith
    rw [hdiff_eq, hw_eq, norm_div, show (40 : ℂ) = ((40 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    linarith
  have hmaps : Set.MapsTo T s s := fun z hz ↦ by
    rw [mem_closedBall_iff_norm]
    have hlip : ‖T z - T zc‖ ≤ (1 / 36 : ℝ) * ‖z - zc‖ := by
      have hd := hT_lip.dist_le_mul z hz zc hzc_mem
      have hKeq : (K : ℝ) = 1 / 36 := rfl
      simpa [dist_eq_norm, hKeq] using hd
    have hle : ‖z - zc‖ ≤ 1 / 40 := mem_closedBall_iff_norm.mp hz
    have h1 : ‖T z - T zc‖ ≤ (1 / 36 : ℝ) * (1 / 40) :=
      hlip.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
    calc ‖T z - zc‖
        = ‖(T z - T zc) + (T zc - zc)‖ := by ring_nf
      _ ≤ ‖T z - T zc‖ + ‖T zc - zc‖ := norm_add_le _ _
      _ ≤ (1 / 36 : ℝ) * (1 / 40) + 3 / 800 := add_le_add h1 hTzc_norm
      _ ≤ r := by norm_num [r]
  have hcontr : ContractingWith K (hmaps.restrict T s s) := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (T x.1) (T y.1) ≤ (K : ℝ) * dist x.1 y.1
    exact hT_lip.dist_le_mul x.1 x.2 y.1 y.2
  obtain ⟨zstar, hzstar_mem, hfix, -, -⟩ :=
    hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hzc_mem (edist_ne_top _ _)
  refine ⟨zstar, hs_sub hzstar_mem, ?_⟩
  have hre := hs_re zstar hzstar_mem
  have hw_ne : 1 + (40 : ℂ) * zstar ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; linarith
  have hlog_ne : (c : ℂ) / (1 + (40 : ℂ) * zstar) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne') hw_ne
  have hfix' : (40 : ℂ) * zstar - 40 =
      Complex.log ((c : ℂ) / (1 + (40 : ℂ) * zstar)) + (Real.pi : ℂ) * I := by
    have hT : T zstar = zstar := hfix
    dsimp [T] at hT
    linear_combination -40 * hT
  have hexp_eq : Complex.exp ((40 : ℂ) * zstar - 40) = -((c : ℂ) / (1 + (40 : ℂ) * zstar)) := by
    rw [hfix', Complex.exp_add, Complex.exp_log hlog_ne, Complex.exp_pi_mul_I]
    ring
  have hexp_split : Complex.exp ((40 : ℂ) * zstar) * (Real.exp (-40) : ℂ) =
      -((c : ℂ) / (1 + (40 : ℂ) * zstar)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← hexp_eq]
    congr 1; push_cast; ring
  rw [deriv_touchardSeries_zero_order]
  have hc_sub : (1 : ℂ) - (Real.exp (-40) : ℂ) = (c : ℂ) := by
    dsimp [c]; push_cast; ring
  calc (1 : ℂ) + ((Complex.exp ((40 : ℂ) * zstar) - 1) +
        (40 : ℂ) * zstar * Complex.exp ((40 : ℂ) * zstar)) * (Real.exp (-40) : ℂ)
      = (1 - (Real.exp (-40) : ℂ)) +
          (1 + (40 : ℂ) * zstar) * (Complex.exp ((40 : ℂ) * zstar) * (Real.exp (-40) : ℂ)) := by
          ring
    _ = (c : ℂ) + (1 + (40 : ℂ) * zstar) * (-((c : ℂ) / (1 + (40 : ℂ) * zstar))) := by
          rw [hc_sub, hexp_split]
    _ = 0 := by field_simp [hw_ne]; ring

/-- **Discrepancy 2b (Theorems 3.1 and 3.2, Equations (3.15) and (3.17), `arXiv:2007.05439v1`,
`l = 0`).**
Even when `l = 0` (where the `e^{-m}` issue does not occur), at `m = 40`, `λ = 9/10`, `α = 4/3`,
both Equations (3.15) and (3.17) hold strictly (`< α - 1`), yet `touchardSeries 0 40` has a
critical point in `Metric.ball 0 1` and therefore `¬ IsSchlicht (touchardSeries 0 40)`. -/
theorem erratum_l_zero_thm3_1_and_3_2_not_isSchlicht :
    let m : ℝ := 40
    let lam : ℝ := 9 / 10
    let α : ℝ := 4 / 3
    (0 < m ∧ 1 < α ∧ α ≤ 4 / 3 ∧ 0 ≤ lam ∧ lam < 1) ∧
      Real.exp (-m) * ((1 - α * lam) * (m * Real.exp m) + (1 - α) * (Real.exp m - 1)) ≤
        α - 1 ∧
      Real.exp (-m) *
        ((1 - α * lam) * ((m ^ 2 + m) * Real.exp m) +
          (2 - α * lam - α) * (m * Real.exp m) +
          (1 - α) * (Real.exp m - 1)) ≤ α - 1 ∧
      ¬ IsSchlicht (touchardSeries 0 m) := by
  intro m lam α
  have hexp_mul : Real.exp (-m) * Real.exp m = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_lt : Real.exp (-m) < 1 := Real.exp_lt_one_iff.mpr (by norm_num [m])
  refine ⟨by norm_num [m, lam, α], ?_, ?_, ?_⟩
  · rw [exp_neg_mul_c1_zero_eq]
    dsimp [m, lam, α]
    linarith
  · have hsimp : Real.exp (-m) *
        ((1 - α * lam) * ((m ^ 2 + m) * Real.exp m) +
          (2 - α * lam - α) * (m * Real.exp m) +
          (1 - α) * (Real.exp m - 1)) =
        (1 - α * lam) * (m ^ 2 + m) + (2 - α * lam - α) * m +
          (1 - α) * (1 - Real.exp (-m)) := by
      calc Real.exp (-m) *
            ((1 - α * lam) * ((m ^ 2 + m) * Real.exp m) +
              (2 - α * lam - α) * (m * Real.exp m) +
              (1 - α) * (Real.exp m - 1))
          = (1 - α * lam) * (m ^ 2 + m) * (Real.exp (-m) * Real.exp m) +
              (2 - α * lam - α) * m * (Real.exp (-m) * Real.exp m) +
              (1 - α) * (Real.exp (-m) * Real.exp m - Real.exp (-m)) := by ring
        _ = (1 - α * lam) * (m ^ 2 + m) + (2 - α * lam - α) * m +
              (1 - α) * (1 - Real.exp (-m)) := by rw [hexp_mul]; ring
    rw [hsimp]
    dsimp [m, lam, α]
    linarith
  · intro hs
    obtain ⟨z, hz, hdz⟩ := touchardSeries_zero_forty_deriv_zero_exists
    exact TauCeti.deriv_ne_zero_of_injOn (differentiableOn_touchardSeries 0 40) isOpen_ball
      hs.injOn hz hdz

private lemma re_div_forty_gt {c t : ℝ}
    (hc_gt : 1 - 1 / (10 ^ 12 : ℝ) < c) (hc_lt : c < 1)
    (ht_gt : (1 / 33.12 : ℝ) < t) (ht_lt : t < (1 / 33.11 : ℝ)) (ht_pos : 0 < t) :
    let N : ℂ := ((c - 37.5 * t : ℝ) : ℂ) + ((-Real.pi * t : ℝ) : ℂ) * I
    let D : ℂ := ((c - 33.85 * t : ℝ) : ℂ) + ((-0.9 * Real.pi * t : ℝ) : ℂ) * I
    D ≠ 0 ∧ (4 / 3 : ℝ) < (N / D).re := by
  intro N D
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hD_re_eq : D.re = c - 33.85 * t := by simp [D]
  have hD_im_eq : D.im = -0.9 * Real.pi * t := by simp [D]
  have hN_re_eq : N.re = c - 37.5 * t := by simp [N]
  have hN_im_eq : N.im = -Real.pi * t := by simp [N]
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    rw [hD_im_eq, Complex.zero_im] at him
    nlinarith [Real.pi_pos]
  refine ⟨hD_ne, ?_⟩
  rw [Complex.div_re, hN_re_eq, hD_re_eq, hN_im_eq, hD_im_eq]
  have hns_eq : Complex.normSq D = (c - 33.85 * t) ^ 2 + (-0.9 * Real.pi * t) ^ 2 := by
    rw [Complex.normSq_apply, hD_re_eq, hD_im_eq]; ring
  rw [hns_eq, ← add_div]
  have hns_pos : 0 < (c - 33.85 * t) ^ 2 + (-0.9 * Real.pi * t) ^ 2 := by
    have hsq_pos : 0 < (-0.9 * Real.pi * t) ^ 2 :=
      sq_pos_of_ne_zero (by nlinarith [Real.pi_pos])
    linarith [sq_nonneg (c - 33.85 * t)]
  rw [lt_div_iff₀ hns_pos]
  have hN_re_bnd : c - 37.5 * t < -0.132 := by linarith
  have hD_re_hi : c - 33.85 * t < -0.0220 := by linarith
  have hD_re_lo : -0.0224 < c - 33.85 * t := by linarith
  have hnum_lo : 0.01100 < (c - 37.5 * t) * (c - 33.85 * t) +
      (-Real.pi * t) * (-0.9 * Real.pi * t) := by
    have h1 : 0.002904 < (c - 37.5 * t) * (c - 33.85 * t) := by nlinarith
    have h2 : 0.008096 < (-Real.pi * t) * (-0.9 * Real.pi * t) := by
      have hpt : (3.1415 : ℝ) * (1 / 33.12 : ℝ) < Real.pi * t := by nlinarith
      nlinarith
    linarith
  have hden_hi : (c - 33.85 * t) ^ 2 + (-0.9 * Real.pi * t) ^ 2 < 0.00780 := by
    have h1 : (c - 33.85 * t) ^ 2 < 0.000502 := by nlinarith
    have h2 : (-0.9 * Real.pi * t) ^ 2 < 0.007294 := by
      have hpt_pos : 0 < Real.pi * t := mul_pos Real.pi_pos ht_pos
      have hpt : Real.pi * t < (3.1416 : ℝ) * (1 / 33.11 : ℝ) := by nlinarith
      nlinarith
    linarith
  linarith

/-- **Discrepancy 2b (Theorems 3.1 and 4.4, `arXiv:2007.05439v1`, `l = 0`, explicit analytic
counterexample).**
At `l = 0, m = 40, λ = 9/10, α = 4/3`, Equation (3.15) holds strictly, yet at the explicit point
`z = 73/80 + (π/40) i ∈ B(0, 1)`, both `touchardSeries 0 40` violates Equation (1.7) and
`touchardIntegralOp 0 40` violates Equation (1.8). -/
theorem erratum_l_zero_thm3_1_and_4_4_analytic_gt :
    let m : ℝ := 40
    let lam : ℝ := 9 / 10
    let α : ℝ := 4 / 3
    let z : ℂ := (73 / 80 : ℂ) + ((Real.pi / 40 : ℝ) : ℂ) * I
    (0 < m ∧ 1 < α ∧ α ≤ 4 / 3 ∧ 0 ≤ lam ∧ lam < 1) ∧
      Real.exp (-m) * ((1 - α * lam) * (m * Real.exp m) + (1 - α) * (Real.exp m - 1)) ≤
        α - 1 ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      ((1 - (lam : ℂ)) * touchardSeries 0 m z +
        (lam : ℂ) * z * deriv (touchardSeries 0 m) z ≠ 0 ∧
        α < (z * deriv (touchardSeries 0 m) z /
          ((1 - (lam : ℂ)) * touchardSeries 0 m z +
            (lam : ℂ) * z * deriv (touchardSeries 0 m) z)).re) ∧
      (deriv (touchardIntegralOp 0 m) z +
        (lam : ℂ) * z * deriv (deriv (touchardIntegralOp 0 m)) z ≠ 0 ∧
        α < ((deriv (touchardIntegralOp 0 m) z +
          z * deriv (deriv (touchardIntegralOp 0 m)) z) /
          (deriv (touchardIntegralOp 0 m) z +
            (lam : ℂ) * z * deriv (deriv (touchardIntegralOp 0 m)) z)).re) := by
  intro m lam α z
  obtain ⟨hc_gt, hc_lt, -⟩ := c_forty_bounds
  obtain ⟨ht_gt, ht_lt⟩ := exp_neg_seven_halves_bounds
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' one_pos, one_pow, Complex.normSq_apply]
    have hre : z.re = 73 / 80 := by dsimp [z]; simp
    have him : z.im = Real.pi / 40 := by dsimp [z]; simp
    rw [hre, him]
    nlinarith
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0
    dsimp [z] at this
    simp at this
  let c : ℝ := 1 - Real.exp (-40)
  let t : ℝ := Real.exp (-7 / 2)
  have hexp_eq : Complex.exp (((40 : ℝ) : ℂ) * z) * (Real.exp (-40) : ℂ) = -(t : ℂ) := by
    have h40z : ((40 : ℝ) : ℂ) * z = ((73 / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * I := by
      dsimp [z]; push_cast; ring
    rw [h40z, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    have he : (Real.exp (73 / 2) : ℂ) * (Real.exp (-40) : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 1; norm_num [t]
    linear_combination -he
  have hphi : touchardSeries 0 40 z = z * ((c - t : ℝ) : ℂ) := by
    rw [touchardSeries_zero_order]
    have h1 : z + z * (Complex.exp (((40 : ℝ) : ℂ) * z) - 1) * (Real.exp (-40) : ℂ) =
        z * ((1 - (Real.exp (-40) : ℂ)) +
          Complex.exp (((40 : ℝ) : ℂ) * z) * (Real.exp (-40) : ℂ)) := by ring
    rw [h1, hexp_eq]
    dsimp [c]; push_cast; ring
  have hdphi : deriv (touchardSeries 0 40) z =
      ((c - 37.5 * t : ℝ) : ℂ) + ((-Real.pi * t : ℝ) : ℂ) * I := by
    rw [deriv_touchardSeries_zero_order]
    have h1 : 1 + ((Complex.exp (((40 : ℝ) : ℂ) * z) - 1) +
        ((40 : ℝ) : ℂ) * z * Complex.exp (((40 : ℝ) : ℂ) * z)) * (Real.exp (-40) : ℂ) =
        (1 - (Real.exp (-40) : ℂ)) +
          (1 + ((40 : ℝ) : ℂ) * z) *
            (Complex.exp (((40 : ℝ) : ℂ) * z) * (Real.exp (-40) : ℂ)) := by ring
    rw [h1, hexp_eq]
    dsimp [z, c]; push_cast; ring
  let N : ℂ := ((c - 37.5 * t : ℝ) : ℂ) + ((-Real.pi * t : ℝ) : ℂ) * I
  let D : ℂ := ((c - 33.85 * t : ℝ) : ℂ) + ((-0.9 * Real.pi * t : ℝ) : ℂ) * I
  obtain ⟨hD_ne, hre_gt⟩ := re_div_forty_gt hc_gt hc_lt ht_gt ht_lt (Real.exp_pos (-7 / 2))
  change D ≠ 0 at hD_ne
  change (4 / 3 : ℝ) < (N / D).re at hre_gt
  have hden_eq : (1 - (lam : ℂ)) * touchardSeries 0 40 z +
      (lam : ℂ) * z * deriv (touchardSeries 0 40) z = z * D := by
    rw [hphi, hdphi]
    dsimp [lam, D]; push_cast; ring
  have hden_ne : (1 - (lam : ℂ)) * touchardSeries 0 40 z +
      (lam : ℂ) * z * deriv (touchardSeries 0 40) z ≠ 0 := by
    rw [hden_eq]
    exact mul_ne_zero hz_ne hD_ne
  have hratio_eq : z * deriv (touchardSeries 0 40) z /
      ((1 - (lam : ℂ)) * touchardSeries 0 40 z +
        (lam : ℂ) * z * deriv (touchardSeries 0 40) z) = N / D := by
    rw [hden_eq, hdphi]
    change z * N / (z * D) = N / D
    rw [mul_div_mul_left _ _ hz_ne]
  have hc1_le : Real.exp (-m) *
      ((1 - α * lam) * (m * Real.exp m) + (1 - α) * (Real.exp m - 1)) ≤ α - 1 :=
    (erratum_l_zero_thm3_1_and_3_2_not_isSchlicht).2.1
  have hm_eq : m = 40 := rfl
  have hα_eq : α = 4 / 3 := rfl
  refine ⟨by norm_num [m, lam, α], hc1_le, hz, ?_, ?_⟩
  · rw [hm_eq, hratio_eq, hα_eq]
    exact ⟨hden_ne, hre_gt⟩
  · have hL2 := deriv_add_mul_deriv_deriv_touchardIntegralOp 0 40 z
    have h1 : z * deriv (touchardIntegralOp 0 40) z = touchardSeries 0 40 z :=
      mul_deriv_touchardIntegralOp 0 40 z
    have hL_den_eq : z * (deriv (touchardIntegralOp 0 40) z +
        (lam : ℂ) * z * deriv (deriv (touchardIntegralOp 0 40)) z) =
        (1 - (lam : ℂ)) * touchardSeries 0 40 z +
          (lam : ℂ) * z * deriv (touchardSeries 0 40) z := by
      linear_combination (1 - (lam : ℂ)) * h1 + (lam : ℂ) * z * hL2
    have hL_den_ne : deriv (touchardIntegralOp 0 40) z +
        (lam : ℂ) * z * deriv (deriv (touchardIntegralOp 0 40)) z ≠ 0 := by
      intro h0
      apply hden_ne
      rw [← hL_den_eq, h0, mul_zero]
    have hL_ratio : (deriv (touchardIntegralOp 0 40) z +
        z * deriv (deriv (touchardIntegralOp 0 40)) z) /
        (deriv (touchardIntegralOp 0 40) z +
          (lam : ℂ) * z * deriv (deriv (touchardIntegralOp 0 40)) z) = N / D := by
      rw [hL2]
      calc deriv (touchardSeries 0 40) z /
            (deriv (touchardIntegralOp 0 40) z +
              (lam : ℂ) * z * deriv (deriv (touchardIntegralOp 0 40)) z)
          = (z * deriv (touchardSeries 0 40) z) /
              (z * (deriv (touchardIntegralOp 0 40) z +
                (lam : ℂ) * z * deriv (deriv (touchardIntegralOp 0 40)) z)) := by
              rw [mul_div_mul_left _ _ hz_ne]
        _ = N / D := by rw [hL_den_eq, ← hratio_eq]
    rw [hm_eq, hL_ratio, hα_eq]
    exact ⟨hL_den_ne, hre_gt⟩

end LZeroUpperBoundErrata

/-! ### Discrepancy 3: Theorem 4.3 (Equation (4.2)) -/

section Theorem43Errata

/-- **Discrepancy 3a (Theorem 4.3, Equation (4.2), `arXiv:2007.05439v1`, missing
`f ∈ \mathcal{V}`).**
With `τ = 1, A = 1/20, B = 0, l = 0, m = 1, λ = 0, α = 4/3`, the function
`f(z) = z - (1/40) z^2` belongs to `IsDixitPalClass 1 (1/20) 0` and satisfies Equation (4.2), yet
its image `touchardOp 0 1 f` has a negative second Taylor coefficient and hence fails
`IsPositiveCoeffAnalytic`. -/
theorem erratum_thm4_3_missing_positive_coeff :
    let τ : ℂ := 1
    let A : ℝ := 1 / 20
    let B : ℝ := 0
    let l : ℕ := 0
    let m : ℝ := 1
    let lam : ℝ := 0
    let α : ℝ := 4 / 3
    let f : ℂ → ℂ := fun z ↦ z - (1 / 40 : ℂ) * z ^ 2
    (τ ≠ 0 ∧ -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧ 0 < m ∧
        1 < α ∧ α ≤ 4 / 3 ∧ 0 ≤ lam ∧ lam < 1) ∧
      IsDixitPalClass τ A B f ∧
      (A - B) * ‖τ‖ * Real.exp (-m) *
        ((1 - α * lam) * (m * Real.exp m) + (1 - α) * (Real.exp m - 1)) ≤ α - 1 ∧
      ¬ IsPositiveCoeffAnalytic (touchardOp l m f) := by
  intro τ A B l m lam α f
  have hf_eq : f = fun w : ℂ ↦ w + ((-1 / 40 : ℝ) : ℂ) * w ^ 2 := by
    ext w; dsimp [f]; push_cast; ring
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    rw [hf_eq]
    intro w _
    exact (hasDerivAt_quad (-1 / 40) w).differentiableAt.differentiableWithinAt
  have hf_norm : IsNormalizedAnalytic f := by
    rw [hf_eq]
    refine isNormalizedAnalytic_iff.mpr ⟨by simpa [hf_eq] using hf_diff, by simp, ?_⟩
    simpa using deriv_quad (-1 / 40) 0
  have hf_dp : IsDixitPalClass τ A B f := by
    rw [isDixitPalClass_iff]
    refine ⟨hf_norm, one_ne_zero, by norm_num [B], by norm_num [A, B], by norm_num [A],
      fun z hz ↦ ?_⟩
    have hdz : deriv f z = 1 - (1 / 20 : ℂ) * z := by
      rw [hf_eq, deriv_quad]; push_cast; ring
    rw [hdz]
    dsimp [τ, A, B]
    simp only [sub_zero, mul_one, zero_mul]
    rw [show (1 - (1 / 20 : ℂ) * z - 1 : ℂ) = -(((1 / 20 : ℝ) : ℂ) * z) by push_cast; ring,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    linarith
  refine ⟨by norm_num [τ, A, B, m, α, lam], hf_dp, ?_, ?_⟩
  · rw [mul_assoc ((A - B) * ‖τ‖), exp_neg_mul_c1_zero_eq]
    dsimp [τ, A, B, m, lam, α]
    rw [norm_one]
    have he_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
    have he_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · intro hpos
    have hre := hpos.taylorCoeffZero_re_nonneg (n := 2) le_rfl
    have htc := taylorCoeffZero_touchardOp_add_two 0 1 hf_diff 0
    have hfq : taylorCoeffZero f 2 = ((-1 / 40 : ℝ) : ℂ) := by
      rw [hf_eq]
      simpa using taylorCoeffZero_quad_add_two (-1 / 40) 0
    rw [htc, hfq, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have he_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
    have hcoeff_neg :
        (((0 + 1 : ℕ) : ℝ) ^ 0 * (1 : ℝ) ^ (0 + 1) / ((0 + 1).factorial : ℝ) * Real.exp (-1)) *
          (-1 / 40 : ℝ) < 0 := by
      norm_num; linarith
    linarith

/-- **Discrepancy 3b (Theorem 4.3, Equation (4.2), `arXiv:2007.05439v1`, necessity direction
fails).**
Even restricting to `f ∈ IsDixitPalClass τ A B ∩ IsPositiveCoeffAnalytic`, the `→` direction of
Theorem 4.3 fails: for `f = id`, `τ = 100, A = 1, B = -1, l = 0, m = 1, λ = 0, α = 4/3`,
`touchardOp 0 1 id = id` belongs to `IsSchlicht ∩ IsPositiveCoeffAnalytic` and satisfies the
convexity criterion `< α` everywhere on `Metric.ball 0 1`, yet Equation (4.2) fails. -/
theorem erratum_thm4_3_only_if_fails :
    let τ : ℂ := 100
    let A : ℝ := 1
    let B : ℝ := -1
    let l : ℕ := 0
    let m : ℝ := 1
    let lam : ℝ := 0
    let α : ℝ := 4 / 3
    let f : ℂ → ℂ := id
    (τ ≠ 0 ∧ -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧ 0 < m ∧
        1 < α ∧ α ≤ 4 / 3 ∧ 0 ≤ lam ∧ lam < 1) ∧
      IsDixitPalClass τ A B f ∧
      IsPositiveCoeffAnalytic f ∧
      IsSchlicht (touchardOp l m f) ∧
      IsPositiveCoeffAnalytic (touchardOp l m f) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv (touchardOp l m f) z + (lam : ℂ) * z * deriv (deriv (touchardOp l m f)) z ≠ 0 ∧
        ((deriv (touchardOp l m f) z + z * deriv (deriv (touchardOp l m f)) z) /
          (deriv (touchardOp l m f) z +
            (lam : ℂ) * z * deriv (deriv (touchardOp l m f)) z)).re < α) ∧
      ¬ ((A - B) * ‖τ‖ * Real.exp (-m) *
        ((1 - α * lam) * (m * Real.exp m) + (1 - α) * (Real.exp m - 1)) ≤ α - 1) := by
  intro τ A B l m lam α f
  refine ⟨by norm_num [τ, A, B, m, α, lam],
    isDixitPalClass_id (by norm_num [τ]) (by norm_num [B]) (by norm_num [A, B]) (by norm_num [A]),
    isPositiveCoeffAnalytic_id, ?_, ?_, ?_, ?_⟩
  · rw [show touchardOp l m f = id from touchardOp_id l m]
    exact isSchlicht_id
  · rw [show touchardOp l m f = id from touchardOp_id l m]
    exact isPositiveCoeffAnalytic_id
  · intro z _
    rw [show touchardOp l m f = id from touchardOp_id l m]
    have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
    rw [hd]
    simp [deriv_const, α]
    norm_num
  · rw [mul_assoc ((A - B) * ‖τ‖), exp_neg_mul_c1_zero_eq]
    dsimp [τ, A, B, m, lam, α]
    rw [show ‖(100 : ℂ)‖ = 100 by norm_num]
    linarith [Real.exp_pos (-1 : ℝ)]

end Theorem43Errata

end Papers.arxiv_2007_05439
