module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Goyal, "Constructing Segmented
   Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial
   Functions", arXiv:2012.01420 (v1), https://arxiv.org/abs/2012.01420v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01420.LagrangeAndSecant
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Second-Derivative Concavity, Segment Integral Averages, and Accuracy Metric

This module formalizes the second-derivative concavity classification of quadratic segments,
segment integral-average identities (including Simpson's rule exactness and uniform-grid
averaging), and the symmetric integral accuracy metric from Ananth Goyal, *Constructing Segmented
Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial Functions*
(`arXiv:2012.01420v1`), under standard Lean axioms.

## Main declarations

* **Second derivatives and concavity classification**:
  * `Papers.arxiv_2012_01420.hasDerivAt_quadFun`,
    `Papers.arxiv_2012_01420.hasDerivAt_quadDeriv`,
    `Papers.arxiv_2012_01420.secondDeriv_quadFun`: first and second derivatives of a general
    quadratic `t ↦ a * t ^ 2 + b * t + c`.
  * `Papers.arxiv_2012_01420.intervalIntegral_secondDeriv_quad`,
    `Papers.arxiv_2012_01420.theorem_2_4_secondDeriv_sign_integral`: integral of the constant
    second derivative `2 * a` over `[x_j, x_k]` and its sign factorization `(a / |a|) * |∫ ...|`.
  * `Papers.arxiv_2012_01420.theorem_2_4_strictConvexOn_iff`,
    `Papers.arxiv_2012_01420.theorem_2_4_strictConcaveOn_iff`,
    `Papers.arxiv_2012_01420.theorem_2_4_convexOn_iff`,
    `Papers.arxiv_2012_01420.theorem_2_4_concaveOn_iff`: exact equivalence between the sign of
    the quadratic leading coefficient `a` and strict/non-strict convexity or concavity on any
    non-degenerate closed interval `[x_j, x_k]`.
  * `Papers.arxiv_2012_01420.segmentQuadPoly_strictConvexOn_iff`,
    `Papers.arxiv_2012_01420.segmentQuadPoly_strictConcaveOn_iff`,
    `Papers.arxiv_2012_01420.segmentQuadPoly_coeff_two_pos_iff`,
    `Papers.arxiv_2012_01420.segmentQuadPoly_coeff_two_neg_iff`,
    `Papers.arxiv_2012_01420.segmentQuadPoly_coeff_two_zero_iff`: concavity classification and
    discrete secant-slope criteria for `segmentQuadPoly`.
* **Segment integral averages**:
  * `Papers.arxiv_2012_01420.segmentAverage_quadFun`,
    `Papers.arxiv_2012_01420.segmentAverage_quadFun_eq_simpson`: exact quadratic segment integral
    average and Simpson's rule identity.
  * `Papers.arxiv_2012_01420.uniform_segmentAverage_sum_eq_globalAverage`: equality between the
    arithmetic mean of uniform-step segment integral averages and the global integral average.
* **Symmetric accuracy metric**:
  * `Papers.arxiv_2012_01420.accuracyRatio`, `Papers.arxiv_2012_01420.symmetricAccuracy`:
    raw and reciprocal-adjusted integral accuracy ratios across `m` segments, together with
    `_def`, `@[simp, grind =]`, self-evaluation, nonnegativity, unit upper bound, and symmetry.

## Source correspondence

* `Template.tex` (`arXiv:2012.01420v1`):
  * Section 2.2, Eq. (2.9) (lines 148–149) and Section 2.3.1, Eqs. (2.23)–(2.24)
    (lines 221–227): `segmentAverage_quadFun`, `segmentAverage_quadFun_eq_simpson`,
    `segmentAverage_segmentQuadPoly`, `uniform_segmentAverage_sum_eq_globalAverage`.
  * Section 2.4, Theorem 2.4 and Eqs. (2.42)–(2.43) (lines 328–344): `hasDerivAt_quadFun`,
    `hasDerivAt_quadDeriv`, `secondDeriv_quadFun`, `intervalIntegral_secondDeriv_quad`,
    `theorem_2_4_secondDeriv_sign_integral`, `theorem_2_4_strictConvexOn_iff`,
    `theorem_2_4_strictConcaveOn_iff`, `theorem_2_4_convexOn_iff`, `theorem_2_4_concaveOn_iff`,
    `segmentQuadPoly_strictConvexOn_iff`, `segmentQuadPoly_strictConcaveOn_iff`,
    `segmentQuadPoly_coeff_two_pos_iff`, `segmentQuadPoly_coeff_two_neg_iff`,
    `segmentQuadPoly_coeff_two_zero_iff`.
  * Section 2.4, Eq. (2.44) (lines 345–348): `accuracyRatio`, `symmetricAccuracy`,
    `accuracyRatio_def`, `symmetricAccuracy_def`, `accuracyRatio_self`, `symmetricAccuracy_self`,
    `symmetricAccuracy_nonneg`, `symmetricAccuracy_le_one`, `symmetricAccuracy_comm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_01420

open MeasureTheory

noncomputable section

section SecondDerivativeAndConcavity

/-- Pointwise differentiability of the quadratic function `t ↦ a * t ^ 2 + b * t + c` with
first derivative `2 * a * x + b` at `x`. -/
theorem hasDerivAt_quadFun (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (2 * a * x + b) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t ^ 2) (2 * a * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul a using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ b * t) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  simpa [add_assoc] using (h1.add h2).add_const c

/-- Pointwise differentiability of the linear derivative `t ↦ 2 * a * t + b` with constant
second derivative `2 * a` at `x`. -/
theorem hasDerivAt_quadDeriv (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * a * t + b) (2 * a) x := by
  simpa using ((hasDerivAt_id x).const_mul (2 * a)).add_const b

/-- The second derivative of `t ↦ a * t ^ 2 + b * t + c` equals `2 * a` everywhere. -/
theorem secondDeriv_quadFun (a b c x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c)) x = 2 * a := by
  have hfn : deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c) = fun t : ℝ ↦ 2 * a * t + b := by
    ext t
    exact (hasDerivAt_quadFun a b c t).deriv
  rw [hfn]
  exact (hasDerivAt_quadDeriv a b x).deriv

/-- Interval integral of the constant second derivative `2 * a` over `x_j..x_k`. -/
theorem intervalIntegral_secondDeriv_quad (a x_j x_k : ℝ) :
    (∫ _t in x_j..x_k, (2 * a)) = 2 * a * (x_k - x_j) := by
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Integral sign identity for the second derivative of a quadratic function on `[x_j, x_k]`
when `a ≠ 0` and `x_j ≤ x_k`. -/
theorem theorem_2_4_secondDeriv_sign_integral (a x_j x_k : ℝ) (ha : a ≠ 0) (hx : x_j ≤ x_k) :
    (∫ _t in x_j..x_k, (2 * a)) = (a / |a|) * |∫ _t in x_j..x_k, (2 * a)| := by
  rw [intervalIntegral_secondDeriv_quad]
  have hsub : 0 ≤ x_k - x_j := sub_nonneg.mpr hx
  have habs_a : |a| ≠ 0 := abs_ne_zero.mpr ha
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hsub]
  field_simp

/-- Integral sign identity expressed directly in terms of the iterated derivative
`deriv (deriv (fun u ↦ a * u ^ 2 + b * u + c))` on `[x_j, x_k]` (`a ≠ 0`, `x_j ≤ x_k`). -/
theorem theorem_2_4_secondDeriv_fun_sign_integral (a b c x_j x_k : ℝ) (ha : a ≠ 0)
    (hx : x_j ≤ x_k) :
    (∫ t in x_j..x_k, deriv (deriv (fun u : ℝ ↦ a * u ^ 2 + b * u + c)) t) =
      (a / |a|) * |∫ t in x_j..x_k, deriv (deriv (fun u : ℝ ↦ a * u ^ 2 + b * u + c)) t| := by
  simp_rw [secondDeriv_quadFun]
  exact theorem_2_4_secondDeriv_sign_integral a x_j x_k ha hx

private lemma quadFun_midpoint_identity (a b c u v : ℝ) :
    (1 / 2 : ℝ) * (a * u ^ 2 + b * u + c) + (1 / 2 : ℝ) * (a * v ^ 2 + b * v + c) -
      (a * ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v) ^ 2 +
        b * ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v) + c) =
      a * ((v - u) ^ 2 / 4) := by
  ring

/-- A quadratic function `x ↦ a * x ^ 2 + b * x + c` is strictly convex on a non-degenerate
closed interval `[x_j, x_k]` (`x_j < x_k`) if and only if `0 < a`. -/
theorem theorem_2_4_strictConvexOn_iff (a b c x_j x_k : ℝ) (hx : x_j < x_k) :
    0 < a ↔ StrictConvexOn ℝ (Set.Icc x_j x_k) (fun x : ℝ ↦ a * x ^ 2 + b * x + c) := by
  constructor
  · intro ha
    refine strictConvexOn_of_deriv2_pos' (convex_Icc x_j x_k) ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ ↦ a * x ^ 2 + b * x + c).continuousOn
    · intro x _
      change 0 < deriv (deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c)) x
      rw [secondDeriv_quadFun]
      linarith
  · intro hconv
    have hxj : x_j ∈ Set.Icc x_j x_k := ⟨le_rfl, hx.le⟩
    have hxk : x_k ∈ Set.Icc x_j x_k := ⟨hx.le, le_rfl⟩
    have hmid :=
      @hconv.2 x_j hxj x_k hxk hx.ne (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hid := quadFun_midpoint_identity a b c x_j x_k
    have hpos_sq : 0 < (x_k - x_j) ^ 2 / 4 := by
      have hsub : 0 < x_k - x_j := sub_pos.mpr hx
      positivity
    have hmul : 0 < a * ((x_k - x_j) ^ 2 / 4) := by linarith
    exact pos_of_mul_pos_left hmul hpos_sq.le

/-- A quadratic function `x ↦ a * x ^ 2 + b * x + c` is strictly concave on a non-degenerate
closed interval `[x_j, x_k]` (`x_j < x_k`) if and only if `a < 0`. -/
theorem theorem_2_4_strictConcaveOn_iff (a b c x_j x_k : ℝ) (hx : x_j < x_k) :
    a < 0 ↔ StrictConcaveOn ℝ (Set.Icc x_j x_k) (fun x : ℝ ↦ a * x ^ 2 + b * x + c) := by
  have hneg :
      (fun x : ℝ ↦ (-a) * x ^ 2 + (-b) * x + (-c)) =
        -(fun x : ℝ ↦ a * x ^ 2 + b * x + c) := by
    ext x
    simp only [Pi.neg_apply]
    ring
  rw [← neg_pos, theorem_2_4_strictConvexOn_iff (-a) (-b) (-c) x_j x_k hx, hneg,
    neg_strictConvexOn_iff]

/-- A quadratic function `x ↦ a * x ^ 2 + b * x + c` is convex on a non-degenerate closed
interval `[x_j, x_k]` (`x_j < x_k`) if and only if `0 ≤ a`. -/
theorem theorem_2_4_convexOn_iff (a b c x_j x_k : ℝ) (hx : x_j < x_k) :
    0 ≤ a ↔ ConvexOn ℝ (Set.Icc x_j x_k) (fun x : ℝ ↦ a * x ^ 2 + b * x + c) := by
  constructor
  · intro ha
    refine convexOn_of_deriv2_nonneg (convex_Icc x_j x_k) ?_ ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ ↦ a * x ^ 2 + b * x + c).continuousOn
    · exact fun x _ ↦ (hasDerivAt_quadFun a b c x).differentiableAt.differentiableWithinAt
    · have hfn : deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c) = fun t : ℝ ↦ 2 * a * t + b := by
        ext t
        exact (hasDerivAt_quadFun a b c t).deriv
      rw [hfn]
      exact fun x _ ↦ (hasDerivAt_quadDeriv a b x).differentiableAt.differentiableWithinAt
    · intro x _
      change 0 ≤ deriv (deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c)) x
      rw [secondDeriv_quadFun]
      linarith
  · intro hconv
    have hxj : x_j ∈ Set.Icc x_j x_k := ⟨le_rfl, hx.le⟩
    have hxk : x_k ∈ Set.Icc x_j x_k := ⟨hx.le, le_rfl⟩
    have hmid :=
      @hconv.2 x_j hxj x_k hxk (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hid := quadFun_midpoint_identity a b c x_j x_k
    have hpos_sq : 0 < (x_k - x_j) ^ 2 / 4 := by
      have hsub : 0 < x_k - x_j := sub_pos.mpr hx
      positivity
    have hmul : 0 ≤ a * ((x_k - x_j) ^ 2 / 4) := by linarith
    exact nonneg_of_mul_nonneg_left hmul hpos_sq

/-- A quadratic function `x ↦ a * x ^ 2 + b * x + c` is concave on a non-degenerate closed
interval `[x_j, x_k]` (`x_j < x_k`) if and only if `a ≤ 0`. -/
theorem theorem_2_4_concaveOn_iff (a b c x_j x_k : ℝ) (hx : x_j < x_k) :
    a ≤ 0 ↔ ConcaveOn ℝ (Set.Icc x_j x_k) (fun x : ℝ ↦ a * x ^ 2 + b * x + c) := by
  have hneg :
      (fun x : ℝ ↦ (-a) * x ^ 2 + (-b) * x + (-c)) =
        -(fun x : ℝ ↦ a * x ^ 2 + b * x + c) := by
    ext x
    simp only [Pi.neg_apply]
    ring
  rw [← neg_nonneg, theorem_2_4_convexOn_iff (-a) (-b) (-c) x_j x_k hx, hneg, neg_convexOn_iff]

end SecondDerivativeAndConcavity

section SegmentQuadraticConcavity

private lemma segmentQuadPoly_eval_eq_quadFun (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) :
    (fun x : ℝ ↦ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x) =
      fun x : ℝ ↦
        (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 * x ^ 2 +
          (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 1 * x +
          (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 0 := by
  ext x
  conv_lhs => rw [segmentQuadPoly_eq_quadratic x₀ y₀ x₁ y₁ x₂ y₂]
  simp

private lemma segmentQuadPoly_eval_apply_quadFun (x₀ y₀ x₁ y₁ x₂ y₂ x : ℝ) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x =
      (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 * x ^ 2 +
        (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 1 * x +
        (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 0 :=
  congrFun (segmentQuadPoly_eval_eq_quadFun x₀ y₀ x₁ y₁ x₂ y₂) x

/-- The second derivative of `x ↦ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x` equals twice its
quadratic coefficient everywhere. -/
theorem segmentQuadPoly_secondDeriv_eval (x₀ y₀ x₁ y₁ x₂ y₂ x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval t)) x =
      2 * (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 := by
  rw [segmentQuadPoly_eval_eq_quadFun]
  exact secondDeriv_quadFun _ _ _ x

/-- For ordered nodes `x₀ < x₁ < x₂`, the second derivative of `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂`
equals `((y₂ - y₁) / (x₂ - x₁) - (y₁ - y₀) / (x₁ - x₀)) / (x₂ - x₀)`. -/
theorem segmentQuadPoly_secondDeriv_eq_dividedDiff (x₀ y₀ x₁ y₁ x₂ y₂ x : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    deriv (deriv (fun t : ℝ ↦ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval t)) x =
      ((y₂ - y₁) / (x₂ - x₁) - (y₁ - y₀) / (x₁ - x₀)) / (x₂ - x₀) := by
  rw [segmentQuadPoly_secondDeriv_eval,
    segmentQuadPoly_coeff_two x₀ y₀ x₁ y₁ x₂ y₂ h₀₁.ne (h₀₁.trans h₁₂).ne h₁₂.ne]
  have h20 : x₂ - x₀ ≠ 0 := sub_ne_zero.mpr (h₀₁.trans h₁₂).ne'
  field_simp

/-- Discrete slope-difference positivity criterion for `segmentQuadPoly` on `x₀ < x₁ < x₂`:
the quadratic coefficient is strictly positive if and only if the right secant slope strictly
exceeds the left secant slope. -/
theorem segmentQuadPoly_coeff_two_pos_iff (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    0 < (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 ↔
      (y₁ - y₀) / (x₁ - x₀) < (y₂ - y₁) / (x₂ - x₁) := by
  rw [segmentQuadPoly_coeff_two x₀ y₀ x₁ y₁ x₂ y₂ h₀₁.ne (h₀₁.trans h₁₂).ne h₁₂.ne]
  have hden : 0 < 2 * (x₂ - x₀) := by linarith
  rw [div_pos_iff_of_pos_right hden, sub_pos]

/-- Discrete slope-difference negativity criterion for `segmentQuadPoly` on `x₀ < x₁ < x₂`:
the quadratic coefficient is strictly negative if and only if the right secant slope is strictly
less than the left secant slope. -/
theorem segmentQuadPoly_coeff_two_neg_iff (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 < 0 ↔
      (y₂ - y₁) / (x₂ - x₁) < (y₁ - y₀) / (x₁ - x₀) := by
  rw [segmentQuadPoly_coeff_two x₀ y₀ x₁ y₁ x₂ y₂ h₀₁.ne (h₀₁.trans h₁₂).ne h₁₂.ne]
  have hden : 0 < 2 * (x₂ - x₀) := by linarith
  rw [div_neg_iff]
  constructor
  · rintro (⟨_, hden_neg⟩ | ⟨hnum, _⟩)
    · linarith
    · exact sub_neg.mp hnum
  · intro hlt
    exact Or.inr ⟨sub_neg.mpr hlt, hden⟩

/-- Discrete slope-difference vanishing criterion for `segmentQuadPoly` on `x₀ < x₁ < x₂`:
the quadratic coefficient vanishes if and only if the left and right secant slopes coincide. -/
theorem segmentQuadPoly_coeff_two_zero_iff (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 = 0 ↔
      (y₁ - y₀) / (x₁ - x₀) = (y₂ - y₁) / (x₂ - x₁) := by
  rw [segmentQuadPoly_coeff_two x₀ y₀ x₁ y₁ x₂ y₂ h₀₁.ne (h₀₁.trans h₁₂).ne h₁₂.ne]
  have hden : 2 * (x₂ - x₀) ≠ 0 := by linarith
  rw [div_eq_zero_iff]
  constructor
  · rintro (hnum | hzero)
    · exact (sub_eq_zero.mp hnum).symm
    · exact False.elim (hden hzero)
  · intro heq
    exact Or.inl (sub_eq_zero.mpr heq.symm)

/-- For ordered nodes `x₀ < x₁ < x₂`, `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` is strictly convex on
`[x₁, x₂]` if and only if the right secant slope strictly exceeds the left secant slope. -/
theorem segmentQuadPoly_strictConvexOn_iff_slope (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    StrictConvexOn ℝ (Set.Icc x₁ x₂) (fun x ↦ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x) ↔
      (y₁ - y₀) / (x₁ - x₀) < (y₂ - y₁) / (x₂ - x₁) := by
  rw [segmentQuadPoly_eval_eq_quadFun, ← theorem_2_4_strictConvexOn_iff _ _ _ x₁ x₂ h₁₂,
    segmentQuadPoly_coeff_two_pos_iff x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₁₂]

/-- For ordered nodes `x₀ < x₁ < x₂`, `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` is strictly concave on
`[x₁, x₂]` if and only if the right secant slope is strictly less than the left secant slope. -/
theorem segmentQuadPoly_strictConcaveOn_iff_slope (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    StrictConcaveOn ℝ (Set.Icc x₁ x₂) (fun x ↦ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x) ↔
      (y₂ - y₁) / (x₂ - x₁) < (y₁ - y₀) / (x₁ - x₀) := by
  rw [segmentQuadPoly_eval_eq_quadFun, ← theorem_2_4_strictConcaveOn_iff _ _ _ x₁ x₂ h₁₂,
    segmentQuadPoly_coeff_two_neg_iff x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₁₂]

/-- For ordered nodes `x₀ < x₁ < x₂`, `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` is strictly convex on
`[x₁, x₂]` if and only if its quadratic coefficient is strictly positive. -/
theorem segmentQuadPoly_strictConvexOn_iff (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    0 < (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 ↔
      StrictConvexOn ℝ (Set.Icc x₁ x₂) (fun x ↦ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x) :=
  (segmentQuadPoly_coeff_two_pos_iff x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₁₂).trans
    (segmentQuadPoly_strictConvexOn_iff_slope x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₁₂).symm

/-- For ordered nodes `x₀ < x₁ < x₂`, `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` is strictly concave on
`[x₁, x₂]` if and only if its quadratic coefficient is strictly negative. -/
theorem segmentQuadPoly_strictConcaveOn_iff (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 < 0 ↔
      StrictConcaveOn ℝ (Set.Icc x₁ x₂) (fun x ↦ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x) :=
  (segmentQuadPoly_coeff_two_neg_iff x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₁₂).trans
    (segmentQuadPoly_strictConcaveOn_iff_slope x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₁₂).symm

private lemma segmentQuadPoly_coeff_two_nonneg_iff (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    0 ≤ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 ↔
      (y₁ - y₀) / (x₁ - x₀) ≤ (y₂ - y₁) / (x₂ - x₁) := by
  rw [segmentQuadPoly_coeff_two x₀ y₀ x₁ y₁ x₂ y₂ h₀₁.ne (h₀₁.trans h₁₂).ne h₁₂.ne]
  have hden : 0 < 2 * (x₂ - x₀) := by linarith
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_le⟩)
    · exact sub_nonneg.mp hnum
    · linarith
  · intro hle
    exact Or.inl ⟨sub_nonneg.mpr hle, hden.le⟩

private lemma segmentQuadPoly_coeff_two_nonpos_iff (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 ≤ 0 ↔
      (y₂ - y₁) / (x₂ - x₁) ≤ (y₁ - y₀) / (x₁ - x₀) := by
  rw [segmentQuadPoly_coeff_two x₀ y₀ x₁ y₁ x₂ y₂ h₀₁.ne (h₀₁.trans h₁₂).ne h₁₂.ne]
  have hden : 0 < 2 * (x₂ - x₀) := by linarith
  rw [div_nonpos_iff]
  constructor
  · rintro (⟨_, hden_le⟩ | ⟨hnum, _⟩)
    · linarith
    · exact sub_nonpos.mp hnum
  · intro hle
    exact Or.inr ⟨sub_nonpos.mpr hle, hden.le⟩

/-- For ordered nodes `x₀ < x₁ < x₂`, `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` is convex on `[x₁, x₂]`
if and only if its quadratic coefficient is nonnegative. -/
theorem segmentQuadPoly_convexOn_iff (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    0 ≤ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 ↔
      ConvexOn ℝ (Set.Icc x₁ x₂) (fun x ↦ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x) := by
  rw [segmentQuadPoly_coeff_two_nonneg_iff x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₁₂,
    segmentQuadPoly_eval_eq_quadFun, ← theorem_2_4_convexOn_iff _ _ _ x₁ x₂ h₁₂,
    segmentQuadPoly_coeff_two_nonneg_iff x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₁₂]

/-- For ordered nodes `x₀ < x₁ < x₂`, `segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂` is concave on `[x₁, x₂]`
if and only if its quadratic coefficient is nonpositive. -/
theorem segmentQuadPoly_concaveOn_iff (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).coeff 2 ≤ 0 ↔
      ConcaveOn ℝ (Set.Icc x₁ x₂) (fun x ↦ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x) := by
  rw [segmentQuadPoly_coeff_two_nonpos_iff x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₁₂,
    segmentQuadPoly_eval_eq_quadFun, ← theorem_2_4_concaveOn_iff _ _ _ x₁ x₂ h₁₂,
    segmentQuadPoly_coeff_two_nonpos_iff x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₁₂]

end SegmentQuadraticConcavity

section SegmentIntegralAverages

private theorem intervalIntegral_quadFun (a b c u v : ℝ) :
    ∫ x in u..v, (a * x ^ 2 + b * x + c) =
      (a / 3 * v ^ 3 + b / 2 * v ^ 2 + c * v) -
        (a / 3 * u ^ 3 + b / 2 * u ^ 2 + c * u) := by
  let F : ℝ → ℝ := fun x ↦ a / 3 * x ^ 3 + b / 2 * x ^ 2 + c * x
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt F (a * x ^ 2 + b * x + c) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ a / 3 * t ^ 3) (a * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (a / 3) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ b / 2 * t ^ 2) (b * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (b / 2) using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact (h1.add h2).add h3
  have hint : IntervalIntegrable (fun x : ℝ ↦ a * x ^ 2 + b * x + c) volume u v :=
    (by fun_prop : Continuous fun x : ℝ ↦ a * x ^ 2 + b * x + c).intervalIntegrable u v
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Exact closed-form segment integral average of a quadratic polynomial `a * x ^ 2 + b * x + c`
over `u..v` when `u ≠ v`. -/
theorem segmentAverage_quadFun (a b c u v : ℝ) (huv : u ≠ v) :
    (∫ x in u..v, (a * x ^ 2 + b * x + c)) / (v - u) =
      a / 3 * (u ^ 2 + u * v + v ^ 2) + b / 2 * (u + v) + c := by
  rw [intervalIntegral_quadFun]
  have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  field_simp
  ring

/-- Simpson's rule exactness for the segment integral average of a quadratic polynomial
`a * x ^ 2 + b * x + c` over `u..v` when `u ≠ v`. -/
theorem segmentAverage_quadFun_eq_simpson (a b c u v : ℝ) (huv : u ≠ v) :
    (∫ x in u..v, (a * x ^ 2 + b * x + c)) / (v - u) =
      ((a * u ^ 2 + b * u + c) +
        4 * (a * ((u + v) / 2) ^ 2 + b * ((u + v) / 2) + c) +
        (a * v ^ 2 + b * v + c)) / 6 := by
  rw [segmentAverage_quadFun a b c u v huv]
  ring

/-- Simpson's rule exactness for the segment integral average of `segmentQuadPoly` on `[x₁, x₂]`
when `x₀`, `x₁`, `x₂` are pairwise distinct. -/
theorem segmentAverage_segmentQuadPoly (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    (∫ x in x₁..x₂, (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x) / (x₂ - x₁) =
      (y₁ + 4 * (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval ((x₁ + x₂) / 2) + y₂) / 6 := by
  rw [segmentQuadPoly_eval_eq_quadFun, segmentAverage_quadFun_eq_simpson _ _ _ x₁ x₂ h₁₂,
    ← segmentQuadPoly_eval_apply_quadFun x₀ y₀ x₁ y₁ x₂ y₂ x₁,
    ← segmentQuadPoly_eval_apply_quadFun x₀ y₀ x₁ y₁ x₂ y₂ x₂,
    ← segmentQuadPoly_eval_apply_quadFun x₀ y₀ x₁ y₁ x₂ y₂ ((x₁ + x₂) / 2),
    segmentQuadPoly_eval_left x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂,
    segmentQuadPoly_eval_right x₀ y₀ x₁ y₁ x₂ y₂ h₀₁ h₀₂ h₁₂]

/-- Equivalence between the half-normalized integral of `quadLagrangePoly + secantPoly` over
`x₁..x₂` and the segment integral average of `segmentQuadPoly` when `x₁ ≠ x₂`. -/
theorem segmentAverage_half_lagrange_add_secant (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (h₁₂ : x₁ ≠ x₂) :
    (1 / (2 * (x₂ - x₁))) *
        ∫ x in x₁..x₂,
          ((quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂).eval x + (secantPoly x₁ y₁ x₂ y₂).eval x) =
      (∫ x in x₁..x₂, (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x) / (x₂ - x₁) := by
  have hint :
      (∫ x in x₁..x₂, (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x) =
        (1 / 2 : ℝ) *
          ∫ x in x₁..x₂,
            ((quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂).eval x + (secantPoly x₁ y₁ x₂ y₂).eval x) := by
    have hfun :
        (fun x : ℝ ↦ (segmentQuadPoly x₀ y₀ x₁ y₁ x₂ y₂).eval x) =
          fun x : ℝ ↦
            (1 / 2 : ℝ) *
              ((quadLagrangePoly x₀ y₀ x₁ y₁ x₂ y₂).eval x + (secantPoly x₁ y₁ x₂ y₂).eval x) := by
      ext x
      rw [segmentQuadPoly_eval]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hint]
  have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  field_simp

/-- For a continuous function `F` on a uniform partition `x k = x₀ + k * h` (`0 < h`, `0 < m`),
the arithmetic mean of the `m` segment integral averages equals the global integral average over
`[x 0, x m]`. -/
theorem uniform_segmentAverage_sum_eq_globalAverage (F : ℝ → ℝ) (hF : Continuous F)
    (x₀ h : ℝ) (hh : 0 < h) (m : ℕ) (hm : 0 < m) :
    let x : Fin (m + 1) → ℝ := fun k ↦ x₀ + (k.1 : ℝ) * h
    (∑ k : Fin m, (∫ t in (x k.castSucc)..(x k.succ), F t) / h) / (m : ℝ) =
      (∫ t in (x 0)..(x ⟨m, Nat.lt_succ_self m⟩), F t) /
        (x ⟨m, Nat.lt_succ_self m⟩ - x 0) := by
  intro x
  have hsum :
      (∑ k : Fin m, ∫ t in (x k.castSucc)..(x k.succ), F t) =
        ∫ t in (x 0)..(x ⟨m, Nat.lt_succ_self m⟩), F t := by
    let a : ℕ → ℝ := fun k ↦ x₀ + (k : ℝ) * h
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume)
      (a := a) (n := m) (fun k _ ↦ hF.intervalIntegrable (a k) (a (k + 1)))
    have hfin :
        (∑ k : Fin m, ∫ t in (x k.castSucc)..(x k.succ), F t) =
          ∑ k ∈ Finset.range m, ∫ t in a k..a (k + 1), F t := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [x, a, Fin.val_castSucc, Fin.val_succ]
    rw [hfin, hadj]
    simp [x, a]
  have hlen : x ⟨m, Nat.lt_succ_self m⟩ - x 0 = (m : ℝ) * h := by
    simp [x]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hh_ne : h ≠ 0 := hh.ne'
  rw [← Finset.sum_div, hsum, hlen, div_div]
  field_simp

end SegmentIntegralAverages

section AccuracyMetric

/-- Raw integral accuracy ratio comparing the sum of segment integrals of `G` over `[a k, b k]`
to that of `F`. -/
def accuracyRatio {m : ℕ} (G F : ℝ → ℝ) (a b : Fin m → ℝ) : ℝ :=
  (∑ k : Fin m, ∫ x in (a k)..(b k), G x) / (∑ k : Fin m, ∫ x in (a k)..(b k), F x)

/-- Definitional unfolding of `accuracyRatio`. -/
theorem accuracyRatio_def {m : ℕ} (G F : ℝ → ℝ) (a b : Fin m → ℝ) :
    accuracyRatio G F a b =
      (∑ k : Fin m, ∫ x in (a k)..(b k), G x) / (∑ k : Fin m, ∫ x in (a k)..(b k), F x) :=
  rfl

/-- Pointwise evaluation of `accuracyRatio`. -/
@[simp, grind =]
theorem accuracyRatio_apply {m : ℕ} (G F : ℝ → ℝ) (a b : Fin m → ℝ) :
    accuracyRatio G F a b =
      (∑ k : Fin m, ∫ x in (a k)..(b k), G x) / (∑ k : Fin m, ∫ x in (a k)..(b k), F x) :=
  rfl

/-- Symmetric integral accuracy metric `A` comparing `G` and `F` across `m` segments `[a k, b k]`,
returning `accuracyRatio G F a b` when the total integral of `G` is at most that of `F`, and the
reciprocal ratio `accuracyRatio F G a b` otherwise. -/
def symmetricAccuracy {m : ℕ} (G F : ℝ → ℝ) (a b : Fin m → ℝ) : ℝ :=
  if (∑ k : Fin m, ∫ x in (a k)..(b k), G x) ≤ (∑ k : Fin m, ∫ x in (a k)..(b k), F x) then
    accuracyRatio G F a b
  else
    accuracyRatio F G a b

/-- Definitional unfolding of `symmetricAccuracy`. -/
theorem symmetricAccuracy_def {m : ℕ} (G F : ℝ → ℝ) (a b : Fin m → ℝ) :
    symmetricAccuracy G F a b =
      if (∑ k : Fin m, ∫ x in (a k)..(b k), G x) ≤ (∑ k : Fin m, ∫ x in (a k)..(b k), F x) then
        accuracyRatio G F a b
      else
        accuracyRatio F G a b :=
  rfl

/-- Pointwise evaluation of `symmetricAccuracy`. -/
@[simp, grind =]
theorem symmetricAccuracy_apply {m : ℕ} (G F : ℝ → ℝ) (a b : Fin m → ℝ) :
    symmetricAccuracy G F a b =
      if (∑ k : Fin m, ∫ x in (a k)..(b k), G x) ≤ (∑ k : Fin m, ∫ x in (a k)..(b k), F x) then
        accuracyRatio G F a b
      else
        accuracyRatio F G a b :=
  rfl

/-- The raw accuracy ratio of `F` with itself equals `1` whenever its total segment integral is
nonzero. -/
theorem accuracyRatio_self {m : ℕ} (F : ℝ → ℝ) (a b : Fin m → ℝ)
    (hF : (∑ k : Fin m, ∫ x in (a k)..(b k), F x) ≠ 0) :
    accuracyRatio F F a b = 1 := by
  rw [accuracyRatio_def, div_self hF]

/-- The symmetric accuracy metric of `F` with itself equals `1` whenever its total segment
integral is nonzero. -/
theorem symmetricAccuracy_self {m : ℕ} (F : ℝ → ℝ) (a b : Fin m → ℝ)
    (hF : (∑ k : Fin m, ∫ x in (a k)..(b k), F x) ≠ 0) :
    symmetricAccuracy F F a b = 1 := by
  rw [symmetricAccuracy_def]
  split_ifs <;> exact accuracyRatio_self F a b hF

/-- Expressing `symmetricAccuracy G F a b` as `min S_G S_F / max S_G S_F`. -/
theorem symmetricAccuracy_eq_min_div_max {m : ℕ} (G F : ℝ → ℝ) (a b : Fin m → ℝ) :
    symmetricAccuracy G F a b =
      min (∑ k : Fin m, ∫ x in (a k)..(b k), G x) (∑ k : Fin m, ∫ x in (a k)..(b k), F x) /
        max (∑ k : Fin m, ∫ x in (a k)..(b k), G x) (∑ k : Fin m, ∫ x in (a k)..(b k), F x) := by
  rw [symmetricAccuracy_def, accuracyRatio_def, accuracyRatio_def]
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h]
  · have h' : (∑ k : Fin m, ∫ x in (a k)..(b k), F x) ≤ (∑ k : Fin m, ∫ x in (a k)..(b k), G x) :=
      le_of_not_ge h
    rw [min_eq_right h', max_eq_left h']

/-- The symmetric accuracy metric is nonnegative whenever both functions have nonnegative total
segment integrals. -/
theorem symmetricAccuracy_nonneg {m : ℕ} (G F : ℝ → ℝ) (a b : Fin m → ℝ)
    (hG : 0 ≤ ∑ k : Fin m, ∫ x in (a k)..(b k), G x)
    (hF : 0 ≤ ∑ k : Fin m, ∫ x in (a k)..(b k), F x) :
    0 ≤ symmetricAccuracy G F a b := by
  rw [symmetricAccuracy_eq_min_div_max]
  exact div_nonneg (le_min hG hF) (le_max_of_le_left hG)

/-- The symmetric accuracy metric is at most `1` whenever both functions have nonnegative total
segment integrals. -/
theorem symmetricAccuracy_le_one {m : ℕ} (G F : ℝ → ℝ) (a b : Fin m → ℝ)
    (hG : 0 ≤ ∑ k : Fin m, ∫ x in (a k)..(b k), G x)
    (hF : 0 ≤ ∑ k : Fin m, ∫ x in (a k)..(b k), F x) :
    symmetricAccuracy G F a b ≤ 1 := by
  rw [symmetricAccuracy_def, accuracyRatio_def, accuracyRatio_def]
  split_ifs with h
  · exact div_le_one_of_le₀ h hF
  · exact div_le_one_of_le₀ (le_of_not_ge h) hG

/-- The symmetric accuracy metric is symmetric in `G` and `F`. -/
theorem symmetricAccuracy_comm {m : ℕ} (G F : ℝ → ℝ) (a b : Fin m → ℝ) :
    symmetricAccuracy G F a b = symmetricAccuracy F G a b := by
  rw [symmetricAccuracy_eq_min_div_max, symmetricAccuracy_eq_min_div_max, min_comm, max_comm]

/-- Nonnegativity and unit upper bound of `symmetricAccuracy G F a b` when `G` and `F` are
pointwise nonnegative on ordered segments `[a k, b k]`. -/
theorem symmetricAccuracy_mem_Icc_of_nonneg {m : ℕ} (G F : ℝ → ℝ) (a b : Fin m → ℝ)
    (hab : ∀ k : Fin m, a k ≤ b k) (hG : ∀ x, 0 ≤ G x) (hF : ∀ x, 0 ≤ F x) :
    symmetricAccuracy G F a b ∈ Set.Icc 0 1 := by
  have hsumG : 0 ≤ ∑ k : Fin m, ∫ x in (a k)..(b k), G x :=
    Finset.sum_nonneg fun k _ ↦ intervalIntegral.integral_nonneg_of_forall (hab k) hG
  have hsumF : 0 ≤ ∑ k : Fin m, ∫ x in (a k)..(b k), F x :=
    Finset.sum_nonneg fun k _ ↦ intervalIntegral.integral_nonneg_of_forall (hab k) hF
  exact ⟨symmetricAccuracy_nonneg G F a b hsumG hsumF,
    symmetricAccuracy_le_one G F a b hsumG hsumF⟩

end AccuracyMetric

end

end Papers.arxiv_2012_01420
