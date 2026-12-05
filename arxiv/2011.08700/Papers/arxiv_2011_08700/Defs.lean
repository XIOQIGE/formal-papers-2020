module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milutin Obradović and Nikola Tuneski, "On a conjecture for the fifth coefficients for the class
\mathcal{U}(\lambda)", arXiv:2011.08700, https://arxiv.org/abs/2011.08700. Original paper
copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.UnivalentFunctions.Subordination

/-!
# Definitions, Extremal Functions, and Threshold Root for the Class $\mathcal{U}(\lambda)$

This module introduces the foundational definitions and analytic preliminaries for the class
$\mathcal{U}(\lambda)$ of normalized analytic functions on the open unit disc
`Metric.ball (0 : ℂ) 1` (`arXiv:2011.08700`).

Specifically, it formalizes:
- the class $\mathcal{U}(\lambda)$ (`Papers.arxiv_2011_08700.IsClassU`) of functions `f` in
  `Complex.IsNormalizedAnalytic` whose normalized difference quotient `dslope f 0` is nowhere
  vanishing on `Metric.ball (0 : ℂ) 1` and satisfies `‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam`
  (noting that nonvanishing of `dslope f 0` is automatic whenever `lam ≤ 1`);
- the extremal subordination target `Papers.arxiv_2011_08700.extremalSubordTarget`
  $z \mapsto 1 / ((1 + z)(1 + \lambda z))$ and extremal function
  `Papers.arxiv_2011_08700.extremalClassU` $z \mapsto z / ((1 + z)(1 + \lambda z))$, establishing
  holomorphy, normalization, membership in $\mathcal{U}(\lambda)$ for $0 < \lambda \le 1$, and
  subordination (Eq. (1)) of its difference quotient;
- the fifth-coefficient threshold polynomial `Papers.arxiv_2011_08700.fifthCoeffThresholdPoly`
  $P(\lambda) = 9\lambda^4 - 3\lambda^3 + \lambda^2 + 2\lambda - 1$, its strict monotonicity on
  `Set.Ici 0`, its unique positive root `Papers.arxiv_2011_08700.lambdaZero`
  $\in (0.400436, 0.400437)$, and the auxiliary algebraic bounds on $[\lambda_0, 1]$ needed for the
  fifth-coefficient bound.

## Main declarations

- `Papers.arxiv_2011_08700.IsClassU`, `Papers.arxiv_2011_08700.isClassU_iff`,
  `Papers.arxiv_2011_08700.isClassU_iff_of_le_one`,
  `Papers.arxiv_2011_08700.IsClassU.isNormalizedAnalytic`,
  `Papers.arxiv_2011_08700.IsClassU.dslope_ne_zero`,
  `Papers.arxiv_2011_08700.IsClassU.ne_zero_of_ne_zero`,
  `Papers.arxiv_2011_08700.IsClassU.norm_dslope_inv_sq_mul_deriv_sub_one_lt`,
  `Papers.arxiv_2011_08700.IsClassU.norm_sub_one_lt`,
  `Papers.arxiv_2011_08700.IsClassU.pos_lam`, `Papers.arxiv_2011_08700.IsClassU.congr`.
- `Papers.arxiv_2011_08700.extremalSubordTarget`,
  `Papers.arxiv_2011_08700.extremalSubordTarget_ne_zero`,
  `Papers.arxiv_2011_08700.differentiableOn_extremalSubordTarget`,
  `Papers.arxiv_2011_08700.extremalClassU`, `Papers.arxiv_2011_08700.dslope_extremalClassU_zero`,
  `Papers.arxiv_2011_08700.isNormalizedAnalytic_extremalClassU`,
  `Papers.arxiv_2011_08700.isClassU_extremalClassU`,
  `Papers.arxiv_2011_08700.isSubordinate_dslope_extremalClassU`.
- `Papers.arxiv_2011_08700.fifthCoeffThresholdPoly`,
  `Papers.arxiv_2011_08700.fifthCoeffThresholdPoly_strictMonoOn`,
  `Papers.arxiv_2011_08700.existsUnique_pos_fifthCoeffThresholdPoly`,
  `Papers.arxiv_2011_08700.lambdaZero`, `Papers.arxiv_2011_08700.lambdaZero_pos`,
  `Papers.arxiv_2011_08700.lambdaZero_root`, `Papers.arxiv_2011_08700.lambdaZero_unique`,
  `Papers.arxiv_2011_08700.lambdaZero_bounds`, `Papers.arxiv_2011_08700.lambdaZero_lt_one`,
  `Papers.arxiv_2011_08700.fifthCoeffThresholdPoly_nonneg_of_lambdaZero_le`,
  `Papers.arxiv_2011_08700.three_cube_add_pos_of_lambdaZero_le`,
  `Papers.arxiv_2011_08700.prokhorovThreshold_of_lambdaZero_le`.

## Source correspondence

In `arXiv:2011.08700` (`main.tex`):
- Abstract and Section 1 (definition of $\mathcal{U}(\lambda)$, subordination Eq. (1), threshold
  equation $9\lambda^4 - 3\lambda^3 + \lambda^2 + 2\lambda - 1 = 0$):
  `Papers.arxiv_2011_08700.IsClassU`, `Papers.arxiv_2011_08700.extremalSubordTarget`,
  `Papers.arxiv_2011_08700.extremalClassU`, `Papers.arxiv_2011_08700.fifthCoeffThresholdPoly`,
  `Papers.arxiv_2011_08700.lambdaZero`.
- Section 2, Theorem 1 preliminaries (Prokhorov–Szynal parameter inequalities and positivity on
  $[\lambda_0, 1]$): `Papers.arxiv_2011_08700.prokhorovThreshold_of_lambdaZero_le`,
  `Papers.arxiv_2011_08700.three_cube_add_pos_of_lambdaZero_le`,
  `Papers.arxiv_2011_08700.fifthCoeffThresholdPoly_nonneg_of_lambdaZero_le`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2011_08700

/-! ### Class $\mathcal{U}(\lambda)$ -/

section ClassU

/-- The class $\mathcal{U}(\lambda)$ of normalized analytic functions `f : ℂ → ℂ` on
`Metric.ball (0 : ℂ) 1` whose difference quotient `dslope f 0` is nowhere vanishing on
`Metric.ball (0 : ℂ) 1` and satisfies `‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam` throughout
`Metric.ball (0 : ℂ) 1`. -/
def IsClassU (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam

/-- Definitional characterization of `Papers.arxiv_2011_08700.IsClassU`. -/
@[simp, grind =]
theorem isClassU_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsClassU lam f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam :=
  Iff.rfl

/-- When `lam ≤ 1`, nonvanishing of `dslope f 0` on `Metric.ball (0 : ℂ) 1` follows automatically
from `‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam`, because `dslope f 0 z = 0` yields `‖-1‖ = 1`
under `0⁻¹ = 0`. -/
theorem isClassU_iff_of_le_one {lam : ℝ} (hlam : lam ≤ 1) {f : ℂ → ℂ} :
    IsClassU lam f ↔ IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.2.2⟩, fun ⟨hfA, hlt⟩ ↦ ⟨hfA, fun z hz h0 ↦ ?_, hlt⟩⟩
  have h1 := hlt z hz
  rw [h0, inv_zero, zero_pow two_ne_zero, zero_mul, zero_sub, norm_neg, norm_one] at h1
  linarith

/-- Every function in `Papers.arxiv_2011_08700.IsClassU lam` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem IsClassU.isNormalizedAnalytic {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassU lam f) :
    IsNormalizedAnalytic f := hf.1

/-- For `IsClassU lam f`, `dslope f 0` does not vanish on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassU.dslope_ne_zero {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassU lam f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := hf.2.1 z hz

/-- Every function in `Papers.arxiv_2011_08700.IsClassU lam` does not vanish on
`Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem IsClassU.ne_zero_of_ne_zero {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassU lam f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : f z ≠ 0 := by
  rw [hf.isNormalizedAnalytic.eq_mul_dslope z]
  exact mul_ne_zero hz0 (hf.dslope_ne_zero hz)

/-- Pointwise defining norm bound for `Papers.arxiv_2011_08700.IsClassU` in terms of
`dslope f 0`. -/
theorem IsClassU.norm_dslope_inv_sq_mul_deriv_sub_one_lt {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsClassU lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(dslope f 0 z)⁻¹ ^ 2 * deriv f z - 1‖ < lam := hf.2.2 z hz

/-- Pointwise defining norm bound for `Papers.arxiv_2011_08700.IsClassU` away from the origin in
the punctured disc form `‖(z / f z) ^ 2 * deriv f z - 1‖ < lam`. -/
theorem IsClassU.norm_sub_one_lt {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassU lam f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖(z / f z) ^ 2 * deriv f z - 1‖ < lam := by
  rw [← inv_div (f z) z, ← hf.isNormalizedAnalytic.dslope_eq_div hz0]
  exact hf.norm_dslope_inv_sq_mul_deriv_sub_one_lt hz

/-- If `Papers.arxiv_2011_08700.IsClassU lam f` is inhabited, then `0 < lam` (by evaluating at
`z = 0`). -/
theorem IsClassU.pos_lam {lam : ℝ} {f : ℂ → ℂ} (hf : IsClassU lam f) : 0 < lam := by
  have h0 := hf.norm_dslope_inv_sq_mul_deriv_sub_one_lt (mem_ball_self one_pos)
  rw [hf.isNormalizedAnalytic.dslope_zero, hf.isNormalizedAnalytic.deriv_zero, inv_one, one_pow,
    one_mul, sub_self, norm_zero] at h0
  exact h0

/-- Membership in `Papers.arxiv_2011_08700.IsClassU lam` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsClassU.congr {lam : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsClassU lam f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsClassU lam f₂ := by
  have hf₂A : IsNormalizedAnalytic f₂ := hf.isNormalizedAnalytic.congr heq
  have hdslope : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f₂ 0 z = dslope f₁ 0 z := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      rw [hf₂A.dslope_zero, hf.isNormalizedAnalytic.dslope_zero]
    · rw [hf₂A.dslope_eq_div hz0, hf.isNormalizedAnalytic.dslope_eq_div hz0, heq hz]
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f₂ z = deriv f₁ z := fun z hz ↦
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).symm.deriv_eq
  refine ⟨hf₂A, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hdslope z hz]
    exact hf.dslope_ne_zero hz
  · rw [hdslope z hz, hderiv z hz]
    exact hf.norm_dslope_inv_sq_mul_deriv_sub_one_lt hz

end ClassU

/-! ### Subordination target and extremal function -/

section Extremal

/-- The extremal subordination target `z ↦ 1 / ((1 + z) * (1 + lam * z))` for the class
$\mathcal{U}(\lambda)$. -/
noncomputable def extremalSubordTarget (lam : ℝ) (z : ℂ) : ℂ :=
  1 / ((1 + z) * (1 + (lam : ℂ) * z))

/-- Definitional formula for `Papers.arxiv_2011_08700.extremalSubordTarget`. -/
theorem extremalSubordTarget_def (lam : ℝ) :
    extremalSubordTarget lam = fun z : ℂ ↦ 1 / ((1 + z) * (1 + (lam : ℂ) * z)) := by rfl

/-- Pointwise evaluation formula `extremalSubordTarget lam z = 1 / ((1 + z) * (1 + lam * z))`. -/
@[simp, grind =]
theorem extremalSubordTarget_apply (lam : ℝ) (z : ℂ) :
    extremalSubordTarget lam z = 1 / ((1 + z) * (1 + (lam : ℂ) * z)) := by rfl

/-- The extremal subordination target equals `1` at the origin. -/
theorem extremalSubordTarget_zero (lam : ℝ) : extremalSubordTarget lam 0 = 1 := by simp

private lemma extremalSubordTarget_denom_ne_zero {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : (1 + z) * (1 + (lam : ℂ) * z) ≠ 0 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 + z ≠ 0 := fun h ↦ by
    have hzn : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [hzn, norm_neg, norm_one] at hz1
    exact lt_irrefl 1 hz1
  have hlz : ‖(lam : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    nlinarith [norm_nonneg z]
  have h1lz : 1 + (lam : ℂ) * z ≠ 0 := fun h ↦ by
    have hlzn : (lam : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h
    rw [hlzn, norm_neg, norm_one] at hlz
    exact lt_irrefl 1 hlz
  exact mul_ne_zero h1z h1lz

/-- For `0 ≤ lam ≤ 1`, `Papers.arxiv_2011_08700.extremalSubordTarget lam` is nonzero throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem extremalSubordTarget_ne_zero {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : extremalSubordTarget lam z ≠ 0 := by
  rw [extremalSubordTarget_apply]
  exact one_div_ne_zero (extremalSubordTarget_denom_ne_zero h0 h1 hz)

/-- For `0 ≤ lam ≤ 1`, `Papers.arxiv_2011_08700.extremalSubordTarget lam` is complex differentiable
on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_extremalSubordTarget {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    DifferentiableOn ℂ (extremalSubordTarget lam) (Metric.ball (0 : ℂ) 1) := by
  rw [extremalSubordTarget_def]
  refine (differentiableOn_const 1).div ?_ (fun z hz ↦ extremalSubordTarget_denom_ne_zero h0 h1 hz)
  exact ((differentiableOn_const 1).add differentiableOn_id).mul
    ((differentiableOn_const 1).add ((differentiableOn_const (lam : ℂ)).mul differentiableOn_id))

/-- The extremal function `z ↦ z / ((1 + z) * (1 + lam * z))` in the class
$\mathcal{U}(\lambda)$. -/
noncomputable def extremalClassU (lam : ℝ) (z : ℂ) : ℂ :=
  z / ((1 + z) * (1 + (lam : ℂ) * z))

/-- Definitional formula for `Papers.arxiv_2011_08700.extremalClassU`. -/
theorem extremalClassU_def (lam : ℝ) :
    extremalClassU lam = fun z : ℂ ↦ z / ((1 + z) * (1 + (lam : ℂ) * z)) := by rfl

/-- Pointwise evaluation formula `extremalClassU lam z = z / ((1 + z) * (1 + lam * z))`. -/
@[simp, grind =]
theorem extremalClassU_apply (lam : ℝ) (z : ℂ) :
    extremalClassU lam z = z / ((1 + z) * (1 + (lam : ℂ) * z)) := by rfl

/-- The extremal function vanishes at the origin. -/
theorem extremalClassU_zero (lam : ℝ) : extremalClassU lam 0 = 0 := by simp

private lemma hasDerivAt_extremalClassU {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (extremalClassU lam)
      ((1 - (lam : ℂ) * z ^ 2) / ((1 + z) * (1 + (lam : ℂ) * z)) ^ 2) z := by
  have hd_denom : HasDerivAt (fun w : ℂ ↦ (1 + w) * (1 + (lam : ℂ) * w))
      (1 * (1 + (lam : ℂ) * z) + (1 + z) * (lam : ℂ)) z := by
    have hA : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by simpa using (hasDerivAt_id z).const_add 1
    have hB : HasDerivAt (fun w : ℂ ↦ 1 + (lam : ℂ) * w) (lam : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (lam : ℂ)).const_add 1
    exact hA.mul hB
  have hdiv := (hasDerivAt_id z).div hd_denom (extremalSubordTarget_denom_ne_zero h0 h1 hz)
  have hfun : ((id : ℂ → ℂ) / fun w : ℂ ↦ (1 + w) * (1 + (lam : ℂ) * w)) =
      extremalClassU lam := rfl
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  simp only [id_eq]
  congr 1
  ring

/-- On `Metric.ball (0 : ℂ) 1` (for `0 ≤ lam ≤ 1`), the normalized difference quotient
`dslope (extremalClassU lam) 0` agrees pointwise with
`Papers.arxiv_2011_08700.extremalSubordTarget lam`. -/
theorem dslope_extremalClassU_zero {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (extremalClassU lam) 0 z = extremalSubordTarget lam z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, (hasDerivAt_extremalClassU h0 h1 (mem_ball_self one_pos)).deriv,
      extremalSubordTarget_zero]
    norm_num
  · rw [dslope_of_ne _ hz0, slope_def_field, extremalClassU_zero, sub_zero, sub_zero,
      extremalClassU_apply, extremalSubordTarget_apply]
    field_simp [extremalSubordTarget_denom_ne_zero h0 h1 hz, hz0]

/-- For `0 ≤ lam ≤ 1`, `Papers.arxiv_2011_08700.extremalClassU lam` belongs to
`Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_extremalClassU {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsNormalizedAnalytic (extremalClassU lam) := by
  refine isNormalizedAnalytic_iff.mpr ⟨?_, extremalClassU_zero lam, ?_⟩
  · exact fun z hz ↦ (hasDerivAt_extremalClassU h0 h1 hz).differentiableAt.differentiableWithinAt
  · have hder := (hasDerivAt_extremalClassU h0 h1 (mem_ball_self one_pos)).deriv
    simpa using hder

/-- For `0 < lam ≤ 1`, the extremal function `Papers.arxiv_2011_08700.extremalClassU lam` belongs
to `Papers.arxiv_2011_08700.IsClassU lam`. -/
theorem isClassU_extremalClassU {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    IsClassU lam (extremalClassU lam) := by
  refine (isClassU_iff_of_le_one h1).mpr ⟨isNormalizedAnalytic_extremalClassU h0.le h1, ?_⟩
  intro z hz
  have hds := dslope_extremalClassU_zero h0.le h1 z hz
  have hder := (hasDerivAt_extremalClassU h0.le h1 hz).deriv
  have hden := extremalSubordTarget_denom_ne_zero h0.le h1 hz
  have hid : (dslope (extremalClassU lam) 0 z)⁻¹ ^ 2 * deriv (extremalClassU lam) z - 1 =
      -(lam : ℂ) * z ^ 2 := by
    rw [hds, extremalSubordTarget_apply, one_div, inv_inv, hder,
      mul_div_cancel₀ _ (pow_ne_zero 2 hden)]
    ring
  rw [hid, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0.le, norm_pow]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  nlinarith

/-- For `0 ≤ lam ≤ 1`, the difference quotient `dslope (extremalClassU lam) 0` is subordinate to
`Papers.arxiv_2011_08700.extremalSubordTarget lam` on `Metric.ball (0 : ℂ) 1`. -/
theorem isSubordinate_dslope_extremalClassU {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsSubordinate (dslope (extremalClassU lam) 0) (extremalSubordTarget lam) :=
  (IsSubordinate.refl (extremalSubordTarget lam)).congr_left fun z hz ↦
    (dslope_extremalClassU_zero h0 h1 z hz).symm

end Extremal

/-! ### Fifth-coefficient threshold polynomial and root $\lambda_0$ -/

section ThresholdRoot

/-- The fifth-coefficient threshold polynomial
$P(\lambda) = 9\lambda^4 - 3\lambda^3 + \lambda^2 + 2\lambda - 1$. -/
def fifthCoeffThresholdPoly (lam : ℝ) : ℝ :=
  9 * lam ^ 4 - 3 * lam ^ 3 + lam ^ 2 + 2 * lam - 1

/-- Definitional formula for `Papers.arxiv_2011_08700.fifthCoeffThresholdPoly`. -/
theorem fifthCoeffThresholdPoly_def :
    fifthCoeffThresholdPoly = fun lam : ℝ ↦ 9 * lam ^ 4 - 3 * lam ^ 3 + lam ^ 2 + 2 * lam - 1 := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2011_08700.fifthCoeffThresholdPoly`. -/
@[simp, grind =]
theorem fifthCoeffThresholdPoly_apply (lam : ℝ) :
    fifthCoeffThresholdPoly lam = 9 * lam ^ 4 - 3 * lam ^ 3 + lam ^ 2 + 2 * lam - 1 := by rfl

/-- `Papers.arxiv_2011_08700.fifthCoeffThresholdPoly` is strictly monotone on `Set.Ici (0 : ℝ)`. -/
theorem fifthCoeffThresholdPoly_strictMonoOn :
    StrictMonoOn fifthCoeffThresholdPoly (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hfac : fifthCoeffThresholdPoly y - fifthCoeffThresholdPoly x =
      (y - x) * ((y - 2 / 9) ^ 2 * (9 * y + 1) + (x - 2 / 9) ^ 2 * (9 * x + 1) +
        y * (3 * x - 1 / 2) ^ 2 + 9 * y ^ 2 * x + x + 3 / 4 * y + 154 / 81) := by
    simp only [fifthCoeffThresholdPoly_apply]
    ring
  have hpos2 : 0 < (y - 2 / 9) ^ 2 * (9 * y + 1) + (x - 2 / 9) ^ 2 * (9 * x + 1) +
      y * (3 * x - 1 / 2) ^ 2 + 9 * y ^ 2 * x + x + 3 / 4 * y + 154 / 81 := by
    positivity
  linarith [mul_pos (sub_pos.mpr hxy) hpos2]

/-- Existence and uniqueness of the positive root $\lambda_0$ of
$9\lambda^4 - 3\lambda^3 + \lambda^2 + 2\lambda - 1 = 0$. -/
theorem existsUnique_pos_fifthCoeffThresholdPoly :
    ∃! lam : ℝ, 0 < lam ∧ fifthCoeffThresholdPoly lam = 0 := by
  have hcont : ContinuousOn fifthCoeffThresholdPoly (Set.Icc 0 1) := by
    rw [fifthCoeffThresholdPoly_def]
    fun_prop
  have h0 : fifthCoeffThresholdPoly 0 ≤ 0 := by norm_num
  have h1 : 0 ≤ fifthCoeffThresholdPoly 1 := by norm_num
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc zero_le_one hcont ⟨h0, h1⟩
  have hlam_pos : 0 < lam := by
    refine lt_of_le_of_ne hlam_mem.1 ?_
    intro heq
    rw [← heq] at hlam_eq
    norm_num at hlam_eq
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  exact fifthCoeffThresholdPoly_strictMonoOn.injOn hy_pos.le hlam_pos.le (hy_eq.trans hlam_eq.symm)

/-- The unique positive root $\lambda_0 \approx 0.400436$ of
$9\lambda^4 - 3\lambda^3 + \lambda^2 + 2\lambda - 1 = 0$. -/
noncomputable def lambdaZero : ℝ := (existsUnique_pos_fifthCoeffThresholdPoly).choose

/-- Positivity of the threshold root `Papers.arxiv_2011_08700.lambdaZero`. -/
theorem lambdaZero_pos : 0 < lambdaZero :=
  (existsUnique_pos_fifthCoeffThresholdPoly).choose_spec.1.1

/-- `Papers.arxiv_2011_08700.lambdaZero` is a root of
`Papers.arxiv_2011_08700.fifthCoeffThresholdPoly`. -/
theorem lambdaZero_root : fifthCoeffThresholdPoly lambdaZero = 0 :=
  (existsUnique_pos_fifthCoeffThresholdPoly).choose_spec.1.2

/-- Any positive root of `Papers.arxiv_2011_08700.fifthCoeffThresholdPoly` equals
`Papers.arxiv_2011_08700.lambdaZero`. -/
theorem lambdaZero_unique {lam : ℝ} (hpos : 0 < lam) (hroot : fifthCoeffThresholdPoly lam = 0) :
    lam = lambdaZero :=
  (existsUnique_pos_fifthCoeffThresholdPoly).choose_spec.2 lam ⟨hpos, hroot⟩

/-- Tight rational enclosure `0.400436 < Papers.arxiv_2011_08700.lambdaZero < 0.400437`. -/
theorem lambdaZero_bounds :
    (400436 / 1000000 : ℝ) < lambdaZero ∧ lambdaZero < (400437 / 1000000 : ℝ) := by
  have ha : fifthCoeffThresholdPoly (400436 / 1000000 : ℝ) < 0 := by norm_num
  have hb : 0 < fifthCoeffThresholdPoly (400437 / 1000000 : ℝ) := by norm_num
  have hmono := fifthCoeffThresholdPoly_strictMonoOn.monotoneOn
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hle_val := hmono lambdaZero_pos.le (by norm_num) hle
    rw [lambdaZero_root] at hle_val
    linarith
  · by_contra hle
    push Not at hle
    have hle_val := hmono (by norm_num) lambdaZero_pos.le hle
    rw [lambdaZero_root] at hle_val
    linarith

/-- The threshold root satisfies `Papers.arxiv_2011_08700.lambdaZero < 1`. -/
theorem lambdaZero_lt_one : lambdaZero < 1 := by
  linarith [lambdaZero_bounds.2]

/-- For `lambdaZero ≤ lam`, the threshold polynomial
`Papers.arxiv_2011_08700.fifthCoeffThresholdPoly lam` is nonnegative. -/
theorem fifthCoeffThresholdPoly_nonneg_of_lambdaZero_le {lam : ℝ} (h : lambdaZero ≤ lam) :
    0 ≤ fifthCoeffThresholdPoly lam := by
  have hle := fifthCoeffThresholdPoly_strictMonoOn.monotoneOn lambdaZero_pos.le
    (lambdaZero_pos.le.trans h) h
  rwa [lambdaZero_root] at hle

/-- For `lambdaZero ≤ lam`, the cubic coefficient `3 * lam ^ 3 + 3 * lam ^ 2 + 2 * lam - 1` is
strictly positive. -/
theorem three_cube_add_pos_of_lambdaZero_le {lam : ℝ} (h : lambdaZero ≤ lam) :
    0 < 3 * lam ^ 3 + 3 * lam ^ 2 + 2 * lam - 1 := by
  have h04 : 0 ≤ lam - 2 / 5 := by linarith [lambdaZero_bounds.1]
  have hid : 3 * lam ^ 3 + 3 * lam ^ 2 + 2 * lam - 1 =
      3 * (lam - 2 / 5) ^ 3 + 33 / 5 * (lam - 2 / 5) ^ 2 + 146 / 25 * (lam - 2 / 5) + 59 / 125 := by
    ring
  rw [hid]
  positivity

/-- For `lambdaZero ≤ lam ≤ 1`, the Prokhorov–Szynal parameters
$\mu = 2 + 3\lambda^2/(1+\lambda)$ and $\nu = 1 + 3\lambda^3/(1+\lambda)$ satisfy
`2 ≤ |μ| ≤ 4` and `(μ^2 + 8) / 12 ≤ ν`. -/
theorem prokhorovThreshold_of_lambdaZero_le {lam : ℝ} (h0 : lambdaZero ≤ lam) (h1 : lam ≤ 1) :
    2 ≤ |2 + 3 * lam ^ 2 / (1 + lam)| ∧ |2 + 3 * lam ^ 2 / (1 + lam)| ≤ 4 ∧
      ((2 + 3 * lam ^ 2 / (1 + lam)) ^ 2 + 8) / 12 ≤ 1 + 3 * lam ^ 3 / (1 + lam) := by
  have hlam_pos : 0 < lam := lambdaZero_pos.trans_le h0
  have hden_pos : 0 < 1 + lam := by linarith
  have hmu_ge : 2 ≤ 2 + 3 * lam ^ 2 / (1 + lam) := by
    have hfrac : 0 ≤ 3 * lam ^ 2 / (1 + lam) := by positivity
    linarith
  have hmu_le : 2 + 3 * lam ^ 2 / (1 + lam) ≤ 4 := by
    have hrem : 2 - 3 * lam ^ 2 / (1 + lam) =
        ((1 - lam) * (3 * lam + 1) + 1) / (1 + lam) := by
      field_simp [hden_pos.ne']
      ring
    have hrem_nonneg : 0 ≤ 2 - 3 * lam ^ 2 / (1 + lam) := by
      rw [hrem]
      have h1sub : 0 ≤ 1 - lam := sub_nonneg.mpr h1
      positivity
    linarith
  have habs : |2 + 3 * lam ^ 2 / (1 + lam)| = 2 + 3 * lam ^ 2 / (1 + lam) :=
    abs_of_nonneg (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rwa [habs]
  · rwa [habs]
  · have hdiff : 1 + 3 * lam ^ 3 / (1 + lam) - ((2 + 3 * lam ^ 2 / (1 + lam)) ^ 2 + 8) / 12 =
        lam ^ 2 * (9 * lam ^ 2 + 8 * lam - 4) / (4 * (1 + lam) ^ 2) := by
      field_simp [hden_pos.ne']
      ring
    have h04 : 0 ≤ lam - 2 / 5 := by linarith [lambdaZero_bounds.1]
    have hquad : 9 * lam ^ 2 + 8 * lam - 4 =
        9 * (lam - 2 / 5) ^ 2 + 76 / 5 * (lam - 2 / 5) + 16 / 25 := by ring
    have hquad_nonneg : 0 ≤ 9 * lam ^ 2 + 8 * lam - 4 := by
      rw [hquad]
      positivity
    have hdiff_nonneg : 0 ≤ 1 + 3 * lam ^ 3 / (1 + lam) -
        ((2 + 3 * lam ^ 2 / (1 + lam)) ^ 2 + 8) / 12 := by
      rw [hdiff]
      positivity
    linarith

end ThresholdRoot

/-! ### Domain-authentic witnesses -/

section Witnesses

private theorem isClassU_id {lam : ℝ} (hlam : 0 < lam) : IsClassU lam id := by
  have hdslope : ∀ z : ℂ, dslope id 0 z = 1 := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp
    · rw [isNormalizedAnalytic_id.dslope_eq_div hz0, id, div_self hz0]
  refine ⟨isNormalizedAnalytic_id, fun z _ ↦ by rw [hdslope z]; exact one_ne_zero, fun z _ ↦ ?_⟩
  simpa [hdslope z, deriv_id] using hlam

private theorem exists_isClassU_and_isSubordinate {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ∃ f : ℂ → ℂ, IsClassU lam f ∧
      IsSubordinate (dslope f 0) (extremalSubordTarget lam) ∧ f ≠ id := by
  refine ⟨extremalClassU lam, isClassU_extremalClassU h0 h1,
    isSubordinate_dslope_extremalClassU h0.le h1, fun heq ↦ ?_⟩
  have hhalf := congrArg (fun g : ℂ → ℂ ↦ g (1 / 2)) heq
  simp only [extremalClassU_apply, id_eq] at hhalf
  have hden_ne : (1 + (1 / 2 : ℂ)) * (1 + (lam : ℂ) * (1 / 2)) ≠ 0 :=
    extremalSubordTarget_denom_ne_zero h0.le h1 (by rw [mem_ball_zero_iff]; norm_num)
  have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hden_one : (1 + (1 / 2 : ℂ)) * (1 + (lam : ℂ) * (1 / 2)) = 1 :=
    mul_left_cancel₀ hhalf_ne (by linear_combination -((div_eq_iff hden_ne).mp hhalf))
  have hre := congrArg Complex.re hden_one
  norm_num at hre
  linarith

private theorem not_isClassU_add_sq {lam : ℝ} (hlam : lam ≤ 1) :
    ¬ IsClassU lam (fun z : ℂ ↦ z + z ^ 2) := by
  intro hf
  have hz : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hderiv : deriv (fun z : ℂ ↦ z + z ^ 2) (-1 / 2 : ℂ) = 0 := by
    have hd := (hasDerivAt_id' (-1 / 2 : ℂ)).fun_add (hasDerivAt_pow 2 (-1 / 2 : ℂ))
    rw [hd.deriv]
    norm_num
  have hlt := hf.norm_dslope_inv_sq_mul_deriv_sub_one_lt hz
  rw [hderiv, mul_zero, zero_sub, norm_neg, norm_one] at hlt
  linarith

end Witnesses

end Papers.arxiv_2011_08700
