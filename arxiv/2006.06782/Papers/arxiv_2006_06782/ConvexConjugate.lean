/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strong Convexity, Smoothness Equivalences, Bregman Duality, and ADA Regularizers

Coordinate-free variational inequalities for differentiable strongly convex and `L`-smooth
potentials on real inner product spaces and Hilbert spaces, Legendre–Fenchel conjugate and Bregman
divergence duality, and closed-form conjugate/primal calculus for the weighted quadratic
regularizers underlying Accelerated Dual Averaging (ADA) and Implicit Accelerated Dual Averaging
(iADA).

## Main declarations

- **Bregman divergence**: `bregmanDivergence`, `bregmanDivergence_def`, `bregmanDivergence_self`,
  `bregmanDivergence_eq_inner`, `bregmanDivergence_nonneg_of_convexOn`,
  `bregmanDivergence_eq_zero_iff_of_strictConvexOn`, `bregmanDivergence_add_smul`.
- **Strong convexity and combined strong-convexity–smoothness bounds**:
  `strongConvexOn_quad_lower_bound`, `strongConvexOn_inner_grad_sub_ge`,
  `strongConvexOn_norm_grad_sub_ge`, `bregmanDivergence_le_norm_grad_sub_sq_div`,
  `strongConvexOn_quad_grad_upper_bound`, `sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn`,
  `strongConvexOn_sub_half_norm_sq_convexOn`, `strongConvexOn_half_mul_norm_sq`,
  `div_two_mul_norm_grad_sub_sq_le_bregman`,
  `nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad`,
  `inner_grad_sub_ge_strongConvex_add_smooth_two_point`,
  `inner_grad_sub_ge_strongConvex_add_smooth`.
- **Smoothness equivalences**: `convex_lipschitzGrad_tfae`.
- **Hilbert conjugate duality**:
  `convexConj`, `convexConj_def`, `convexConj_apply`, `convexConj_add_const`,
  `convexConj_le_convexConj_of_le`, `isMaxOn_inner_sub_iff_grad_eq`,
  `existsUnique_isMaxOn_inner_sub_of_strongConvexOn`, `coe_convexConj_eq_fenchelConjugate`,
  `isGreatest_inner_sub_of_strongConvexOn`, `ciSup_inner_sub_of_strongConvexOn`,
  `hasLipschitzGrad_convexConj_of_strongConvexOn`, `hasGradientAt_convexConj_of_strongConvexOn`,
  `isMaxOn_inner_sub_gradient_convexConj`, `isMaxOn_inner_sub_iff_eq_gradient_convexConj`,
  `isMaxOn_inner_sub_convexConj_grad`, `convexConj_eq_inner_gradient_sub`,
  `gradient_convexConj_apply_grad`, `grad_apply_gradient_convexConj`,
  `bregmanDivergence_eq_bregmanDivergence_convexConj`, `gradient_convexConj_add_const`.
- **Weighted quadratic regularizer for ADA and iADA**:
  `adaQuadReg`, `adaQuadReg_def`, `adaQuadReg_apply`, `adaQuadRegGrad`, `adaQuadRegGrad_def`,
  `adaQuadRegGrad_apply`, `adaQuadConj`, `adaQuadConj_def`, `adaQuadConj_apply`,
  `adaQuadConjGrad`, `adaQuadConjGrad_def`, `adaQuadConjGrad_apply`, `adaPrimalObj`,
  `adaPrimalObj_def`, `adaPrimalObj_apply`, `hasFDerivAt_adaQuadReg`,
  `hasLipschitzGrad_adaQuadReg`, `strongConvexOn_adaQuadReg`, `convexOn_adaQuadReg`,
  `inner_sub_adaQuadReg_eq_conj_sub_sq`, `isMaxOn_inner_sub_adaQuadReg`,
  `isMaxOn_inner_sub_adaQuadReg_iff`, `isGreatest_inner_sub_adaQuadReg`,
  `ciSup_inner_sub_adaQuadReg`, `fenchelConjugate_adaQuadReg`, `convexConj_adaQuadReg`,
  `hasFDerivAt_adaQuadConj`, `hasLipschitzGrad_adaQuadConj`, `bregmanDivergence_adaQuadReg`,
  `bregmanDivergence_adaQuadConj`, `adaQuadConjGrad_adaQuadRegGrad`,
  `adaQuadRegGrad_adaQuadConjGrad`, `bregmanDivergence_adaQuadReg_eq_conj`,
  `adaPrimalObj_eq_min_add_sq`, `adaPrimalObj_apply_conjGrad`, `isMinOn_adaPrimalObj`,
  `isMinOn_adaPrimalObj_iff`, `isLeast_adaPrimalObj`, `ciInf_adaPrimalObj`,
  `sum_adaQuadReg_eq_adaQuadReg_add_const`.
- **Non-vacuity and sharpness witnesses**:
  `adaQuadReg_pos_witness`, `not_strongConvexOn_adaQuadReg_of_gt`,
  `not_convexOn_adaQuadReg_of_neg`, `not_exists_pos_strongConvexOn_adaQuadReg_of_neg`.

## Source correspondence

Read against `main.tex` (arXiv:2006.06782v4):

- Section 2 (`Lemma 2.1`): `strongConvexOn_quad_lower_bound`,
  `strongConvexOn_inner_grad_sub_ge`, `strongConvexOn_norm_grad_sub_ge`,
  `bregmanDivergence_le_norm_grad_sub_sq_div`, `strongConvexOn_quad_grad_upper_bound`,
  `sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn`.
- Section 2 (`Lemma 2.2`): `convex_lipschitzGrad_tfae`,
  `div_two_mul_norm_grad_sub_sq_le_bregman`,
  `nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad`,
  `inner_grad_sub_ge_strongConvex_add_smooth_two_point`,
  `inner_grad_sub_ge_strongConvex_add_smooth`.
- Section 2 (eq. (2.2) and `Lemma 2.3`):
  `bregmanDivergence`, `bregmanDivergence_eq_inner`, `bregmanDivergence_nonneg_of_convexOn`,
  `bregmanDivergence_eq_zero_iff_of_strictConvexOn`, `bregmanDivergence_add_smul`,
  `convexConj`, `isMaxOn_inner_sub_iff_grad_eq`,
  `existsUnique_isMaxOn_inner_sub_of_strongConvexOn`, `coe_convexConj_eq_fenchelConjugate`,
  `isGreatest_inner_sub_of_strongConvexOn`, `ciSup_inner_sub_of_strongConvexOn`,
  `hasLipschitzGrad_convexConj_of_strongConvexOn`, `hasGradientAt_convexConj_of_strongConvexOn`,
  `isMaxOn_inner_sub_gradient_convexConj`, `isMaxOn_inner_sub_iff_eq_gradient_convexConj`,
  `isMaxOn_inner_sub_convexConj_grad`, `convexConj_eq_inner_gradient_sub`,
  `gradient_convexConj_apply_grad`, `grad_apply_gradient_convexConj`,
  `bregmanDivergence_eq_bregmanDivergence_convexConj`, `convexConj_le_convexConj_of_le`.
- Section 4 (ADA/iADA regularizers and conjugates):
  `adaQuadReg`, `adaQuadRegGrad`, `adaQuadConj`, `adaQuadConjGrad`, `adaPrimalObj`,
  `hasFDerivAt_adaQuadReg`, `strongConvexOn_adaQuadReg`, `isMaxOn_inner_sub_adaQuadReg`,
  `isGreatest_inner_sub_adaQuadReg`, `ciSup_inner_sub_adaQuadReg`, `convexConj_adaQuadReg`,
  `hasFDerivAt_adaQuadConj`, `hasLipschitzGrad_adaQuadConj`, `bregmanDivergence_adaQuadReg`,
  `bregmanDivergence_adaQuadConj`, `adaQuadConjGrad_adaQuadRegGrad`,
  `adaQuadRegGrad_adaQuadConjGrad`, `adaPrimalObj_eq_min_add_sq`, `isMinOn_adaPrimalObj`,
  `sum_adaQuadReg_eq_adaQuadReg_add_const`, `convexConj_add_const`,
  `gradient_convexConj_add_const`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2006_06782

/-! ### Bregman divergence and gradient helpers -/

section BregmanCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bregman divergence `D_ψ(x, y) = ψ(x) - ψ(y) - Dψ(y)(x - y)` (eq. (2.2) of `main.tex`). -/
def bregmanDivergence (ψ : E → ℝ) (x y : E) : ℝ :=
  ψ x - ψ y - (fderiv ℝ ψ y) (x - y)

/-- Defining formula for `bregmanDivergence`. -/
theorem bregmanDivergence_def (ψ : E → ℝ) (x y : E) :
    bregmanDivergence ψ x y = ψ x - ψ y - (fderiv ℝ ψ y) (x - y) := rfl

/-- When `ψ` has Fréchet derivative `L` at `y`,
`bregmanDivergence ψ x y = ψ x - ψ y - L (x - y)`. -/
theorem bregmanDivergence_eq_of_hasFDerivAt {ψ : E → ℝ} {L : E →L[ℝ] ℝ} {y : E}
    (hy : HasFDerivAt ψ L y) (x : E) :
    bregmanDivergence ψ x y = ψ x - ψ y - L (x - y) := by
  rw [bregmanDivergence_def, hy.fderiv]

/-- The Bregman divergence of a point from itself vanishes. -/
@[simp, grind =]
theorem bregmanDivergence_self (ψ : E → ℝ) (x : E) : bregmanDivergence ψ x x = 0 := by
  simp [bregmanDivergence_def]

/-- Additivity of `bregmanDivergence` in the potential when both summands are differentiable at
`y`. -/
theorem bregmanDivergence_add {ψ φ : E → ℝ} {y : E}
    (hψ : DifferentiableAt ℝ ψ y) (hφ : DifferentiableAt ℝ φ y) (x : E) :
    bregmanDivergence (fun z ↦ ψ z + φ z) x y =
      bregmanDivergence ψ x y + bregmanDivergence φ x y := by
  simp only [bregmanDivergence_def, fderiv_fun_add hψ hφ, FunLike.coe_add, Pi.add_apply]
  ring

/-- Scalar homogeneity of `bregmanDivergence` in the potential. -/
theorem bregmanDivergence_const_mul (c : ℝ) (ψ : E → ℝ) (x y : E) :
    bregmanDivergence (fun z ↦ c * ψ z) x y = c * bregmanDivergence ψ x y := by
  by_cases hc : c = 0
  · subst hc
    have h0 : HasFDerivAt (fun _ : E ↦ (0 : ℝ)) (0 : E →L[ℝ] ℝ) y :=
      hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y
    have hfun : (fun z ↦ (0 : ℝ) * ψ z) = fun _ ↦ (0 : ℝ) := by ext z; simp
    rw [hfun, bregmanDivergence_eq_of_hasFDerivAt h0]
    simp
  · by_cases hd : DifferentiableAt ℝ ψ y
    · have hfd : HasFDerivAt (fun z ↦ c * ψ z) (c • fderiv ℝ ψ y) y := hd.hasFDerivAt.const_mul c
      rw [bregmanDivergence_eq_of_hasFDerivAt hfd, bregmanDivergence_def]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ c * ψ z) y := by
        intro hcd
        have hψ' : DifferentiableAt ℝ (fun z ↦ c⁻¹ * (c * ψ z)) y := hcd.const_mul c⁻¹
        have heq : (fun z ↦ c⁻¹ * (c * ψ z)) = ψ := by ext z; field_simp [hc]
        exact hd (heq ▸ hψ')
      rw [bregmanDivergence_def, bregmanDivergence_def,
        fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
      simp
      ring

/-- First-order supporting-hyperplane inequality for a globally convex differentiable function on a
real normed space: `0 ≤ bregmanDivergence ψ x y`. -/
theorem bregmanDivergence_nonneg_of_convexOn {ψ : E → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) (hd : Differentiable ℝ ψ) (x y : E) :
    0 ≤ bregmanDivergence ψ x y := by
  by_contra hneg
  push Not at hneg
  have hxy : x ≠ y := by
    rintro rfl
    rw [bregmanDivergence_self] at hneg
    exact lt_irrefl 0 hneg
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hc : 0 < (-bregmanDivergence ψ x y) / (2 * ‖x - y‖) := by
    have hpos : 0 < -bregmanDivergence ψ x y := neg_pos.mpr hneg
    positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (hd y).hasFDerivAt)) hc)
  let t : ℝ := min (1 / 2) ((δ / 2) / ‖x - y‖)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_lt : t * ‖x - y‖ < δ := by
    have hle : t * ‖x - y‖ ≤ ((δ / 2) / ‖x - y‖) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
    rw [div_mul_cancel₀ _ hnorm_pos.ne'] at hle
    linarith
  let w : E := y + t • (x - y)
  have hwy : w - y = t • (x - y) := by simp [w]
  have hwy_norm : ‖w - y‖ = t * ‖x - y‖ := by
    rw [hwy, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have herr := hball w (by rw [mem_ball, dist_eq_norm, hwy_norm]; exact ht_lt)
  rw [Real.norm_eq_abs, hwy_norm, hwy, map_smul, smul_eq_mul] at herr
  have herr_low := (abs_le.mp herr).1
  have hcomb : w = (1 - t) • y + t • x := by simp only [w]; module
  have hcv := hψ.2 (mem_univ y) (mem_univ x) (sub_nonneg.mpr ht_le_one) ht_pos.le
    (sub_add_cancel 1 t)
  rw [← hcomb] at hcv
  simp only [smul_eq_mul] at hcv
  have hupper : ψ w - ψ y - t * (fderiv ℝ ψ y) (x - y) ≤ t * bregmanDivergence ψ x y := by
    rw [bregmanDivergence_def]; linarith
  have hbound : -((-bregmanDivergence ψ x y) / (2 * ‖x - y‖) * (t * ‖x - y‖)) =
      (1 / 2 : ℝ) * (t * bregmanDivergence ψ x y) := by
    have hn0 : ‖x - y‖ ≠ 0 := hnorm_pos.ne'
    field_simp [hn0]
  have hneg_t : t * bregmanDivergence ψ x y < 0 := mul_neg_of_pos_of_neg ht_pos hneg
  linarith

/-- For a globally strictly convex differentiable potential `ψ`, `bregmanDivergence ψ x y = 0`
holds if and only if `x = y`. -/
theorem bregmanDivergence_eq_zero_iff_of_strictConvexOn {ψ : E → ℝ}
    (hψ : StrictConvexOn ℝ Set.univ ψ) (hd : Differentiable ℝ ψ) (x y : E) :
    bregmanDivergence ψ x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ hxy ▸ bregmanDivergence_self ψ x⟩
  by_contra hne
  have hstrict := hψ.2 (mem_univ y) (mem_univ x) (Ne.symm hne) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid_nn := bregmanDivergence_nonneg_of_convexOn hψ.convexOn hd
    ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x) y
  have hsub : ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x) - y = (1 / 2 : ℝ) • (x - y) := by module
  rw [bregmanDivergence_def, hsub, map_smul, smul_eq_mul] at hmid_nn
  rw [bregmanDivergence_def] at h0
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Additivity and scalar homogeneity of `bregmanDivergence`: for potentials `ψ, φ` differentiable
at the anchor `y` and any scalar `a : ℝ`, `bregmanDivergence (fun z ↦ ψ z + a * φ z) x y` equals
`bregmanDivergence ψ x y + a * bregmanDivergence φ x y`. -/
theorem bregmanDivergence_add_smul {ψ φ : E → ℝ} {y : E}
    (hψ : DifferentiableAt ℝ ψ y) (hφ : DifferentiableAt ℝ φ y) (a : ℝ) (x : E) :
    bregmanDivergence (fun z ↦ ψ z + a * φ z) x y =
      bregmanDivergence ψ x y + a * bregmanDivergence φ x y := by
  rw [bregmanDivergence_add hψ (hφ.const_mul a), bregmanDivergence_const_mul]

/-- An `m`-strongly convex function with `0 ≤ m` is convex. -/
theorem strongConvexOn_convexOn {m : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Set.univ m f) (hm : 0 ≤ m) : ConvexOn ℝ Set.univ f := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsc := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hsc ⊢
  have hnn : 0 ≤ a * b * (m / 2 * ‖x - y‖ ^ 2) := by positivity
  linarith

end BregmanCore

section GradientBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Equivalence between `HasGradientAt f v x` and `HasFDerivAt f (innerSL ℝ v) x` on a real
Hilbert space. -/
theorem hasGradientAt_iff_hasFDerivAt_innerSL {f : E → ℝ} {v x : E} :
    HasGradientAt f v x ↔ HasFDerivAt f (innerSL ℝ v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (InnerProductSpace.toDual ℝ E) v = innerSL ℝ v := by
    ext w
    simp [InnerProductSpace.toDual_apply_apply]
  rw [heq]

end GradientBridge

/-! ### Strong convexity and combined strong-convexity–smoothness inequalities -/

section StrongConvexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_sub_half_mul_norm_sq_le_div {m : ℝ} (hm : 0 < m) (u v : E) :
    inner ℝ u v - m / 2 * ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 / (2 * m) := by
  have hsq_nonneg : 0 ≤ ‖u - m • v‖ ^ 2 / (2 * m) := by positivity
  have hexp : ‖u - m • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * m * inner ℝ u v + m ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hm.le, real_inner_smul_right, mul_pow]
    ring
  have hdiv : ‖u - m • v‖ ^ 2 / (2 * m) =
      ‖u‖ ^ 2 / (2 * m) - inner ℝ u v + m / 2 * ‖v‖ ^ 2 := by
    rw [hexp]; have hm0 : m ≠ 0 := hm.ne'; field_simp
  linarith

/-- Quadratic tangent paraboloid lower bound (`Lemma 2.1(a)`):
`f x + ⟪g x, y - x⟫_ℝ + (m / 2) * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem strongConvexOn_quad_lower_bound {m : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ m f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (x y : E) : f x + inner ℝ (g x) (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  hf.add_inner_add_half_le_of_hasFDerivAt (hd x) y

/-- Strong monotonicity of the gradient (`Lemma 2.1(b)`):
`m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ`. -/
theorem strongConvexOn_inner_grad_sub_ge {m : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ m f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (x y : E) : m * ‖x - y‖ ^ 2 ≤ inner ℝ (g x - g y) (x - y) := by
  have h1 := hf.add_inner_add_half_le_of_hasFDerivAt (hd x) y
  have h2 := hf.add_inner_add_half_le_of_hasFDerivAt (hd y) x
  rw [norm_sub_rev y x] at h1
  have hin : inner ℝ (g x - g y) (x - y) = -inner ℝ (g x) (y - x) - inner ℝ (g y) (x - y) := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]; ring
  linarith

/-- Gradient norm coercivity lower bound `m * ‖x - y‖ ≤ ‖g x - g y‖` for an `m`-strongly convex
differentiable function. -/
theorem strongConvexOn_norm_grad_sub_ge {m : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ m f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (x y : E) : m * ‖x - y‖ ≤ ‖g x - g y‖ := by
  by_cases hxy : ‖x - y‖ = 0
  · rw [hxy, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have hmon := strongConvexOn_inner_grad_sub_ge hf hd x y
    have hcs := real_inner_le_norm (g x - g y) (x - y)
    have hmul : (m * ‖x - y‖) * ‖x - y‖ ≤ ‖g x - g y‖ * ‖x - y‖ := by nlinarith
    exact le_of_mul_le_mul_right hmul hpos

/-- Upper bound on the Bregman divergence of an `m`-strongly convex differentiable potential
(`0 < m`) by the squared gradient difference (`Lemma 2.1(c)`):
`bregmanDivergence f y x ≤ ‖g y - g x‖ ^ 2 / (2 * m)`. -/
theorem bregmanDivergence_le_norm_grad_sub_sq_div {m : ℝ} {f : E → ℝ} {g : E → E}
    (hm : 0 < m) (hf : StrongConvexOn Set.univ m f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (x y : E) :
    bregmanDivergence f y x ≤ ‖g y - g x‖ ^ 2 / (2 * m) := by
  have hlow := hf.add_inner_add_half_le_of_hasFDerivAt (hd y) x
  rw [norm_sub_rev x y] at hlow
  have hbreg : bregmanDivergence f y x = f y - f x - inner ℝ (g x) (y - x) := by
    rw [bregmanDivergence_eq_of_hasFDerivAt (hd x), innerSL_apply_apply]
  have hdiff : inner ℝ (g y - g x) (y - x) = -inner ℝ (g y) (x - y) - inner ℝ (g x) (y - x) := by
    rw [inner_sub_left, show x - y = -(y - x) by abel, inner_neg_right]; ring
  have hstep : bregmanDivergence f y x ≤ inner ℝ (g y - g x) (y - x) - m / 2 * ‖y - x‖ ^ 2 := by
    linarith
  exact hstep.trans (inner_sub_half_mul_norm_sq_le_div hm (g y - g x) (y - x))

/-- Quadratic gradient-norm upper bound for an `m`-strongly convex differentiable potential
(`0 < m`, `Lemma 2.1(c)`): `f y ≤ f x + ⟪g x, y - x⟫_ℝ + (1 / (2 * m)) * ‖g y - g x‖ ^ 2`. -/
theorem strongConvexOn_quad_grad_upper_bound {m : ℝ} {f : E → ℝ} {g : E → E}
    (hm : 0 < m) (hf : StrongConvexOn Set.univ m f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (x y : E) :
    f y ≤ f x + inner ℝ (g x) (y - x) + 1 / (2 * m) * ‖g y - g x‖ ^ 2 := by
  have hb := bregmanDivergence_le_norm_grad_sub_sq_div hm hf hd x y
  rw [bregmanDivergence_eq_of_hasFDerivAt (hd x), innerSL_apply_apply] at hb
  have hdiv : ‖g y - g x‖ ^ 2 / (2 * m) = 1 / (2 * m) * ‖g y - g x‖ ^ 2 := by ring
  linarith

/-- Polyak–Łojasiewicz inequality for an `m`-strongly convex differentiable potential (`0 < m`) at a
stationary point `g xStar = 0`: `f x - f xStar ≤ ‖g x‖ ^ 2 / (2 * m)`. -/
theorem sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn {m : ℝ} {f : E → ℝ} {g : E → E}
    (hm : 0 < m) (hf : StrongConvexOn Set.univ m f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) {xStar : E} (hstat : g xStar = 0) (x : E) :
    f x - f xStar ≤ ‖g x‖ ^ 2 / (2 * m) := by
  have hb := bregmanDivergence_le_norm_grad_sub_sq_div hm hf hd xStar x
  rw [bregmanDivergence_eq_of_hasFDerivAt (hd xStar), innerSL_apply_apply, hstat,
    inner_zero_left, sub_zero, sub_zero] at hb
  exact hb

/-- Subtracting `(m / 2) * ‖x‖ ^ 2` from an `m`-strongly convex function yields a convex
function. -/
theorem strongConvexOn_sub_half_norm_sq_convexOn {m : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Set.univ m f) :
    ConvexOn ℝ Set.univ (fun x ↦ f x - m / 2 * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsc := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hsc ⊢
  have hnorm : ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    have hzero : a + b - 1 = 0 := sub_eq_zero.mpr hab
    have halg : (a * ‖x‖) ^ 2 + 2 * (a * (b * inner ℝ x y)) + (b * ‖y‖) ^ 2 -
        (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2)) =
        a * (a + b - 1) * ‖x‖ ^ 2 + b * (a + b - 1) * ‖y‖ ^ 2 := by ring
    rw [hzero] at halg
    linarith
  rw [hnorm]
  linarith

/-- The quadratic function `x ↦ (m / 2) * ‖x‖ ^ 2` is `m`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_half_mul_norm_sq (m : ℝ) :
    StrongConvexOn Set.univ m (fun x : E ↦ m / 2 * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    have hzero : a + b - 1 = 0 := sub_eq_zero.mpr hab
    have halg : (a * ‖x‖) ^ 2 + 2 * (a * (b * inner ℝ x y)) + (b * ‖y‖) ^ 2 -
        (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2)) =
        a * (a + b - 1) * ‖x‖ ^ 2 + b * (a + b - 1) * ‖y‖ ^ 2 := by ring
    rw [hzero] at halg
    linarith
  rw [hnorm]
  linarith

/-- Baillon–Haddad Bregman lower bound (`Lemma 2.2(c)`): for a convex differentiable function `f`
satisfying the `L`-quadratic upper bound (`0 < L`),
`1 / (2 * L) * ‖g y - g x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫_ℝ`. -/
theorem div_two_mul_norm_grad_sub_sq_le_bregman {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : E, f v ≤ f u + inner ℝ (g u) (v - u) + L / 2 * ‖v - u‖ ^ 2) (x y : E) :
    1 / (2 * L) * ‖g y - g x‖ ^ 2 ≤ f y - f x - inner ℝ (g x) (y - x) := by
  let v : E := y - (1 / L) • (g y - g x)
  have hlow := hf.add_inner_le_of_hasFDerivAt (hd x) v
  have hup := hub y v
  have hvy : v - y = -((1 / L) • (g y - g x)) := by simp [v]
  have hvx : v - x = (y - x) - (1 / L) • (g y - g x) := by simp only [v]; abel
  have hnorm_vy : ‖v - y‖ ^ 2 = (1 / L) ^ 2 * ‖g y - g x‖ ^ 2 := by
    rw [hvy, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L), mul_pow]
  have hin_y : inner ℝ (g y) (v - y) = -(1 / L) * inner ℝ (g y) (g y - g x) := by
    rw [hvy, inner_neg_right, real_inner_smul_right]; ring
  have hin_x : inner ℝ (g x) (v - x) =
      inner ℝ (g x) (y - x) - (1 / L) * inner ℝ (g x) (g y - g x) := by
    rw [hvx, inner_sub_right, real_inner_smul_right]
  have hdiff_in : inner ℝ (g y) (g y - g x) - inner ℝ (g x) (g y - g x) = ‖g y - g x‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hcoeff : -(1 / L) + L / 2 * (1 / L) ^ 2 = -(1 / (2 * L)) := by
    have hL0 : L ≠ 0 := hL.ne'
    field_simp
    ring
  rw [hnorm_vy, hin_y] at hup
  rw [hin_x] at hlow
  have hkey : (1 / L) * (inner ℝ (g y) (g y - g x) - inner ℝ (g x) (g y - g x)) -
      L / 2 * ((1 / L) ^ 2 * ‖g y - g x‖ ^ 2) ≤ f y - f x - inner ℝ (g x) (y - x) := by linarith
  rw [hdiff_in] at hkey
  have halg : (1 / L) * ‖g y - g x‖ ^ 2 - L / 2 * ((1 / L) ^ 2 * ‖g y - g x‖ ^ 2) =
      1 / (2 * L) * ‖g y - g x‖ ^ 2 := by
    linear_combination -‖g y - g x‖ ^ 2 * hcoeff
  linarith

/-- Nesterov coercivity inequality for an `m`-strongly convex, `M`-smooth function (`0 < m`,
`0 < M`):
`m * M / (m + M) * ‖x - y‖ ^ 2 + 1 / (m + M) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ`. -/
theorem nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad {m M : ℝ} {f : E → ℝ} {g : E → E}
    (hm : 0 < m) (hM : 0 < M) (hf : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad M f g) (x y : E) :
    m * M / (m + M) * ‖x - y‖ ^ 2 + 1 / (m + M) * ‖g x - g y‖ ^ 2 ≤
      inner ℝ (g x - g y) (x - y) := by
  by_cases hsub : Subsingleton E
  · rw [Subsingleton.elim x y]; simp
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hmM : m ≤ M := hf.le_of_hasLipschitzGrad hsmooth
    rcases hmM.eq_or_lt with rfl | hlt
    · have hnorm_ge := strongConvexOn_norm_grad_sub_ge hf hsmooth.hasFDerivAt x y
      have hnorm_le := hsmooth.lipschitz x y
      have hnorm_eq : ‖g x - g y‖ = m * ‖x - y‖ := le_antisymm hnorm_le hnorm_ge
      have hmon := strongConvexOn_inner_grad_sub_ge hf hsmooth.hasFDerivAt x y
      have h2m : m + m ≠ 0 := (add_pos hm hm).ne'
      rw [hnorm_eq, mul_pow]
      have hlhs : m * m / (m + m) * ‖x - y‖ ^ 2 + 1 / (m + m) * (m ^ 2 * ‖x - y‖ ^ 2) =
          m * ‖x - y‖ ^ 2 := by field_simp [h2m]
      linarith
    · let φ : E → ℝ := fun z ↦ f z - m / 2 * ‖z‖ ^ 2
      let h : E → E := fun z ↦ g z - m • z
      have hφ_conv : ConvexOn ℝ Set.univ φ := strongConvexOn_sub_half_norm_sq_convexOn hf
      have hφ_deriv : ∀ z : E, HasFDerivAt φ (innerSL ℝ (h z)) z := fun z ↦ by
        have hnsq := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (m / 2)
        refine ((hsmooth.hasFDerivAt z).sub hnsq).congr_fderiv ?_
        ext v
        simp [h]
        ring
      have hφ_ub : ∀ u v : E,
          φ v ≤ φ u + inner ℝ (h u) (v - u) + (M - m) / 2 * ‖v - u‖ ^ 2 := fun u v ↦ by
        have hfu := hsmooth.apply_le_add_inner_add_div_norm_sq u v
        have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u (v - u) + ‖v - u‖ ^ 2 := by
          conv_lhs => rw [show v = u + (v - u) by abel]
          rw [norm_add_sq_real]
        simp only [φ, h, inner_sub_left, real_inner_smul_left]
        rw [hnsq]
        linarith
      have hpos : 0 < M - m := sub_pos.mpr hlt
      have hb1 := div_two_mul_norm_grad_sub_sq_le_bregman hpos hφ_conv hφ_deriv hφ_ub x y
      have hb2 := div_two_mul_norm_grad_sub_sq_le_bregman hpos hφ_conv hφ_deriv hφ_ub y x
      rw [norm_sub_rev (h y) (h x)] at hb1
      have hin : -inner ℝ (h x) (y - x) - inner ℝ (h y) (x - y) =
          inner ℝ (h x - h y) (x - y) := by
        calc
          -inner ℝ (h x) (y - x) - inner ℝ (h y) (x - y)
              = inner ℝ (h x) (x - y) - inner ℝ (h y) (x - y) := by
                  rw [show y - x = -(x - y) by abel, inner_neg_right, neg_neg]
          _ = inner ℝ (h x - h y) (x - y) := (inner_sub_left _ _ _).symm
      have hcoco : 1 / (M - m) * ‖h x - h y‖ ^ 2 ≤ inner ℝ (h x - h y) (x - y) := by
        have hsum : 1 / (2 * (M - m)) * ‖h x - h y‖ ^ 2 + 1 / (2 * (M - m)) * ‖h x - h y‖ ^ 2 =
            1 / (M - m) * ‖h x - h y‖ ^ 2 := by
          have h0 : M - m ≠ 0 := hpos.ne'; field_simp; ring
        linarith
      have hh_diff : h x - h y = (g x - g y) - m • (x - y) := by
        simp only [h, smul_sub]; abel
      have hnorm_hh : ‖h x - h y‖ ^ 2 =
          ‖g x - g y‖ ^ 2 - 2 * m * inner ℝ (g x - g y) (x - y) + m ^ 2 * ‖x - y‖ ^ 2 := by
        rw [hh_diff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hm.le, mul_pow,
          real_inner_smul_right]
        ring
      have hin_hh : inner ℝ (h x - h y) (x - y) =
          inner ℝ (g x - g y) (x - y) - m * ‖x - y‖ ^ 2 := by
        rw [hh_diff, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hnorm_hh, hin_hh] at hcoco
      have hmul := mul_le_mul_of_nonneg_left hcoco hpos.le
      rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at hmul
      have hsum_pos : 0 < m + M := add_pos hm hM
      have hmul2 : (m + M) * (m * M / (m + M) * ‖x - y‖ ^ 2 +
          1 / (m + M) * ‖g x - g y‖ ^ 2) ≤ (m + M) * inner ℝ (g x - g y) (x - y) := by
        have hne : m + M ≠ 0 := hsum_pos.ne'
        have hlhs : (m + M) * (m * M / (m + M) * ‖x - y‖ ^ 2 +
            1 / (m + M) * ‖g x - g y‖ ^ 2) =
            m * M * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 := by field_simp [hne]
        linarith
      exact le_of_mul_le_mul_left hmul2 hsum_pos

/-- Two-point combined `m`-strong-convexity and `L`-smoothness lower bound (`0 ≤ m`, `0 < L`):
`(m / 2) * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 / (2 * L) ≤ ⟪g x - g y, x - y⟫_ℝ`. -/
theorem inner_grad_sub_ge_strongConvex_add_smooth_two_point {m L : ℝ} {f : E → ℝ} {g : E → E}
    (hm : 0 ≤ m) (hL : 0 < L) (hf : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    m / 2 * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 / (2 * L) ≤ inner ℝ (g x - g y) (x - y) := by
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn hf hm
  have hsm := div_two_mul_norm_grad_sub_sq_le_bregman hL hf_conv hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq y x
  have hsc := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y
  rw [norm_sub_rev y x] at hsc
  have hin : inner ℝ (g x - g y) (x - y) = -inner ℝ (g x) (y - x) - inner ℝ (g y) (x - y) := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]; ring
  have hdiv : ‖g x - g y‖ ^ 2 / (2 * L) = 1 / (2 * L) * ‖g x - g y‖ ^ 2 := by ring
  linarith

/-- Combined `m`-strong-convexity and `L`-smoothness inner-product bound around a stationary point
`g xStar = 0` (`0 ≤ m`, `0 < L`):
`(m / 2) * ‖x - xStar‖ ^ 2 + ‖g x‖ ^ 2 / (2 * L) ≤ ⟪g x, x - xStar⟫_ℝ`. -/
theorem inner_grad_sub_ge_strongConvex_add_smooth {m L : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hm : 0 ≤ m) (hL : 0 < L) (hf : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hg0 : g xStar = 0) (x : E) :
    m / 2 * ‖x - xStar‖ ^ 2 + ‖g x‖ ^ 2 / (2 * L) ≤ inner ℝ (g x) (x - xStar) := by
  simpa only [hg0, sub_zero] using
    inner_grad_sub_ge_strongConvex_add_smooth_two_point hm hL hf hsmooth x xStar
end StrongConvexity

/-! ### Smoothness equivalences for convex differentiable potentials -/

section SmoothnessEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-way equivalence (`List.TFAE`) for a globally convex differentiable potential `f : E → ℝ`
with gradient field `g : E → E` and smoothness parameter `0 < L` (`Lemma 2.2`):
1. Global `L`-Lipschitz gradient: `∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖`.
2. Quadratic Taylor upper bound: `∀ x y, f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`.
3. Bregman gradient-norm lower bound:
   `∀ x y, f x + ⟪g x, y - x⟫_ℝ + (1 / (2 * L)) * ‖g y - g x‖ ^ 2 ≤ f y`. -/
theorem convex_lipschitzGrad_tfae {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hL : 0 < L)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    List.TFAE [
      ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖,
      ∀ x y : E, f y ≤ f x + inner ℝ (g x) (y - x) + L / 2 * ‖y - x‖ ^ 2,
      ∀ x y : E, f x + inner ℝ (g x) (y - x) + 1 / (2 * L) * ‖g y - g x‖ ^ 2 ≤ f y] := by
  tfae_have 1 → 2 := fun h1 x y ↦
    (TauCeti.hasLipschitzGrad_iff.mpr ⟨hL.le, hd, h1⟩).apply_le_add_inner_add_div_norm_sq x y
  tfae_have 2 → 3 := fun h2 x y ↦ by
    have hb := div_two_mul_norm_grad_sub_sq_le_bregman hL hf hd h2 x y; linarith
  tfae_have 3 → 1 := fun h3 x y ↦ by
    have hxy := h3 x y; have hyx := h3 y x
    rw [norm_sub_rev (g y) (g x)] at hxy
    have hin : -inner ℝ (g x) (y - x) - inner ℝ (g y) (x - y) = inner ℝ (g x - g y) (x - y) := by
      rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]; ring
    have htwo : 1 / (2 * L) * ‖g x - g y‖ ^ 2 + 1 / (2 * L) * ‖g x - g y‖ ^ 2 =
        1 / L * ‖g x - g y‖ ^ 2 := by have hL0 : L ≠ 0 := hL.ne'; field_simp; ring
    have hcoco : 1 / L * ‖g x - g y‖ ^ 2 ≤ inner ℝ (g x - g y) (x - y) := by linarith
    have hcs : 1 / L * ‖g x - g y‖ ^ 2 ≤ ‖g x - g y‖ * ‖x - y‖ :=
      hcoco.trans (real_inner_le_norm (g x - g y) (x - y))
    have hmul : ‖g x - g y‖ ^ 2 ≤ L * (‖g x - g y‖ * ‖x - y‖) := by
      have hm := mul_le_mul_of_nonneg_left hcs hL.le
      rwa [← mul_assoc, mul_one_div_cancel hL.ne', one_mul] at hm
    by_cases hg0 : ‖g x - g y‖ = 0
    · rw [hg0]; positivity
    · have hgpos : 0 < ‖g x - g y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
      exact le_of_mul_le_mul_left (by nlinarith : ‖g x - g y‖ * ‖g x - g y‖ ≤
        ‖g x - g y‖ * (L * ‖x - y‖)) hgpos
  tfae_finish

end SmoothnessEquivalence

/-! ### Bregman divergence properties and Hilbert-space convex conjugate duality -/

section BregmanAndConjugateDuality

section InnerProductBregman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product representation of `bregmanDivergence` when `ψ` has Fréchet derivative
`innerSL ℝ (gψ y)` at the anchor `y`. -/
theorem bregmanDivergence_eq_inner {ψ : E → ℝ} {gψ : E → E} {y : E}
    (hy : HasFDerivAt ψ (innerSL ℝ (gψ y)) y) (x : E) :
    bregmanDivergence ψ x y = ψ x - ψ y - inner ℝ (gψ y) (x - y) := by
  rw [bregmanDivergence_eq_of_hasFDerivAt hy, innerSL_apply_apply]
/-- Real-valued Legendre–Fenchel conjugate
`convexConj ψ z = (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) z).toReal`
of a potential `ψ : E → ℝ` on a real inner product space `E`. -/
def convexConj (ψ : E → ℝ) (z : E) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) z).toReal
/-- Function-level defining formula for `convexConj`. -/
theorem convexConj_def (ψ : E → ℝ) :
    convexConj ψ =
      fun z ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) z).toReal := rfl
/-- Pointwise evaluation formula for `convexConj`. -/
@[grind =]
theorem convexConj_apply (ψ : E → ℝ) (z : E) :
    convexConj ψ z =
      (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) z).toReal := rfl
/-- Shifting a potential `ψ` by an additive constant `c : ℝ` subtracts `c` from `convexConj` at
every dual point `z` where the conjugate of `ψ` is finite (`≠ ⊤`). -/
theorem convexConj_add_const {ψ : E → ℝ} (c : ℝ) {z : E}
    (hz : TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) z ≠ ⊤) :
    convexConj (fun x ↦ ψ x + c) z = convexConj ψ z - c := by
  have hbot : TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) z ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top (ψ 0)) z
  rw [convexConj_apply, convexConj_apply]
  have hcast : (fun x ↦ ((ψ x + c : ℝ) : EReal)) = fun x ↦ (ψ x : EReal) + (c : EReal) :=
    funext fun x ↦ EReal.coe_add (ψ x) c
  rw [hcast, TauCeti.fenchelConjugate_add_const]
  set Fz : EReal := TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) z
  have hFz : Fz = ((Fz.toReal : ℝ) : EReal) := (EReal.coe_toReal hz hbot).symm
  conv_lhs => rw [hFz]
  rw [← EReal.coe_sub, EReal.toReal_coe]
/-- Pointwise order reversal of `convexConj` on finite conjugate points: if `∀ x, ψ₁ x ≤ ψ₂ x` and
the Fenchel conjugate of `ψ₁` is finite (`≠ ⊤`) at `z`, then `convexConj ψ₂ z ≤ convexConj ψ₁ z`. -/
theorem convexConj_le_convexConj_of_le {ψ₁ ψ₂ : E → ℝ} (hle : ∀ x : E, ψ₁ x ≤ ψ₂ x) {z : E}
    (hz₁ : TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ₁ x : EReal)) z ≠ ⊤) :
    convexConj ψ₂ z ≤ convexConj ψ₁ z := by
  have hanti : TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ₂ x : EReal)) z ≤
      TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ₁ x : EReal)) z :=
    TauCeti.fenchelConjugate_antitone (innerₗ E) (fun x ↦ EReal.coe_le_coe_iff.mpr (hle x)) z
  have hbot₂ : TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ₂ x : EReal)) z ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top (ψ₂ 0)) z
  rw [convexConj_apply, convexConj_apply]
  exact EReal.toReal_le_toReal hanti hbot₂ hz₁
/-- First-order optimality characterization for the conjugate maximization problem: for an
`m`-strongly convex differentiable potential `ψ : E → ℝ` (`0 ≤ m`) with gradient field `gψ`,
a point `x : E` globally maximizes `u ↦ ⟪z, u⟫_ℝ - ψ u` on `Set.univ` if and only if `gψ x = z`. -/
theorem isMaxOn_inner_sub_iff_grad_eq {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 ≤ m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ u : E, HasFDerivAt ψ (innerSL ℝ (gψ u)) u) (z x : E) :
    IsMaxOn (fun u ↦ inner ℝ z u - ψ u) Set.univ x ↔ gψ x = z := by
  rw [isMaxOn_iff]
  constructor
  · intro hmax
    by_contra hne
    have hpos : 0 < ‖gψ x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hc : 0 < (1 / 2 : ℝ) * ‖gψ x - z‖ := by positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (hd x))) hc)
    let t : ℝ := (δ / 2) / ‖gψ x - z‖
    have ht : 0 < t := by positivity
    let w : E := x - t • (gψ x - z)
    have hwx : w - x = -(t • (gψ x - z)) := by simp [w]
    have hwx_norm : ‖w - x‖ = δ / 2 := by
      rw [hwx, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
      exact div_mul_cancel₀ (δ / 2) hpos.ne'
    have herr := hball w (by rw [mem_ball, dist_eq_norm, hwx_norm]; linarith)
    rw [innerSL_apply_apply, Real.norm_eq_abs] at herr
    have herr_upp := (abs_le.mp herr).2
    have hmax_w : inner ℝ z w - ψ w ≤ inner ℝ z x - ψ x := hmax w (mem_univ w)
    have hin_low : inner ℝ (z - gψ x) (w - x) ≤ ψ w - ψ x - inner ℝ (gψ x) (w - x) := by
      rw [inner_sub_left, inner_sub_right]; linarith
    have hin_eq : inner ℝ (z - gψ x) (w - x) = t * ‖gψ x - z‖ ^ 2 := by
      rw [hwx, inner_neg_right, real_inner_smul_right,
        show z - gψ x = -(gψ x - z) by abel, inner_neg_left, real_inner_self_eq_norm_sq]
      ring
    have hrhs_eq : (1 / 2 : ℝ) * ‖gψ x - z‖ * ‖w - x‖ = (1 / 2 : ℝ) * (t * ‖gψ x - z‖ ^ 2) := by
      rw [hwx, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]; ring
    have hprod_pos : 0 < t * ‖gψ x - z‖ ^ 2 := by positivity
    linarith
  · intro hgx u _
    have hconv : ConvexOn ℝ Set.univ ψ := strongConvexOn_convexOn hψ hm
    have htan := hconv.add_inner_le_of_hasFDerivAt (hd x) u
    rw [hgx, inner_sub_right] at htan
    linarith

end InnerProductBregman

section HilbertConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Existence and uniqueness of the global maximizer of `x ↦ ⟪z, x⟫_ℝ - ψ x` on a real Hilbert
space `E` for any `m`-strongly convex differentiable potential `ψ : E → ℝ` (`0 < m`). -/
theorem existsUnique_isMaxOn_inner_sub_of_strongConvexOn {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ x : E, HasFDerivAt ψ (innerSL ℝ (gψ x)) x) (z : E) :
    ∃! xHat : E, IsMaxOn (fun x ↦ inner ℝ z x - ψ x) Set.univ xHat := by
  classical
  let Φ : E → ℝ := fun x ↦ ψ x - inner ℝ z x
  have hΦ_bdd : BddBelow (range Φ) := by
    refine ⟨ψ 0 - ‖z - gψ 0‖ ^ 2 / (2 * m), ?_⟩
    rintro _ ⟨x, rfl⟩
    have hlow := hψ.add_inner_add_half_le_of_hasFDerivAt (hd 0) x
    simp only [sub_zero] at hlow
    have hsq := inner_sub_half_mul_norm_sq_le_div hm (z - gψ 0) x
    rw [inner_sub_left] at hsq
    dsimp only [Φ]; linarith
  have hΦ_ne : (range Φ).Nonempty := ⟨Φ 0, 0, rfl⟩
  let v : ℝ := sInf (range Φ)
  have hv_le : ∀ x : E, v ≤ Φ x := fun x ↦ csInf_le hΦ_bdd ⟨x, rfl⟩
  have hex_seq : ∀ n : ℕ, ∃ x : E, Φ x < v + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨x, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt hΦ_ne
        (lt_add_of_pos_right v (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨x, hy⟩
  let u : ℕ → E := fun n ↦ (hex_seq n).choose
  have hu_lt : ∀ n : ℕ, Φ (u n) < v + 1 / ((n : ℝ) + 1) := fun n ↦ (hex_seq n).choose_spec
  have hmid_ineq : ∀ x y : E, m / 8 * ‖x - y‖ ^ 2 ≤ 1 / 2 * (Φ x - v) + 1 / 2 * (Φ y - v) := by
    intro x y
    have hsc := hψ.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid_v : v ≤ Φ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hv_le _
    have hin_mid : inner ℝ z ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
        1 / 2 * inner ℝ z x + 1 / 2 * inner ℝ z y := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [Φ, smul_eq_mul] at hsc hmid_v ⊢
    rw [hin_mid] at hmid_v; linarith
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < m / 8 * (ε / 2) ^ 2 by positivity)
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hsq_lt : m / 8 * ‖u n - u k‖ ^ 2 < m / 8 * (ε / 2) ^ 2 := by
      linarith [hmid_ineq (u n) (u k), hu_lt n, hu_lt k]
    have hsq : ‖u n - u k‖ ^ 2 < (ε / 2) ^ 2 := lt_of_mul_lt_mul_left hsq_lt (by positivity)
    have habs := sq_lt_sq.mp hsq
    rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (half_pos hε)] at habs
    rw [dist_eq_norm]; linarith
  obtain ⟨xHat, hxHat⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hΦ_cont : Continuous Φ :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt).sub
      (continuous_const.inner continuous_id)
  have hlim_rhs : Tendsto (fun n : ℕ ↦ v + 1 / ((n : ℝ) + 1)) atTop (𝓝 v) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := v)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hΦ_eq : Φ xHat = v := tendsto_nhds_unique (hΦ_cont.continuousAt.tendsto.comp hxHat)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun n ↦ hv_le (u n)) (fun n ↦ (hu_lt n).le))
  have hmax : IsMaxOn (fun x ↦ inner ℝ z x - ψ x) Set.univ xHat := by
    rw [isMaxOn_iff]; intro x _; have hx := hv_le x; dsimp only [Φ] at hΦ_eq hx; linarith
  refine ⟨xHat, hmax, fun y hy ↦ ?_⟩
  have hgx : gψ xHat = z := (isMaxOn_inner_sub_iff_grad_eq hm.le hψ hd z xHat).mp hmax
  have hgy : gψ y = z := (isMaxOn_inner_sub_iff_grad_eq hm.le hψ hd z y).mp hy
  have hnorm_le := strongConvexOn_norm_grad_sub_ge hψ hd y xHat
  rw [hgx, hgy, sub_self, norm_zero] at hnorm_le
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hnorm_le hm) (norm_nonneg _)))

/-- For an `m`-strongly convex differentiable potential `ψ : E → ℝ` (`0 < m`) on a Hilbert space,
the Fenchel conjugate is finite everywhere and equals `(convexConj ψ z : EReal)`. -/
theorem coe_convexConj_eq_fenchelConjugate {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ x : E, HasFDerivAt ψ (innerSL ℝ (gψ x)) x) (z : E) :
    ((convexConj ψ z : ℝ) : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) z := by
  obtain ⟨xHat, hmax, -⟩ := existsUnique_isMaxOn_inner_sub_of_strongConvexOn hm hψ hd z
  rw [isMaxOn_iff] at hmax
  have hle : TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) z ≤
      ((inner ℝ z xHat - ψ xHat : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rw [innerₗ_apply_apply, real_inner_comm z x, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hmax x (mem_univ x)
  have hge : ((inner ℝ z xHat - ψ xHat : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) z := by
    simpa only [innerₗ_apply_apply, real_inner_comm z xHat, EReal.coe_sub] using
      TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) xHat z
  rw [convexConj_apply, le_antisymm hle hge, EReal.toReal_coe]

/-- For an `m`-strongly convex differentiable potential `ψ : E → ℝ` (`0 < m`) on a Hilbert space,
`convexConj ψ z` is the greatest element of `(fun x ↦ ⟪z, x⟫_ℝ - ψ x) '' Set.univ`. -/
theorem isGreatest_inner_sub_of_strongConvexOn {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ x : E, HasFDerivAt ψ (innerSL ℝ (gψ x)) x) (z : E) :
    IsGreatest ((fun x ↦ inner ℝ z x - ψ x) '' Set.univ) (convexConj ψ z) := by
  obtain ⟨xHat, hmax, -⟩ := existsUnique_isMaxOn_inner_sub_of_strongConvexOn hm hψ hd z
  rw [isMaxOn_iff] at hmax
  have hcoe := coe_convexConj_eq_fenchelConjugate hm hψ hd z
  have hge : ((inner ℝ z xHat - ψ xHat : ℝ) : EReal) ≤ ((convexConj ψ z : ℝ) : EReal) := by
    rw [hcoe]
    simpa only [innerₗ_apply_apply, real_inner_comm z xHat, EReal.coe_sub] using
      TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun x ↦ (ψ x : EReal)) xHat z
  have hle : ((convexConj ψ z : ℝ) : EReal) ≤ ((inner ℝ z xHat - ψ xHat : ℝ) : EReal) := by
    rw [hcoe]; refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rw [innerₗ_apply_apply, real_inner_comm z x, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hmax x (mem_univ x)
  have hval : convexConj ψ z = inner ℝ z xHat - ψ xHat :=
    EReal.coe_eq_coe_iff.mp (le_antisymm hle hge)
  refine ⟨⟨xHat, mem_univ xHat, hval.symm⟩, ?_⟩
  rintro _ ⟨x, -, rfl⟩; rw [hval]; exact hmax x (mem_univ x)

/-- Real supremum characterization `(⨆ x : E, (⟪z, x⟫_ℝ - ψ x)) = convexConj ψ z` for an
`m`-strongly convex differentiable potential `ψ : E → ℝ` (`0 < m`) on a Hilbert space. -/
theorem ciSup_inner_sub_of_strongConvexOn {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ x : E, HasFDerivAt ψ (innerSL ℝ (gψ x)) x) (z : E) :
    (⨆ x : E, (inner ℝ z x - ψ x)) = convexConj ψ z := by
  obtain ⟨⟨xHat, -, hxHat_eq⟩, hub⟩ := isGreatest_inner_sub_of_strongConvexOn hm hψ hd z
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun x ↦ hub ⟨x, mem_univ x, rfl⟩) (fun w hw ↦ ⟨xHat, ?_⟩)
  dsimp only at hxHat_eq; linarith

private lemma exists_hasFDerivAt_and_grad_eq_convexConj {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ x : E, HasFDerivAt ψ (innerSL ℝ (gψ x)) x) :
    ∃ xHat : E → E,
      (∀ z : E, IsMaxOn (fun x ↦ inner ℝ z x - ψ x) Set.univ (xHat z)) ∧
      (∀ z : E, gψ (xHat z) = z) ∧
      (∀ z : E, convexConj ψ z = inner ℝ z (xHat z) - ψ (xHat z)) ∧
      (∀ z : E, HasFDerivAt (convexConj ψ) (innerSL ℝ (xHat z)) z) ∧
      (∀ z w : E, ‖xHat z - xHat w‖ ≤ (1 / m) * ‖z - w‖) := by
  classical
  let xHat : E → E := fun z ↦
    (existsUnique_isMaxOn_inner_sub_of_strongConvexOn hm hψ hd z).choose
  have hxMax : ∀ z : E, IsMaxOn (fun x ↦ inner ℝ z x - ψ x) Set.univ (xHat z) := fun z ↦
    (existsUnique_isMaxOn_inner_sub_of_strongConvexOn hm hψ hd z).choose_spec.1
  have hxg : ∀ z : E, gψ (xHat z) = z := fun z ↦
    (isMaxOn_inner_sub_iff_grad_eq hm.le hψ hd z (xHat z)).mp (hxMax z)
  have hxVal : ∀ z : E, convexConj ψ z = inner ℝ z (xHat z) - ψ (xHat z) := fun z ↦ by
    obtain ⟨⟨x₀, -, hx₀⟩, hub⟩ := isGreatest_inner_sub_of_strongConvexOn hm hψ hd z
    have hmax₀ : IsMaxOn (fun x ↦ inner ℝ z x - ψ x) Set.univ x₀ := by
      rw [isMaxOn_iff]; intro x _; dsimp only at hx₀ ⊢; rw [hx₀]; exact hub ⟨x, mem_univ x, rfl⟩
    have heq₀ : x₀ = xHat z :=
      (existsUnique_isMaxOn_inner_sub_of_strongConvexOn hm hψ hd z).choose_spec.2 x₀ hmax₀
    exact (heq₀ ▸ hx₀).symm
  have hxLip : ∀ z w : E, ‖xHat z - xHat w‖ ≤ (1 / m) * ‖z - w‖ := fun z w ↦ by
    have hcoer := strongConvexOn_norm_grad_sub_ge hψ hd (xHat z) (xHat w)
    rw [hxg z, hxg w] at hcoer
    have hmul := mul_le_mul_of_nonneg_left hcoer (one_div_nonneg.mpr hm.le)
    rwa [← mul_assoc, one_div_mul_cancel hm.ne', one_mul] at hmul
  have hxFDeriv : ∀ z : E, HasFDerivAt (convexConj ψ) (innerSL ℝ (xHat z)) z := fun z ↦ by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds z (show 0 < 2 * m * c by positivity)] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hlow_err : 0 ≤ convexConj ψ w - convexConj ψ z - inner ℝ (xHat z) (w - z) := by
      have hw_ge : inner ℝ w (xHat z) - ψ (xHat z) ≤ convexConj ψ w := by
        rw [hxVal w]; exact (isMaxOn_iff.mp (hxMax w)) (xHat z) (mem_univ (xHat z))
      have hin : inner ℝ w (xHat z) - inner ℝ z (xHat z) = inner ℝ (xHat z) (w - z) := by
        rw [← inner_sub_left, real_inner_comm]
      linarith [hxVal z]
    have hupp_err : convexConj ψ w - convexConj ψ z - inner ℝ (xHat z) (w - z) ≤
        ‖w - z‖ ^ 2 / (2 * m) := by
      have hsc := hψ.add_inner_add_half_le_of_hasFDerivAt (hd (xHat z)) (xHat w)
      rw [hxg z] at hsc
      have hsq := inner_sub_half_mul_norm_sq_le_div hm (w - z) (xHat w - xHat z)
      have hin : inner ℝ w (xHat w) - inner ℝ z (xHat z) - inner ℝ (xHat z) (w - z) -
          inner ℝ z (xHat w - xHat z) = inner ℝ (w - z) (xHat w - xHat z) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right,
          real_inner_comm (xHat z) w, real_inner_comm (xHat z) z]; ring
      linarith [hxVal w, hxVal z]
    rw [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg hlow_err]
    refine hupp_err.trans ?_
    rw [div_le_iff₀ (by positivity : 0 < 2 * m)]
    have hmul : ‖w - z‖ * ‖w - z‖ ≤ (2 * m * c) * ‖w - z‖ :=
      mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)
    nlinarith
  exact ⟨xHat, hxMax, hxg, hxVal, hxFDeriv, hxLip⟩

/-- On a real Hilbert space, the convex conjugate `convexConj ψ` of an `m`-strongly convex
differentiable potential `ψ : E → ℝ` (`0 < m`) has `(1 / m)`-Lipschitz gradient
`gradient (convexConj ψ)`. -/
theorem hasLipschitzGrad_convexConj_of_strongConvexOn {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ x : E, HasFDerivAt ψ (innerSL ℝ (gψ x)) x) :
    TauCeti.HasLipschitzGrad (1 / m) (convexConj ψ) (gradient (convexConj ψ)) := by
  obtain ⟨xHat, -, -, -, hxFDeriv, hxLip⟩ := exists_hasFDerivAt_and_grad_eq_convexConj hm hψ hd
  have hxGrad_eq : ∀ z : E, gradient (convexConj ψ) z = xHat z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hxFDeriv z)).gradient
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun z ↦ ?_, fun z w ↦ ?_⟩
  · rw [hxGrad_eq z]; exact hxFDeriv z
  · rw [hxGrad_eq z, hxGrad_eq w]; exact hxLip z w

/-- Everywhere `HasGradientAt` differentiability of `convexConj ψ` for an `m`-strongly convex
differentiable potential `ψ : E → ℝ` (`0 < m`) on a Hilbert space. -/
theorem hasGradientAt_convexConj_of_strongConvexOn {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ x : E, HasFDerivAt ψ (innerSL ℝ (gψ x)) x) (z : E) :
    HasGradientAt (convexConj ψ) (gradient (convexConj ψ) z) z :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    ((hasLipschitzGrad_convexConj_of_strongConvexOn hm hψ hd).hasFDerivAt z)
/-- The conjugate gradient `gradient (convexConj ψ) z` maximizes `x ↦ ⟪z, x⟫_ℝ - ψ x` over `E`. -/
theorem isMaxOn_inner_sub_gradient_convexConj {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ x : E, HasFDerivAt ψ (innerSL ℝ (gψ x)) x) (z : E) :
    IsMaxOn (fun x ↦ inner ℝ z x - ψ x) Set.univ (gradient (convexConj ψ) z) := by
  obtain ⟨xHat, hxMax, -, -, hxFDeriv, -⟩ := exists_hasFDerivAt_and_grad_eq_convexConj hm hψ hd
  rw [(hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hxFDeriv z)).gradient]
  exact hxMax z
/-- Unique argmax characterization of the conjugate gradient: `x` globally maximizes
`u ↦ ⟪z, u⟫_ℝ - ψ u` on `Set.univ` if and only if `x = gradient (convexConj ψ) z`. -/
theorem isMaxOn_inner_sub_iff_eq_gradient_convexConj {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ x : E, HasFDerivAt ψ (innerSL ℝ (gψ x)) x) (z x : E) :
    IsMaxOn (fun u ↦ inner ℝ z u - ψ u) Set.univ x ↔ x = gradient (convexConj ψ) z := by
  obtain ⟨x₀, _, huniq⟩ := existsUnique_isMaxOn_inner_sub_of_strongConvexOn hm hψ hd z
  have hg_eq : gradient (convexConj ψ) z = x₀ :=
    huniq _ (isMaxOn_inner_sub_gradient_convexConj hm hψ hd z)
  exact ⟨fun hx ↦ (huniq x hx).trans hg_eq.symm,
    fun h ↦ h ▸ isMaxOn_inner_sub_gradient_convexConj hm hψ hd z⟩
/-- Evaluation of `convexConj ψ z` at its maximizer `gradient (convexConj ψ) z`:
`convexConj ψ z = ⟪z, gradient (convexConj ψ) z⟫_ℝ - ψ (gradient (convexConj ψ) z)`. -/
theorem convexConj_eq_inner_gradient_sub {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ x : E, HasFDerivAt ψ (innerSL ℝ (gψ x)) x) (z : E) :
    convexConj ψ z =
      inner ℝ z (gradient (convexConj ψ) z) - ψ (gradient (convexConj ψ) z) := by
  obtain ⟨xHat, -, -, hxVal, hxFDeriv, -⟩ := exists_hasFDerivAt_and_grad_eq_convexConj hm hψ hd
  rw [(hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hxFDeriv z)).gradient]
  exact hxVal z
/-- Forward Legendre gradient inversion (`Lemma 2.3(a)`): `gradient (convexConj ψ) (gψ x) = x`
for any `m`-strongly convex differentiable potential `ψ : E → ℝ` (`0 < m`) on a Hilbert space. -/
theorem gradient_convexConj_apply_grad {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ u : E, HasFDerivAt ψ (innerSL ℝ (gψ u)) u) (x : E) :
    gradient (convexConj ψ) (gψ x) = x := by
  have hmax : IsMaxOn (fun u ↦ inner ℝ (gψ x) u - ψ u) Set.univ x :=
    (isMaxOn_inner_sub_iff_grad_eq hm.le hψ hd (gψ x) x).mpr rfl
  exact ((isMaxOn_inner_sub_iff_eq_gradient_convexConj hm hψ hd (gψ x) x).mp hmax).symm

/-- Reverse Legendre gradient inversion (`Lemma 2.3(a)`): `gψ (gradient (convexConj ψ) z) = z`
for any `m`-strongly convex differentiable potential `ψ : E → ℝ` (`0 < m`) on a Hilbert space. -/
theorem grad_apply_gradient_convexConj {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ u : E, HasFDerivAt ψ (innerSL ℝ (gψ u)) u) (z : E) :
    gψ (gradient (convexConj ψ) z) = z :=
  (isMaxOn_inner_sub_iff_grad_eq hm.le hψ hd z (gradient (convexConj ψ) z)).mp
    (isMaxOn_inner_sub_gradient_convexConj hm hψ hd z)

/-- Dual argmax characterization (`Lemma 2.3(a)`): `gψ x` globally maximizes
`z ↦ ⟪z, x⟫_ℝ - convexConj ψ z` on `Set.univ`. -/
theorem isMaxOn_inner_sub_convexConj_grad {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ u : E, HasFDerivAt ψ (innerSL ℝ (gψ u)) u) (x : E) :
    IsMaxOn (fun z ↦ inner ℝ z x - convexConj ψ z) Set.univ (gψ x) := by
  rw [isMaxOn_iff]
  intro z _
  have hval_gx : convexConj ψ (gψ x) = inner ℝ (gψ x) x - ψ x := by
    rw [convexConj_eq_inner_gradient_sub hm hψ hd (gψ x),
      gradient_convexConj_apply_grad hm hψ hd x]
  have hge_z : inner ℝ z x - ψ x ≤ convexConj ψ z := by
    have hgreatest := isGreatest_inner_sub_of_strongConvexOn hm hψ hd z
    exact hgreatest.2 ⟨x, mem_univ x, rfl⟩
  linarith

/-- Bregman divergence duality on a Hilbert space (`Lemma 2.3(b)`): for an `m`-strongly convex
differentiable potential `ψ : E → ℝ` (`0 < m`) with gradient field `gψ`,
`bregmanDivergence ψ x y = bregmanDivergence (convexConj ψ) (gψ y) (gψ x)`. -/
theorem bregmanDivergence_eq_bregmanDivergence_convexConj {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ u : E, HasFDerivAt ψ (innerSL ℝ (gψ u)) u) (x y : E) :
    bregmanDivergence ψ x y = bregmanDivergence (convexConj ψ) (gψ y) (gψ x) := by
  have hconj_hd := (hasLipschitzGrad_convexConj_of_strongConvexOn hm hψ hd).hasFDerivAt
  rw [bregmanDivergence_eq_inner (hd y) x, bregmanDivergence_eq_inner (hconj_hd (gψ x)) (gψ y)]
  have hgx := gradient_convexConj_apply_grad hm hψ hd x
  have hgy := gradient_convexConj_apply_grad hm hψ hd y
  have hvx := convexConj_eq_inner_gradient_sub hm hψ hd (gψ x)
  have hvy := convexConj_eq_inner_gradient_sub hm hψ hd (gψ y)
  rw [hgx] at hvx ⊢
  rw [hgy] at hvy
  rw [hvx, hvy, inner_sub_right, inner_sub_right, real_inner_comm x (gψ y),
    real_inner_comm x (gψ x)]
  ring
/-- Shifting an `m`-strongly convex differentiable potential `ψ` (`0 < m`) by an additive constant
`c : ℝ` leaves `gradient (convexConj (fun x ↦ ψ x + c))` unchanged. -/
theorem gradient_convexConj_add_const {m : ℝ} {ψ : E → ℝ} {gψ : E → E}
    (hm : 0 < m) (hψ : StrongConvexOn Set.univ m ψ)
    (hd : ∀ u : E, HasFDerivAt ψ (innerSL ℝ (gψ u)) u) (c : ℝ) (z : E) :
    gradient (convexConj (fun x ↦ ψ x + c)) z = gradient (convexConj ψ) z := by
  have heq : convexConj (fun x ↦ ψ x + c) = fun w ↦ convexConj ψ w - c := by
    ext w; refine convexConj_add_const c ?_
    rw [← coe_convexConj_eq_fenchelConjugate hm hψ hd w]; exact EReal.coe_ne_top _
  rw [heq]
  have hdf : HasFDerivAt (fun w ↦ convexConj ψ w - c)
      (innerSL ℝ (gradient (convexConj ψ) z)) z :=
    ((hasLipschitzGrad_convexConj_of_strongConvexOn hm hψ hd).hasFDerivAt z).sub_const c
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hdf).gradient
end HilbertConjugate
end BregmanAndConjugateDuality

/-! ### Weighted quadratic regularizer for ADA and iADA -/

section AdaQuadraticRegularizer
section NormedGroupDefs
variable {E : Type*} [NormedAddCommGroup E]
/-- Weighted quadratic regularizer `(A / 2) * ‖x - x0‖ ^ 2` anchored at `x0 : E` with weight
`A : ℝ`. -/
def adaQuadReg (A : ℝ) (x0 x : E) : ℝ := (A / 2) * ‖x - x0‖ ^ 2
/-- Function-level defining formula for `adaQuadReg`. -/
theorem adaQuadReg_def (A : ℝ) (x0 : E) : adaQuadReg A x0 = fun x ↦ (A / 2) * ‖x - x0‖ ^ 2 := rfl
/-- Pointwise evaluation formula for `adaQuadReg`. -/
@[simp, grind =]
theorem adaQuadReg_apply (A : ℝ) (x0 x : E) : adaQuadReg A x0 x = (A / 2) * ‖x - x0‖ ^ 2 := rfl
end NormedGroupDefs

section NormedDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Gradient field `A • (x - x0)` of `adaQuadReg A x0`. -/
def adaQuadRegGrad (A : ℝ) (x0 x : E) : E := A • (x - x0)
/-- Function-level defining formula for `adaQuadRegGrad`. -/
theorem adaQuadRegGrad_def (A : ℝ) (x0 : E) : adaQuadRegGrad A x0 = fun x ↦ A • (x - x0) := rfl
/-- Pointwise evaluation formula for `adaQuadRegGrad`. -/
@[simp, grind =]
theorem adaQuadRegGrad_apply (A : ℝ) (x0 x : E) : adaQuadRegGrad A x0 x = A • (x - x0) := rfl
/-- Closed-form conjugate gradient `x0 + A⁻¹ • z` of `adaQuadConj A x0`. -/
def adaQuadConjGrad (A : ℝ) (x0 z : E) : E := x0 + A⁻¹ • z
/-- Function-level defining formula for `adaQuadConjGrad`. -/
theorem adaQuadConjGrad_def (A : ℝ) (x0 : E) : adaQuadConjGrad A x0 = fun z ↦ x0 + A⁻¹ • z := rfl
/-- Pointwise evaluation formula for `adaQuadConjGrad`. -/
@[simp, grind =]
theorem adaQuadConjGrad_apply (A : ℝ) (x0 z : E) : adaQuadConjGrad A x0 z = x0 + A⁻¹ • z := rfl
/-- Left inverse identity `adaQuadConjGrad A x0 (adaQuadRegGrad A x0 x) = x` for `0 < A`. -/
@[grind =]
theorem adaQuadConjGrad_adaQuadRegGrad {A : ℝ} (hA : 0 < A) (x0 x : E) :
    adaQuadConjGrad A x0 (adaQuadRegGrad A x0 x) = x := by
  simp only [adaQuadConjGrad_apply, adaQuadRegGrad_apply, smul_smul, inv_mul_cancel₀ hA.ne',
    one_smul, add_sub_cancel]
/-- Right inverse identity `adaQuadRegGrad A x0 (adaQuadConjGrad A x0 z) = z` for `0 < A`. -/
@[grind =]
theorem adaQuadRegGrad_adaQuadConjGrad {A : ℝ} (hA : 0 < A) (x0 z : E) :
    adaQuadRegGrad A x0 (adaQuadConjGrad A x0 z) = z := by
  simp only [adaQuadRegGrad_apply, adaQuadConjGrad_apply, add_sub_cancel_left, smul_smul,
    mul_inv_cancel₀ hA.ne', one_smul]
end NormedDefs

section InnerProductProps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Closed-form convex conjugate `⟪z, x0⟫_ℝ + ‖z‖ ^ 2 / (2 * A)` of `adaQuadReg A x0`
for `0 < A`. -/
def adaQuadConj (A : ℝ) (x0 z : E) : ℝ := inner ℝ z x0 + ‖z‖ ^ 2 / (2 * A)
/-- Function-level defining formula for `adaQuadConj`. -/
theorem adaQuadConj_def (A : ℝ) (x0 : E) :
    adaQuadConj A x0 = fun z ↦ inner ℝ z x0 + ‖z‖ ^ 2 / (2 * A) := rfl
/-- Pointwise evaluation formula for `adaQuadConj`. -/
@[simp, grind =]
theorem adaQuadConj_apply (A : ℝ) (x0 z : E) :
    adaQuadConj A x0 z = inner ℝ z x0 + ‖z‖ ^ 2 / (2 * A) := rfl
/-- Dual-averaging primal objective `⟪-z, x - x0⟫_ℝ + (A / 2) * ‖x - x0‖ ^ 2`. -/
def adaPrimalObj (A : ℝ) (x0 z x : E) : ℝ := inner ℝ (-z) (x - x0) + (A / 2) * ‖x - x0‖ ^ 2
/-- Function-level defining formula for `adaPrimalObj`. -/
theorem adaPrimalObj_def (A : ℝ) (x0 z : E) :
    adaPrimalObj A x0 z = fun x ↦ inner ℝ (-z) (x - x0) + (A / 2) * ‖x - x0‖ ^ 2 := rfl
/-- Pointwise evaluation formula for `adaPrimalObj`. -/
@[simp, grind =]
theorem adaPrimalObj_apply (A : ℝ) (x0 z x : E) :
    adaPrimalObj A x0 z x = inner ℝ (-z) (x - x0) + (A / 2) * ‖x - x0‖ ^ 2 := rfl
/-- Fréchet derivative of `adaQuadReg A x0` at `x`:
`HasFDerivAt (adaQuadReg A x0) (innerSL ℝ (adaQuadRegGrad A x0 x)) x`. -/
theorem hasFDerivAt_adaQuadReg (A : ℝ) (x0 x : E) :
    HasFDerivAt (adaQuadReg A x0) (innerSL ℝ (adaQuadRegGrad A x0 x)) x := by
  have hshift : HasFDerivAt (fun y : E ↦ y - x0) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x0
  have hcomp := (hasStrictFDerivAt_norm_sq (x - x0)).hasFDerivAt.comp x hshift
  refine (hcomp.const_mul (A / 2)).congr_fderiv ?_
  ext v
  simp only [adaQuadRegGrad_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul,
    smul_eq_mul]
  ring
/-- Global `A`-smoothness of `adaQuadReg A x0` for `0 ≤ A`. -/
theorem hasLipschitzGrad_adaQuadReg {A : ℝ} (hA : 0 ≤ A) (x0 : E) :
    TauCeti.HasLipschitzGrad A (adaQuadReg A x0) (adaQuadRegGrad A x0) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hA, hasFDerivAt_adaQuadReg A x0, fun x y ↦ ?_⟩
  simp only [adaQuadRegGrad_apply]
  rw [← smul_sub, show (x - x0) - (y - x0) = x - y by abel, norm_smul, Real.norm_of_nonneg hA]
/-- `adaQuadReg A x0` is `A`-strongly convex on `Set.univ` for every `A : ℝ`. -/
theorem strongConvexOn_adaQuadReg (A : ℝ) (x0 : E) :
    StrongConvexOn Set.univ A (adaQuadReg A x0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [adaQuadReg_apply, smul_eq_mul]
  have hcomb : (a • x + b • y) - x0 = a • (x - x0) + b • (y - x0) := by
    calc
      (a • x + b • y) - x0 = (a • x + b • y) - (a + b) • x0 := by rw [hab, one_smul]
      _ = a • (x - x0) + b • (y - x0) := by module
  have hdiff : x - y = (x - x0) - (y - x0) := by abel
  rw [hcomb, hdiff, norm_add_sq_real (a • (x - x0)) (b • (y - x0)),
    norm_sub_sq_real (x - x0) (y - x0), norm_smul, norm_smul,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
  have hzero : a + b - 1 = 0 := sub_eq_zero.mpr hab
  have halg : A / 2 * ((a * ‖x - x0‖) ^ 2 + 2 * (a * (b * inner ℝ (x - x0) (y - x0))) +
      (b * ‖y - x0‖) ^ 2) -
      (a * (A / 2 * ‖x - x0‖ ^ 2) + b * (A / 2 * ‖y - x0‖ ^ 2) -
        a * b * (A / 2 * (‖x - x0‖ ^ 2 - 2 * inner ℝ (x - x0) (y - x0) + ‖y - x0‖ ^ 2))) =
      A / 2 * (a * (a + b - 1) * ‖x - x0‖ ^ 2 + b * (a + b - 1) * ‖y - x0‖ ^ 2) := by ring
  have hrhs0 :
      A / 2 * (a * (a + b - 1) * ‖x - x0‖ ^ 2 + b * (a + b - 1) * ‖y - x0‖ ^ 2) = 0 := by
    rw [hzero]; ring
  linarith
/-- Convexity of `adaQuadReg A x0` on `Set.univ` for `0 ≤ A`. -/
theorem convexOn_adaQuadReg {A : ℝ} (hA : 0 ≤ A) (x0 : E) :
    ConvexOn ℝ Set.univ (adaQuadReg A x0) :=
  strongConvexOn_convexOn (strongConvexOn_adaQuadReg A x0) hA
/-- Exact square-completion identity for the conjugate objective (`A ≠ 0`):
`⟪z, x⟫_ℝ - adaQuadReg A x0 x = adaQuadConj A x0 z - (A / 2) * ‖x - adaQuadConjGrad A x0 z‖ ^ 2`. -/
theorem inner_sub_adaQuadReg_eq_conj_sub_sq {A : ℝ} (hA : A ≠ 0) (x0 z x : E) :
    inner ℝ z x - adaQuadReg A x0 x =
      adaQuadConj A x0 z - (A / 2) * ‖x - adaQuadConjGrad A x0 z‖ ^ 2 := by
  simp only [adaQuadReg_apply, adaQuadConj_apply, adaQuadConjGrad_apply]
  have hsub : x - (x0 + A⁻¹ • z) = (x - x0) - A⁻¹ • z := by abel
  rw [hsub, norm_sub_sq_real (x - x0) (A⁻¹ • z), norm_smul, Real.norm_eq_abs,
    real_inner_smul_right, mul_pow, sq_abs]
  have hin : inner ℝ z x = inner ℝ z x0 + inner ℝ (x - x0) z := by
    rw [real_inner_comm z (x - x0), ← inner_add_right, add_sub_cancel]
  rw [hin]; field_simp [hA]; ring
/-- For `0 < A`, `adaQuadConjGrad A x0 z = x0 + A⁻¹ • z` globally maximizes
`x ↦ ⟪z, x⟫_ℝ - adaQuadReg A x0 x` on `Set.univ`. -/
theorem isMaxOn_inner_sub_adaQuadReg {A : ℝ} (hA : 0 < A) (x0 z : E) :
    IsMaxOn (fun x ↦ inner ℝ z x - adaQuadReg A x0 x) Set.univ (adaQuadConjGrad A x0 z) := by
  rw [isMaxOn_iff]; intro x _
  rw [inner_sub_adaQuadReg_eq_conj_sub_sq hA.ne' x0 z x,
    inner_sub_adaQuadReg_eq_conj_sub_sq hA.ne' x0 z (adaQuadConjGrad A x0 z),
    sub_self, norm_zero]
  have hnn : 0 ≤ (A / 2) * ‖x - adaQuadConjGrad A x0 z‖ ^ 2 := by positivity
  linarith
/-- Unique maximizer characterization for `0 < A`: `x` maximizes
`u ↦ ⟪z, u⟫_ℝ - adaQuadReg A x0 u` on `Set.univ` if and only if `x = adaQuadConjGrad A x0 z`. -/
theorem isMaxOn_inner_sub_adaQuadReg_iff {A : ℝ} (hA : 0 < A) (x0 z x : E) :
    IsMaxOn (fun u ↦ inner ℝ z u - adaQuadReg A x0 u) Set.univ x ↔
      x = adaQuadConjGrad A x0 z := by
  refine ⟨fun hmax ↦ ?_, fun hx ↦ hx ▸ isMaxOn_inner_sub_adaQuadReg hA x0 z⟩
  have hle := (isMaxOn_iff.mp hmax) (adaQuadConjGrad A x0 z) (mem_univ _)
  rw [inner_sub_adaQuadReg_eq_conj_sub_sq hA.ne' x0 z x,
    inner_sub_adaQuadReg_eq_conj_sub_sq hA.ne' x0 z (adaQuadConjGrad A x0 z),
    sub_self, norm_zero] at hle
  have hsq_le : (A / 2) * ‖x - adaQuadConjGrad A x0 z‖ ^ 2 ≤ 0 := by linarith
  have hsq0 := nonpos_of_mul_nonpos_right hsq_le (half_pos hA)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
/-- For `0 < A`, `adaQuadConj A x0 z` is the greatest value of
`x ↦ ⟪z, x⟫_ℝ - adaQuadReg A x0 x` over `Set.univ`. -/
theorem isGreatest_inner_sub_adaQuadReg {A : ℝ} (hA : 0 < A) (x0 z : E) :
    IsGreatest ((fun x ↦ inner ℝ z x - adaQuadReg A x0 x) '' Set.univ)
      (adaQuadConj A x0 z) := by
  have hat : inner ℝ z (adaQuadConjGrad A x0 z) - adaQuadReg A x0 (adaQuadConjGrad A x0 z) =
      adaQuadConj A x0 z := by
    rw [inner_sub_adaQuadReg_eq_conj_sub_sq hA.ne' x0 z (adaQuadConjGrad A x0 z), sub_self,
      norm_zero]; ring
  refine ⟨⟨adaQuadConjGrad A x0 z, mem_univ _, hat⟩, ?_⟩
  rintro _ ⟨x, -, rfl⟩; rw [← hat]
  exact (isMaxOn_iff.mp (isMaxOn_inner_sub_adaQuadReg hA x0 z)) x (mem_univ x)
/-- Real supremum formula `(⨆ x : E, (⟪z, x⟫_ℝ - adaQuadReg A x0 x)) = adaQuadConj A x0 z`
for `0 < A`. -/
theorem ciSup_inner_sub_adaQuadReg {A : ℝ} (hA : 0 < A) (x0 z : E) :
    (⨆ x : E, (inner ℝ z x - adaQuadReg A x0 x)) = adaQuadConj A x0 z := by
  obtain ⟨⟨xHat, -, hxHat_eq⟩, hub⟩ := isGreatest_inner_sub_adaQuadReg hA x0 z
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun x ↦ hub ⟨x, mem_univ x, rfl⟩) (fun w hw ↦ ⟨xHat, ?_⟩)
  dsimp only at hxHat_eq; linarith
/-- Extended-real Fenchel conjugate of `adaQuadReg A x0` for `0 < A`. -/
theorem fenchelConjugate_adaQuadReg {A : ℝ} (hA : 0 < A) (x0 z : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (adaQuadReg A x0 x : EReal)) z =
      (adaQuadConj A x0 z : EReal) := by
  obtain ⟨⟨xHat, -, hxHat_eq⟩, hub⟩ := isGreatest_inner_sub_adaQuadReg hA x0 z
  dsimp only at hxHat_eq
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rw [innerₗ_apply_apply, real_inner_comm z x, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hub ⟨x, mem_univ x, rfl⟩
  · rw [← hxHat_eq]
    simpa only [innerₗ_apply_apply, real_inner_comm z xHat, EReal.coe_sub] using
      TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun x ↦ (adaQuadReg A x0 x : EReal)) xHat z
/-- `convexConj (adaQuadReg A x0) z` simplifies to `adaQuadConj A x0 z` for `0 < A`. -/
@[simp, grind =]
theorem convexConj_adaQuadReg {A : ℝ} (hA : 0 < A) (x0 z : E) :
    convexConj (adaQuadReg A x0) z = adaQuadConj A x0 z := by
  rw [convexConj_apply, fenchelConjugate_adaQuadReg hA x0 z, EReal.toReal_coe]
/-- Fréchet derivative of `adaQuadConj A x0` for `0 < A`:
`HasFDerivAt (adaQuadConj A x0) (innerSL ℝ (adaQuadConjGrad A x0 z)) z`. -/
theorem hasFDerivAt_adaQuadConj {A : ℝ} (hA : 0 < A) (x0 z : E) :
    HasFDerivAt (adaQuadConj A x0) (innerSL ℝ (adaQuadConjGrad A x0 z)) z := by
  have hlin : HasFDerivAt (fun w : E ↦ inner ℝ w x0) (innerSL ℝ x0) z := by
    have heq : (fun w : E ↦ inner ℝ w x0) = fun w ↦ (innerSL ℝ x0) w := by
      ext w; simp only [innerSL_apply_apply, real_inner_comm]
    rw [heq]; exact (innerSL ℝ x0).hasFDerivAt
  have hnsq := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (2 * A)⁻¹
  have hdiv_eq : (fun w : E ↦ ‖w‖ ^ 2 / (2 * A)) = fun w ↦ (2 * A)⁻¹ * ‖w‖ ^ 2 := by ext w; ring
  rw [← hdiv_eq] at hnsq
  refine (hlin.add hnsq).congr_fderiv ?_
  ext v
  simp only [adaQuadConjGrad_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, innerSL_apply_apply, inner_add_left, real_inner_smul_left]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have hA0 : A ≠ 0 := hA.ne'; field_simp [hA0]
/-- `A⁻¹`-smoothness of `adaQuadConj A x0` for `0 < A`. -/
theorem hasLipschitzGrad_adaQuadConj {A : ℝ} (hA : 0 < A) (x0 : E) :
    TauCeti.HasLipschitzGrad A⁻¹ (adaQuadConj A x0) (adaQuadConjGrad A x0) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨inv_nonneg.mpr hA.le, hasFDerivAt_adaQuadConj hA x0, fun z w ↦ ?_⟩
  simp only [adaQuadConjGrad_apply]
  rw [show (x0 + A⁻¹ • z) - (x0 + A⁻¹ • w) = A⁻¹ • (z - w) by rw [smul_sub]; abel,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
/-- Closed-form Bregman divergence of `adaQuadReg A x0`:
`bregmanDivergence (adaQuadReg A x0) x y = (A / 2) * ‖x - y‖ ^ 2`. -/
@[simp, grind =]
theorem bregmanDivergence_adaQuadReg (A : ℝ) (x0 x y : E) :
    bregmanDivergence (adaQuadReg A x0) x y = (A / 2) * ‖x - y‖ ^ 2 := by
  rw [bregmanDivergence_eq_of_hasFDerivAt (hasFDerivAt_adaQuadReg A x0 y)]
  simp only [adaQuadReg_apply, adaQuadRegGrad_apply, innerSL_apply_apply, real_inner_smul_left]
  rw [show x - x0 = (x - y) + (y - x0) by abel, norm_add_sq_real, real_inner_comm (x - y) (y - x0)]
  ring
/-- Closed-form Bregman divergence of `adaQuadConj A x0` for `0 < A`:
`bregmanDivergence (adaQuadConj A x0) z w = ‖z - w‖ ^ 2 / (2 * A)`. -/
@[simp, grind =]
theorem bregmanDivergence_adaQuadConj {A : ℝ} (hA : 0 < A) (x0 z w : E) :
    bregmanDivergence (adaQuadConj A x0) z w = ‖z - w‖ ^ 2 / (2 * A) := by
  rw [bregmanDivergence_eq_of_hasFDerivAt (hasFDerivAt_adaQuadConj hA x0 w)]
  simp only [adaQuadConj_apply, adaQuadConjGrad_apply, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left]
  have hin : inner ℝ z x0 - inner ℝ w x0 - inner ℝ x0 (z - w) = 0 := by
    rw [← inner_sub_left, real_inner_comm (z - w) x0, sub_self]
  have hnsq : ‖z‖ ^ 2 = ‖z - w‖ ^ 2 + 2 * inner ℝ w (z - w) + ‖w‖ ^ 2 := by
    conv_lhs => rw [show z = (z - w) + w by abel]
    rw [norm_add_sq_real, real_inner_comm (z - w) w]
  rw [hnsq]; have hA0 : A ≠ 0 := hA.ne'; field_simp [hA0]
  linear_combination 2 * A * hin
/-- Bregman duality for `adaQuadReg` and `adaQuadConj` (`0 < A`) without requiring completeness:
`bregmanDivergence (adaQuadReg A x0) x y` equals
`bregmanDivergence (adaQuadConj A x0) (adaQuadRegGrad A x0 y) (adaQuadRegGrad A x0 x)`. -/
theorem bregmanDivergence_adaQuadReg_eq_conj {A : ℝ} (hA : 0 < A) (x0 x y : E) :
    bregmanDivergence (adaQuadReg A x0) x y =
      bregmanDivergence (adaQuadConj A x0) (adaQuadRegGrad A x0 y) (adaQuadRegGrad A x0 x) := by
  rw [bregmanDivergence_adaQuadReg, bregmanDivergence_adaQuadConj hA]
  simp only [adaQuadRegGrad_apply]
  have hdiff : A • (y - x0) - A • (x - x0) = A • (y - x) := by rw [← smul_sub]; congr 1; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg hA.le, norm_sub_rev y x, mul_pow]
  have hA0 : A ≠ 0 := hA.ne'; field_simp [hA0]
/-- Algebraic square-completion identity for `adaPrimalObj` (`0 < A`):
`adaPrimalObj A x0 z x = -(‖z‖ ^ 2 / (2 * A)) + (A / 2) * ‖(x - x0) - A⁻¹ • z‖ ^ 2`. -/
theorem adaPrimalObj_eq_min_add_sq {A : ℝ} (hA : 0 < A) (x0 z x : E) :
    adaPrimalObj A x0 z x =
      -(‖z‖ ^ 2 / (2 * A)) + (A / 2) * ‖(x - x0) - A⁻¹ • z‖ ^ 2 := by
  simp only [adaPrimalObj_apply, inner_neg_left]
  rw [norm_sub_sq_real (x - x0) (A⁻¹ • z), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hA.le), real_inner_smul_right,
    real_inner_comm (x - x0) z, mul_pow]
  have hA0 : A ≠ 0 := hA.ne'; field_simp [hA0]; ring
/-- Value of `adaPrimalObj A x0 z` at its minimizer `adaQuadConjGrad A x0 z` (`0 < A`). -/
@[grind =]
theorem adaPrimalObj_apply_conjGrad {A : ℝ} (hA : 0 < A) (x0 z : E) :
    adaPrimalObj A x0 z (adaQuadConjGrad A x0 z) = -(‖z‖ ^ 2 / (2 * A)) := by
  rw [adaPrimalObj_eq_min_add_sq hA x0 z (adaQuadConjGrad A x0 z)]
  simp [adaQuadConjGrad_apply]
/-- For `0 < A`, `adaQuadConjGrad A x0 z = x0 + A⁻¹ • z` globally minimizes
`x ↦ ⟪-z, x - x0⟫_ℝ + (A / 2) * ‖x - x0‖ ^ 2` on `Set.univ`. -/
theorem isMinOn_adaPrimalObj {A : ℝ} (hA : 0 < A) (x0 z : E) :
    IsMinOn (adaPrimalObj A x0 z) Set.univ (adaQuadConjGrad A x0 z) := by
  rw [isMinOn_iff]; intro x _
  rw [adaPrimalObj_apply_conjGrad hA x0 z, adaPrimalObj_eq_min_add_sq hA x0 z x]
  have hnn : 0 ≤ (A / 2) * ‖(x - x0) - A⁻¹ • z‖ ^ 2 := by positivity
  linarith
/-- Unique minimizer equivalence for `adaPrimalObj` (`0 < A`): `x` globally minimizes
`adaPrimalObj A x0 z` on `Set.univ` if and only if `x = adaQuadConjGrad A x0 z`. -/
theorem isMinOn_adaPrimalObj_iff {A : ℝ} (hA : 0 < A) (x0 z x : E) :
    IsMinOn (adaPrimalObj A x0 z) Set.univ x ↔ x = adaQuadConjGrad A x0 z := by
  refine ⟨fun hmin ↦ ?_, fun hx ↦ hx ▸ isMinOn_adaPrimalObj hA x0 z⟩
  have hle := (isMinOn_iff.mp hmin) (adaQuadConjGrad A x0 z) (mem_univ _)
  rw [adaPrimalObj_apply_conjGrad hA x0 z, adaPrimalObj_eq_min_add_sq hA x0 z x] at hle
  have hsq_le : (A / 2) * ‖(x - x0) - A⁻¹ • z‖ ^ 2 ≤ 0 := by linarith
  have hsq0 := nonpos_of_mul_nonpos_right hsq_le (half_pos hA)
  have h0 : (x - x0) - A⁻¹ • z = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  rw [adaQuadConjGrad_apply]
  exact sub_eq_zero.mp ((show x - (x0 + A⁻¹ • z) = (x - x0) - A⁻¹ • z by abel).trans h0)
/-- For `0 < A`, `-(‖z‖ ^ 2 / (2 * A))` is the least value of `adaPrimalObj A x0 z` on
`Set.univ`. -/
theorem isLeast_adaPrimalObj {A : ℝ} (hA : 0 < A) (x0 z : E) :
    IsLeast ((adaPrimalObj A x0 z) '' Set.univ) (-(‖z‖ ^ 2 / (2 * A))) := by
  refine ⟨⟨adaQuadConjGrad A x0 z, mem_univ _, adaPrimalObj_apply_conjGrad hA x0 z⟩, ?_⟩
  rintro _ ⟨x, -, rfl⟩; rw [← adaPrimalObj_apply_conjGrad hA x0 z]
  exact (isMinOn_iff.mp (isMinOn_adaPrimalObj hA x0 z)) x (mem_univ x)
/-- Real infimum formula `(⨅ x : E, adaPrimalObj A x0 z x) = -(‖z‖ ^ 2 / (2 * A))` for `0 < A`. -/
theorem ciInf_adaPrimalObj {A : ℝ} (hA : 0 < A) (x0 z : E) :
    (⨅ x : E, adaPrimalObj A x0 z x) = -(‖z‖ ^ 2 / (2 * A)) := by
  obtain ⟨⟨xMin, -, hxMin_eq⟩, hlb⟩ := isLeast_adaPrimalObj hA x0 z
  refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (fun x ↦ hlb ⟨x, mem_univ x, rfl⟩) (fun w hw ↦ ⟨xMin, ?_⟩)
  linarith
/-- Parallel-axis (Huygens–Steiner) reduction of a multi-center weighted quadratic sum
`∑ i ∈ s, adaQuadReg (w i) (p i) x + adaQuadReg m0 x0 x` to a single `adaQuadReg M xBar x`
shifted by its minimum value at the weighted barycenter
`xBar = (∑ i ∈ s, w i + m0)⁻¹ • (∑ i ∈ s, w i • p i + m0 • x0)`. -/
theorem sum_adaQuadReg_eq_adaQuadReg_add_const {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (p : ι → E) (m0 : ℝ) (x0 : E) (hM : ∑ i ∈ s, w i + m0 ≠ 0) (x : E) :
    let M : ℝ := ∑ i ∈ s, w i + m0
    let xBar : E := M⁻¹ • (∑ i ∈ s, w i • p i + m0 • x0)
    ∑ i ∈ s, adaQuadReg (w i) (p i) x + adaQuadReg m0 x0 x =
      adaQuadReg M xBar x +
        (∑ i ∈ s, adaQuadReg (w i) (p i) xBar + adaQuadReg m0 x0 xBar) := by
  intro M xBar
  have hMxBar : M • xBar = ∑ i ∈ s, w i • p i + m0 • x0 := smul_inv_smul₀ hM _
  have hterm : ∀ (c : ℝ) (q : E),
      adaQuadReg c q x = (c / 2) * ‖x - xBar‖ ^ 2 + inner ℝ (x - xBar) (c • (xBar - q)) +
        adaQuadReg c q xBar := fun c q ↦ by
    simp only [adaQuadReg_apply]
    rw [show x - q = (x - xBar) + (xBar - q) by abel, norm_add_sq_real, real_inner_smul_right]
    ring
  have hsum_terms : ∑ i ∈ s, adaQuadReg (w i) (p i) x =
      ∑ i ∈ s, ((w i / 2) * ‖x - xBar‖ ^ 2 +
        inner ℝ (x - xBar) (w i • (xBar - p i)) + adaQuadReg (w i) (p i) xBar) :=
    Finset.sum_congr rfl fun i _ ↦ hterm (w i) (p i)
  rw [hsum_terms, hterm m0 x0, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← inner_sum]
  have hdiv_sum : ∑ i ∈ s, w i / 2 + m0 / 2 = M / 2 := by
    dsimp only [M]; rw [← Finset.sum_div]; ring
  have hcenter_zero : ∑ i ∈ s, w i • (xBar - p i) + m0 • (xBar - x0) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib]; rw [← Finset.sum_smul]
    have htot : (∑ i ∈ s, w i) • xBar + m0 • xBar = M • xBar := by dsimp only [M]; rw [add_smul]
    calc
      (∑ i ∈ s, w i) • xBar - ∑ i ∈ s, w i • p i + (m0 • xBar - m0 • x0)
        = ((∑ i ∈ s, w i) • xBar + m0 • xBar) - (∑ i ∈ s, w i • p i + m0 • x0) := by abel
      _ = 0 := by rw [htot, hMxBar, sub_self]
  have hin_zero : inner ℝ (x - xBar) (∑ i ∈ s, w i • (xBar - p i)) +
      inner ℝ (x - xBar) (m0 • (xBar - x0)) = 0 := by
    rw [← inner_add_right, hcenter_zero, inner_zero_right]
  simp only [adaQuadReg_apply]
  linear_combination (norm := ring) ‖x - xBar‖ ^ 2 * hdiv_sum + hin_zero
end InnerProductProps
end AdaQuadraticRegularizer

/-! ### Non-vacuity and sharpness witnesses on nontrivial inner product spaces -/

section NonVacuityWitnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Positive active witness: for `0 < A`, `adaQuadReg A x0` simultaneously satisfies
`StrongConvexOn Set.univ A` and `TauCeti.HasLipschitzGrad A` with gradient `adaQuadRegGrad A x0`. -/
theorem adaQuadReg_pos_witness {A : ℝ} (hA : 0 < A) (x0 : E) :
    StrongConvexOn Set.univ A (adaQuadReg A x0) ∧
      TauCeti.HasLipschitzGrad A (adaQuadReg A x0) (adaQuadRegGrad A x0) :=
  ⟨strongConvexOn_adaQuadReg A x0, hasLipschitzGrad_adaQuadReg hA.le x0⟩
/-- Sharpness counterexample: on a nontrivial real inner product space `E`, `adaQuadReg A x0` is
never `m`-strongly convex for any parameter `m > A`. -/
theorem not_strongConvexOn_adaQuadReg_of_gt [Nontrivial E] {A m : ℝ} (hAm : A < m) (x0 : E) :
    ¬ StrongConvexOn Set.univ m (adaQuadReg A x0) := by
  intro hm
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have htan := hm.add_inner_add_half_le_of_hasFDerivAt
    (hasFDerivAt_adaQuadReg A x0 x0) (x0 + v)
  simp only [adaQuadReg_apply, adaQuadRegGrad_apply, sub_self, norm_zero, sq, mul_zero,
    smul_zero, inner_zero_left, add_sub_cancel_left, zero_add] at htan
  have hv_pos : 0 < ‖v‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hv)
  nlinarith
/-- Sharpness counterexample: on a nontrivial real inner product space `E`, when `A < 0`,
`adaQuadReg A x0` is not convex on `Set.univ`. -/
theorem not_convexOn_adaQuadReg_of_neg [Nontrivial E] {A : ℝ} (hA : A < 0) (x0 : E) :
    ¬ ConvexOn ℝ Set.univ (adaQuadReg A x0) := by
  rw [← strongConvexOn_zero]
  exact not_strongConvexOn_adaQuadReg_of_gt hA x0
/-- Sharpness counterexample: on a nontrivial real inner product space `E`, when `A < 0`,
`adaQuadReg A x0` fails `StrongConvexOn Set.univ m` for every positive modulus `m > 0`. -/
theorem not_exists_pos_strongConvexOn_adaQuadReg_of_neg [Nontrivial E] {A : ℝ} (hA : A < 0)
    (x0 : E) : ¬ ∃ m > 0, StrongConvexOn Set.univ m (adaQuadReg A x0) := by
  rintro ⟨m, hm, hsc⟩
  exact not_strongConvexOn_adaQuadReg_of_gt (hA.trans hm) x0 hsc
end NonVacuityWitnesses

end Papers.arxiv_2006_06782
