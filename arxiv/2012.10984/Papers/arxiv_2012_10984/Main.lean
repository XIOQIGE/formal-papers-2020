module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Armen Edigarian, "A characterization of holomorphic mappings on a poly-plane", arXiv:2012.10984 (v1)
(2020-12-20), https://arxiv.org/abs/2012.10984. Original paper copyright (c) 2020 Armen Edigarian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2012_10984.Defs
public import Papers.arxiv_2012_10984.Hyperbolic
public import Papers.arxiv_2012_10984.Linearity
public import TauCeti.Analysis.Complex.PartialDeriv

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Characterization of Holomorphic Mappings on a Poly-Plane

Main characterization theorems for holomorphic mappings $f : \mathbb{H}^n \to \mathbb{H}$
satisfying the diagonal translation law $f(z + c) = f(z) + c$ for some $c > 0$:

1. **Diagonal scaling limit**: `Papers.arxiv_2012_10984.tendsto_div_diag_I_of_add_const` proves
   that $t^{-1} f(i t, \dots, i t) \to i$ as $t \to +\infty$, forcing the constant term $\alpha_0$
   in any rescaled limit $h$ to vanish.
2. **Characterization of rescaled limits and imaginary-part rigidity**:
   `Papers.arxiv_2012_10984.exists_convex_linear_of_tendsto_div_of_add_const`,
   `Papers.arxiv_2012_10984.im_le_im_of_tendsto_div_of_add_const`,
   `Papers.arxiv_2012_10984.eq_add_ofReal_of_im_eq_of_tendsto_div_of_add_const`, and the combined
   theorem `Papers.arxiv_2012_10984.tendsto_scaling_linear_and_eq_add_of_im_eq`.
3. **Partial-derivative rigidity**:
   `Papers.arxiv_2012_10984.eq_sum_mul_of_diag_eq_of_partialDeriv_of_add_const` deduces
   $f(z) = \sum_j \alpha_j z_j$ from $f(\lambda,\dots,\lambda) = \lambda$,
   $\partial_{z_j} f(\lambda,\dots,\lambda) = \alpha_j$, and $f(z + c) = f(z) + c$.
4. **Positively homogeneous cone, fractional-power family, and witnesses**:
   `Papers.arxiv_2012_10984.homogeneous_add_smul_mem`, `Papers.arxiv_2012_10984.homogeneousProd`
   (with its holomorphy, upper-half-plane mapping, and homogeneity lemmas),
   `Papers.arxiv_2012_10984.thm1_joint_nonvacuity_n2`, and
   `Papers.arxiv_2012_10984.homogeneousProd_n2_not_affine`.

## Main declarations

* `Papers.arxiv_2012_10984.tendsto_div_diag_I_of_add_const`
* `Papers.arxiv_2012_10984.exists_convex_linear_of_tendsto_div_of_add_const`
* `Papers.arxiv_2012_10984.im_le_im_of_tendsto_div_of_add_const`
* `Papers.arxiv_2012_10984.eq_add_ofReal_of_im_eq_of_tendsto_div_of_add_const`
* `Papers.arxiv_2012_10984.tendsto_scaling_linear_and_eq_add_of_im_eq`
* `Papers.arxiv_2012_10984.eq_sum_mul_of_diag_eq_of_partialDeriv_of_add_const`
* `Papers.arxiv_2012_10984.homogeneous_add_smul_mem`
* `Papers.arxiv_2012_10984.homogeneousProd`
* `Papers.arxiv_2012_10984.homogeneousProd_def`
* `Papers.arxiv_2012_10984.differentiableOn_homogeneousProd`
* `Papers.arxiv_2012_10984.mapsTo_homogeneousProd_upperHalfPlaneSet`
* `Papers.arxiv_2012_10984.homogeneousProd_pos_smul`
* `Papers.arxiv_2012_10984.thm1_joint_nonvacuity_n2`
* `Papers.arxiv_2012_10984.homogeneousProd_n2_not_affine`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.10984v1`):

* Lines 50–62 (Theorem 1):
  `Papers.arxiv_2012_10984.eq_sum_mul_of_diag_eq_of_partialDeriv_of_add_const`.
* Lines 68–74 and 218–224 (Theorem 2):
  `Papers.arxiv_2012_10984.tendsto_div_diag_I_of_add_const`,
  `Papers.arxiv_2012_10984.exists_convex_linear_of_tendsto_div_of_add_const`,
  `Papers.arxiv_2012_10984.im_le_im_of_tendsto_div_of_add_const`,
  `Papers.arxiv_2012_10984.eq_add_ofReal_of_im_eq_of_tendsto_div_of_add_const`, and
  `Papers.arxiv_2012_10984.tendsto_scaling_linear_and_eq_add_of_im_eq`.
* Lines 227–237 (Remark 8 on positively homogeneous maps):
  `Papers.arxiv_2012_10984.homogeneous_add_smul_mem`, `Papers.arxiv_2012_10984.homogeneousProd`,
  `Papers.arxiv_2012_10984.differentiableOn_homogeneousProd`,
  `Papers.arxiv_2012_10984.mapsTo_homogeneousProd_upperHalfPlaneSet`,
  `Papers.arxiv_2012_10984.homogeneousProd_pos_smul`,
  `Papers.arxiv_2012_10984.thm1_joint_nonvacuity_n2`, and
  `Papers.arxiv_2012_10984.homogeneousProd_n2_not_affine`.

-/

public section

open Complex Filter Metric Set Topology UpperHalfPlane

namespace Papers.arxiv_2012_10984

/-! ### Diagonal scaling limit for translation-invariant maps -/

section DiagonalLimit

private theorem add_I_diag_mem_polySet {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : -1 < ζ.im) :
    diag n (ζ + Complex.I) ∈ polySet n := by
  refine (diag_mem_polySet_iff hn).mpr ?_
  simp only [Complex.add_im, Complex.I_im]
  linarith

private theorem exp_two_pi_I_varphi_div_re {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : 0 < w.im) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I * w / (c : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.div_ofReal_re]
  have hre : (2 * ↑Real.pi * Complex.I * w).re = -2 * Real.pi * w.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  refine Real.exp_le_one_iff.mpr ?_
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, hw]) hc.le

private theorem differentiableOn_logDeriv_of_ne_zero {Ψ : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hΨ : DifferentiableOn ℂ Ψ s) (hne : ∀ q ∈ s, Ψ q ≠ 0) :
    DifferentiableOn ℂ (logDeriv Ψ) s := by
  have hder : DifferentiableOn ℂ (deriv Ψ) s := hΨ.deriv hs
  have hdiv : DifferentiableOn ℂ (fun q ↦ deriv Ψ q / Ψ q) s := hder.div hΨ hne
  exact hdiv.congr fun q _ ↦ logDeriv_apply Ψ q

private theorem circleIntegral_logDeriv_eq_of_factor {Φ Ψ : ℂ → ℂ} {k : ℕ} {δ r : ℝ}
    (hr : 0 < r) (hrδ : r < δ) (hΨ_diff : DifferentiableOn ℂ Ψ (ball (0 : ℂ) δ))
    (hΨ_ne : ∀ q ∈ ball (0 : ℂ) δ, Ψ q ≠ 0)
    (hΦ_eq : ∀ q ∈ ball (0 : ℂ) δ, Φ q = q ^ k * Ψ q) :
    (∮ q in C((0 : ℂ), r), logDeriv Φ q) = 2 * ↑Real.pi * Complex.I * (k : ℂ) := by
  have hcl_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) δ := closedBall_subset_ball hrδ
  have hsph_sub : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) δ := sphere_subset_closedBall.trans hcl_sub
  have hlogΨ_diff : DifferentiableOn ℂ (logDeriv Ψ) (closedBall (0 : ℂ) r) :=
    (differentiableOn_logDeriv_of_ne_zero isOpen_ball hΨ_diff hΨ_ne).mono hcl_sub
  have hlogΨ_zero : (∮ q in C((0 : ℂ), r), logDeriv Ψ q) = 0 :=
    (hlogΨ_diff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
  have hcongr : EqOn (logDeriv Φ) (fun q ↦ (k : ℂ) * (q - 0)⁻¹ + logDeriv Ψ q)
      (sphere (0 : ℂ) r) := by
    intro q hq
    have hq_ball : q ∈ ball (0 : ℂ) δ := hsph_sub hq
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mem_sphere_zero_iff_norm, norm_zero] at hq
      exact hr.ne hq
    have hev : Φ =ᶠ[𝓝 q] fun w ↦ w ^ k * Ψ w :=
      eventually_of_mem (isOpen_ball.mem_nhds hq_ball) hΦ_eq
    have hmul := logDeriv_fun_mul (f := fun w : ℂ ↦ w ^ k) (g := Ψ) q
      (pow_ne_zero k hq_ne) (hΨ_ne q hq_ball)
      (differentiableAt_id.pow k) (hΨ_diff.differentiableAt (isOpen_ball.mem_nhds hq_ball))
    rw [(logDeriv_congr_nhds hev).eq_of_nhds, hmul, logDeriv_pow]
    simp [sub_zero, div_eq_mul_inv]
  have hint1 : CircleIntegrable (fun q : ℂ ↦ (k : ℂ) * (q - 0)⁻¹) (0 : ℂ) r := by
    refine ContinuousOn.circleIntegrable hr.le ?_
    refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun q hq ↦ ?_)
    intro hq0
    change q - 0 = 0 at hq0
    rw [sub_zero] at hq0
    rw [hq0, mem_sphere_zero_iff_norm, norm_zero] at hq
    exact hr.ne hq
  have hint2 : CircleIntegrable (logDeriv Ψ) (0 : ℂ) r :=
    (hlogΨ_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  rw [circleIntegral.integral_congr hr.le hcongr, circleIntegral.integral_add hint1 hint2,
    hlogΨ_zero, add_zero, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_center_inv 0 hr.ne']
  ring

private theorem qParam_eq_circleMap {c y x : ℝ} (hc : 0 < c) :
    Function.Periodic.qParam c ((x : ℂ) + (y : ℂ) * Complex.I) =
      circleMap (0 : ℂ) (Real.exp (-2 * Real.pi * y / c)) (2 * Real.pi / c * x) := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [Function.Periodic.qParam, circleMap, zero_add, Complex.ofReal_exp]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    2 * ↑Real.pi * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) / (c : ℂ)
      = 2 * ↑Real.pi * (x : ℂ) * Complex.I / (c : ℂ) +
          2 * ↑Real.pi * (y : ℂ) * (Complex.I * Complex.I) / (c : ℂ) := by ring
    _ = 2 * ↑Real.pi * (x : ℂ) * Complex.I / (c : ℂ) +
          (-2 * ↑Real.pi * (y : ℂ) / (c : ℂ)) := by rw [hI2]; ring
    _ = -2 * ↑Real.pi * (y : ℂ) / (c : ℂ) +
          2 * ↑Real.pi / (c : ℂ) * (x : ℂ) * Complex.I := by ring

private theorem circleIntegral_logDeriv_cuspFunction_eq {φ : ℂ → ℂ} {c y : ℝ}
    (hc : 0 < c) (hy : 0 < y)
    (hφ_diff : DifferentiableOn ℂ φ {ζ : ℂ | -1 < ζ.im})
    (hφ_per : ∀ {ζ : ℂ}, -1 < ζ.im → φ (ζ + (c : ℂ)) = φ ζ + (c : ℂ))
    {g₀ : ℂ → ℂ}
    (hg₀_eq : ∀ ζ : ℂ, 0 < ζ.im → g₀ ζ = Complex.exp (2 * ↑Real.pi * Complex.I * φ ζ / (c : ℂ)))
    (hg₀_per : Function.Periodic g₀ c) :
    (∮ q in C((0 : ℂ), Real.exp (-2 * Real.pi * y / c)),
        logDeriv (Function.Periodic.cuspFunction c g₀) q) = 2 * ↑Real.pi * Complex.I := by
  set r : ℝ := Real.exp (-2 * Real.pi * y / c)
  set Φ : ℂ → ℂ := Function.Periodic.cuspFunction c g₀
  have hUopen : IsOpen {ζ : ℂ | -1 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hVopen : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hg₀_diff : ∀ ζ : ℂ, 0 < ζ.im → DifferentiableAt ℂ g₀ ζ := by
    intro ζ hζ
    have hζ1 : -1 < ζ.im := by linarith
    have hev : (fun w ↦ Complex.exp (2 * ↑Real.pi * Complex.I * φ w / (c : ℂ))) =ᶠ[𝓝 ζ] g₀ := by
      filter_upwards [hVopen.mem_nhds hζ] with w hw
      exact (hg₀_eq w hw).symm
    have hd : DifferentiableAt ℂ
        (fun w ↦ Complex.exp (2 * ↑Real.pi * Complex.I * φ w / (c : ℂ))) ζ :=
      (((hφ_diff.differentiableAt (hUopen.mem_nhds hζ1)).const_mul _).div_const _).cexp
    exact hd.congr_of_eventuallyEq hev.symm
  have hΦ_diff_at : ∀ x : ℝ,
      DifferentiableAt ℂ Φ (Function.Periodic.qParam c ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    intro x
    have him : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
    exact Function.Periodic.differentiableAt_cuspFunction hc.ne' hg₀_per (hg₀_diff _ him)
  have hident : ∀ x : ℝ,
      logDeriv Φ (Function.Periodic.qParam c ((x : ℂ) + (y : ℂ) * Complex.I)) *
          Function.Periodic.qParam c ((x : ℂ) + (y : ℂ) * Complex.I) =
        deriv φ ((x : ℂ) + (y : ℂ) * Complex.I) := by
    intro x
    set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hz_im : 0 < z.im := by simp [z, hy]
    have hz_im1 : -1 < z.im := by linarith
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * Complex.I) 1 x :=
      ((hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * Complex.I)).comp_ofReal
    have hq_deriv :
        HasDerivAt (fun s : ℝ ↦ Function.Periodic.qParam c ((s : ℂ) + (y : ℂ) * Complex.I))
          (Function.Periodic.qParam c z * (2 * ↑Real.pi * Complex.I / (c : ℂ))) x := by
      have hq : HasDerivAt (fun w : ℂ ↦ Complex.exp (2 * ↑Real.pi * Complex.I * w / (c : ℂ)))
          (Complex.exp (2 * ↑Real.pi * Complex.I * z / (c : ℂ)) *
            (2 * ↑Real.pi * Complex.I / (c : ℂ))) z := by
        have hm : HasDerivAt (fun w ↦ 2 * ↑Real.pi * Complex.I * w / (c : ℂ))
            (2 * ↑Real.pi * Complex.I / (c : ℂ)) z := by
          simpa using
            ((hasDerivAt_id z).const_mul (2 * ↑Real.pi * Complex.I)).div_const (c : ℂ)
        exact hm.cexp
      simpa only [mul_one, Function.comp_def, Function.Periodic.qParam] using hq.comp x hline
    have hΦ_deriv :
        HasDerivAt (fun s : ℝ ↦ Φ (Function.Periodic.qParam c ((s : ℂ) + (y : ℂ) * Complex.I)))
          (deriv Φ (Function.Periodic.qParam c z) *
            (Function.Periodic.qParam c z * (2 * ↑Real.pi * Complex.I / (c : ℂ)))) x :=
      (hΦ_diff_at x).hasDerivAt.comp x hq_deriv
    have hφ_at : HasDerivAt (fun s : ℝ ↦ φ ((s : ℂ) + (y : ℂ) * Complex.I))
        (deriv φ z) x := by
      have h1 := (hφ_diff.differentiableAt (hUopen.mem_nhds hz_im1)).hasDerivAt
      simpa only [mul_one, Function.comp_def] using h1.comp x hline
    have hrhs_deriv : HasDerivAt
        (fun s : ℝ ↦ Complex.exp (2 * ↑Real.pi * Complex.I *
          φ ((s : ℂ) + (y : ℂ) * Complex.I) / (c : ℂ)))
        (Complex.exp (2 * ↑Real.pi * Complex.I * φ z / (c : ℂ)) *
          (2 * ↑Real.pi * Complex.I * deriv φ z / (c : ℂ))) x := by
      have hm : HasDerivAt (fun s : ℝ ↦ 2 * ↑Real.pi * Complex.I *
          φ ((s : ℂ) + (y : ℂ) * Complex.I) / (c : ℂ))
          (2 * ↑Real.pi * Complex.I * deriv φ z / (c : ℂ)) x :=
        (hφ_at.const_mul (2 * ↑Real.pi * Complex.I)).div_const (c : ℂ)
      exact hm.cexp
    have hfun_eq : (fun s : ℝ ↦ Φ (Function.Periodic.qParam c ((s : ℂ) + (y : ℂ) * Complex.I))) =
        fun s : ℝ ↦ Complex.exp (2 * ↑Real.pi * Complex.I *
          φ ((s : ℂ) + (y : ℂ) * Complex.I) / (c : ℂ)) := by
      funext s
      have hs_im : 0 < ((s : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
      dsimp only [Φ]
      rw [Function.Periodic.eq_cuspFunction hc.ne' hg₀_per, hg₀_eq _ hs_im]
    rw [hfun_eq] at hΦ_deriv
    have hd_eq := hΦ_deriv.unique hrhs_deriv
    have hΦ_val : Φ (Function.Periodic.qParam c z) =
        Complex.exp (2 * ↑Real.pi * Complex.I * φ z / (c : ℂ)) := by
      dsimp only [Φ]
      rw [Function.Periodic.eq_cuspFunction hc.ne' hg₀_per, hg₀_eq _ hz_im]
    have hΦ_ne : Φ (Function.Periodic.qParam c z) ≠ 0 := by
      rw [hΦ_val]
      exact Complex.exp_ne_zero _
    have hconst_ne : (2 * ↑Real.pi * Complex.I / (c : ℂ)) ≠ 0 :=
      div_ne_zero Complex.two_pi_I_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
    rw [← hΦ_val] at hd_eq
    have hd_eq' : deriv Φ (Function.Periodic.qParam c z) * Function.Periodic.qParam c z *
        (2 * ↑Real.pi * Complex.I / (c : ℂ)) =
        Φ (Function.Periodic.qParam c z) * deriv φ z * (2 * ↑Real.pi * Complex.I / (c : ℂ)) := by
      linear_combination hd_eq
    have hmul_eq : deriv Φ (Function.Periodic.qParam c z) * Function.Periodic.qParam c z =
        Φ (Function.Periodic.qParam c z) * deriv φ z :=
      mul_right_cancel₀ hconst_ne hd_eq'
    rw [logDeriv_apply, div_mul_eq_mul_div, hmul_eq, mul_div_cancel_left₀ _ hΦ_ne]
  have hcircle_eq : (∮ q in C((0 : ℂ), r), logDeriv Φ q) =
      ((2 * Real.pi / c : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..c, Complex.I * deriv φ ((x : ℂ) + (y : ℂ) * Complex.I) := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (fun θ ↦ deriv (circleMap 0 r) θ • logDeriv Φ (circleMap 0 r θ))
      (2 * Real.pi / c) (a := 0) (b := c)
    have h0 : 2 * Real.pi / c * 0 = 0 := mul_zero _
    have h1 : 2 * Real.pi / c * c = 2 * Real.pi := div_mul_cancel₀ _ hc.ne'
    rw [h0, h1] at hcomp
    change ∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap 0 r) θ • logDeriv Φ (circleMap 0 r θ) = _
    rw [← hcomp, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [deriv_circleMap, smul_eq_mul, ← qParam_eq_circleMap hc]
    have hmul : Function.Periodic.qParam c ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I *
        logDeriv Φ (Function.Periodic.qParam c ((x : ℂ) + (y : ℂ) * Complex.I)) =
        Complex.I * (logDeriv Φ (Function.Periodic.qParam c ((x : ℂ) + (y : ℂ) * Complex.I)) *
          Function.Periodic.qParam c ((x : ℂ) + (y : ℂ) * Complex.I)) := by ring
    rw [hmul, hident x]
  have hder_cont : Continuous (fun x : ℝ ↦ deriv φ ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    have hcont_on : ContinuousOn (deriv φ) {ζ : ℂ | -1 < ζ.im} :=
      (hφ_diff.deriv hUopen).continuousOn
    refine hcont_on.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun x ↦ ?_
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    linarith
  have hder_int : IntervalIntegrable (fun x : ℝ ↦ deriv φ ((x : ℂ) + (y : ℂ) * Complex.I))
      MeasureTheory.volume 0 c := hder_cont.intervalIntegrable 0 c
  have hhas : ∀ x ∈ Set.uIcc 0 c,
      HasDerivAt (fun s : ℝ ↦ φ ((s : ℂ) + (y : ℂ) * Complex.I))
        (deriv φ ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
    intro x _
    have hx_im1 : -1 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp; linarith
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * Complex.I) 1 x :=
      ((hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * Complex.I)).comp_ofReal
    have h1 := (hφ_diff.differentiableAt (hUopen.mem_nhds hx_im1)).hasDerivAt
    simpa only [mul_one, Function.comp_def] using h1.comp x hline
  have hint_val :
      (∫ x in (0 : ℝ)..c, deriv φ ((x : ℂ) + (y : ℂ) * Complex.I)) = (c : ℂ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hder_int]
    have hy_im1 : -1 < ((y : ℂ) * Complex.I).im := by simp; linarith
    have hper_y := hφ_per hy_im1
    rw [add_comm] at hper_y
    simp only [Complex.ofReal_zero, zero_add]
    rw [hper_y]
    ring
  rw [hcircle_eq, intervalIntegral.integral_const_mul, hint_val]
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  push_cast
  field_simp [hc_ne]

private theorem constant_int_of_continuousOn_Ici {u : ℝ → ℂ} {T₀ : ℝ}
    (hcont : ContinuousOn u (Set.Ici T₀))
    (hint : ∀ t ∈ Set.Ici T₀, ∃ m : ℤ, u t = (m : ℂ)) :
    ∀ t ∈ Set.Ici T₀, u t = u T₀ := by
  have hre : ∀ t ∈ Set.Ici T₀, u t = ((u t).re : ℂ) := by
    intro t ht
    obtain ⟨m, hm⟩ := hint t ht
    rw [hm]
    simp
  have hv_cont : ContinuousOn (fun t ↦ (u t).re) (Set.Ici T₀) :=
    Complex.continuous_re.comp_continuousOn hcont
  intro t ht
  rw [hre t ht, hre T₀ (mem_Ici.mpr le_rfl)]
  congr 1
  by_contra hne
  obtain ⟨m, hm⟩ := hint t ht
  obtain ⟨m₀, hm₀⟩ := hint T₀ (mem_Ici.mpr le_rfl)
  have hm_re : (u t).re = (m : ℝ) := by rw [hm]; simp
  have hm₀_re : (u T₀).re = (m₀ : ℝ) := by rw [hm₀]; simp
  have hm_ne : m ≠ m₀ := fun heq ↦ hne (by rw [hm_re, hm₀_re, heq])
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · have hhalf : (m : ℝ) + (1 / 2 : ℝ) ∈ Set.Icc (u t).re (u T₀).re := by
      rw [hm_re, hm₀_re]
      have hm1 : m + 1 ≤ m₀ := Int.add_one_le_iff.mpr hlt
      have hm1' : (m : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast hm1
      exact ⟨by linarith, by linarith⟩
    have hIcc_sub : Set.Icc T₀ t ⊆ Set.Ici T₀ := fun s hs ↦ hs.1
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc' ht (hv_cont.mono hIcc_sub) hhalf
    obtain ⟨ms, hms⟩ := hint s (hIcc_sub hs)
    have hms_re : (u s).re = (ms : ℝ) := by rw [hms]; simp
    dsimp only at hs_eq
    rw [hms_re] at hs_eq
    have h2 : (2 * ms : ℤ) = 2 * m + 1 := by
      have h2r : ((2 * ms : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2r
    omega
  · have hhalf : (m₀ : ℝ) + (1 / 2 : ℝ) ∈ Set.Icc (u T₀).re (u t).re := by
      rw [hm_re, hm₀_re]
      have hm1 : m₀ + 1 ≤ m := Int.add_one_le_iff.mpr hgt
      have hm1' : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
      exact ⟨by linarith, by linarith⟩
    have hIcc_sub : Set.Icc T₀ t ⊆ Set.Ici T₀ := fun s hs ↦ hs.1
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht (hv_cont.mono hIcc_sub) hhalf
    obtain ⟨ms, hms⟩ := hint s (hIcc_sub hs)
    have hms_re : (u s).re = (ms : ℝ) := by rw [hms]; simp
    dsimp only at hs_eq
    rw [hms_re] at hs_eq
    have h2 : (2 * ms : ℤ) = 2 * m₀ + 1 := by
      have h2r : ((2 * ms : ℤ) : ℝ) = ((2 * m₀ + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2r
    omega

/-- **Diagonal scaling limit for translation-invariant maps.** If
`f : polySet n → upperHalfPlaneSet` (`1 ≤ n`) is holomorphic and satisfies
`f (z + diag n (c : ℂ)) = f z + (c : ℂ)` for some `c > 0`, then
`(t : ℂ)⁻¹ * f (diag n ((t : ℂ) * Complex.I))` tends to `Complex.I` as `t → +∞`. -/
theorem tendsto_div_diag_I_of_add_const {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ} {c : ℝ}
    (hc : 0 < c) (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps : MapsTo f (polySet n) upperHalfPlaneSet)
    (hper : ∀ z ∈ polySet n, f (z + diag n (c : ℂ)) = f z + (c : ℂ)) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * f (diag n ((t : ℂ) * Complex.I))) atTop (𝓝 Complex.I) := by
  let φ : ℂ → ℂ := fun ζ ↦ f (diag n (ζ + Complex.I))
  let U : Set ℂ := {ζ : ℂ | -1 < ζ.im}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hdiag_mem : ∀ ζ ∈ U, diag n (ζ + Complex.I) ∈ polySet n := fun ζ hζ ↦
    add_I_diag_mem_polySet hn hζ
  have hφ_diff : DifferentiableOn ℂ φ U :=
    hf.comp ((differentiable_diag n).comp (differentiable_id.add_const Complex.I)).differentiableOn
      hdiag_mem
  have hφ_per : ∀ {ζ : ℂ}, -1 < ζ.im → φ (ζ + (c : ℂ)) = φ ζ + (c : ℂ) := by
    intro ζ hζ
    have hstep : diag n (ζ + (c : ℂ) + Complex.I) = diag n (ζ + Complex.I) + diag n (c : ℂ) := by
      ext j
      simp only [Pi.add_apply, diag_apply]
      ring
    change f (diag n (ζ + (c : ℂ) + Complex.I)) = f (diag n (ζ + Complex.I)) + (c : ℂ)
    rw [hstep]
    exact hper _ (add_I_diag_mem_polySet hn hζ)
  let g₀ : ℂ → ℂ := fun ζ ↦
    if 0 < ζ.im then Complex.exp (2 * ↑Real.pi * Complex.I * φ ζ / (c : ℂ)) else 0
  have hg₀_per : Function.Periodic g₀ c := by
    intro ζ
    have him : (ζ + (c : ℂ)).im = ζ.im := by simp
    by_cases hζ : 0 < ζ.im
    · have hζ1 : -1 < ζ.im := by linarith
      have hζ' : 0 < (ζ + (c : ℂ)).im := by rwa [him]
      simp only [g₀, hζ, hζ', ↓reduceIte, hφ_per hζ1]
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have hexp_arg : 2 * ↑Real.pi * Complex.I * (φ ζ + (c : ℂ)) / (c : ℂ) =
          2 * ↑Real.pi * Complex.I * φ ζ / (c : ℂ) + 2 * ↑Real.pi * Complex.I := by
        field_simp [hc_ne]
      rw [hexp_arg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · simp [g₀, hζ]
  have hVopen : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hg₀_diff : ∀ ζ : ℂ, 0 < ζ.im → DifferentiableAt ℂ g₀ ζ := by
    intro ζ hζ
    have hζ1 : -1 < ζ.im := by linarith
    have hev : (fun w ↦ Complex.exp (2 * ↑Real.pi * Complex.I * φ w / (c : ℂ))) =ᶠ[𝓝 ζ] g₀ := by
      filter_upwards [hVopen.mem_nhds hζ] with w hw
      simp [g₀, show 0 < w.im from hw]
    have hd : DifferentiableAt ℂ
        (fun w ↦ Complex.exp (2 * ↑Real.pi * Complex.I * φ w / (c : ℂ))) ζ :=
      (((hφ_diff.differentiableAt (hUopen.mem_nhds hζ1)).const_mul _).div_const _).cexp
    exact hd.congr_of_eventuallyEq hev.symm
  have hg₀_hol : ∀ᶠ ζ in comap Complex.im atTop, DifferentiableAt ℂ g₀ ζ := by
    filter_upwards [(tendsto_comap : Tendsto Complex.im (comap Complex.im atTop) atTop).eventually
      (eventually_gt_atTop (0 : ℝ))] with ζ hζ
    exact hg₀_diff ζ hζ
  have hg₀_bd : BoundedAtFilter (comap Complex.im atTop) g₀ := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [(tendsto_comap : Tendsto Complex.im (comap Complex.im atTop) atTop).eventually
      (eventually_gt_atTop (0 : ℝ))] with ζ hζ
    simp only [g₀, hζ, ↓reduceIte, Pi.one_apply, norm_one, mul_one]
    exact exp_two_pi_I_varphi_div_re hc (hmaps (add_I_diag_mem_polySet hn (by linarith)))
  let Φ : ℂ → ℂ := Function.Periodic.cuspFunction c g₀
  have hΦ_diff0 : DifferentiableAt ℂ Φ 0 :=
    Function.Periodic.differentiableAt_cuspFunction_zero hc hg₀_per hg₀_hol hg₀_bd
  have hΦ_diff_ball : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) := by
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq_ne
    · exact hΦ_diff0.differentiableWithinAt
    · have hq_norm : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
      have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
      have him : 0 < (Function.Periodic.invQParam c q).im := by
        rw [Function.Periodic.im_invQParam]
        have hneg1 : -c / (2 * Real.pi) < 0 :=
          div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (by positivity)
        have hneg2 : Real.log ‖q‖ < 0 := Real.log_neg hq_pos hq_norm
        exact mul_pos_of_neg_of_neg hneg1 hneg2
      have hdiff := Function.Periodic.differentiableAt_cuspFunction hc.ne' hg₀_per
        (hg₀_diff _ him)
      rw [Function.Periodic.qParam_right_inv hc.ne' hq_ne] at hdiff
      exact hdiff.differentiableWithinAt
  have hΦ_ne_zero : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → Φ q ≠ 0 := by
    intro q hq hq_ne
    have hq_norm : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
    have him : 0 < (Function.Periodic.invQParam c q).im := by
      rw [Function.Periodic.im_invQParam]
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (by positivity))
        (Real.log_neg hq_pos hq_norm)
    dsimp only [Φ]
    rw [Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq_ne]
    simp only [g₀, him, ↓reduceIte]
    exact Complex.exp_ne_zero _
  have hΦ_ana : AnalyticAt ℂ Φ 0 := hΦ_diff_ball.analyticAt (ball_mem_nhds 0 one_pos)
  have hΦ_order_ne_top : analyticOrderAt Φ 0 ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hzero
    obtain ⟨ε, hε, hε_prop⟩ :=
      Metric.eventually_nhds_iff.mp (hzero.and (ball_mem_nhds (0 : ℂ) one_pos))
    let q : ℂ := ((min ε 1 / 2 : ℝ) : ℂ)
    have hq_pos : 0 < min ε 1 / 2 := by positivity
    have hq_dist : dist q 0 < ε := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
      linarith [min_le_left ε 1]
    have hq_mem := hε_prop hq_dist
    have hq_ne : q ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
    exact hΦ_ne_zero q hq_mem.2 hq_ne hq_mem.1
  let k : ℕ := analyticOrderNatAt Φ 0
  obtain ⟨Ψ, hΨ_ana, hΨ0, hΦ_eq_nhds⟩ := hΦ_ana.analyticOrderAt_ne_top.mp hΦ_order_ne_top
  have hΦ_mul : Φ =ᶠ[𝓝 0] fun q ↦ q ^ k * Ψ q := by
    filter_upwards [hΦ_eq_nhds] with q hq
    simpa [sub_zero, smul_eq_mul] using hq
  have hΨ_div_mem : (fun q ↦ Ψ q / Ψ 0) ⁻¹' ball (1 : ℂ) (1 / 2) ∈ 𝓝 0 := by
    have hcont : ContinuousAt (fun q ↦ Ψ q / Ψ 0) 0 :=
      hΨ_ana.continuousAt.div continuousAt_const hΨ0
    have hball : ball (1 : ℂ) (1 / 2 : ℝ) ∈ 𝓝 (Ψ 0 / Ψ 0) := by
      simpa [div_self hΨ0] using ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)
    exact hcont.preimage_mem_nhds hball
  have hΨ_diff_nhds : ∀ᶠ q in 𝓝 (0 : ℂ), DifferentiableAt ℂ Ψ q :=
    hΨ_ana.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  have hcomb : ∀ᶠ q in 𝓝 (0 : ℂ),
      q ∈ ball (0 : ℂ) 1 ∧ Φ q = q ^ k * Ψ q ∧ DifferentiableAt ℂ Ψ q ∧ Ψ q ≠ 0 ∧
        Ψ q / Ψ 0 ∈ ball (1 : ℂ) (1 / 2) :=
    Filter.inter_mem (ball_mem_nhds (0 : ℂ) one_pos) (hΦ_mul.and (hΨ_diff_nhds.and
      ((hΨ_ana.continuousAt.eventually_ne hΨ0).and hΨ_div_mem)))
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hcomb
  have hlim_exp : Tendsto (fun y : ℝ ↦ Real.exp (-2 * Real.pi * y / c)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hneg : Tendsto (fun y : ℝ ↦ (-2 * Real.pi) * y) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (show -2 * Real.pi < 0 by linarith [Real.pi_pos]) tendsto_id
    simpa only [neg_mul] using hneg.atBot_div_const hc
  obtain ⟨y, hy_exp, hy_pos⟩ :=
    ((hlim_exp.eventually (gt_mem_nhds hδ_pos)).and (eventually_gt_atTop (0 : ℝ))).exists
  let r : ℝ := Real.exp (-2 * Real.pi * y / c)
  have hr_pos : 0 < r := Real.exp_pos _
  have hΨ_diff_ball : DifferentiableOn ℂ Ψ (ball (0 : ℂ) δ) :=
    fun q hq ↦ (hδ_prop hq).2.2.1.differentiableWithinAt
  have hk_int1 : (∮ q in C((0 : ℂ), r), logDeriv Φ q) = 2 * ↑Real.pi * Complex.I * (k : ℂ) :=
    circleIntegral_logDeriv_eq_of_factor hr_pos hy_exp hΨ_diff_ball
      (fun q hq ↦ (hδ_prop hq).2.2.2.1) (fun q hq ↦ (hδ_prop hq).2.1)
  have hk_int2 : (∮ q in C((0 : ℂ), r), logDeriv Φ q) = 2 * ↑Real.pi * Complex.I :=
    circleIntegral_logDeriv_cuspFunction_eq hc hy_pos hφ_diff hφ_per
      (fun ζ hζ ↦ by simp [g₀, hζ]) hg₀_per
  have hk_eqC : (k : ℂ) = 1 := by
    have hmul := hk_int1.symm.trans hk_int2
    exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (by simpa using hmul)
  have hk_eq : k = 1 := by exact_mod_cast hk_eqC
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim_exp.eventually (gt_mem_nhds hδ_pos))
  let T₀ : ℝ := max 1 T₁
  let qf : ℝ → ℂ := fun t ↦ Function.Periodic.qParam c (Complex.I * (t : ℂ))
  let u : ℝ → ℂ := fun t ↦
    (2 * ↑Real.pi * Complex.I * (φ (Complex.I * (t : ℂ)) - Complex.I * (t : ℂ)) / (c : ℂ) -
      Complex.log (Ψ 0) - Complex.log (Ψ (qf t) / Ψ 0)) / (2 * ↑Real.pi * Complex.I)
  have hqf_mem : ∀ t ∈ Set.Ici T₀, qf t ∈ ball (0 : ℂ) δ := by
    intro t ht
    have ht1 : T₁ ≤ t := (le_max_right 1 T₁).trans ht
    rw [mem_ball_zero_iff]
    have hnorm : ‖qf t‖ = Real.exp (-2 * Real.pi * t / c) := by
      simp only [qf, Function.Periodic.norm_qParam, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add]
    rw [hnorm]
    exact hT₁ t ht1
  have hu_int : ∀ t ∈ Set.Ici T₀, ∃ m : ℤ, u t = (m : ℂ) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ((le_max_left 1 T₁).trans ht)
    have hq_ball : qf t ∈ ball (0 : ℂ) δ := hqf_mem t ht
    have hq_prop := hδ_prop hq_ball
    have him : 0 < (Complex.I * (t : ℂ)).im := by simp [ht_pos]
    have hΦ_lhs : Φ (qf t) =
        Complex.exp (2 * ↑Real.pi * Complex.I * φ (Complex.I * (t : ℂ)) / (c : ℂ)) := by
      dsimp only [Φ, qf]
      rw [Function.Periodic.eq_cuspFunction hc.ne' hg₀_per]
      simp only [g₀, him, ↓reduceIte]
    have hΦ_rhs : Φ (qf t) = qf t * Ψ (qf t) := by
      rw [hq_prop.2.1, hk_eq, pow_one]
    have hq_exp : qf t = Complex.exp (2 * ↑Real.pi * Complex.I * (Complex.I * (t : ℂ)) / (c : ℂ)) :=
      rfl
    have hΨdiv_ne : Ψ (qf t) / Ψ 0 ≠ 0 := div_ne_zero hq_prop.2.2.2.1 hΨ0
    have hexp_eq : Complex.exp (2 * ↑Real.pi * Complex.I * φ (Complex.I * (t : ℂ)) / (c : ℂ)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (Complex.I * (t : ℂ)) / (c : ℂ) +
          Complex.log (Ψ 0) + Complex.log (Ψ (qf t) / Ψ 0)) := by
      rw [← hΦ_lhs, hΦ_rhs, Complex.exp_add, Complex.exp_add, ← hq_exp,
        Complex.exp_log hΨ0, Complex.exp_log hΨdiv_ne, mul_assoc, mul_div_cancel₀ _ hΨ0]
    have hsub_eq : 2 * ↑Real.pi * Complex.I * u t =
        2 * ↑Real.pi * Complex.I * φ (Complex.I * (t : ℂ)) / (c : ℂ) -
        (2 * ↑Real.pi * Complex.I * (Complex.I * (t : ℂ)) / (c : ℂ) +
          Complex.log (Ψ 0) + Complex.log (Ψ (qf t) / Ψ 0)) := by
      dsimp only [u]
      rw [mul_div_cancel₀ _ Complex.two_pi_I_ne_zero]
      ring
    have hexp_one : Complex.exp (2 * ↑Real.pi * Complex.I * u t) = 1 := by
      rw [hsub_eq, Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_one
    refine ⟨m, ?_⟩
    exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (by simpa [mul_comm] using hm)
  have hqf_cont : Continuous qf :=
    Function.Periodic.continuous_qParam.comp (continuous_const.mul Complex.continuous_ofReal)
  have hu_cont : ContinuousOn u (Set.Ici T₀) := by
    have hφ_on : ContinuousOn (fun t : ℝ ↦ φ (Complex.I * (t : ℂ))) (Set.Ici T₀) := by
      refine hφ_diff.continuousOn.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn
        fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le one_pos ((le_max_left 1 T₁).trans ht)
      simp only [U, Set.mem_ofPred_eq, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add]
      linarith
    have hΨ_on : ContinuousOn (fun t : ℝ ↦ Ψ (qf t)) (Set.Ici T₀) :=
      hΨ_diff_ball.continuousOn.comp hqf_cont.continuousOn hqf_mem
    have hlog_on : ContinuousOn (fun t : ℝ ↦ Complex.log (Ψ (qf t) / Ψ 0)) (Set.Ici T₀) := by
      intro t ht
      have hmem : Ψ (qf t) / Ψ 0 ∈ ball (1 : ℂ) (1 / 2) := (hδ_prop (hqf_mem t ht)).2.2.2.2
      have hslit : Ψ (qf t) / Ψ 0 ∈ slitPlane := by
        simpa using Complex.mem_slitPlane_of_norm_lt_one (z := Ψ (qf t) / Ψ 0 - 1)
          (by rw [← dist_eq_norm]; exact (mem_ball.mp hmem).trans (by norm_num))
      have hdiv_within : ContinuousWithinAt (fun s : ℝ ↦ Ψ (qf s) / Ψ 0) (Set.Ici T₀) t :=
        (hΨ_on t ht).div_const (Ψ 0)
      exact (continuousAt_clog hslit).comp_continuousWithinAt (f := fun s ↦ Ψ (qf s) / Ψ 0)
        hdiv_within
    refine (((continuousOn_const.mul (hφ_on.sub
      (continuous_const.mul Complex.continuous_ofReal).continuousOn)).div_const _).sub
        continuousOn_const |>.sub hlog_on).div_const _
  have hu_const : ∀ t ∈ Set.Ici T₀, u t = u T₀ := constant_int_of_continuousOn_Ici hu_cont hu_int
  have hφ_diff_lim : Tendsto (fun t : ℝ ↦ φ (Complex.I * (t : ℂ)) - Complex.I * (t : ℂ)) atTop
      (𝓝 ((c : ℂ) / (2 * ↑Real.pi * Complex.I) * (2 * ↑Real.pi * Complex.I * u T₀ +
        Complex.log (Ψ 0)))) := by
    have hqf_zero : Tendsto qf atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine hlim_exp.congr fun t ↦ ?_
      simp [qf, Function.Periodic.norm_qParam]
    have hΨ_lim : Tendsto (fun t : ℝ ↦ Ψ (qf t) / Ψ 0) atTop (𝓝 1) := by
      have h1 : Ψ 0 / Ψ 0 = 1 := div_self hΨ0
      rw [← h1]
      exact (hΨ_ana.continuousAt.tendsto.comp hqf_zero).div_const (Ψ 0)
    have hlog_lim : Tendsto (fun t : ℝ ↦ Complex.log (Ψ (qf t) / Ψ 0)) atTop (𝓝 0) := by
      simpa only [Complex.log_one, Function.comp_def] using
        (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hΨ_lim
    have hconst_lim : Tendsto (fun t : ℝ ↦ (c : ℂ) / (2 * ↑Real.pi * Complex.I) *
        (2 * ↑Real.pi * Complex.I * u T₀ + Complex.log (Ψ 0) +
          Complex.log (Ψ (qf t) / Ψ 0))) atTop
        (𝓝 ((c : ℂ) / (2 * ↑Real.pi * Complex.I) *
          (2 * ↑Real.pi * Complex.I * u T₀ + Complex.log (Ψ 0)))) := by
      simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.add hlog_lim))
    refine hconst_lim.congr' ?_
    filter_upwards [eventually_ge_atTop T₀] with t ht
    have hut := hu_const t ht
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hu_expr : 2 * ↑Real.pi * Complex.I * (φ (Complex.I * (t : ℂ)) - Complex.I * (t : ℂ)) /
        (c : ℂ) = 2 * ↑Real.pi * Complex.I * u t + Complex.log (Ψ 0) +
          Complex.log (Ψ (qf t) / Ψ 0) := by
      dsimp only [u]
      rw [mul_div_cancel₀ _ Complex.two_pi_I_ne_zero]
      ring
    rw [hut] at hu_expr
    calc
      (c : ℂ) / (2 * ↑Real.pi * Complex.I) *
          (2 * ↑Real.pi * Complex.I * u T₀ + Complex.log (Ψ 0) + Complex.log (Ψ (qf t) / Ψ 0))
        = (c : ℂ) / (2 * ↑Real.pi * Complex.I) *
            (2 * ↑Real.pi * Complex.I * (φ (Complex.I * (t : ℂ)) - Complex.I * (t : ℂ)) /
              (c : ℂ)) := by rw [hu_expr]
      _ = φ (Complex.I * (t : ℂ)) - Complex.I * (t : ℂ) := by
        field_simp [Complex.two_pi_I_ne_zero, hc_ne]
  have hinv_zero : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) := by
    have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
    rw [← h0]
    exact (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero |>.congr fun t ↦
      Complex.ofReal_inv t
  have hφ_div_lim : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * φ (Complex.I * (t : ℂ))) atTop
      (𝓝 Complex.I) := by
    have hmul : Tendsto (fun t : ℝ ↦
        (t : ℂ)⁻¹ * (φ (Complex.I * (t : ℂ)) - Complex.I * (t : ℂ)) + Complex.I) atTop
        (𝓝 (0 * ((c : ℂ) / (2 * ↑Real.pi * Complex.I) * (2 * ↑Real.pi * Complex.I * u T₀ +
          Complex.log (Ψ 0))) + Complex.I)) :=
      (hinv_zero.mul hφ_diff_lim).add tendsto_const_nhds
    rw [zero_mul, zero_add] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [ht_ne]
    ring
  have hshift : Tendsto (fun s : ℝ ↦ s - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  have hcomp_lim := hφ_div_lim.comp hshift
  have hratio_lim : Tendsto (fun s : ℝ ↦ ((s - 1 : ℝ) : ℂ) / (s : ℂ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv_zero
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    push_cast
    field_simp [hs_ne]
  have hprod := hratio_lim.mul hcomp_lim
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hs1_ne : ((s - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hdiag_eq : diag n (Complex.I * ((s - 1 : ℝ) : ℂ) + Complex.I) =
      diag n ((s : ℂ) * Complex.I) := by
    ext j
    simp only [diag_apply]
    push_cast
    ring
  change ((s - 1 : ℝ) : ℂ) / (s : ℂ) *
      (((s - 1 : ℝ) : ℂ)⁻¹ * f (diag n (Complex.I * ((s - 1 : ℝ) : ℂ) + Complex.I))) =
    (s : ℂ)⁻¹ * f (diag n ((s : ℂ) * Complex.I))
  rw [hdiag_eq]
  field_simp [hs_ne, hs1_ne]

end DiagonalLimit

/-! ### Characterization of rescaled limits and imaginary-part rigidity -/

section ScalingRigidity

/-- **Linearity of rescaled limits.** If `f : polySet n → upperHalfPlaneSet` is holomorphic and
satisfies `f (z + diag n (c : ℂ)) = f z + (c : ℂ)` for some `c > 0`, and
`(t j)⁻¹ * f (t j • z)` converges pointwise on `polySet n` to a holomorphic map
`h : polySet n → upperHalfPlaneSet` as `t j → ∞`, then `h z = ∑ j, (α j : ℂ) * z j` for some
nonnegative weights `α` summing to `1`. -/
theorem exists_convex_linear_of_tendsto_div_of_add_const {n : ℕ} {f h : (Fin n → ℂ) → ℂ} {c : ℝ}
    (hc : 0 < c) (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps_f : MapsTo f (polySet n) upperHalfPlaneSet)
    (hper : ∀ z ∈ polySet n, f (z + diag n (c : ℂ)) = f z + (c : ℂ))
    (hh : DifferentiableOn ℂ h (polySet n))
    (hmaps_h : MapsTo h (polySet n) upperHalfPlaneSet)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hlim : ∀ z ∈ polySet n, Tendsto (fun j ↦ (t j : ℂ)⁻¹ * f (t j • z)) atTop (𝓝 (h z))) :
    ∃ α : Fin n → ℝ, (∀ j : Fin n, 0 ≤ α j) ∧ (∑ j : Fin n, α j = 1) ∧
      ∀ z ∈ polySet n, h z = ∑ j : Fin n, (α j : ℂ) * z j := by
  have hh_per : ∀ z ∈ polySet n, ∀ s : ℝ, h (z + diag n (s : ℂ)) = h z + (s : ℂ) :=
    fun z hz s ↦
      eq_add_real_of_tendsto_div_of_add_const hc hf hmaps_f hper hh hmaps_h ht hlim hz s
  obtain ⟨α₀, α, _, hα_nonneg, hα_sum, hα_repr⟩ :=
    exists_affine_convex_eq_of_add_real hh hmaps_h hh_per
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hα_sum
  have hdiag_mem : diag n Complex.I ∈ polySet n := diag_mem_polySet (by simp)
  have hlim_diag : Tendsto (fun j ↦ (t j : ℂ)⁻¹ * f (t j • diag n Complex.I)) atTop
      (𝓝 (h (diag n Complex.I))) :=
    hlim _ hdiag_mem
  have hlim_I := (tendsto_div_diag_I_of_add_const hn hc hf hmaps_f hper).comp ht
  have hlim_I' :
      Tendsto (fun j ↦ (t j : ℂ)⁻¹ * f (t j • diag n Complex.I)) atTop (𝓝 Complex.I) :=
    hlim_I.congr fun j ↦ by simp [real_smul_diag]
  have h_diag_eq : h (diag n Complex.I) = Complex.I := tendsto_nhds_unique hlim_diag hlim_I'
  have h_formula : h (diag n Complex.I) = α₀ + Complex.I := by
    rw [hα_repr _ hdiag_mem]
    have hsum : ∑ j : Fin n, (α j : ℂ) * diag n Complex.I j = Complex.I := by
      calc
        ∑ j : Fin n, (α j : ℂ) * diag n Complex.I j
          = ∑ j : Fin n, (α j : ℂ) * Complex.I := by simp [diag_apply]
        _ = (∑ j : Fin n, (α j : ℂ)) * Complex.I := (Finset.sum_mul _ _ _).symm
        _ = ((∑ j : Fin n, α j : ℝ) : ℂ) * Complex.I := by push_cast; rfl
        _ = Complex.I := by rw [hα_sum, Complex.ofReal_one, one_mul]
    rw [hsum]
  have hα₀ : α₀ = 0 := by
    have heq : α₀ + Complex.I = Complex.I := h_formula.symm.trans h_diag_eq
    linear_combination heq
  refine ⟨α, hα_nonneg, hα_sum, fun z hz ↦ ?_⟩
  rw [hα_repr z hz, hα₀, zero_add]

/-- **Imaginary-part domination by a rescaled limit.** Under the hypotheses of
`Papers.arxiv_2012_10984.exists_convex_linear_of_tendsto_div_of_add_const`,
`(h z).im ≤ (f z).im` for every `z ∈ polySet n`. -/
theorem im_le_im_of_tendsto_div_of_add_const {n : ℕ} {f h : (Fin n → ℂ) → ℂ} {c : ℝ}
    (hc : 0 < c) (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps_f : MapsTo f (polySet n) upperHalfPlaneSet)
    (hper : ∀ z ∈ polySet n, f (z + diag n (c : ℂ)) = f z + (c : ℂ))
    (hh : DifferentiableOn ℂ h (polySet n))
    (hmaps_h : MapsTo h (polySet n) upperHalfPlaneSet)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hlim : ∀ z ∈ polySet n, Tendsto (fun j ↦ (t j : ℂ)⁻¹ * f (t j • z)) atTop (𝓝 (h z)))
    {z : Fin n → ℂ} (hz : z ∈ polySet n) :
    (h z).im ≤ (f z).im := by
  obtain ⟨α, _, _, hα_repr⟩ :=
    exists_convex_linear_of_tendsto_div_of_add_const hc hf hmaps_f hper hh hmaps_h ht hlim
  let w : Fin n → ℝ := fun k ↦ (z k).im
  have hw : ∀ k : Fin n, 0 < w k := mem_polySet_iff.mp hz
  let iw : Fin n → ℂ := fun k ↦ (w k : ℂ) * Complex.I
  have hiw_mem : iw ∈ polySet n := mem_polySet_iff.mpr fun k ↦ by simp [iw, hw k]
  have him_ge : (h iw).im ≤ (f z).im :=
    im_ge_im_of_tendsto hf hmaps_f hw ht (hmaps_h hiw_mem) (hlim iw hiw_mem) hz fun _ ↦ rfl
  have him_eq : (h iw).im = (h z).im := by
    rw [hα_repr iw hiw_mem, hα_repr z hz]
    simp only [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [iw, w, Complex.mul_im]
  linarith

/-- **Imaginary-part equality rigidity.** Under the hypotheses of
`Papers.arxiv_2012_10984.exists_convex_linear_of_tendsto_div_of_add_const`, if there exists
`w ∈ polySet n` with `(f w - h w).im = 0`, then `f z = h z + (α : ℂ)` on `polySet n` for some
real constant `α : ℝ`. -/
theorem eq_add_ofReal_of_im_eq_of_tendsto_div_of_add_const {n : ℕ} {f h : (Fin n → ℂ) → ℂ}
    {c : ℝ} (hc : 0 < c) (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps_f : MapsTo f (polySet n) upperHalfPlaneSet)
    (hper : ∀ z ∈ polySet n, f (z + diag n (c : ℂ)) = f z + (c : ℂ))
    (hh : DifferentiableOn ℂ h (polySet n))
    (hmaps_h : MapsTo h (polySet n) upperHalfPlaneSet)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hlim : ∀ z ∈ polySet n, Tendsto (fun j ↦ (t j : ℂ)⁻¹ * f (t j • z)) atTop (𝓝 (h z)))
    (hw : ∃ w ∈ polySet n, (f w - h w).im = 0) :
    ∃ α : ℝ, ∀ z ∈ polySet n, f z = h z + (α : ℂ) := by
  obtain ⟨w, hw_mem, hw_im⟩ := hw
  have him_le : ∀ z ∈ polySet n, (h z).im ≤ (f z).im := fun z hz ↦
    im_le_im_of_tendsto_div_of_add_const hc hf hmaps_f hper hh hmaps_h ht hlim hz
  let g : (Fin n → ℂ) → ℂ := fun z ↦ f z - h z
  let F : (Fin n → ℂ) → ℂ := fun z ↦ Complex.exp (Complex.I * g z)
  have hg_diff : DifferentiableOn ℂ g (polySet n) := hf.sub hh
  have hF_diff : DifferentiableOn ℂ F (polySet n) := fun z hz ↦
    ((hg_diff z hz).const_mul Complex.I).cexp
  have hF_norm_le : ∀ z ∈ polySet n, ‖F z‖ ≤ 1 := by
    intro z hz
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [g, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
      zero_mul, one_mul, zero_sub]
    linarith [him_le z hz]
  have hF_norm_w : ‖F w‖ = 1 := by
    simp [F, g, Complex.norm_exp, Complex.mul_re, hw_im]
  have hF_max : IsMaxOn (norm ∘ F) (polySet n) w := by
    intro z hz
    simpa [Function.comp_apply, hF_norm_w] using hF_norm_le z hz
  have hF_const : EqOn F (Function.const _ (F w)) (polySet n) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (isPreconnected_polySet n) (isOpen_polySet n)
      hF_diff hw_mem hF_max
  have hg_fderiv : ∀ z ∈ polySet n, fderivWithin ℂ g (polySet n) z = 0 := by
    intro z hz
    have hU : polySet n ∈ 𝓝 z := (isOpen_polySet n).mem_nhds hz
    have hF_ev : F =ᶠ[𝓝 z] fun _ ↦ F w := eventually_of_mem hU hF_const
    have hF_zero : HasFDerivAt F (0 : (Fin n → ℂ) →L[ℂ] ℂ) z :=
      (hasFDerivAt_const (F w) z).congr_of_eventuallyEq hF_ev
    have hg_at : DifferentiableAt ℂ g z := hg_diff.differentiableAt hU
    have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (Complex.I * u))
        (Complex.exp (Complex.I * g z) * Complex.I) (g z) := by
      simpa using ((hasDerivAt_id (g z)).const_mul Complex.I).cexp
    have hF_chain : HasFDerivAt F ((F z * Complex.I) • fderiv ℂ g z) z :=
      hexp.comp_hasFDerivAt z hg_at.hasFDerivAt
    have hsmul_zero : (F z * Complex.I) • fderiv ℂ g z = 0 := hF_chain.unique hF_zero
    have hcoeff_ne : F z * Complex.I ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
    have hfderiv_zero : fderiv ℂ g z = 0 := (smul_eq_zero.mp hsmul_zero).resolve_left hcoeff_ne
    rw [fderivWithin_of_isOpen (isOpen_polySet n) hz, hfderiv_zero]
  have hg_const : ∀ z ∈ polySet n, g z = g w := fun z hz ↦
    (convex_polySet n).is_const_of_fderivWithin_eq_zero hg_diff hg_fderiv hz hw_mem
  refine ⟨(f w - h w).re, fun z hz ↦ ?_⟩
  have hre_eq : ((f w - h w).re : ℂ) = f w - h w := Complex.ext rfl (by simp [hw_im])
  have hgz := hg_const z hz
  dsimp only [g] at hgz
  rw [← hre_eq] at hgz
  linear_combination hgz

/-- **Characterization of rescaled limits and imaginary-part rigidity.** For any holomorphic map
`f : polySet n → upperHalfPlaneSet` satisfying `f (z + diag n (c : ℂ)) = f z + (c : ℂ)` (`c > 0`),
any holomorphic limit `h : polySet n → upperHalfPlaneSet` of `(t j)⁻¹ * f (t j • z)` along
`t j → ∞` is a convex linear combination `h z = ∑ j, (α j : ℂ) * z j`; moreover, if
`(f w - h w).im = 0` at some `w ∈ polySet n`, then `f = h + (α : ℂ)` on `polySet n` for some
real constant `α : ℝ`. -/
theorem tendsto_scaling_linear_and_eq_add_of_im_eq {n : ℕ} {f h : (Fin n → ℂ) → ℂ} {c : ℝ}
    (hc : 0 < c) (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps_f : MapsTo f (polySet n) upperHalfPlaneSet)
    (hper : ∀ z ∈ polySet n, f (z + diag n (c : ℂ)) = f z + (c : ℂ))
    (hh : DifferentiableOn ℂ h (polySet n))
    (hmaps_h : MapsTo h (polySet n) upperHalfPlaneSet)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hlim : ∀ z ∈ polySet n, Tendsto (fun j ↦ (t j : ℂ)⁻¹ * f (t j • z)) atTop (𝓝 (h z))) :
    (∃ α : Fin n → ℝ, (∀ j : Fin n, 0 ≤ α j) ∧ (∑ j : Fin n, α j = 1) ∧
        ∀ z ∈ polySet n, h z = ∑ j : Fin n, (α j : ℂ) * z j) ∧
      ((∃ w ∈ polySet n, (f w - h w).im = 0) →
        ∃ α : ℝ, ∀ z ∈ polySet n, f z = h z + (α : ℂ)) :=
  ⟨exists_convex_linear_of_tendsto_div_of_add_const hc hf hmaps_f hper hh hmaps_h ht hlim,
    fun hw ↦ eq_add_ofReal_of_im_eq_of_tendsto_div_of_add_const hc hf hmaps_f hper hh hmaps_h ht
      hlim hw⟩

end ScalingRigidity

/-! ### Partial-derivative rigidity on the diagonal -/

section PartialDerivRigidity

private theorem pos_smul_mem_polySet_main {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polySet n)
    {r : ℝ} (hr : 0 < r) : r • z ∈ polySet n := by
  rw [mem_polySet_iff] at hz ⊢
  intro j
  simpa [Complex.real_smul] using mul_pos hr (hz j)

/-- **Partial-derivative rigidity on the poly-plane.** If `f : polySet n → upperHalfPlaneSet` is
holomorphic, satisfies `f (diag n lam) = lam` and `TauCeti.partialDeriv j f (diag n lam) = α j`
on `upperHalfPlaneSet` with `α j ∈ [0, 1]` and `∑ j, α j = 1`, and satisfies
`f (z + diag n (c : ℂ)) = f z + (c : ℂ)` for some `c > 0`, then `f z = ∑ j, (α j : ℂ) * z j` for
all `z ∈ polySet n`. -/
theorem eq_sum_mul_of_diag_eq_of_partialDeriv_of_add_const {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {α : Fin n → ℝ} {c : ℝ} (hc : 0 < c) (hf : DifferentiableOn ℂ f (polySet n))
    (hmaps : MapsTo f (polySet n) upperHalfPlaneSet)
    (hdiag : ∀ lam ∈ upperHalfPlaneSet, f (diag n lam) = lam)
    (hderiv : ∀ lam ∈ upperHalfPlaneSet, ∀ j : Fin n,
      TauCeti.partialDeriv j f (diag n lam) = (α j : ℂ))
    (hα_mem : ∀ j : Fin n, α j ∈ Set.Icc 0 1) (hα_sum : ∑ j : Fin n, α j = 1)
    (hper : ∀ z ∈ polySet n, f (z + diag n (c : ℂ)) = f z + (c : ℂ))
    {z : Fin n → ℂ} (hz : z ∈ polySet n) :
    f z = ∑ j : Fin n, (α j : ℂ) * z j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hα_sum
  let F : ℕ → (Fin n → ℂ) → ℂ := fun k u ↦ ((k + 1 : ℝ) : ℂ)⁻¹ * f ((k + 1 : ℝ) • u)
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) (polySet n) := by
    intro k
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    have hsmul : Differentiable ℂ (fun u : Fin n → ℂ ↦ (k + 1 : ℝ) • u) := by
      have hfn : (fun u : Fin n → ℂ ↦ (k + 1 : ℝ) • u) =
          fun u ↦ ((k + 1 : ℝ) : ℂ) • u := by
        ext u j
        simp [Complex.real_smul]
      rw [hfn]
      exact differentiable_id.const_smul ((k + 1 : ℝ) : ℂ)
    exact (hf.comp hsmul.differentiableOn fun u hu ↦
      pos_smul_mem_polySet_main hu hk_pos).const_mul (((k + 1 : ℝ) : ℂ)⁻¹)
  have hF_maps : ∀ k : ℕ, MapsTo (F k) (polySet n) upperHalfPlaneSet := by
    intro k u hu
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    have hfm : 0 < (f ((k + 1 : ℝ) • u)).im := hmaps (pos_smul_mem_polySet_main hu hk_pos)
    have hre_inv : (((k + 1 : ℝ) : ℂ)⁻¹).re = (k + 1 : ℝ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re]
    have him_inv : (((k + 1 : ℝ) : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_inv, Complex.ofReal_im]
    have him : (F k u).im = (k + 1 : ℝ)⁻¹ * (f ((k + 1 : ℝ) • u)).im := by
      dsimp only [F]
      rw [Complex.mul_im, hre_inv, him_inv, zero_mul, add_zero]
    change 0 < (F k u).im
    rw [him]
    exact mul_pos (inv_pos.mpr hk_pos) hfm
  have hF_fix : ∀ k : ℕ, F k (diag n Complex.I) = Complex.I := by
    intro k
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    have hk_ne : ((k + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
    have hmem : ((k + 1 : ℝ) : ℂ) * Complex.I ∈ upperHalfPlaneSet := by simp [hk_pos]
    dsimp only [F]
    rw [real_smul_diag, hdiag _ hmem, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
  obtain ⟨φ, h, hφ, hh_diff, hh_maps, hh_unif⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_polySet hF_diff hF_maps hF_fix
  let t : ℕ → ℝ := fun k ↦ (φ k : ℝ) + 1
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hlim : ∀ u ∈ polySet n, Tendsto (fun k ↦ (t k : ℂ)⁻¹ * f (t k • u)) atTop (𝓝 (h u)) := by
    intro u hu
    refine (hh_unif.tendsto_at hu).congr fun k ↦ ?_
    simp [F, t]
  obtain ⟨β, _, _, hβ_repr⟩ :=
    exists_convex_linear_of_tendsto_div_of_add_const hc hf hmaps hper hh_diff hh_maps ht_top hlim
  have hαβ : ∀ j : Fin n, α j = β j := by
    intro j
    let u : ℂ → Fin n → ℂ := fun s ↦ Function.update (diag n Complex.I) j s
    have hu_cont : Continuous u := by
      refine continuous_pi fun i ↦ ?_
      by_cases hi : i = j
      · subst hi
        have hfun : (fun s : ℂ ↦ u s i) = fun s ↦ s := by funext s; simp [u]
        rw [hfun]
        exact continuous_id
      · have hfun : (fun s : ℂ ↦ u s i) = fun _ ↦ Complex.I := by funext s; simp [u, hi]
        rw [hfun]
        exact continuous_const
    have hu_diff : Differentiable ℂ u := by
      refine differentiable_pi.mpr fun i ↦ ?_
      by_cases hi : i = j
      · subst hi
        have hfun : (fun s : ℂ ↦ u s i) = fun s ↦ s := by funext s; simp [u]
        rw [hfun]
        exact differentiable_id
      · have hfun : (fun s : ℂ ↦ u s i) = fun _ ↦ Complex.I := by funext s; simp [u, hi]
        rw [hfun]
        exact differentiable_const _
    have hu_maps : MapsTo u (ball Complex.I (1 / 2)) (polySet n) := by
      intro s hs
      rw [mem_polySet_iff]
      intro i
      by_cases hi : i = j
      · subst hi
        have hnorm : ‖s - Complex.I‖ < 1 / 2 := by simpa [dist_eq_norm] using mem_ball.mp hs
        have him : |s.im - 1| < 1 / 2 := by
          simpa [Complex.sub_im] using (Complex.abs_im_le_norm (s - Complex.I)).trans_lt hnorm
        have him_pos : 0 < s.im := by linarith [(abs_lt.mp him).1]
        simpa [u] using him_pos
      · simp [u, hi]
    let G : ℕ → ℂ → ℂ := fun k s ↦ F (φ k) (u s)
    let g : ℂ → ℂ := fun s ↦ h (u s)
    have hG_unif : TendstoLocallyUniformlyOn G g atTop (ball Complex.I (1 / 2)) :=
      hh_unif.comp u hu_maps hu_cont.continuousOn
    have hG_diff : ∀ k : ℕ, DifferentiableOn ℂ (G k) (ball Complex.I (1 / 2)) := fun k ↦
      (hF_diff (φ k)).comp hu_diff.differentiableOn hu_maps
    have hG_deriv := hG_unif.deriv (Eventually.of_forall hG_diff) isOpen_ball
    have hI_mem : Complex.I ∈ ball Complex.I (1 / 2) := mem_ball_self (by norm_num)
    have hderiv_lim : Tendsto (fun k ↦ deriv (G k) Complex.I) atTop (𝓝 (deriv g Complex.I)) :=
      hG_deriv.tendsto_at hI_mem
    have hGk_deriv : ∀ k : ℕ, deriv (G k) Complex.I = (α j : ℂ) := by
      intro k
      have htk_pos : 0 < t k := by positivity
      have htk_ne : (t k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htk_pos.ne'
      let wk : Fin n → ℂ := diag n ((t k : ℂ) * Complex.I)
      have hwk_mem : wk ∈ polySet n := diag_mem_polySet (by simp [htk_pos])
      have hwk_diff : DifferentiableAt ℂ f wk :=
        hf.differentiableAt ((isOpen_polySet n).mem_nhds hwk_mem)
      have hpd := TauCeti.partialDeriv_eq_deriv_update hwk_diff j
      have hlam_mem : (t k : ℂ) * Complex.I ∈ upperHalfPlaneSet := by simp [htk_pos]
      have hpd_val : deriv (fun v ↦ f (Function.update wk j v)) (wk j) = (α j : ℂ) := by
        rw [← hpd]
        exact hderiv _ hlam_mem j
      have hslice_diff : DifferentiableAt ℂ (fun v ↦ f (Function.update wk j v)) (wk j) := by
        have hupd : Differentiable ℂ (fun v : ℂ ↦ Function.update wk j v) := by
          refine differentiable_pi.mpr fun i ↦ ?_
          by_cases hi : i = j
          · subst hi
            have hfun : (fun v : ℂ ↦ Function.update wk i v i) = fun v ↦ v := by
              funext v; simp
            rw [hfun]
            exact differentiable_id
          · have hfun : (fun v : ℂ ↦ Function.update wk j v i) = fun _ ↦ wk i := by
              funext v; simp [hi]
            rw [hfun]
            exact differentiable_const _
        have hwk_at : DifferentiableAt ℂ f (Function.update wk j (wk j)) := by
          simpa [Function.update_eq_self] using hwk_diff
        exact hwk_at.comp (wk j) (hupd (wk j))
      have hslice_has : HasDerivAt (fun v ↦ f (Function.update wk j v)) (α j : ℂ)
          ((t k : ℂ) * Complex.I) := by
        have h1 := hslice_diff.hasDerivAt
        rw [hpd_val] at h1
        simpa [wk, diag_apply] using h1
      have hmul_has : HasDerivAt (fun s : ℂ ↦ (t k : ℂ) * s) (t k : ℂ) Complex.I := by
        simpa using (hasDerivAt_id Complex.I).const_mul (t k : ℂ)
      have hcomp_has : HasDerivAt (fun s ↦ f (Function.update wk j ((t k : ℂ) * s)))
          ((α j : ℂ) * (t k : ℂ)) Complex.I :=
        hslice_has.comp Complex.I hmul_has
      have hGk_eq : G k = fun s ↦ (t k : ℂ)⁻¹ * f (Function.update wk j ((t k : ℂ) * s)) := by
        funext s
        have harg : t k • u s = Function.update wk j ((t k : ℂ) * s) := by
          ext i
          by_cases hi : i = j
          · subst hi; simp [u, wk, Complex.real_smul]
          · simp [u, wk, hi, Complex.real_smul, diag_apply]
        simp only [G, F, t]
        rw [← harg]
      rw [hGk_eq]
      have hfinal := hcomp_has.const_mul (t k : ℂ)⁻¹
      rw [hfinal.deriv]
      field_simp [htk_ne]
    have hg_deriv : deriv g Complex.I = (β j : ℂ) := by
      let C : ℂ := ∑ i ∈ Finset.univ.erase j, (β i : ℂ) * Complex.I
      have hev : g =ᶠ[𝓝 Complex.I] fun s ↦ (β j : ℂ) * s + C := by
        filter_upwards [ball_mem_nhds Complex.I (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
        dsimp only [g]
        rw [hβ_repr (u s) (hu_maps hs), ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hterm : (β j : ℂ) * u s j = (β j : ℂ) * s := by simp [u]
        have hrest : ∑ i ∈ Finset.univ.erase j, (β i : ℂ) * u s i = C := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [u, hij, diag_apply]
        rw [hterm, hrest]
      rw [hev.deriv_eq]
      have hlin : HasDerivAt (fun s : ℂ ↦ (β j : ℂ) * s + C) (β j : ℂ) Complex.I := by
        simpa using ((hasDerivAt_id Complex.I).const_mul (β j : ℂ)).add_const C
      exact hlin.deriv
    have hconst_lim : Tendsto (fun _ : ℕ ↦ (α j : ℂ)) atTop (𝓝 (β j : ℂ)) := by
      rw [← hg_deriv]
      exact hderiv_lim.congr fun k ↦ hGk_deriv k
    have hC_eq : (α j : ℂ) = (β j : ℂ) := tendsto_nhds_unique tendsto_const_nhds hconst_lim
    exact Complex.ofReal_inj.mp hC_eq
  have hh_repr : ∀ u ∈ polySet n, h u = ∑ j : Fin n, (α j : ℂ) * u j := by
    intro u hu
    rw [hβ_repr u hu]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hαβ j]
  have hw_ex : ∃ w ∈ polySet n, (f w - h w).im = 0 := by
    refine ⟨diag n Complex.I, diag_mem_polySet (by simp), ?_⟩
    have hfI : f (diag n Complex.I) = Complex.I := hdiag Complex.I (by simp)
    have hhI : h (diag n Complex.I) = Complex.I := by
      rw [hh_repr _ (diag_mem_polySet (by simp))]
      calc
        ∑ j : Fin n, (α j : ℂ) * diag n Complex.I j
          = (∑ j : Fin n, (α j : ℂ)) * Complex.I := by
              simp only [diag_apply, Finset.sum_mul]
        _ = ((∑ j : Fin n, α j : ℝ) : ℂ) * Complex.I := by push_cast; rfl
        _ = Complex.I := by rw [hα_sum, Complex.ofReal_one, one_mul]
    rw [hfI, hhI, sub_self, Complex.zero_im]
  obtain ⟨γ, hγ⟩ :=
    eq_add_ofReal_of_im_eq_of_tendsto_div_of_add_const hc hf hmaps hper hh_diff hh_maps ht_top
      hlim hw_ex
  have hγ_zero : (γ : ℂ) = 0 := by
    have hI := hγ (diag n Complex.I) (diag_mem_polySet (by simp))
    have hfI : f (diag n Complex.I) = Complex.I := hdiag Complex.I (by simp)
    have hhI : h (diag n Complex.I) = Complex.I := by
      rw [hh_repr _ (diag_mem_polySet (by simp))]
      calc
        ∑ j : Fin n, (α j : ℂ) * diag n Complex.I j
          = (∑ j : Fin n, (α j : ℂ)) * Complex.I := by
              simp only [diag_apply, Finset.sum_mul]
        _ = ((∑ j : Fin n, α j : ℝ) : ℂ) * Complex.I := by push_cast; rfl
        _ = Complex.I := by rw [hα_sum, Complex.ofReal_one, one_mul]
    rw [hfI, hhI] at hI
    linear_combination -hI
  rw [hγ z hz, hγ_zero, add_zero, hh_repr z hz]

end PartialDerivRigidity

/-! ### Positively homogeneous cone, fractional-power family, and witnesses -/

section HomogeneousRemark

/-- **Positive cone closure for positively homogeneous holomorphic maps.** If `f₁, f₂` map
`polySet n` holomorphically into `upperHalfPlaneSet` and satisfy `fᵢ (m • z) = m * fᵢ z` for a
given `m > 0`, then for any `a₁, a₂ > 0` the linear combination `a₁ • f₁ + a₂ • f₂` also maps
`polySet n` holomorphically into `upperHalfPlaneSet`, preserves `polySet n` under `m • ·`, and
satisfies the same scaling law. -/
theorem homogeneous_add_smul_mem {n : ℕ} {f₁ f₂ : (Fin n → ℂ) → ℂ} {a₁ a₂ m : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hm : 0 < m)
    (hf₁ : DifferentiableOn ℂ f₁ (polySet n))
    (hmaps₁ : MapsTo f₁ (polySet n) upperHalfPlaneSet)
    (hhom₁ : ∀ z ∈ polySet n, f₁ (m • z) = (m : ℂ) * f₁ z)
    (hf₂ : DifferentiableOn ℂ f₂ (polySet n))
    (hmaps₂ : MapsTo f₂ (polySet n) upperHalfPlaneSet)
    (hhom₂ : ∀ z ∈ polySet n, f₂ (m • z) = (m : ℂ) * f₂ z) :
    DifferentiableOn ℂ (a₁ • f₁ + a₂ • f₂) (polySet n) ∧
      MapsTo (a₁ • f₁ + a₂ • f₂) (polySet n) upperHalfPlaneSet ∧
      ∀ z ∈ polySet n, m • z ∈ polySet n ∧
        (a₁ • f₁ + a₂ • f₂) (m • z) = (m : ℂ) * (a₁ • f₁ + a₂ • f₂) z := by
  have hsmul₁ : DifferentiableOn ℂ (a₁ • f₁) (polySet n) := by
    have heq : a₁ • f₁ = fun z ↦ (a₁ : ℂ) * f₁ z := by
      ext z
      simp [Complex.real_smul]
    rw [heq]
    exact hf₁.const_mul (a₁ : ℂ)
  have hsmul₂ : DifferentiableOn ℂ (a₂ • f₂) (polySet n) := by
    have heq : a₂ • f₂ = fun z ↦ (a₂ : ℂ) * f₂ z := by
      ext z
      simp [Complex.real_smul]
    rw [heq]
    exact hf₂.const_mul (a₂ : ℂ)
  refine ⟨hsmul₁.add hsmul₂, ?_, ?_⟩
  · intro z hz
    have h1 : 0 < (f₁ z).im := hmaps₁ hz
    have h2 : 0 < (f₂ z).im := hmaps₂ hz
    change 0 < ((a₁ • f₁ + a₂ • f₂) z).im
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    positivity
  · intro z hz
    refine ⟨pos_smul_mem_polySet_main hz hm, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    rw [hhom₁ z hz, hhom₂ z hz]
    ring

/-- The fractional-power product map `z ↦ ∏ j, (z j) ^ (α j : ℂ)` on `Fin n → ℂ`. -/
@[expose] noncomputable def homogeneousProd {n : ℕ} (α : Fin n → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∏ j : Fin n, (z j) ^ (α j : ℂ)

/-- Definitional formula for `Papers.arxiv_2012_10984.homogeneousProd`. -/
theorem homogeneousProd_def {n : ℕ} (α : Fin n → ℝ) (z : Fin n → ℂ) :
    homogeneousProd α z = ∏ j : Fin n, (z j) ^ (α j : ℂ) :=
  rfl

/-- `Papers.arxiv_2012_10984.homogeneousProd α` is complex differentiable on `polySet n`. -/
theorem differentiableOn_homogeneousProd {n : ℕ} (α : Fin n → ℝ) :
    DifferentiableOn ℂ (homogeneousProd α) (polySet n) := by
  intro z hz
  have hfactor : ∀ j : Fin n, DifferentiableAt ℂ (fun w : Fin n → ℂ ↦ (w j) ^ (α j : ℂ)) z := by
    intro j
    have hzim : 0 < (z j).im := mem_polySet_iff.mp hz j
    have hz_slit : z j ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hzim.ne')
    exact (differentiableAt_apply j z).cpow_const hz_slit
  have hd : DifferentiableAt ℂ (fun w : Fin n → ℂ ↦ ∏ j : Fin n, (w j) ^ (α j : ℂ)) z :=
    (HasFDerivAt.finsetProd fun j _ ↦ (hfactor j).hasFDerivAt).differentiableAt
  exact hd.differentiableWithinAt.congr (fun w _ ↦ homogeneousProd_def α w)
    (homogeneousProd_def α z)

/-- For nonnegative weights `α : Fin n → ℝ` summing to `1`,
`Papers.arxiv_2012_10984.homogeneousProd α` maps `polySet n` into `upperHalfPlaneSet`. -/
theorem mapsTo_homogeneousProd_upperHalfPlaneSet {n : ℕ} {α : Fin n → ℝ}
    (hα_nonneg : ∀ j : Fin n, 0 ≤ α j) (hα_sum : ∑ j : Fin n, α j = 1) :
    MapsTo (homogeneousProd α) (polySet n) upperHalfPlaneSet := by
  intro z hz
  rw [homogeneousProd_def]
  have hz_ne : ∀ j : Fin n, z j ≠ 0 := by
    intro j h0
    have hzim := mem_polySet_iff.mp hz j
    rw [h0, Complex.zero_im] at hzim
    exact lt_irrefl 0 hzim
  have hprod_exp : (∏ j : Fin n, (z j) ^ (α j : ℂ)) =
      Complex.exp (∑ j : Fin n, (α j : ℂ) * Complex.log (z j)) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.cpow_def_of_ne_zero (hz_ne j), mul_comm]
  let W : ℂ := ∑ j : Fin n, (α j : ℂ) * Complex.log (z j)
  have hW_im : W.im = ∑ j : Fin n, α j * (z j).arg := by
    simp only [W, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.mul_im, Complex.log_im]
  have harg_bounds : ∀ j : Fin n, 0 < (z j).arg ∧ (z j).arg < Real.pi := by
    intro j
    have hbd := Complex.abs_arg_sub_pi_div_two_lt_of_im_pos (mem_polySet_iff.mp hz j)
    have hpair := abs_lt.mp hbd
    exact ⟨by linarith, by linarith⟩
  have hex_pos : ∃ j₀ : Fin n, 0 < α j₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∀ j : Fin n, α j = 0 := fun j ↦ le_antisymm (hno j) (hα_nonneg j)
    simp [hzero] at hα_sum
  obtain ⟨j₀, hj₀⟩ := hex_pos
  have hW_pos : 0 < W.im := by
    rw [hW_im]
    have hterm_pos : 0 < α j₀ * (z j₀).arg := mul_pos hj₀ (harg_bounds j₀).1
    have hterm_le : α j₀ * (z j₀).arg ≤ ∑ j : Fin n, α j * (z j).arg :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hα_nonneg j) (harg_bounds j).1.le)
        (Finset.mem_univ j₀)
    exact lt_of_lt_of_le hterm_pos hterm_le
  have hW_lt_pi : W.im < Real.pi := by
    rw [hW_im]
    have hsum_pi : (∑ j : Fin n, α j * Real.pi) = Real.pi := by
      rw [← Finset.sum_mul, hα_sum, one_mul]
    rw [← hsum_pi]
    exact Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (harg_bounds j).2.le (hα_nonneg j))
      ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (harg_bounds j₀).2 hj₀⟩
  change 0 < (∏ j : Fin n, (z j) ^ (α j : ℂ)).im
  rw [hprod_exp, Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hW_pos hW_lt_pi)

/-- For weights `α : Fin n → ℝ` summing to `1` and any `m > 0`,
`Papers.arxiv_2012_10984.homogeneousProd α` satisfies
`homogeneousProd α (m • z) = (m : ℂ) * homogeneousProd α z` for all `z : Fin n → ℂ`. -/
theorem homogeneousProd_pos_smul {n : ℕ} {α : Fin n → ℝ} (hα_sum : ∑ j : Fin n, α j = 1)
    {m : ℝ} (hm : 0 < m) (z : Fin n → ℂ) :
    homogeneousProd α (m • z) = (m : ℂ) * homogeneousProd α z := by
  rw [homogeneousProd_def, homogeneousProd_def]
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  calc
    ∏ j : Fin n, ((m • z) j) ^ (α j : ℂ)
      = ∏ j : Fin n, ((m : ℂ) * z j) ^ (α j : ℂ) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [Complex.real_smul]
    _ = ∏ j : Fin n, ((m : ℂ) ^ (α j : ℂ) * (z j) ^ (α j : ℂ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ TauCeti.ofReal_mul_cpow hm.le (z j) (α j : ℂ)
    _ = (∏ j : Fin n, (m : ℂ) ^ (α j : ℂ)) * ∏ j : Fin n, (z j) ^ (α j : ℂ) :=
          Finset.prod_mul_distrib
    _ = (m : ℂ) ^ (∑ j : Fin n, (α j : ℂ)) * ∏ j : Fin n, (z j) ^ (α j : ℂ) := by
          rw [← TauCeti.cpow_sum hm_ne (fun j ↦ (α j : ℂ)) Finset.univ]
    _ = (m : ℂ) * ∏ j : Fin n, (z j) ^ (α j : ℂ) := by
          have hsumC : (∑ j : Fin n, (α j : ℂ)) = 1 := by
            have h := congrArg (Complex.ofReal) hα_sum
            simpa using h
          rw [hsumC, Complex.cpow_one]

/-- **Joint intended-domain non-vacuity for `n = 2`.** On `polySet 2`, the convex linear map
`z ↦ (1 / 3 : ℂ) * z 0 + (2 / 3 : ℂ) * z 1` simultaneously satisfies all hypotheses of the
translation-invariant characterization, rescaled-limit rigidity, and partial-derivative rigidity
theorems (with `α = ![1 / 3, 2 / 3]`, `c = 1`, `t k = k + 1`, and `w = diag 2 Complex.I`). -/
theorem thm1_joint_nonvacuity_n2 :
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦ (1 / 3 : ℂ) * z 0 + (2 / 3 : ℂ) * z 1
    let α : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    (0 : ℝ) < 1 ∧
      DifferentiableOn ℂ f (polySet 2) ∧
      MapsTo f (polySet 2) upperHalfPlaneSet ∧
      (∀ z ∈ polySet 2, ∀ s : ℝ, f (z + diag 2 (s : ℂ)) = f z + (s : ℂ)) ∧
      (∀ z ∈ polySet 2, f (z + diag 2 (1 : ℂ)) = f z + (1 : ℂ)) ∧
      Tendsto t atTop atTop ∧
      (∀ z ∈ polySet 2, Tendsto (fun j ↦ (t j : ℂ)⁻¹ * f (t j • z)) atTop (𝓝 (f z))) ∧
      (∃ w ∈ polySet 2, (f w - f w).im = 0) ∧
      (∀ lam ∈ upperHalfPlaneSet, f (diag 2 lam) = lam) ∧
      (∀ lam ∈ upperHalfPlaneSet, ∀ j : Fin 2,
        TauCeti.partialDeriv j f (diag 2 lam) = (α j : ℂ)) ∧
      (∀ j : Fin 2, α j ∈ Set.Icc 0 1) ∧
      (∑ j : Fin 2, α j = 1) := by
  intro f α t
  have hf_entire : Differentiable ℂ f :=
    ((differentiable_apply (0 : Fin 2)).const_mul (1 / 3 : ℂ)).add
      ((differentiable_apply (1 : Fin 2)).const_mul (2 / 3 : ℂ))
  have hmaps : MapsTo f (polySet 2) upperHalfPlaneSet := by
    intro z hz
    have h0 : 0 < (z 0).im := mem_polySet_iff.mp hz 0
    have h1 : 0 < (z 1).im := mem_polySet_iff.mp hz 1
    change 0 < (f z).im
    have hre1 : (1 / 3 : ℂ).re = 1 / 3 := by norm_num
    have him1 : (1 / 3 : ℂ).im = 0 := by norm_num
    have hre2 : (2 / 3 : ℂ).re = 2 / 3 := by norm_num
    have him2 : (2 / 3 : ℂ).im = 0 := by norm_num
    simp only [f, Complex.add_im, Complex.mul_im, hre1, him1, hre2, him2, zero_mul, add_zero]
    linarith
  have hper_real : ∀ z ∈ polySet 2, ∀ s : ℝ, f (z + diag 2 (s : ℂ)) = f z + (s : ℂ) := by
    intro z _ s
    simp only [f, Pi.add_apply, diag_apply]
    ring
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlim : ∀ z ∈ polySet 2,
      Tendsto (fun j ↦ (t j : ℂ)⁻¹ * f (t j • z)) atTop (𝓝 (f z)) := by
    intro z _
    have heq : (fun j : ℕ ↦ (t j : ℂ)⁻¹ * f (t j • z)) = fun _ ↦ f z := by
      funext j
      have hj_pos : 0 < t j := by dsimp [t]; positivity
      have hj_ne : (t j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj_pos.ne'
      simp only [f, Pi.smul_apply, Complex.real_smul]
      field_simp [hj_ne]
    rw [heq]
    exact tendsto_const_nhds
  have hderiv : ∀ lam ∈ upperHalfPlaneSet, ∀ j : Fin 2,
      TauCeti.partialDeriv j f (diag 2 lam) = (α j : ℂ) := by
    intro lam _ j
    rw [TauCeti.partialDeriv_eq_deriv_update (hf_entire (diag 2 lam)) j]
    fin_cases j <;> dsimp
    · have hfun : (fun s ↦ f (Function.update (diag 2 lam) 0 s)) =
          fun s ↦ (1 / 3 : ℂ) * s + (2 / 3 : ℂ) * lam := by
        funext s
        simp [f, diag_apply]
      rw [hfun]
      simp [α]
    · have hfun : (fun s ↦ f (Function.update (diag 2 lam) 1 s)) =
          fun s ↦ (1 / 3 : ℂ) * lam + (2 / 3 : ℂ) * s := by
        funext s
        simp [f, diag_apply]
      rw [hfun]
      simp [α]
  refine ⟨one_pos, hf_entire.differentiableOn, hmaps, hper_real,
    fun z hz ↦ hper_real z hz 1, ht_top, hlim,
    ⟨diag 2 Complex.I, diag_mem_polySet (by simp), by simp⟩,
    fun lam _ ↦ by simp [f, diag_apply]; ring, hderiv, fun j ↦ ?_, ?_⟩
  · fin_cases j
    · simp [α]
      norm_num
    · simp [α]
      norm_num
  · simp [α, Fin.sum_univ_two]
    norm_num

/-- **Non-affine positively homogeneous witness for `n = 2`.** With `α = ![1 / 2, 1 / 2]`, the
map `g := Papers.arxiv_2012_10984.homogeneousProd α` is holomorphic on `polySet 2`, maps
`polySet 2` into
`upperHalfPlaneSet`, satisfies `g (m • z) = m * g z` for all `m > 0`, and is not the restriction of
any complex affine function `z ↦ a₀ + a₁ * z 0 + a₂ * z 1` on `polySet 2`. -/
theorem homogeneousProd_n2_not_affine :
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let g : (Fin 2 → ℂ) → ℂ := homogeneousProd α
    DifferentiableOn ℂ g (polySet 2) ∧
      MapsTo g (polySet 2) upperHalfPlaneSet ∧
      (∀ m : ℝ, 0 < m → ∀ z ∈ polySet 2, g (m • z) = (m : ℂ) * g z) ∧
      ¬ ∃ a₀ a₁ a₂ : ℂ, ∀ z ∈ polySet 2, g z = a₀ + a₁ * z 0 + a₂ * z 1 := by
  intro α g
  have hα_nonneg : ∀ j : Fin 2, 0 ≤ α j := fun j ↦ by
    fin_cases j <;> simp [α]
  have hα_sum : ∑ j : Fin 2, α j = 1 := by
    simp [α, Fin.sum_univ_two]
    norm_num
  refine ⟨differentiableOn_homogeneousProd α,
    mapsTo_homogeneousProd_upperHalfPlaneSet hα_nonneg hα_sum,
    fun m hm z _ ↦ homogeneousProd_pos_smul hα_sum hm z, ?_⟩
  rintro ⟨a₀, a₁, a₂, haff⟩
  let z₀₀ : Fin 2 → ℂ := ![Complex.I, Complex.I]
  let z₁₀ : Fin 2 → ℂ := ![4 * Complex.I, Complex.I]
  let z₀₁ : Fin 2 → ℂ := ![Complex.I, 4 * Complex.I]
  let z₁₁ : Fin 2 → ℂ := ![4 * Complex.I, 4 * Complex.I]
  have hz₀₀ : z₀₀ ∈ polySet 2 := mem_polySet_iff.mpr fun j ↦ by fin_cases j <;> simp [z₀₀]
  have hz₁₀ : z₁₀ ∈ polySet 2 := mem_polySet_iff.mpr fun j ↦ by fin_cases j <;> simp [z₁₀]
  have hz₀₁ : z₀₁ ∈ polySet 2 := mem_polySet_iff.mpr fun j ↦ by fin_cases j <;> simp [z₀₁]
  have hz₁₁ : z₁₁ ∈ polySet 2 := mem_polySet_iff.mpr fun j ↦ by fin_cases j <;> simp [z₁₁]
  have hI_half : Complex.I ^ (1 / 2 : ℂ) * Complex.I ^ (1 / 2 : ℂ) = Complex.I := by
    rw [← Complex.cpow_add _ _ Complex.I_ne_zero]
    norm_num
  have h4_half : (4 : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h4, hhalf, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4)]
    have hr : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      have h4sq : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4sq, Real.sqrt_sq (by norm_num)]
    rw [hr]
    norm_num
  have h4I_half : (4 * Complex.I) ^ (1 / 2 : ℂ) = 2 * Complex.I ^ (1 / 2 : ℂ) := by
    have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    rw [h4, TauCeti.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 4), ← h4, h4_half]
  have hg₀₀ : g z₀₀ = Complex.I := by
    simp only [g, homogeneousProd_def, Fin.prod_univ_two, z₀₀, α, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [hI_half]
  have hg₁₀ : g z₁₀ = 2 * Complex.I := by
    simp only [g, homogeneousProd_def, Fin.prod_univ_two, z₁₀, α, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [h4I_half, mul_assoc, hI_half]
  have hg₀₁ : g z₀₁ = 2 * Complex.I := by
    simp only [g, homogeneousProd_def, Fin.prod_univ_two, z₀₁, α, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [h4I_half, mul_left_comm, hI_half]
  have hg₁₁ : g z₁₁ = 4 * Complex.I := by
    simp only [g, homogeneousProd_def, Fin.prod_univ_two, z₁₁, α, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [h4I_half]
    calc
      2 * Complex.I ^ (1 / 2 : ℂ) * (2 * Complex.I ^ (1 / 2 : ℂ))
        = 4 * (Complex.I ^ (1 / 2 : ℂ) * Complex.I ^ (1 / 2 : ℂ)) := by ring
      _ = 4 * Complex.I := by rw [hI_half]
  have hdiff_aff : g z₁₁ - g z₁₀ - g z₀₁ + g z₀₀ = 0 := by
    rw [haff z₁₁ hz₁₁, haff z₁₀ hz₁₀, haff z₀₁ hz₀₁, haff z₀₀ hz₀₀]
    simp only [z₀₀, z₁₀, z₀₁, z₁₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hg₁₁, hg₁₀, hg₀₁, hg₀₀] at hdiff_aff
  have hI0 : Complex.I = 0 := by linear_combination hdiff_aff
  exact Complex.I_ne_zero hI0

end HomogeneousRemark

end Papers.arxiv_2012_10984
