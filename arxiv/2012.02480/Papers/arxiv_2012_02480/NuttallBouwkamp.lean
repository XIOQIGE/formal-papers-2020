module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Mező, "An integral representation
   for the Lambert W function", arXiv:2012.02480 (v2), https://arxiv.org/abs/2012.02480v2. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Nuttall--Bouwkamp Integral

This module formalizes Equation (1) of István Mező, *An integral representation for the Lambert
$W$ function*, `arXiv:2012.02480v2`, namely the Nuttall--Bouwkamp integral identity
$$\int_0^\pi \left[\frac{\sin t}{t} \exp(t \cot t)\right]^\nu \, dt
  = \frac{\pi \nu^\nu}{\Gamma(1 + \nu)} \quad \text{for } \nu \ge 0.$$

We introduce the real kernel `nuttallBouwkampKernel` given by
$K(t) = \frac{\sin t}{t} \exp(t \cot t)$ and establish its positivity, logarithmic decomposition,
strict antitonicity, endpoint limits $K(0^+) = e$ and $K(\pi^-) = 0$, sharp enclosure
$0 < K(t) < e$ on $(0, \pi)$, and interval integrability of $K(t)^\nu$ on $[0, \pi]$ for all
$\nu \ge 0$.

For $0 < \nu < 1$, we evaluate the integral by deforming the contour
$\gamma(t) = t \cot t + i t$ in the upper half-plane $\{w \in \mathbb{C} : \mathrm{Im}\, w > 0\}$
onto a horizontal ray just above the real axis, passing to the boundary via dominated convergence,
and combining the resulting Laplace--Gamma integral on $(0, \infty)$ with Euler's reflection
formula $\Gamma(\nu)\Gamma(1 - \nu) = \pi / \sin(\pi \nu)$. We then extend the identity from
$(0, 1)$ to all $\nu > 0$ by holomorphic continuation on the open right half-plane
$\{s \in \mathbb{C} : \mathrm{Re}\, s > 0\}$ via parametric differentiation under the integral sign
and the identity principle for analytic functions, and combine with the direct evaluation at
$\nu = 0$.

## Main declarations

* `Papers.arxiv_2012_02480.nuttallBouwkampKernel`,
  `Papers.arxiv_2012_02480.nuttallBouwkampKernel_def`: the kernel
  $K(t) = \frac{\sin t}{t} \exp(t \cot t)$.
* `Papers.arxiv_2012_02480.nuttallBouwkampKernel_pos`,
  `Papers.arxiv_2012_02480.log_nuttallBouwkampKernel`,
  `Papers.arxiv_2012_02480.strictAntiOn_nuttallBouwkampKernel`,
  `Papers.arxiv_2012_02480.tendsto_nuttallBouwkampKernel_nhdsGT_zero`,
  `Papers.arxiv_2012_02480.tendsto_nuttallBouwkampKernel_nhdsLT_pi`,
  `Papers.arxiv_2012_02480.nuttallBouwkampKernel_lt_exp_one`: positivity, logarithm, strict
  antitonicity, endpoint limits, and sharp upper bound $K(t) < e$ on $(0, \pi)$.
* `Papers.arxiv_2012_02480.continuousOn_nuttallBouwkampKernel`,
  `Papers.arxiv_2012_02480.intervalIntegrable_nuttallBouwkampKernel_rpow`,
  `Papers.arxiv_2012_02480.intervalIntegrable_nuttallBouwkampKernel_pow`: continuity on
  $(0, \pi)$ and interval integrability of real and natural powers on $[0, \pi]$.
* `Papers.arxiv_2012_02480.nuttall_bouwkamp_integral_kernel`,
  `Papers.arxiv_2012_02480.nuttall_bouwkamp_integral`: the Nuttall--Bouwkamp integral evaluation
  for all real $\nu \ge 0$.
* `Papers.arxiv_2012_02480.nuttall_bouwkamp_integral_nat`,
  `Papers.arxiv_2012_02480.nuttall_bouwkamp_integral_zero`,
  `Papers.arxiv_2012_02480.nuttall_bouwkamp_integral_one`,
  `Papers.arxiv_2012_02480.nuttall_bouwkamp_integral_two`,
  `Papers.arxiv_2012_02480.nuttall_bouwkamp_integral_one_half`: natural-number factorial
  specialization and concrete evaluations at $\nu \in \{0, 1, 2, 1/2\}$.

## Source correspondence

* `main.tex` (`arXiv:2012.02480v2`):
  - : `nuttallBouwkampKernel`, `nuttall_bouwkamp_integral_kernel`,
    `nuttall_bouwkamp_integral`, `nuttall_bouwkamp_integral_nat`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2012_02480

/-! ### 1. Kernel definition and basic algebraic properties -/

/-- The Nuttall--Bouwkamp kernel $K(t) = \frac{\sin t}{t} \exp(t \cot t)$. -/
def nuttallBouwkampKernel (t : ℝ) : ℝ :=
  (Real.sin t / t) * Real.exp (t * Real.cot t)

/-- Definitional unfolding of `nuttallBouwkampKernel`. -/
theorem nuttallBouwkampKernel_def (t : ℝ) :
    nuttallBouwkampKernel t = (Real.sin t / t) * Real.exp (t * Real.cot t) := by
  rfl

/-- At $t = 0$, totalized division gives `nuttallBouwkampKernel 0 = 0`. -/
@[simp, grind =]
theorem nuttallBouwkampKernel_zero : nuttallBouwkampKernel 0 = 0 := by
  simp [nuttallBouwkampKernel]

/-- At $t = \pi$, `nuttallBouwkampKernel Real.pi = 0` since $\sin \pi = 0$. -/
@[simp, grind =]
theorem nuttallBouwkampKernel_pi : nuttallBouwkampKernel Real.pi = 0 := by
  simp [nuttallBouwkampKernel]

/-- The Nuttall--Bouwkamp kernel is an even function on $\mathbb{R}$. -/
@[simp, grind =]
theorem nuttallBouwkampKernel_neg (t : ℝ) :
    nuttallBouwkampKernel (-t) = nuttallBouwkampKernel t := by
  simp only [nuttallBouwkampKernel, Real.cot_eq_cos_div_sin, Real.sin_neg, Real.cos_neg]
  have h1 : -Real.sin t / -t = Real.sin t / t := neg_div_neg_eq (Real.sin t) t
  have h2 : -t * (Real.cos t / -Real.sin t) = t * (Real.cos t / Real.sin t) := by ring
  rw [h1, h2]

/-- At $t = \pi / 2$, `nuttallBouwkampKernel (Real.pi / 2) = 2 / Real.pi`. -/
@[simp, grind =]
theorem nuttallBouwkampKernel_pi_div_two :
    nuttallBouwkampKernel (Real.pi / 2) = 2 / Real.pi := by
  rw [nuttallBouwkampKernel, Real.cot_eq_cos_div_sin, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp [div_div_eq_mul_div]

/-! ### 2. Positivity, monotonicity, endpoint limits, and integrability on `[0, π]` -/

private lemma hasDerivAt_cot_of_sin_ne_zero {t : ℝ} (hs : Real.sin t ≠ 0) :
    HasDerivAt Real.cot (-(1 / Real.sin t ^ 2)) t := by
  have hfn : Real.cot = fun x ↦ Real.cos x / Real.sin x := funext Real.cot_eq_cos_div_sin
  rw [hfn]
  convert (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hs using 1
  have hsq : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  field_simp [hs]
  linarith

private lemma hasDerivAt_mul_cot {t : ℝ} (hs : Real.sin t ≠ 0) :
    HasDerivAt (fun x ↦ x * Real.cot x) (Real.cot t - t / Real.sin t ^ 2) t := by
  have hd : HasDerivAt (fun x ↦ x * Real.cot x)
      (1 * Real.cot t + t * -(1 / Real.sin t ^ 2)) t :=
    (hasDerivAt_id t).mul (hasDerivAt_cot_of_sin_ne_zero hs)
  rwa [show 1 * Real.cot t + t * -(1 / Real.sin t ^ 2) = Real.cot t - t / Real.sin t ^ 2 by ring]
    at hd

private lemma mul_cot_deriv_neg {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    Real.cot t - t / Real.sin t ^ 2 < 0 := by
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin2 : Real.sin (2 * t) < 2 * t := Real.sin_lt (by linarith [ht.1])
  have hnum : Real.sin t * Real.cos t - t < 0 := by
    have h1 : 2 * Real.sin t * Real.cos t = Real.sin (2 * t) := (Real.sin_two_mul t).symm
    linarith
  have hrewrite : Real.cot t - t / Real.sin t ^ 2 =
      (Real.sin t * Real.cos t - t) / Real.sin t ^ 2 := by
    rw [Real.cot_eq_cos_div_sin]; field_simp [hsin.ne']
  rw [hrewrite]
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hsin)

/-- The Nuttall--Bouwkamp kernel is strictly positive on $(0, \pi)$. -/
theorem nuttallBouwkampKernel_pos {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    0 < nuttallBouwkampKernel t :=
  mul_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2) ht.1) (Real.exp_pos _)

/-- Logarithmic decomposition of `nuttallBouwkampKernel` on $(0, \pi)$. -/
theorem log_nuttallBouwkampKernel {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    Real.log (nuttallBouwkampKernel t) = Real.log (Real.sin t / t) + t * Real.cot t := by
  have hdiv : 0 < Real.sin t / t := div_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2) ht.1
  rw [nuttallBouwkampKernel, Real.log_mul hdiv.ne' (Real.exp_pos _).ne', Real.log_exp]

private lemma hasDerivAt_log_kernel_aux {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun x ↦ Real.log (Real.sin x) - Real.log x + x * Real.cot x)
      (2 * Real.cot t - t⁻¹ - t / Real.sin t ^ 2) t := by
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hd1 : HasDerivAt (fun x ↦ Real.log (Real.sin x)) (Real.cot t) t := by
    have hc : HasDerivAt (Real.log ∘ Real.sin) ((Real.sin t)⁻¹ * Real.cos t) t :=
      (Real.hasDerivAt_log hsin.ne').comp t (Real.hasDerivAt_sin t)
    rwa [show (Real.sin t)⁻¹ * Real.cos t = Real.cot t by
      rw [Real.cot_eq_cos_div_sin, inv_mul_eq_div]] at hc
  have hsum : HasDerivAt (fun x ↦ Real.log (Real.sin x) - Real.log x + x * Real.cot x)
      (Real.cot t - t⁻¹ + (Real.cot t - t / Real.sin t ^ 2)) t :=
    (hd1.sub (Real.hasDerivAt_log ht.1.ne')).add (hasDerivAt_mul_cot hsin.ne')
  rwa [show Real.cot t - t⁻¹ + (Real.cot t - t / Real.sin t ^ 2) =
      2 * Real.cot t - t⁻¹ - t / Real.sin t ^ 2 by ring] at hsum

private lemma log_kernel_deriv_neg {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    2 * Real.cot t - t⁻¹ - t / Real.sin t ^ 2 < 0 := by
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hrewrite :
      2 * Real.cot t - t⁻¹ - t / Real.sin t ^ 2 =
        -((Real.sin t - t * Real.cos t) ^ 2 + t ^ 2 * Real.sin t ^ 2) /
          (t * Real.sin t ^ 2) := by
    rw [Real.cot_eq_cos_div_sin]
    have hsq : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    field_simp [ht.1.ne', hsin.ne']
    nlinarith [hsq]
  rw [hrewrite]
  have hnum : 0 < (Real.sin t - t * Real.cos t) ^ 2 + t ^ 2 * Real.sin t ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos ht.1) (sq_pos_of_pos hsin))
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (mul_pos ht.1 (sq_pos_of_pos hsin))

/-- The Nuttall--Bouwkamp kernel is continuous on $(0, \pi)$. -/
theorem continuousOn_nuttallBouwkampKernel :
    ContinuousOn nuttallBouwkampKernel (Ioo 0 Real.pi) := by
  intro t ht
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have hcot : ContinuousAt Real.cot t := (hasDerivAt_cot_of_sin_ne_zero hsin).continuousAt
  have h1 : ContinuousAt (fun x ↦ Real.sin x / x) t :=
    Real.continuous_sin.continuousAt.div continuousAt_id ht.1.ne'
  have h2 : ContinuousAt (fun x ↦ Real.exp (x * Real.cot x)) t :=
    Real.continuous_exp.continuousAt.comp (continuousAt_id.mul hcot)
  exact (h1.mul h2).continuousWithinAt

/-- The Nuttall--Bouwkamp kernel is strictly decreasing on $(0, \pi)$. -/
theorem strictAntiOn_nuttallBouwkampKernel :
    StrictAntiOn nuttallBouwkampKernel (Ioo 0 Real.pi) := by
  let L : ℝ → ℝ := fun x ↦ Real.log (Real.sin x) - Real.log x + x * Real.cot x
  have hL_cont : ContinuousOn L (Ioo 0 Real.pi) :=
    fun t ht ↦ (hasDerivAt_log_kernel_aux ht).continuousAt.continuousWithinAt
  have hL_anti : StrictAntiOn L (Ioo 0 Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) hL_cont ?_
    intro t ht
    rw [interior_Ioo] at ht
    rw [(hasDerivAt_log_kernel_aux ht).deriv]
    exact log_kernel_deriv_neg ht
  intro x hx y hy hxy
  have hLx : nuttallBouwkampKernel x = Real.exp (L x) := by
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    rw [← Real.exp_log (nuttallBouwkampKernel_pos hx), log_nuttallBouwkampKernel hx,
      Real.log_div hsin.ne' hx.1.ne']
  have hLy : nuttallBouwkampKernel y = Real.exp (L y) := by
    have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    rw [← Real.exp_log (nuttallBouwkampKernel_pos hy), log_nuttallBouwkampKernel hy,
      Real.log_div hsin.ne' hy.1.ne']
  rw [hLx, hLy]
  exact Real.exp_lt_exp.mpr (hL_anti hx hy hxy)

private lemma tendsto_mul_cot_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ t * Real.cot t) (𝓝[>] 0) (𝓝 1) := by
  have hsin_div : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.cos_zero] using
      (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun t : ℝ ↦ Real.cos t / (Real.sin t / t)) (𝓝[>] 0) (𝓝 (1 / 1)) :=
    hcos.div hsin_div one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  rw [Real.cot_eq_cos_div_sin]
  field_simp [ht.1.ne', hsin]

private lemma tendsto_neg_mul_cot_nhdsLT_pi :
    Tendsto (fun t : ℝ ↦ -(t * Real.cot t)) (𝓝[<] Real.pi) atTop := by
  have hsin_pos : ∀ᶠ t in 𝓝[<] Real.pi, 0 < Real.sin t := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with t ht
    exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin_zero : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝 0) := by
    simpa [Real.sin_pi] using
      (Real.continuous_sin.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds
  have hinv_sin : Tendsto (fun t : ℝ ↦ (Real.sin t)⁻¹) (𝓝[<] Real.pi) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsin_zero, hsin_pos⟩)
  have hnum : Tendsto (fun t : ℝ ↦ -t * Real.cos t) (𝓝[<] Real.pi) (𝓝 Real.pi) := by
    have h1 : Tendsto (fun t : ℝ ↦ -t * Real.cos t) (𝓝 Real.pi)
        (𝓝 (-Real.pi * Real.cos Real.pi)) :=
      (continuous_neg.mul Real.continuous_cos).continuousAt.tendsto
    rw [Real.cos_pi, mul_neg_one, neg_neg] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine (hnum.pos_mul_atTop Real.pi_pos hinv_sin).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [Real.cot_eq_cos_div_sin]; ring

/-- As $t \to 0^+$, the Nuttall--Bouwkamp kernel converges to $e$. -/
theorem tendsto_nuttallBouwkampKernel_nhdsGT_zero :
    Tendsto nuttallBouwkampKernel (𝓝[>] 0) (𝓝 (Real.exp 1)) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (t * Real.cot t)) (𝓝[>] 0) (𝓝 (Real.exp 1)) :=
    (Real.continuous_exp.tendsto 1).comp tendsto_mul_cot_nhdsGT_zero
  change Tendsto (fun t : ℝ ↦ (Real.sin t / t) * Real.exp (t * Real.cot t))
    (𝓝[>] 0) (𝓝 (Real.exp 1))
  simpa only [one_mul] using h1.mul h2

/-- As $t \to \pi^-$, the Nuttall--Bouwkamp kernel converges to $0$. -/
theorem tendsto_nuttallBouwkampKernel_nhdsLT_pi :
    Tendsto nuttallBouwkampKernel (𝓝[<] Real.pi) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[<] Real.pi) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ Real.sin t / t) Real.pi :=
      Real.continuous_sin.continuousAt.div continuousAt_id Real.pi_pos.ne'
    simpa [Real.sin_pi] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (t * Real.cot t)) (𝓝[<] Real.pi) (𝓝 0) := by
    have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_neg_mul_cot_nhdsLT_pi
    simpa only [Function.comp_def, neg_neg] using hexp
  change Tendsto (fun t : ℝ ↦ (Real.sin t / t) * Real.exp (t * Real.cot t))
    (𝓝[<] Real.pi) (𝓝 0)
  simpa only [mul_zero] using h1.mul h2

/-- Sharp upper bound on $(0, \pi)$: `nuttallBouwkampKernel t < Real.exp 1`. -/
theorem nuttallBouwkampKernel_lt_exp_one {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    nuttallBouwkampKernel t < Real.exp 1 := by
  have ht0 : 0 < t := ht.1
  have htpi : t < Real.pi := ht.2
  have ht2_mem : t / 2 ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hlt : nuttallBouwkampKernel t < nuttallBouwkampKernel (t / 2) :=
    strictAntiOn_nuttallBouwkampKernel ht2_mem ht (by linarith)
  have hle : nuttallBouwkampKernel (t / 2) ≤ Real.exp 1 := by
    refine ge_of_tendsto tendsto_nuttallBouwkampKernel_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos ht0)] with s ⟨hs0, hst2⟩
    exact (strictAntiOn_nuttallBouwkampKernel ⟨hs0, by linarith⟩ ht2_mem hst2).le
  exact hlt.trans_le hle

private def nuttallBouwkampKernelExt (t : ℝ) : ℝ :=
  if t ≤ 0 then Real.exp 1 else if Real.pi ≤ t then 0 else nuttallBouwkampKernel t

private lemma nuttallBouwkampKernelExt_eq_on_Ioo {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    nuttallBouwkampKernelExt t = nuttallBouwkampKernel t := by
  simp [nuttallBouwkampKernelExt, not_le.mpr ht.1, not_le.mpr ht.2]

private lemma continuous_nuttallBouwkampKernelExt : Continuous nuttallBouwkampKernelExt := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ContinuousAt.congr (f := fun _ ↦ Real.exp 1) continuousAt_const ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [nuttallBouwkampKernelExt, hy.le]
  · rw [ContinuousAt, ← nhdsLE_sup_nhdsGT 0, tendsto_sup]
    rw [show nuttallBouwkampKernelExt 0 = Real.exp 1 by simp [nuttallBouwkampKernelExt]]
    refine ⟨(tendsto_const_nhds (x := Real.exp 1)).congr' ?_,
      tendsto_nuttallBouwkampKernel_nhdsGT_zero.congr' ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y ≤ 0)
      simp [nuttallBouwkampKernelExt, hy]
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with y hy
      exact (nuttallBouwkampKernelExt_eq_on_Ioo hy).symm
  · rcases lt_trichotomy x Real.pi with hxpi | rfl | hxpi
    · refine ((continuousOn_nuttallBouwkampKernel x ⟨hx, hxpi⟩).continuousAt
        (Ioo_mem_nhds hx hxpi)).congr ?_
      filter_upwards [Ioo_mem_nhds hx hxpi] with y hy
      exact (nuttallBouwkampKernelExt_eq_on_Ioo hy).symm
    · rw [ContinuousAt, ← nhdsLT_sup_nhdsGE Real.pi, tendsto_sup]
      rw [show nuttallBouwkampKernelExt Real.pi = 0 by
        simp [nuttallBouwkampKernelExt, not_le.mpr Real.pi_pos]]
      refine ⟨tendsto_nuttallBouwkampKernel_nhdsLT_pi.congr' ?_,
        (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_⟩
      · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with y hy
        exact (nuttallBouwkampKernelExt_eq_on_Ioo hy).symm
      · filter_upwards [self_mem_nhdsWithin] with y (hy : Real.pi ≤ y)
        simp [nuttallBouwkampKernelExt, not_le.mpr (Real.pi_pos.trans_le hy), hy]
    · refine ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_
      filter_upwards [Ioi_mem_nhds hxpi] with y hy
      simp [nuttallBouwkampKernelExt, not_le.mpr (Real.pi_pos.trans hy), hy.le]

/-- For every $\nu \ge 0$, $t \mapsto K(t)^\nu$ is interval integrable on $[0, \pi]$. -/
theorem intervalIntegrable_nuttallBouwkampKernel_rpow {ν : ℝ} (hν : 0 ≤ ν) :
    IntervalIntegrable (fun t ↦ nuttallBouwkampKernel t ^ ν) volume 0 Real.pi := by
  have hcont : Continuous (fun t ↦ nuttallBouwkampKernelExt t ^ ν) :=
    (Real.continuous_rpow_const hν).comp continuous_nuttallBouwkampKernelExt
  have hint_ext : IntervalIntegrable (fun t ↦ nuttallBouwkampKernelExt t ^ ν) volume 0 Real.pi :=
    hcont.intervalIntegrable 0 Real.pi
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le] at hint_ext ⊢
  refine hint_ext.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [nuttallBouwkampKernelExt_eq_on_Ioo ht]

/-- Natural-number powers $t \mapsto K(t)^n$ are interval integrable on $[0, \pi]$. -/
theorem intervalIntegrable_nuttallBouwkampKernel_pow (n : ℕ) :
    IntervalIntegrable (fun t ↦ nuttallBouwkampKernel t ^ n) volume 0 Real.pi := by
  simpa only [Real.rpow_natCast] using
    intervalIntegrable_nuttallBouwkampKernel_rpow (Nat.cast_nonneg (α := ℝ) n)

/-! ### 3. Evaluation for `0 < ν < 1` via upper-half-plane contour homotopy -/

private def nbCurve (t : ℝ) : ℂ :=
  ((t * Real.cot t : ℝ) : ℂ) + (t : ℂ) * Complex.I

private def nbIntegrand (ν : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((ν : ℂ) * w - (ν : ℂ) * Complex.log w)

private def nbHomotopy (η s t : ℝ) : ℂ :=
  ((t * Real.cot t : ℝ) : ℂ) + (((1 - s) * t + s * η : ℝ) : ℂ) * Complex.I

private def nbHomotopyDt (s t : ℝ) : ℂ :=
  ((Real.cot t - t / Real.sin t ^ 2 : ℝ) : ℂ) + ((1 - s : ℝ) : ℂ) * Complex.I

private def nbHomotopyDs (η t : ℝ) : ℂ :=
  ((η - t : ℝ) : ℂ) * Complex.I

private lemma hasDerivAt_nbIntegrand (ν : ℝ) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (nbIntegrand ν) (((ν : ℂ) - (ν : ℂ) / w) * nbIntegrand ν w) w := by
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hw.ne')
  have h1 : HasDerivAt (fun z : ℂ ↦ (ν : ℂ) * z) (ν : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (ν : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ (ν : ℂ) * Complex.log z) ((ν : ℂ) * w⁻¹) w :=
    (Complex.hasDerivAt_log hslit).const_mul (ν : ℂ)
  have hexp : HasDerivAt (Complex.exp ∘ fun z : ℂ ↦ (ν : ℂ) * z - (ν : ℂ) * Complex.log z)
      (Complex.exp ((ν : ℂ) * w - (ν : ℂ) * Complex.log w) * ((ν : ℂ) - (ν : ℂ) * w⁻¹)) w :=
    (Complex.hasDerivAt_exp ((ν : ℂ) * w - (ν : ℂ) * Complex.log w)).comp w (h1.sub h2)
  rwa [show Complex.exp ((ν : ℂ) * w - (ν : ℂ) * Complex.log w) * ((ν : ℂ) - (ν : ℂ) * w⁻¹) =
      ((ν : ℂ) - (ν : ℂ) / w) * nbIntegrand ν w by
    unfold nbIntegrand; rw [div_eq_mul_inv, mul_comm]] at hexp

private lemma continuousOn_nbIntegrand_im_pos (ν : ℝ) :
    ContinuousOn (nbIntegrand ν) {w : ℂ | 0 < w.im} :=
  fun _ hw ↦ (hasDerivAt_nbIntegrand ν hw).continuousAt.continuousWithinAt

private lemma norm_nbIntegrand_eq (ν x y : ℝ) (hxy : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0) :
    ‖nbIntegrand ν ((x : ℂ) + (y : ℂ) * Complex.I)‖ =
      ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ (-ν) * Real.exp (ν * x) := by
  have hw_pos : 0 < ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := norm_pos_iff.mpr hxy
  rw [nbIntegrand, Complex.norm_exp]
  have hre :
      ((ν : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) -
          (ν : ℂ) * Complex.log ((x : ℂ) + (y : ℂ) * Complex.I)).re =
        -ν * Real.log ‖(x : ℂ) + (y : ℂ) * Complex.I‖ + ν * x := by
    simp [Complex.log_re]; ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos hw_pos]; ring_nf

private lemma norm_nbIntegrand_le_abs_rpow (ν : ℝ) (hν : 0 ≤ ν) {x y : ℝ} (hx : x ≠ 0) :
    ‖nbIntegrand ν ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ |x| ^ (-ν) * Real.exp (ν * x) := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hle_norm : |x| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
  have hw_ne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := norm_pos_iff.mp (hx_pos.trans_le hle_norm)
  rw [norm_nbIntegrand_eq ν x y hw_ne]
  have hrpow : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ (-ν) ≤ |x| ^ (-ν) := by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg hx_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos ν) (Real.rpow_le_rpow hx_pos.le hle_norm hν)
  exact mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le

private lemma nbCurve_eq_polar {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    nbCurve t =
      ((t / Real.sin t : ℝ) : ℂ) * (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I) := by
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have hcot : t * Real.cot t = (t / Real.sin t) * Real.cos t := by
    rw [Real.cot_eq_cos_div_sin]; ring
  have htsin : (t / Real.sin t) * Real.sin t = t := div_mul_cancel₀ t hsin
  unfold nbCurve
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  conv_lhs =>
    rw [hcot]
    rhs
    rw [htsin.symm]
  simp only [Complex.ofReal_mul]; ring

private lemma log_nbCurve {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    Complex.log (nbCurve t) =
      ((-Real.log (Real.sin t / t) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hr : 0 < t / Real.sin t := div_pos ht.1 hsin
  have hθ : t ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
  have hpolar := nbCurve_eq_polar ht
  have hnorm : ‖nbCurve t‖ = t / Real.sin t := by
    rw [hpolar, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_cos_add_sin_mul_I t, mul_one]
  have harg : (nbCurve t).arg = t := by
    rw [hpolar]; exact Complex.arg_mul_cos_add_sin_mul_I hr hθ
  rw [Complex.log, hnorm, harg, ← Real.log_inv, inv_div]

private lemma nbIntegrand_nbCurve {ν t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    nbIntegrand ν (nbCurve t) = ((nuttallBouwkampKernel t ^ ν : ℝ) : ℂ) := by
  have hexp_arg :
      (ν : ℂ) * nbCurve t - (ν : ℂ) * Complex.log (nbCurve t) =
        ((ν * Real.log (nuttallBouwkampKernel t) : ℝ) : ℂ) := by
    rw [log_nbCurve ht, log_nuttallBouwkampKernel ht]
    unfold nbCurve
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg]; ring
  rw [nbIntegrand, hexp_arg, ← Complex.ofReal_exp,
    Real.rpow_def_of_pos (nuttallBouwkampKernel_pos ht), mul_comm]

private lemma nbIntegrand_nbCurve_mul_deriv_im {ν t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    (nbIntegrand ν (nbCurve t) * nbHomotopyDt 0 t).im = nuttallBouwkampKernel t ^ ν := by
  rw [nbIntegrand_nbCurve ht]
  unfold nbHomotopyDt
  set r : ℝ := Real.cot t - t / Real.sin t ^ 2
  have hdt : (((r : ℂ) + ((1 - (0 : ℝ) : ℝ) : ℂ) * Complex.I)).im = 1 := by
    simp [Complex.add_im, Complex.ofReal_im]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hdt]; ring

private lemma nbHomotopy_im (η s t : ℝ) : (nbHomotopy η s t).im = (1 - s) * t + s * η := by
  unfold nbHomotopy
  set x : ℝ := t * Real.cot t
  set y : ℝ := (1 - s) * t + s * η
  simp

private lemma nbHomotopy_im_pos {a b η s t : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc a b) :
    0 < (nbHomotopy η s t).im := by
  have ht_pos : 0 < t := ha.trans_le ht.1
  rw [nbHomotopy_im]
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simp [ht_pos]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) ht_pos.le) (mul_pos hs0 hη)

private lemma hasDerivAt_nbHomotopy_s (η s t : ℝ) :
    HasDerivAt (fun u ↦ nbHomotopy η u t) (nbHomotopyDs η t) s := by
  unfold nbHomotopy nbHomotopyDs
  have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) * t + u * η) (η - t) s := by
    have ha : HasDerivAt (fun u : ℝ ↦ (1 - u) * t) ((0 - 1) * t) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const t
    have hb : HasDerivAt (fun u : ℝ ↦ u * η) (1 * η) s := (hasDerivAt_id s).mul_const η
    have hab : HasDerivAt (fun u : ℝ ↦ (1 - u) * t + u * η) ((0 - 1) * t + 1 * η) s := ha.add hb
    rwa [show (0 - 1) * t + 1 * η = η - t by ring] at hab
  simpa using ((h1.ofReal_comp).mul_const Complex.I).const_add ((t * Real.cot t : ℝ) : ℂ)

private lemma hasDerivAt_nbHomotopy_t (η s : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun v ↦ nbHomotopy η s v) (nbHomotopyDt s t) t := by
  unfold nbHomotopy nbHomotopyDt
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  have h1 : HasDerivAt (fun v : ℝ ↦ ((v * Real.cot v : ℝ) : ℂ))
      ((Real.cot t - t / Real.sin t ^ 2 : ℝ) : ℂ) t :=
    (hasDerivAt_mul_cot hsin).ofReal_comp
  have h2_real : HasDerivAt (fun v : ℝ ↦ (1 - s) * v + s * η) (1 - s) t := by
    have ha : HasDerivAt (fun v : ℝ ↦ (1 - s) * v + s * η) ((1 - s) * 1) t :=
      ((hasDerivAt_id t).const_mul (1 - s)).add_const (s * η)
    rwa [mul_one] at ha
  exact h1.add ((h2_real.ofReal_comp).mul_const Complex.I)

private def nbHomotopyMixedDeriv (ν η s t : ℝ) : ℂ :=
  nbHomotopyDs η t *
      (((ν : ℂ) - (ν : ℂ) / nbHomotopy η s t) * nbIntegrand ν (nbHomotopy η s t)) *
      nbHomotopyDt s t -
    nbIntegrand ν (nbHomotopy η s t) * Complex.I

private lemma mixed_deriv_homotopy (ν η s : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi)
    (him : 0 < (nbHomotopy η s t).im) :
    HasDerivAt (fun u ↦ nbIntegrand ν (nbHomotopy η u t) * nbHomotopyDt u t)
        (nbHomotopyMixedDeriv ν η s t) s ∧
      HasDerivAt (fun v ↦ nbIntegrand ν (nbHomotopy η s v) * nbHomotopyDs η v)
        (nbHomotopyMixedDeriv ν η s t) t := by
  unfold nbHomotopyMixedDeriv
  have hdf := hasDerivAt_nbIntegrand ν him
  have hds_f : HasDerivAt (fun u ↦ nbIntegrand ν (nbHomotopy η u t))
      (nbHomotopyDs η t *
        (((ν : ℂ) - (ν : ℂ) / nbHomotopy η s t) * nbIntegrand ν (nbHomotopy η s t))) s := by
    have hc := HasDerivAt.scomp s hdf (hasDerivAt_nbHomotopy_s η s t)
    rwa [smul_eq_mul] at hc
  have hdt_f : HasDerivAt (fun v ↦ nbIntegrand ν (nbHomotopy η s v))
      (nbHomotopyDt s t *
        (((ν : ℂ) - (ν : ℂ) / nbHomotopy η s t) * nbIntegrand ν (nbHomotopy η s t))) t := by
    have hc := HasDerivAt.scomp t hdf (hasDerivAt_nbHomotopy_t η s ht)
    rwa [smul_eq_mul] at hc
  have hds_Dt : HasDerivAt (fun u ↦ nbHomotopyDt u t) (-Complex.I) s := by
    unfold nbHomotopyDt
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
      have h0 : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) s :=
        (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      rwa [show (0 : ℝ) - 1 = -1 by ring] at h0
    simpa using ((hlin.ofReal_comp).mul_const Complex.I).const_add
      ((Real.cot t - t / Real.sin t ^ 2 : ℝ) : ℂ)
  have hdt_Ds : HasDerivAt (fun v ↦ nbHomotopyDs η v) (-Complex.I) t := by
    unfold nbHomotopyDs
    have hlin : HasDerivAt (fun v : ℝ ↦ η - v) (-1) t := by
      have h0 : HasDerivAt (fun v : ℝ ↦ η - v) (0 - 1) t :=
        (hasDerivAt_const t η).sub (hasDerivAt_id t)
      rwa [show (0 : ℝ) - 1 = -1 by ring] at h0
    simpa using (hlin.ofReal_comp).mul_const Complex.I
  refine ⟨?_, ?_⟩
  · convert hds_f.mul hds_Dt using 1; ring
  · convert hdt_f.mul hdt_Ds using 1; ring

private lemma nbHomotopy_im_pos_on_Ioo_ext {a b η : ℝ}
    (ha : 0 < a) (hab : a < b) (hη : 0 < η) :
    ∃ δ > 0, ∀ s ∈ Ioo (-δ) (1 + δ), ∀ t ∈ Icc a b, 0 < (nbHomotopy η s t).im := by
  have hb_pos : 0 < b := ha.trans hab
  refine ⟨min (a / (2 * (a + η))) (η / (2 * (b + η))), lt_min (by positivity) (by positivity), ?_⟩
  intro s hs t ht
  rw [nbHomotopy_im]
  rcases lt_or_ge s 0 with hs0 | hs0
  · have hδ1 : min (a / (2 * (a + η))) (η / (2 * (b + η))) ≤ a / (2 * (a + η)) := min_le_left _ _
    have hs_gt : -(a / (2 * (a + η))) < s := by linarith [hs.1]
    have h1st : a < (1 - s) * t := by nlinarith [ht.1]
    have hsη : -(a / 2) < s * η := by
      have hden : 0 < 2 * (a + η) := by positivity
      have h1 : -a < s * (2 * (a + η)) := by
        have := (neg_div (2 * (a + η)) a) ▸ hs_gt
        rwa [div_lt_iff₀ hden] at this
      nlinarith [ha, hη]
    linarith
  · rcases le_or_gt s 1 with hs1 | hs1
    · have h := nbHomotopy_im_pos ha hη ⟨hs0, hs1⟩ ht
      rwa [nbHomotopy_im] at h
    · have hδ2 : min (a / (2 * (a + η))) (η / (2 * (b + η))) ≤ η / (2 * (b + η)) :=
        min_le_right _ _
      have hs_lt : s - 1 < η / (2 * (b + η)) := by linarith [hs.2]
      have hsη : η < s * η := by nlinarith [hη]
      have h1st : -(η / 2) < (1 - s) * t := by
        have hden : 0 < 2 * (b + η) := by positivity
        have h1 : (s - 1) * (2 * (b + η)) < η := (lt_div_iff₀ hden).mp hs_lt
        have h2 : (s - 1) * b < η / 2 := by nlinarith [hb_pos, hη]
        have h3 : (s - 1) * t ≤ (s - 1) * b := mul_le_mul_of_nonneg_left ht.2 (by linarith)
        linarith
      linarith

private lemma continuousOn_nbHomotopy_uncurry {a b η δ : ℝ}
    (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn (fun p : ℝ × ℝ ↦ nbHomotopy η p.1 p.2) (Ioo (-δ) (1 + δ) ×ˢ Icc a b) := by
  intro p hp
  have ht_mem : p.2 ∈ Ioo 0 Real.pi := ⟨ha.trans_le hp.2.1, hp.2.2.trans_lt hb⟩
  have hsin : Real.sin p.2 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_mem.1 ht_mem.2).ne'
  have hcot : ContinuousAt (fun x ↦ x * Real.cot x) p.2 := (hasDerivAt_mul_cot hsin).continuousAt
  have hre_c : ContinuousAt (fun q : ℝ × ℝ ↦ ((q.2 * Real.cot q.2 : ℝ) : ℂ)) p :=
    (Complex.continuous_ofReal.continuousAt.comp hcot).comp continuousAt_snd
  have him_c : ContinuousAt
      (fun q : ℝ × ℝ ↦ (((1 - q.1) * q.2 + q.1 * η : ℝ) : ℂ) * Complex.I) p := by fun_prop
  exact (hre_c.add him_c).continuousWithinAt

private lemma continuousOn_nbHomotopyDt_uncurry {a b δ : ℝ}
    (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn (fun p : ℝ × ℝ ↦ nbHomotopyDt p.1 p.2) (Ioo (-δ) (1 + δ) ×ˢ Icc a b) := by
  intro p hp
  have ht_mem : p.2 ∈ Ioo 0 Real.pi := ⟨ha.trans_le hp.2.1, hp.2.2.trans_lt hb⟩
  have hsin : Real.sin p.2 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_mem.1 ht_mem.2).ne'
  have hcot : ContinuousAt Real.cot p.2 := (hasDerivAt_cot_of_sin_ne_zero hsin).continuousAt
  have hdiv : ContinuousAt (fun x : ℝ ↦ x / Real.sin x ^ 2) p.2 :=
    continuousAt_id.div (Real.continuous_sin.continuousAt.pow 2) (pow_ne_zero 2 hsin)
  have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ ((Real.cot q.2 - q.2 / Real.sin q.2 ^ 2 : ℝ) : ℂ)) p :=
    (Complex.continuous_ofReal.continuousAt.comp (hcot.sub hdiv)).comp continuousAt_snd
  have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ ((1 - q.1 : ℝ) : ℂ) * Complex.I) p := by fun_prop
  exact (h1.add h2).continuousWithinAt

private lemma homotopy_integral_identity {ν a b η : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi) (hη : 0 < η) :
    (∫ t in a..b, nbIntegrand ν (nbHomotopy η 1 t) * nbHomotopyDt 1 t) -
        (∫ t in a..b, nbIntegrand ν (nbHomotopy η 0 t) * nbHomotopyDt 0 t) =
      ∫ s in (0 : ℝ)..1,
        (nbIntegrand ν (nbHomotopy η s b) * nbHomotopyDs η b -
          nbIntegrand ν (nbHomotopy η s a) * nbHomotopyDs η a) := by
  obtain ⟨δ, hδ_pos, hV_im⟩ := nbHomotopy_im_pos_on_Ioo_ext ha hab hη
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hΦ_cont := continuousOn_nbHomotopy_uncurry (η := η) (δ := δ) ha hb
  have hDt_cont := continuousOn_nbHomotopyDt_uncurry (δ := δ) ha hb
  have hDs_cont : ContinuousOn (fun p : ℝ × ℝ ↦ nbHomotopyDs η p.2)
      (Ioo (-δ) (1 + δ) ×ˢ Icc a b) := by unfold nbHomotopyDs; fun_prop
  have hfΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ nbIntegrand ν (nbHomotopy η p.1 p.2))
      (Ioo (-δ) (1 + δ) ×ˢ Icc a b) :=
    (continuousOn_nbIntegrand_im_pos ν).comp hΦ_cont (fun p hp ↦ hV_im p.1 hp.1 p.2 hp.2)
  have hH_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ nbIntegrand ν (nbHomotopy η p.1 p.2) * nbHomotopyDt p.1 p.2)
      (Ioo (-δ) (1 + δ) ×ˢ Icc a b) := hfΦ_cont.mul hDt_cont
  have hH'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ nbHomotopyMixedDeriv ν η p.1 p.2)
      (Ioo (-δ) (1 + δ) ×ˢ Icc a b) := by
    unfold nbHomotopyMixedDeriv
    have hinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (ν : ℂ) - (ν : ℂ) / nbHomotopy η p.1 p.2)
        (Ioo (-δ) (1 + δ) ×ˢ Icc a b) := by
      refine continuousOn_const.sub (continuousOn_const.div hΦ_cont ?_)
      intro p hp h0; have him := hV_im p.1 hp.1 p.2 hp.2; simp [h0] at him
    exact ((hDs_cont.mul (hinv_cont.mul hfΦ_cont)).mul hDt_cont).sub
      (hfΦ_cont.mul continuousOn_const)
  have h_slice_H : ∀ s ∈ Ioo (-δ) (1 + δ),
      ContinuousOn (fun t ↦ nbIntegrand ν (nbHomotopy η s t) * nbHomotopyDt s t) (uIcc a b) := by
    intro s hs t ht
    rw [huIcc] at ht
    have hpair : ContinuousWithinAt (fun x : ℝ ↦ (s, x)) (uIcc a b) t :=
      continuousWithinAt_const.prodMk continuousWithinAt_id
    exact (hH_cont (s, t) ⟨hs, ht⟩).comp hpair (fun x hx ↦ ⟨hs, huIcc ▸ hx⟩)
  have h_slice_H' : ∀ s ∈ Ioo (-δ) (1 + δ),
      ContinuousOn (fun t ↦ nbHomotopyMixedDeriv ν η s t) (uIcc a b) := by
    intro s hs t ht
    rw [huIcc] at ht
    have hpair : ContinuousWithinAt (fun x : ℝ ↦ (s, x)) (uIcc a b) t :=
      continuousWithinAt_const.prodMk continuousWithinAt_id
    exact (hH'_cont (s, t) ⟨hs, ht⟩).comp hpair (fun x hx ↦ ⟨hs, huIcc ▸ hx⟩)
  have h_hasDeriv_I : ∀ s₀ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ∫ t in a..b, nbIntegrand ν (nbHomotopy η s t) * nbHomotopyDt s t)
        (∫ t in a..b, nbHomotopyMixedDeriv ν η s₀ t) s₀ := by
    intro s₀ hs₀
    have hs₀_V : s₀ ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    let r : ℝ := min (s₀ - (-δ)) ((1 + δ) - s₀) / 2
    have hr_pos : 0 < r := by
      have h1 : 0 < s₀ - (-δ) := sub_pos.mpr hs₀_V.1
      have h2 : 0 < (1 + δ) - s₀ := sub_pos.mpr hs₀_V.2
      positivity
    let K_s : Set ℝ := Icc (s₀ - r) (s₀ + r)
    have hKs_nhds : K_s ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith) (by linarith)
    have hKs_sub : K_s ⊆ Ioo (-δ) (1 + δ) := by
      intro s hs
      have hr1 : r ≤ (s₀ - (-δ)) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have hr2 : r ≤ ((1 + δ) - s₀) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
      (continuous_norm.comp_continuousOn (hH'_cont.mono (prod_mono_left hKs_sub)))
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ M) hKs_nhds ?_ (h_slice_H s₀ hs₀_V).intervalIntegrable ?_ ?_
      intervalIntegrable_const ?_).2
    · filter_upwards [hKs_nhds] with s hs
      exact ((h_slice_H s (hKs_sub hs)).mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc
    · exact ((h_slice_H' s₀ hs₀_V).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall (fun t ht s hs ↦ ?_)
      exact hM ⟨(s, t), ⟨hs, huIcc ▸ uIoc_subset_uIcc ht⟩, rfl⟩
    · refine Eventually.of_forall (fun t ht s hs ↦ ?_)
      have ht_Icc : t ∈ Icc a b := huIcc ▸ uIoc_subset_uIcc ht
      exact (mixed_deriv_homotopy ν η s ⟨ha.trans_le ht_Icc.1, ht_Icc.2.trans_lt hb⟩
        (hV_im s (hKs_sub hs) t ht_Icc)).1
  have h_ftc_t : ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ t in a..b, nbHomotopyMixedDeriv ν η s t) =
        nbIntegrand ν (nbHomotopy η s b) * nbHomotopyDs η b -
          nbIntegrand ν (nbHomotopy η s a) * nbHomotopyDs η a := by
    intro s hs
    have hs_V : s ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ nbIntegrand ν (nbHomotopy η s t) * nbHomotopyDs η t)
      (f' := fun t ↦ nbHomotopyMixedDeriv ν η s t)
      (fun t ht ↦ ?_) (h_slice_H' s hs_V).intervalIntegrable
    rw [huIcc] at ht
    exact (mixed_deriv_homotopy ν η s ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
      (hV_im s hs_V t ht)).2
  have h_rhs_cont : ContinuousOn
      (fun s ↦ nbIntegrand ν (nbHomotopy η s b) * nbHomotopyDs η b -
        nbIntegrand ν (nbHomotopy η s a) * nbHomotopyDs η a)
      (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have h_at : ∀ c ∈ Icc a b,
        ContinuousOn (fun s ↦ nbIntegrand ν (nbHomotopy η s c) * nbHomotopyDs η c)
          (Icc (0 : ℝ) 1) := by
      intro c hc s hs
      have him_sc : 0 < (nbHomotopy η s c).im := nbHomotopy_im_pos ha hη hs hc
      exact (((hasDerivAt_nbIntegrand ν him_sc).scomp s
        (hasDerivAt_nbHomotopy_s η s c)).continuousAt.continuousWithinAt).mul
        continuousWithinAt_const
    exact (h_at b ⟨hab.le, le_rfl⟩).sub (h_at a ⟨le_rfl, hab.le⟩)
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ ∫ t in a..b, nbIntegrand ν (nbHomotopy η s t) * nbHomotopyDt s t)
    (f' := fun s ↦ nbIntegrand ν (nbHomotopy η s b) * nbHomotopyDs η b -
      nbIntegrand ν (nbHomotopy η s a) * nbHomotopyDs η a)
    (fun s hs ↦ ?_) h_rhs_cont.intervalIntegrable
  rw [uIcc_of_le zero_le_one] at hs
  rw [← h_ftc_t s hs]
  exact h_hasDeriv_I s hs

private lemma horizontal_line_substitution {ν a b η : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi) :
    (∫ t in a..b, nbIntegrand ν (nbHomotopy η 1 t) * nbHomotopyDt 1 t) =
      -∫ u in (b * Real.cot b)..(a * Real.cot a),
        nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I) := by
  let φ : ℝ → ℝ := fun t ↦ t * Real.cot t
  let φ' : ℝ → ℝ := fun t ↦ Real.cot t - t / Real.sin t ^ 2
  let g : ℝ → ℂ := fun u ↦ nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I)
  have hφ_cont : ContinuousOn φ (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    intro t ht
    exact (hasDerivAt_mul_cot
      (Real.sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) (ht.2.trans_lt hb)).ne').continuousAt
      |>.continuousWithinAt
  have hφ_deriv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt φ (φ' t) t := by
    intro t ht
    rw [min_eq_left hab.le, max_eq_right hab.le] at ht
    exact hasDerivAt_mul_cot (Real.sin_pos_of_pos_of_lt_pi (ha.trans ht.1) (ht.2.trans hb)).ne'
  have hφ'_nonpos : ∀ t ∈ Ioo (min a b) (max a b), φ' t ≤ 0 := by
    intro t ht
    rw [min_eq_left hab.le, max_eq_right hab.le] at ht
    exact (mul_cot_deriv_neg ⟨ha.trans ht.1, ht.2.trans hb⟩).le
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (g := g) hφ_cont hφ_deriv hφ'_nonpos
  have hcongr : (∫ t in a..b, nbIntegrand ν (nbHomotopy η 1 t) * nbHomotopyDt 1 t) =
      ∫ t in a..b, φ' t • (g ∘ φ) t := by
    refine intervalIntegral.integral_congr (fun t _ ↦ ?_)
    dsimp only [Function.comp_apply, g, φ, φ']
    unfold nbHomotopy nbHomotopyDt
    simp [Complex.real_smul, mul_comm]
  rw [hcongr, hsub, intervalIntegral.integral_symm (φ b) (φ a)]

private lemma side_segment_bound_left {ν a η : ℝ} (hν : 0 ≤ ν)
    (ha_pos : 0 < a) (ha_lt : a < Real.pi / 2) (hη_pos : 0 < η) (hη_lt : η < a) :
    ‖∫ s in (0 : ℝ)..1, nbIntegrand ν (nbHomotopy η s a) * nbHomotopyDs η a‖ ≤
      a * ((a * Real.cot a) ^ (-ν) * Real.exp (ν * (a * Real.cot a))) := by
  have hsin_pos : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi ha_pos (ha_lt.trans (half_lt_self Real.pi_pos))
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha_lt⟩
  have hcot_pos : 0 < a * Real.cot a := by
    rw [Real.cot_eq_cos_div_sin]; exact mul_pos ha_pos (div_pos hcos_pos hsin_pos)
  have hDs_norm : ‖nbHomotopyDs η a‖ ≤ a := by
    unfold nbHomotopyDs
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    linarith
  have hpt : ∀ s ∈ uIoc (0 : ℝ) 1,
      ‖nbIntegrand ν (nbHomotopy η s a) * nbHomotopyDs η a‖ ≤
        a * ((a * Real.cot a) ^ (-ν) * Real.exp (ν * (a * Real.cot a))) := by
    intro s _
    rw [norm_mul]
    have hf_le : ‖nbIntegrand ν (nbHomotopy η s a)‖ ≤
        |a * Real.cot a| ^ (-ν) * Real.exp (ν * (a * Real.cot a)) := by
      unfold nbHomotopy; exact norm_nbIntegrand_le_abs_rpow ν hν hcot_pos.ne'
    rw [abs_of_pos hcot_pos] at hf_le
    calc
      ‖nbIntegrand ν (nbHomotopy η s a)‖ * ‖nbHomotopyDs η a‖
        ≤ ((a * Real.cot a) ^ (-ν) * Real.exp (ν * (a * Real.cot a))) * a :=
          mul_le_mul hf_le hDs_norm (norm_nonneg _) (by positivity)
      _ = a * ((a * Real.cot a) ^ (-ν) * Real.exp (ν * (a * Real.cot a))) := mul_comm _ _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt

private lemma side_segment_bound_right {ν b η : ℝ} (hν : 0 ≤ ν)
    (hb_gt : Real.pi / 2 < b) (hb_lt : b < Real.pi) (hη_pos : 0 < η) (hη_lt : η < b) :
    ‖∫ s in (0 : ℝ)..1, nbIntegrand ν (nbHomotopy η s b) * nbHomotopyDs η b‖ ≤
      Real.pi * ((-b * Real.cot b) ^ (-ν) * Real.exp (ν * (b * Real.cot b))) := by
  have hb_pos : 0 < b := (half_pos Real.pi_pos).trans hb_gt
  have hsin_pos : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb_pos hb_lt
  have hcos_neg : Real.cos b < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hb_gt (hb_lt.trans (by linarith [Real.pi_pos]))
  have hcot_neg : b * Real.cot b < 0 := by
    rw [Real.cot_eq_cos_div_sin]
    exact mul_neg_of_pos_of_neg hb_pos (div_neg_of_neg_of_pos hcos_neg hsin_pos)
  have hcot_pos : 0 < -b * Real.cot b := by linarith
  have hDs_norm : ‖nbHomotopyDs η b‖ ≤ Real.pi := by
    unfold nbHomotopyDs
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    linarith
  have hpt : ∀ s ∈ uIoc (0 : ℝ) 1,
      ‖nbIntegrand ν (nbHomotopy η s b) * nbHomotopyDs η b‖ ≤
        Real.pi * ((-b * Real.cot b) ^ (-ν) * Real.exp (ν * (b * Real.cot b))) := by
    intro s _
    rw [norm_mul]
    have hf_le : ‖nbIntegrand ν (nbHomotopy η s b)‖ ≤
        |b * Real.cot b| ^ (-ν) * Real.exp (ν * (b * Real.cot b)) := by
      unfold nbHomotopy; exact norm_nbIntegrand_le_abs_rpow ν hν hcot_neg.ne
    rw [show |b * Real.cot b| = -b * Real.cot b by rw [abs_of_neg hcot_neg]; ring] at hf_le
    have hfactor : 0 ≤ (-b * Real.cot b) ^ (-ν) * Real.exp (ν * (b * Real.cot b)) :=
      mul_nonneg (Real.rpow_nonneg hcot_pos.le _) (Real.exp_pos _).le
    calc
      ‖nbIntegrand ν (nbHomotopy η s b)‖ * ‖nbHomotopyDs η b‖
        ≤ ((-b * Real.cot b) ^ (-ν) * Real.exp (ν * (b * Real.cot b))) * Real.pi :=
          mul_le_mul hf_le hDs_norm (norm_nonneg _) hfactor
      _ = Real.pi * ((-b * Real.cot b) ^ (-ν) * Real.exp (ν * (b * Real.cot b))) := mul_comm _ _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt

private lemma tendsto_nbIntegrand_im_pos_re {ν u : ℝ} (hu : 0 < u) :
    Tendsto (fun η : ℝ ↦ (nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 0) := by
  have hlog_cont : ContinuousAt Complex.log (u : ℂ) :=
    continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hu))
  have hpath : Tendsto (fun η : ℝ ↦ (u : ℂ) + (η : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (u : ℂ)) := by
    have hc : Continuous (fun η : ℝ ↦ (u : ℂ) + (η : ℂ) * Complex.I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hf_lim : Tendsto (fun η : ℝ ↦ nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (nbIntegrand ν (u : ℂ))) :=
    (Complex.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds.mul hpath).sub (tendsto_const_nhds.mul (hlog_cont.tendsto.comp hpath)))
  have hval : (nbIntegrand ν (u : ℂ)).im = 0 := by
    unfold nbIntegrand
    rw [← Complex.ofReal_log hu.le]
    rw [show (ν : ℂ) * (u : ℂ) - (ν : ℂ) * ((Real.log u : ℝ) : ℂ) =
      ((ν * u - ν * Real.log u : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      Complex.ofReal_im]
  simpa only [Function.comp_def, hval] using (Complex.continuous_im.tendsto _).comp hf_lim

private lemma tendsto_nbIntegrand_im_neg_re {ν u : ℝ} (hu : u < 0) :
    Tendsto (fun η : ℝ ↦ (nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (-Real.sin (Real.pi * ν) * ((-u) ^ (-ν) * Real.exp (ν * u)))) := by
  have hu_re : ((u : ℂ)).re < 0 := by simpa using hu
  have hpath_nhds : Tendsto (fun η : ℝ ↦ (u : ℂ) + (η : ℂ) * Complex.I)
      (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] (u : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun η : ℝ ↦ (u : ℂ) + (η : ℂ) * Complex.I) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      simp [hη.le]
  have hlog_lim :=
    (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hu_re (Complex.ofReal_im u)).comp
      hpath_nhds
  have hpath0 := tendsto_nhds_of_tendsto_nhdsWithin hpath_nhds
  have hf_lim : Tendsto (fun η : ℝ ↦ nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0)
      (𝓝 (Complex.exp ((ν : ℂ) * (u : ℂ) -
        (ν : ℂ) * (↑(Real.log ‖(u : ℂ)‖) + ↑Real.pi * Complex.I)))) :=
    (Complex.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds.mul hpath0).sub (tendsto_const_nhds.mul hlog_lim))
  have him_lim :
      Tendsto (fun η : ℝ ↦ (nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I)).im)
        (𝓝[>] 0)
        (𝓝 ((Complex.exp ((ν : ℂ) * (u : ℂ) -
          (ν : ℂ) * (↑(Real.log ‖(u : ℂ)‖) + ↑Real.pi * Complex.I))).im)) :=
    (Complex.continuous_im.tendsto _).comp hf_lim
  have hexp_im :
      (Complex.exp ((ν : ℂ) * (u : ℂ) -
        (ν : ℂ) * (↑(Real.log ‖(u : ℂ)‖) + ↑Real.pi * Complex.I))).im =
        -Real.sin (Real.pi * ν) * ((-u) ^ (-ν) * Real.exp (ν * u)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hu]
    rw [show (ν : ℂ) * (u : ℂ) - (ν : ℂ) * (↑(Real.log (-u)) + ↑Real.pi * Complex.I) =
      ((ν * u - ν * Real.log (-u) : ℝ) : ℂ) + ((-Real.pi * ν : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_im]
    have hre :
        (((ν * u - ν * Real.log (-u) : ℝ) : ℂ) + ((-Real.pi * ν : ℝ) : ℂ) * Complex.I).re =
          ν * u - ν * Real.log (-u) := by simp
    have him :
        (((ν * u - ν * Real.log (-u) : ℝ) : ℂ) + ((-Real.pi * ν : ℝ) : ℂ) * Complex.I).im =
          -Real.pi * ν := by simp
    rw [hre, him, neg_mul, Real.sin_neg, sub_eq_add_neg, Real.exp_add,
      Real.rpow_def_of_pos (neg_pos.mpr hu)]
    ring_nf
  rwa [hexp_im] at him_lim

private lemma intervalIntegrable_abs_rpow_mul_exp {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) (c d : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-ν) * Real.exp (ν * u)) volume c d := by
  have hrpow_pos : ∀ R : ℝ, IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-ν)) volume 0 R := by
    intro R
    rcases le_or_gt 0 R with hR | hR
    · have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R)
        (r := -ν) (by linarith [hν.2])
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR] at h ⊢
      exact h.congr_fun (fun u hu ↦ by rw [abs_of_pos hu.1]) measurableSet_Ioc
    · have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := -R)
        (r := -ν) (by linarith [hν.2])
      rw [IntervalIntegrable.iff_comp_neg, neg_zero]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : 0 ≤ -R)] at h ⊢
      exact h.congr_fun (fun u hu ↦ by simp [abs_of_pos hu.1]) measurableSet_Ioc
  have hexp_cont : Continuous (fun u : ℝ ↦ Real.exp (ν * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact ((hrpow_pos c).symm.trans (hrpow_pos d)).mul_continuousOn hexp_cont.continuousOn

private lemma tendsto_horizontal_im_integral {ν c d : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1)
    (hc : c < 0) (hd : 0 < d) :
    Tendsto (fun η : ℝ ↦
        -(∫ u in c..d, nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I)).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sin (Real.pi * ν) * ∫ r in (0 : ℝ)..(-c), r ^ (-ν) * Real.exp (-ν * r))) := by
  let f_lim : ℝ → ℝ := fun u ↦
    if u < 0 then -Real.sin (Real.pi * ν) * ((-u) ^ (-ν) * Real.exp (ν * u)) else 0
  have hcont_line : ∀ {η : ℝ}, 0 < η →
      ContinuousOn (fun u : ℝ ↦ nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I)) (uIcc c d) := by
    intro η hη
    have hline : Continuous (fun u : ℝ ↦ (u : ℂ) + (η : ℂ) * Complex.I) := by fun_prop
    refine (continuousOn_nbIntegrand_im_pos ν).comp hline.continuousOn ?_
    intro u _
    change 0 < ((u : ℂ) + (η : ℂ) * Complex.I).im
    simp [hη]
  have h_im_eq : ∀ᶠ (η : ℝ) in 𝓝[>] (0 : ℝ),
      -(∫ u in c..d, nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I)).im =
        -∫ u in c..d, (nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I)).im := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have him := Complex.imCLM.intervalIntegral_comp_comm
      ((hcont_line hη).intervalIntegrable (μ := volume))
    simp only [Complex.imCLM_apply] at him
    exact congrArg Neg.neg him.symm
  have hdct : Tendsto
      (fun η : ℝ ↦ ∫ u in c..d, (nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I)).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in c..d, f_lim u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ ↦ |u| ^ (-ν) * Real.exp (ν * u)) ?_ ?_
      (intervalIntegrable_abs_rpow_mul_exp hν c d) ?_
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      exact ((Complex.continuous_im.comp_continuousOn (hcont_line hη)).mono
        uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with η _
      have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [h0] with u hu _
      exact (Real.norm_eq_abs _).trans_le
        ((Complex.abs_im_le_norm _).trans (norm_nbIntegrand_le_abs_rpow ν hν.1.le hu))
    · have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [h0] with u hu _
      dsimp only [f_lim]
      rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hu_neg).elim)]
        exact tendsto_nbIntegrand_im_neg_re hu_neg
      · rw [ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_gt hu_pos h).elim)]
        exact tendsto_nbIntegrand_im_pos_re hu_pos
  have hint_c0 : IntervalIntegrable f_lim volume c 0 := by
    have hsmul := (intervalIntegrable_abs_rpow_mul_exp hν c 0).smul (-Real.sin (Real.pi * ν))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le] at hsmul ⊢
    refine hsmul.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp only [f_lim, Pi.smul_apply, smul_eq_mul]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hu.2).elim), abs_of_neg hu.2]
  have hint_0d : IntervalIntegrable f_lim volume 0 d := by
    have h0 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 d := intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le] at h0 ⊢
    exact h0.congr_fun
      (fun u hu ↦ (ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_gt hu.1 h).elim)).symm)
      measurableSet_Ioc
  have heval : -(∫ u in c..d, f_lim u) =
      Real.sin (Real.pi * ν) * ∫ r in (0 : ℝ)..(-c), r ^ (-ν) * Real.exp (-ν * r) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_c0 hint_0d]
    have h0d_zero : (∫ u in (0 : ℝ)..d, f_lim u) = 0 := by
      have hcongr : (∫ u in (0 : ℝ)..d, f_lim u) = ∫ _ in (0 : ℝ)..d, (0 : ℝ) := by
        rw [intervalIntegral.integral_of_le hd.le, intervalIntegral.integral_of_le hd.le]
        exact setIntegral_congr_fun measurableSet_Ioc
          (fun u hu ↦ ite_eq_right_iff.mpr (fun h ↦ (not_lt_of_gt hu.1 h).elim))
      rw [hcongr, intervalIntegral.integral_zero]
    rw [h0d_zero, add_zero]
    have hc0_eq : (∫ u in c..(0 : ℝ), f_lim u) =
        -Real.sin (Real.pi * ν) * ∫ u in c..(0 : ℝ), (-u) ^ (-ν) * Real.exp (ν * u) := by
      rw [intervalIntegral.integral_of_le hc.le, intervalIntegral.integral_of_le hc.le,
        ← integral_const_mul, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo
        (fun u hu ↦ ite_eq_left_iff.mpr (fun h ↦ (h hu.2).elim))
    have hcomp_neg : (∫ u in c..(0 : ℝ), (-u) ^ (-ν) * Real.exp (ν * u)) =
        ∫ r in (0 : ℝ)..(-c), r ^ (-ν) * Real.exp (-ν * r) := by
      have h1 := intervalIntegral.integral_comp_neg
        (a := c) (b := (0 : ℝ)) (fun r : ℝ ↦ r ^ (-ν) * Real.exp (-ν * r))
      rw [neg_zero] at h1; rw [← h1]
      exact intervalIntegral.integral_congr (fun _ _ ↦ by ring_nf)
    rw [hc0_eq, hcomp_neg]; ring
  rw [← heval]
  exact hdct.neg.congr' (EventuallyEq.symm h_im_eq)

private lemma truncated_contour_identity {ν a b : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a) (ha_lt : a < Real.pi / 2) (hb_gt : Real.pi / 2 < b) (hb_lt : b < Real.pi) :
    |(∫ t in a..b, nuttallBouwkampKernel t ^ ν) -
        Real.sin (Real.pi * ν) * ∫ r in (0 : ℝ)..(-b * Real.cot b),
          r ^ (-ν) * Real.exp (-ν * r)| ≤
      a * ((a * Real.cot a) ^ (-ν) * Real.exp (ν * (a * Real.cot a))) +
        Real.pi * ((-b * Real.cot b) ^ (-ν) * Real.exp (ν * (b * Real.cot b))) := by
  have hab : a < b := ha_lt.trans hb_gt
  have hsin_a : 0 < Real.sin a :=
    Real.sin_pos_of_pos_of_lt_pi ha_pos (ha_lt.trans (half_lt_self Real.pi_pos))
  have hcota_pos : 0 < a * Real.cot a := by
    rw [Real.cot_eq_cos_div_sin]
    exact mul_pos ha_pos (div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, ha_lt⟩) hsin_a)
  have hb_pos : 0 < b := (half_pos Real.pi_pos).trans hb_gt
  have hcos_b : Real.cos b < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hb_gt (hb_lt.trans (by linarith [Real.pi_pos]))
  have hcotb_neg : b * Real.cot b < 0 := by
    rw [Real.cot_eq_cos_div_sin]
    exact mul_neg_of_pos_of_neg hb_pos
      (div_neg_of_neg_of_pos hcos_b (Real.sin_pos_of_pos_of_lt_pi hb_pos hb_lt))
  let Ia : ℝ := a * ((a * Real.cot a) ^ (-ν) * Real.exp (ν * (a * Real.cot a)))
  let Ib : ℝ := Real.pi * ((-b * Real.cot b) ^ (-ν) * Real.exp (ν * (b * Real.cot b)))
  let J0 : ℝ := ∫ t in a..b, nuttallBouwkampKernel t ^ ν
  let J1 : ℝ → ℝ := fun η ↦ -(∫ u in (b * Real.cot b)..(a * Real.cot a),
    nbIntegrand ν ((u : ℂ) + (η : ℂ) * Complex.I)).im
  have h_diff_le : ∀ᶠ η in 𝓝[>] (0 : ℝ), |J1 η - J0| ≤ Ia + Ib := by
    filter_upwards [Ioo_mem_nhdsGT ha_pos] with η ⟨hη_pos, hη_lt_a⟩
    have hη_lt_b : η < b := hη_lt_a.trans hab
    have hhom := homotopy_integral_identity (ν := ν) ha_pos hab hb_lt hη_pos
    rw [horizontal_line_substitution ha_pos hab hb_lt] at hhom
    have hJ0_eq : (∫ t in a..b, nbIntegrand ν (nbHomotopy η 0 t) * nbHomotopyDt 0 t).im = J0 := by
      have hcont0 : ContinuousOn
          (fun t ↦ nbIntegrand ν (nbHomotopy η 0 t) * nbHomotopyDt 0 t) (uIcc a b) := by
        rw [uIcc_of_le hab.le]
        intro t ht
        have ht_Ioo : t ∈ Ioo 0 Real.pi := ⟨ha_pos.trans_le ht.1, ht.2.trans_lt hb_lt⟩
        have him0 := nbHomotopy_im_pos ha_pos hη_pos ⟨le_rfl, zero_le_one⟩ ht
        have hc1 : ContinuousWithinAt (fun x ↦ nbIntegrand ν (nbHomotopy η 0 x)) (Icc a b) t :=
          ((hasDerivAt_nbIntegrand ν him0).scomp t
            (hasDerivAt_nbHomotopy_t η 0 ht_Ioo)).continuousAt.continuousWithinAt
        have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_Ioo.1 ht_Ioo.2).ne'
        have hcot : ContinuousAt Real.cot t := (hasDerivAt_cot_of_sin_ne_zero hsin).continuousAt
        have hdiv : ContinuousAt (fun x : ℝ ↦ x / Real.sin x ^ 2) t :=
          continuousAt_id.div (Real.continuous_sin.continuousAt.pow 2) (pow_ne_zero 2 hsin)
        have hc2 : ContinuousAt (nbHomotopyDt 0) t := by
          unfold nbHomotopyDt
          exact (Complex.continuous_ofReal.continuousAt.comp (hcot.sub hdiv)).add continuousAt_const
        exact hc1.mul hc2.continuousWithinAt
      have him_int := Complex.imCLM.intervalIntegral_comp_comm
        (hcont0.intervalIntegrable (μ := volume))
      simp only [Complex.imCLM_apply] at him_int; rw [← him_int]
      refine intervalIntegral.integral_congr (fun t ht ↦ ?_)
      rw [uIcc_of_le hab.le] at ht
      rw [show nbHomotopy η 0 t = nbCurve t by unfold nbHomotopy nbCurve; simp]
      exact nbIntegrand_nbCurve_mul_deriv_im ⟨ha_pos.trans_le ht.1, ht.2.trans_lt hb_lt⟩
    have him_hom := congrArg Complex.im hhom
    rw [Complex.sub_im, Complex.neg_im, hJ0_eq] at him_hom
    change J1 η - J0 = _ at him_hom
    have hcont_side : ∀ c ∈ Icc a b,
        IntervalIntegrable (fun s ↦ nbIntegrand ν (nbHomotopy η s c) * nbHomotopyDs η c)
          volume 0 1 := by
      intro c hc; refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
      intro s hs
      exact (((hasDerivAt_nbIntegrand ν (nbHomotopy_im_pos ha_pos hη_pos hs hc)).scomp s
        (hasDerivAt_nbHomotopy_s η s c)).continuousAt.continuousWithinAt).mul
        continuousWithinAt_const
    rw [intervalIntegral.integral_sub (hcont_side b ⟨hab.le, le_rfl⟩)
      (hcont_side a ⟨le_rfl, hab.le⟩)] at him_hom
    calc
      |J1 η - J0|
        = |((∫ s in (0 : ℝ)..1, nbIntegrand ν (nbHomotopy η s b) * nbHomotopyDs η b) -
            (∫ s in (0 : ℝ)..1, nbIntegrand ν (nbHomotopy η s a) * nbHomotopyDs η a)).im| := by
            rw [him_hom]
      _ ≤ ‖(∫ s in (0 : ℝ)..1, nbIntegrand ν (nbHomotopy η s b) * nbHomotopyDs η b) -
            (∫ s in (0 : ℝ)..1, nbIntegrand ν (nbHomotopy η s a) * nbHomotopyDs η a)‖ :=
            Complex.abs_im_le_norm _
      _ ≤ ‖∫ s in (0 : ℝ)..1, nbIntegrand ν (nbHomotopy η s b) * nbHomotopyDs η b‖ +
            ‖∫ s in (0 : ℝ)..1, nbIntegrand ν (nbHomotopy η s a) * nbHomotopyDs η a‖ :=
            norm_sub_le _ _
      _ ≤ Ib + Ia := add_le_add
            (side_segment_bound_right hν.1.le hb_gt hb_lt hη_pos hη_lt_b)
            (side_segment_bound_left hν.1.le ha_pos ha_lt hη_pos hη_lt_a)
      _ = Ia + Ib := add_comm _ _
  have hJ1_lim := tendsto_horizontal_im_integral hν hcotb_neg hcota_pos
  rw [show -(b * Real.cot b) = -b * Real.cot b by ring] at hJ1_lim
  have habs_lim : Tendsto (fun η ↦ |J1 η - J0|) (𝓝[>] 0)
      (𝓝 (|(Real.sin (Real.pi * ν) * ∫ r in (0 : ℝ)..(-b * Real.cot b),
          r ^ (-ν) * Real.exp (-ν * r)) - J0|)) := (hJ1_lim.sub tendsto_const_nhds).abs
  have hle := le_of_tendsto habs_lim h_diff_le
  rwa [abs_sub_comm] at hle

private lemma nuttall_bouwkamp_integral_Ioo_zero_one {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t ^ ν) =
      Real.pi * ν ^ ν / Real.Gamma (1 + ν) := by
  let f_gamma : ℝ → ℝ := fun r ↦ r ^ (-ν) * Real.exp (-ν * r)
  have hf_gamma_int : IntegrableOn f_gamma (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -ν) (p := 1) (b := ν)
      (by linarith [hν.2]) zero_lt_one hν.1).congr_fun
      (fun _ _ ↦ by dsimp only [f_gamma]; rw [Real.rpow_one]) measurableSet_Ioi
  have h_step1 : ∀ b, Real.pi / 2 < b → b < Real.pi →
      |(∫ t in (0 : ℝ)..b, nuttallBouwkampKernel t ^ ν) -
          Real.sin (Real.pi * ν) * ∫ r in (0 : ℝ)..(-b * Real.cot b), f_gamma r| ≤
        Real.pi * ((-b * Real.cot b) ^ (-ν) * Real.exp (ν * (b * Real.cot b))) := by
    intro b hb_gt hb_lt
    have hb_pos : 0 < b := (half_pos Real.pi_pos).trans hb_gt
    have hint_0b : IntegrableOn (fun t ↦ nuttallBouwkampKernel t ^ ν) (uIcc 0 b) volume := by
      rw [uIcc_of_le hb_pos.le, ← intervalIntegrable_iff_integrableOn_Icc_of_le hb_pos.le]
      exact (intervalIntegrable_nuttallBouwkampKernel_rpow hν.1.le).mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le Real.pi_pos.le]; exact ⟨hb_pos.le, hb_lt.le⟩))
    have hJ_lim : Tendsto (fun a ↦ ∫ t in a..b, nuttallBouwkampKernel t ^ ν)
        (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..b, nuttallBouwkampKernel t ^ ν)) := by
      have hc := intervalIntegral.continuousOn_primitive_interval_left hint_0b
      rw [uIcc_of_le hb_pos.le] at hc
      have hc0 := (hc 0 ⟨le_rfl, hb_pos.le⟩).tendsto
      rw [nhdsWithin_Icc_eq_nhdsGE hb_pos] at hc0
      exact hc0.mono_left (nhdsWithin_mono 0 (fun _ hx ↦ le_of_lt hx))
    have hIa_lim : Tendsto
        (fun a : ℝ ↦ a * ((a * Real.cot a) ^ (-ν) * Real.exp (ν * (a * Real.cot a))))
        (𝓝[>] 0) (𝓝 0) := by
      have hcota := tendsto_mul_cot_nhdsGT_zero
      have hrpow := ((Real.continuousAt_rpow_const 1 (-ν) (Or.inl one_ne_zero)).tendsto).comp hcota
      have hexp := (Real.continuous_exp.tendsto (ν * 1)).comp (tendsto_const_nhds.mul hcota)
      have ha0 : Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ha0.mul (hrpow.mul hexp)
    have h_ev : ∀ᶠ a in 𝓝[>] (0 : ℝ),
        |(∫ t in a..b, nuttallBouwkampKernel t ^ ν) -
            Real.sin (Real.pi * ν) * ∫ r in (0 : ℝ)..(-b * Real.cot b), f_gamma r| ≤
          a * ((a * Real.cot a) ^ (-ν) * Real.exp (ν * (a * Real.cot a))) +
            Real.pi * ((-b * Real.cot b) ^ (-ν) * Real.exp (ν * (b * Real.cot b))) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with a ⟨ha_pos, ha_lt⟩
      exact truncated_contour_identity hν ha_pos ha_lt hb_gt hb_lt
    simpa [zero_add] using le_of_tendsto_of_tendsto
      ((hJ_lim.sub tendsto_const_nhds).abs) (hIa_lim.add tendsto_const_nhds) h_ev
  have hint_0pi : IntegrableOn (fun t ↦ nuttallBouwkampKernel t ^ ν) (uIcc 0 Real.pi) volume := by
    rw [uIcc_of_le Real.pi_pos.le, ← intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le]
    exact intervalIntegrable_nuttallBouwkampKernel_rpow hν.1.le
  have hJb_lim : Tendsto (fun b ↦ ∫ t in (0 : ℝ)..b, nuttallBouwkampKernel t ^ ν)
      (𝓝[<] Real.pi) (𝓝 (∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t ^ ν)) := by
    have hprim_b := intervalIntegral.continuousOn_primitive_interval hint_0pi
    rw [uIcc_of_le Real.pi_pos.le] at hprim_b
    have hcpi := (hprim_b Real.pi ⟨Real.pi_pos.le, le_rfl⟩).tendsto
    rw [nhdsWithin_Icc_eq_nhdsLE Real.pi_pos] at hcpi
    exact hcpi.mono_left (nhdsWithin_mono Real.pi (fun _ hx ↦ le_of_lt hx))
  have hcot_atTop : Tendsto (fun b : ℝ ↦ -b * Real.cot b) (𝓝[<] Real.pi) atTop :=
    tendsto_neg_mul_cot_nhdsLT_pi.congr (fun _ ↦ by ring)
  have hGamma_lim := intervalIntegral_tendsto_integral_Ioi 0 hf_gamma_int hcot_atTop
  have hIb_lim : Tendsto
      (fun b : ℝ ↦ Real.pi * ((-b * Real.cot b) ^ (-ν) * Real.exp (ν * (b * Real.cot b))))
      (𝓝[<] Real.pi) (𝓝 0) := by
    have hcomp := (tendsto_const_nhds (x := Real.pi)).mul
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-ν) ν hν.1).comp hcot_atTop)
    rw [mul_zero] at hcomp
    exact hcomp.congr (fun _ ↦ by dsimp only [Function.comp_def]; congr 2; ring_nf)
  have h_ev_b : ∀ᶠ b in 𝓝[<] Real.pi,
      |(∫ t in (0 : ℝ)..b, nuttallBouwkampKernel t ^ ν) -
          Real.sin (Real.pi * ν) * ∫ r in (0 : ℝ)..(-b * Real.cot b), f_gamma r| ≤
        Real.pi * ((-b * Real.cot b) ^ (-ν) * Real.exp (ν * (b * Real.cot b))) := by
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self Real.pi_pos)] with b ⟨hb_gt, hb_lt⟩
    exact h_step1 b hb_gt hb_lt
  have habs_le_zero :
      |(∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t ^ ν) -
          Real.sin (Real.pi * ν) * ∫ r in Ioi (0 : ℝ), f_gamma r| ≤ 0 :=
    le_of_tendsto_of_tendsto ((hJb_lim.sub (tendsto_const_nhds.mul hGamma_lim)).abs) hIb_lim h_ev_b
  have heq_sin_gamma :
      (∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t ^ ν) =
        Real.sin (Real.pi * ν) * ∫ r in Ioi (0 : ℝ), f_gamma r :=
    sub_eq_zero.mp (abs_nonpos_iff.mp habs_le_zero)
  have h_laplace : (∫ r in Ioi (0 : ℝ), f_gamma r) = ν ^ (ν - 1) * Real.Gamma (1 - ν) := by
    have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -ν) (b := ν)
      zero_lt_one (by linarith [hν.2]) hν.1
    have hcongr : (∫ r in Ioi (0 : ℝ), f_gamma r) =
        ∫ r in Ioi (0 : ℝ), r ^ (-ν) * Real.exp (-ν * r ^ (1 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ by dsimp [f_gamma]; rw [Real.rpow_one])
    rw [hcongr, h1, show -(-ν + 1) / (1 : ℝ) = ν - 1 by ring,
      show (-ν + 1) / (1 : ℝ) = 1 - ν by ring, div_one, mul_one]
  rw [heq_sin_gamma, h_laplace]
  have hsin_pos : 0 < Real.sin (Real.pi * ν) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hν.1) (by nlinarith [Real.pi_pos, hν.2])
  have hrefl : Real.Gamma ν * Real.Gamma (1 - ν) = Real.pi / Real.sin (Real.pi * ν) :=
    Real.Gamma_mul_Gamma_one_sub ν
  have hGν_pos : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν.1
  have hG_rec : Real.Gamma (1 + ν) = ν * Real.Gamma ν := by
    rw [add_comm, Real.Gamma_add_one hν.1.ne']
  have hsin_mul_G1sub :
      Real.sin (Real.pi * ν) * Real.Gamma (1 - ν) = Real.pi / Real.Gamma ν := by
    rw [eq_div_iff hGν_pos.ne']
    have h2 := (eq_div_iff hsin_pos.ne').mp hrefl; linarith
  have hrpow_split : ν ^ ν = ν * ν ^ (ν - 1) := by
    have h := Real.rpow_add hν.1 1 (ν - 1)
    rwa [Real.rpow_one, show 1 + (ν - 1) = ν by ring] at h
  calc
    Real.sin (Real.pi * ν) * (ν ^ (ν - 1) * Real.Gamma (1 - ν))
      = (Real.sin (Real.pi * ν) * Real.Gamma (1 - ν)) * ν ^ (ν - 1) := by ring
    _ = (Real.pi / Real.Gamma ν) * ν ^ (ν - 1) := by rw [hsin_mul_G1sub]
    _ = (Real.pi * (ν * ν ^ (ν - 1))) / (ν * Real.Gamma ν) := by
          field_simp [hν.1.ne', hGν_pos.ne']
    _ = Real.pi * ν ^ ν / Real.Gamma (1 + ν) := by rw [← hrpow_split, ← hG_rec]

/-! ### 4. Holomorphic continuation on `Re s > 0` and general evaluation for `ν ≥ 0` -/

private def nbComplexLHS (s : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..Real.pi, Complex.exp (s * ((Real.log (nuttallBouwkampKernel t) : ℝ) : ℂ))

private def nbComplexRHS (s : ℂ) : ℂ :=
  (Real.pi : ℂ) * Complex.exp (s * Complex.log s) / Complex.Gamma (1 + s)

private lemma abs_log_mul_rpow_le_of_pos_lt_exp_one {u σ σ₀ σ₁ : ℝ}
    (hu_pos : 0 < u) (hu_lt : u < Real.exp 1)
    (hσ₀ : 0 < σ₀) (hσ_lo : σ₀ ≤ σ) (hσ_hi : σ ≤ σ₁) :
    |Real.log u| * u ^ σ ≤ max (Real.exp σ₁) σ₀⁻¹ := by
  rcases le_or_gt 1 u with hu1 | hu1
  · have hlog_le : Real.log u ≤ 1 := by
      have h := Real.log_le_log hu_pos hu_lt.le; rwa [Real.log_exp] at h
    have hrpow_le : u ^ σ ≤ Real.exp σ₁ := calc
      u ^ σ ≤ (Real.exp 1) ^ σ := Real.rpow_le_rpow hu_pos.le hu_lt.le (hσ₀.le.trans hσ_lo)
      _ = Real.exp σ := by rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
      _ ≤ Real.exp σ₁ := Real.exp_le_exp.mpr hσ_hi
    have hprod : |Real.log u| * u ^ σ ≤ Real.exp σ₁ := by
      rw [abs_of_nonneg (Real.log_nonneg hu1)]
      exact (mul_le_mul hlog_le hrpow_le (Real.rpow_nonneg hu_pos.le σ) zero_le_one).trans_eq
        (one_mul _)
    exact hprod.trans (le_max_left _ _)
  · have hlog_neg : Real.log u < 0 := Real.log_neg hu_pos hu1
    have h1 : σ₀ * (-Real.log u) ≤ u ^ (-σ₀) := calc
      σ₀ * (-Real.log u) ≤ σ₀ * (-Real.log u) + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ Real.exp (σ₀ * (-Real.log u)) := Real.add_one_le_exp _
      _ = u ^ (-σ₀) := by rw [Real.rpow_def_of_pos hu_pos]; congr 1; ring
    have h2 : (-Real.log u) * u ^ σ ≤ σ₀⁻¹ * u ^ (σ - σ₀) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu_pos.le σ)
      rw [← Real.rpow_add hu_pos, show -σ₀ + σ = σ - σ₀ by ring] at hmul
      rw [← div_eq_inv_mul, le_div_iff₀' hσ₀]
      linarith
    have hrpow_le_one : u ^ (σ - σ₀) ≤ 1 :=
      Real.rpow_le_one hu_pos.le hu1.le (sub_nonneg.mpr hσ_lo)
    have hprod : |Real.log u| * u ^ σ ≤ σ₀⁻¹ := by
      rw [abs_of_neg hlog_neg]
      exact (h2.trans (mul_le_mul_of_nonneg_left hrpow_le_one (inv_nonneg.mpr hσ₀.le))).trans_eq
        (mul_one _)
    exact hprod.trans (le_max_right _ _)

private lemma continuousOn_exp_complex_log_kernel {s : ℂ} :
    ContinuousOn (fun t : ℝ ↦ Complex.exp (s * ((Real.log (nuttallBouwkampKernel t) : ℝ) : ℂ)))
      (Ioo 0 Real.pi) := by
  intro t ht
  have hlog_c : ContinuousWithinAt (fun x ↦ Real.log (nuttallBouwkampKernel x)) (Ioo 0 Real.pi) t :=
    (Real.continuousAt_log (nuttallBouwkampKernel_pos ht).ne').comp_continuousWithinAt
      (continuousOn_nuttallBouwkampKernel t ht)
  have hofR := Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hlog_c
  exact Complex.continuous_exp.continuousAt.comp_continuousWithinAt
    (continuousWithinAt_const.mul hofR)

private lemma intervalIntegrable_exp_complex_log_kernel {s : ℂ} (hs : 0 < s.re) :
    IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (s * ((Real.log (nuttallBouwkampKernel t) : ℝ) : ℂ)))
      volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  have hdom : IntegrableOn (fun t ↦ nuttallBouwkampKernel t ^ s.re) (Ioo 0 Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp
      (intervalIntegrable_nuttallBouwkampKernel_rpow hs.le)
  refine hdom.mono' (continuousOn_exp_complex_log_kernel.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Complex.norm_exp, show (s * ((Real.log (nuttallBouwkampKernel t) : ℝ) : ℂ)).re =
      Real.log (nuttallBouwkampKernel t) * s.re by simp [Complex.mul_re]; ring,
    ← Real.rpow_def_of_pos (nuttallBouwkampKernel_pos ht)]

private lemma differentiableOn_nbComplexLHS :
    DifferentiableOn ℂ nbComplexLHS {s : ℂ | 0 < s.re} := by
  intro s₀ (hs₀ : 0 < s₀.re)
  let r : ℝ := s₀.re / 2
  have hr_pos : 0 < r := half_pos hs₀
  let B : Set ℂ := Metric.ball s₀ r
  have hB_nhds : B ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr_pos
  have hB_re : ∀ s ∈ B, r ≤ s.re ∧ s.re ≤ 2 * s₀.re := by
    intro s hs
    have hdist : ‖s - s₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
    have hnorm : |s.re - s₀.re| < r :=
      (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀) :
        |s.re - s₀.re| ≤ ‖s - s₀‖).trans_lt hdist
    rw [abs_lt] at hnorm
    dsimp only [r] at hnorm ⊢
    exact ⟨by linarith, by linarith⟩
  let F : ℂ → ℝ → ℂ := fun s t ↦
    Complex.exp (s * ((Real.log (nuttallBouwkampKernel t) : ℝ) : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    ((Real.log (nuttallBouwkampKernel t) : ℝ) : ℂ) * F s t
  let M : ℝ := max (Real.exp (2 * s₀.re)) r⁻¹
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (uIoc 0 Real.pi)) := by
    intro s
    rw [uIoc_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (continuousOn_exp_complex_log_kernel (s := s)).aestronglyMeasurable measurableSet_Ioo
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (uIoc 0 Real.pi)) := by
    rw [uIoc_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hcont : ContinuousOn (F' s₀) (Ioo 0 Real.pi) := by
      intro t ht
      have hlog_c : ContinuousWithinAt
          (fun x ↦ ((Real.log (nuttallBouwkampKernel x) : ℝ) : ℂ)) (Ioo 0 Real.pi) t :=
        Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt <|
          (Real.continuousAt_log (nuttallBouwkampKernel_pos ht).ne').comp_continuousWithinAt
            (continuousOn_nuttallBouwkampKernel t ht)
      exact hlog_c.mul (continuousOn_exp_complex_log_kernel t ht)
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have h_ae_Ioo : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc 0 Real.pi → t ∈ Ioo 0 Real.pi := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ Real.pi := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht_ne ht_mem
    rw [uIoc_of_le Real.pi_pos.le] at ht_mem
    exact ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
  have hderiv : HasDerivAt nbComplexLHS (∫ t in (0 : ℝ)..Real.pi, F' s₀ t) s₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ ↦ M) hB_nhds (Eventually.of_forall hF_meas)
      (intervalIntegrable_exp_complex_log_kernel hs₀) hF'_meas ?_
      intervalIntegrable_const ?_).2
    · filter_upwards [h_ae_Ioo] with t ht_imp ht_mem s hs
      have ht := ht_imp ht_mem
      obtain ⟨hre_lo, hre_hi⟩ := hB_re s hs
      dsimp only [F', F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (s * ((Real.log (nuttallBouwkampKernel t) : ℝ) : ℂ)).re =
          Real.log (nuttallBouwkampKernel t) * s.re by simp [Complex.mul_re]; ring,
        ← Real.rpow_def_of_pos (nuttallBouwkampKernel_pos ht)]
      exact abs_log_mul_rpow_le_of_pos_lt_exp_one (nuttallBouwkampKernel_pos ht)
        (nuttallBouwkampKernel_lt_exp_one ht) hr_pos hre_lo hre_hi
    · refine Eventually.of_forall (fun t _ s _ ↦ ?_)
      dsimp only [F, F']
      set c : ℂ := ((Real.log (nuttallBouwkampKernel t) : ℝ) : ℂ)
      have hmul : HasDerivAt (fun z : ℂ ↦ z * c) c s := by simpa using (hasDerivAt_id s).mul_const c
      simpa only [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp (s * c)).comp s hmul
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma differentiableOn_nbComplexRHS :
    DifferentiableOn ℂ nbComplexRHS {s : ℂ | 0 < s.re} := by
  intro s (hs : 0 < s.re)
  have hslit : s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hs)
  have hlog : DifferentiableAt ℂ Complex.log s := (Complex.hasDerivAt_log hslit).differentiableAt
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) * Complex.exp (z * Complex.log z)) s :=
    differentiableAt_const _ |>.mul (Complex.differentiable_exp.differentiableAt.comp s
      (differentiableAt_id.mul hlog))
  have h1s_re : 0 < (1 + s).re := by simp; linarith
  have h1s_not_neg_nat : ∀ m : ℕ, 1 + s ≠ -(m : ℂ) := by
    intro m h_eq
    have hre := congrArg Complex.re h_eq; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + z)) s :=
    (Complex.differentiableAt_Gamma (1 + s) h1s_not_neg_nat).comp s
      (differentiableAt_const _ |>.add differentiableAt_id)
  exact (hnum.div hden (Complex.Gamma_ne_zero_of_re_pos h1s_re)).differentiableWithinAt

private lemma nbComplexLHS_ofReal {ν : ℝ} :
    nbComplexLHS (ν : ℂ) =
      ((∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t ^ ν : ℝ) : ℂ) := by
  unfold nbComplexLHS
  rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ ?_)
  rw [show (ν : ℂ) * ((Real.log (nuttallBouwkampKernel t) : ℝ) : ℂ) =
      ((Real.log (nuttallBouwkampKernel t) * ν : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (nuttallBouwkampKernel_pos ht)]

private lemma nbComplexRHS_ofReal_pos {ν : ℝ} (hν : 0 < ν) :
    nbComplexRHS (ν : ℂ) = ((Real.pi * ν ^ ν / Real.Gamma (1 + ν) : ℝ) : ℂ) := by
  unfold nbComplexRHS
  rw [← Complex.ofReal_log hν.le,
    show (ν : ℂ) * ((Real.log ν : ℝ) : ℂ) = ((Real.log ν * ν : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hν,
    show (1 : ℂ) + (ν : ℂ) = ((1 + ν : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  push_cast; rfl

private lemma nbComplexLHS_eq_nbComplexRHS_on_re_pos :
    EqOn nbComplexLHS nbComplexRHS {s : ℂ | 0 < s.re} := by
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hLHS_ana : AnalyticOnNhd ℂ nbComplexLHS U :=
    differentiableOn_nbComplexLHS.analyticOnNhd hU_open
  have hRHS_ana : AnalyticOnNhd ℂ nbComplexRHS U :=
    differentiableOn_nbComplexRHS.analyticOnNhd hU_open
  have hz0_mem : (1 / 2 : ℂ) ∈ U := by change (0 : ℝ) < (1 / 2 : ℂ).re; norm_num
  have h_eq_real : ∀ ν ∈ Ioo (0 : ℝ) 1, nbComplexLHS (ν : ℂ) = nbComplexRHS (ν : ℂ) := by
    intro ν hν
    rw [nbComplexLHS_ofReal, nbComplexRHS_ofReal_pos hν.1,
      nuttall_bouwkamp_integral_Ioo_zero_one hν]
  have h_closure : (1 / 2 : ℂ) ∈
      closure ({z : ℂ | nbComplexLHS z = nbComplexRHS z} \ {(1 / 2 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let ν : ℝ := 1 / 2 + δ
    have hν_mem : ν ∈ Ioo (0 : ℝ) 1 := by
      have hle : δ ≤ 1 / 4 := min_le_right _ _
      exact ⟨by dsimp [ν]; linarith, by dsimp [ν]; linarith⟩
    refine ⟨(ν : ℂ), ⟨h_eq_real ν hν_mem, ?_⟩, ?_⟩
    · intro h_eq; have hre := congrArg Complex.re h_eq; simp [ν] at hre; linarith
    · rw [Complex.dist_eq, show (1 / 2 : ℂ) - (ν : ℂ) = ((-δ : ℝ) : ℂ) by
        dsimp only [ν]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact hLHS_ana.eqOn_of_preconnected_of_mem_closure hRHS_ana
    (convex_halfSpace_re_gt 0).isPreconnected hz0_mem h_closure

/-- The Nuttall--Bouwkamp integral identity in terms of `nuttallBouwkampKernel`:
$$\int_0^\pi K(t)^\nu \, dt = \frac{\pi \nu^\nu}{\Gamma(1 + \nu)} \quad \text{for all } \nu \ge 0.$$
-/
theorem nuttall_bouwkamp_integral_kernel {ν : ℝ} (hν : 0 ≤ ν) :
    (∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t ^ ν) =
      Real.pi * ν ^ ν / Real.Gamma (1 + ν) := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · simp [Real.Gamma_one]
  · have hre : 0 < ((ν : ℂ)).re := by simpa using hν_pos
    have heq := nbComplexLHS_eq_nbComplexRHS_on_re_pos hre
    rw [nbComplexLHS_ofReal, nbComplexRHS_ofReal_pos hν_pos] at heq
    exact Complex.ofReal_inj.mp heq

/-- **The Nuttall--Bouwkamp Integral**: for every real $\nu \ge 0$,
$$\int_0^\pi \left[\frac{\sin t}{t} \exp(t \cot t)\right]^\nu \, dt
  = \frac{\pi \nu^\nu}{\Gamma(1 + \nu)}.$$ -/
theorem nuttall_bouwkamp_integral {ν : ℝ} (hν : 0 ≤ ν) :
    (∫ t in (0 : ℝ)..Real.pi,
      ((Real.sin t / t) * Real.exp (t * Real.cot t)) ^ ν) =
      Real.pi * ν ^ ν / Real.Gamma (1 + ν) :=
  nuttall_bouwkamp_integral_kernel hν

/-- Natural-number specialization of the Nuttall--Bouwkamp integral: for all $n \in \mathbb{N}$,
$$\int_0^\pi K(t)^n \, dt = \frac{\pi n^n}{n!}.$$ -/
theorem nuttall_bouwkamp_integral_nat (n : ℕ) :
    (∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t ^ n) =
      Real.pi * (n : ℝ) ^ n / (n.factorial : ℝ) := by
  have h := nuttall_bouwkamp_integral_kernel (Nat.cast_nonneg (α := ℝ) n)
  simp only [Real.rpow_natCast] at h
  rw [h, add_comm (1 : ℝ) (n : ℝ), Real.Gamma_nat_eq_factorial]

/-! ### 5. Concrete special-value evaluations -/

/-- At $\nu = 0$, the Nuttall--Bouwkamp integral equals $\pi$. -/
theorem nuttall_bouwkamp_integral_zero :
    (∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t ^ (0 : ℝ)) = Real.pi := by
  simp

/-- At $\nu = 1$, $\int_0^\pi K(t) \, dt = \pi$. -/
@[simp, grind =]
theorem nuttall_bouwkamp_integral_one :
    (∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t) = Real.pi := by
  simpa using nuttall_bouwkamp_integral_nat 1

/-- At $\nu = 2$, $\int_0^\pi K(t)^2 \, dt = 2\pi$. -/
theorem nuttall_bouwkamp_integral_two :
    (∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t ^ 2) = 2 * Real.pi := by
  have h := nuttall_bouwkamp_integral_nat 2
  norm_num [Nat.factorial] at h ⊢
  linarith

/-- At $\nu = 1 / 2$, $\int_0^\pi K(t)^{1/2} \, dt = \sqrt{2\pi}$. -/
theorem nuttall_bouwkamp_integral_one_half :
    (∫ t in (0 : ℝ)..Real.pi, nuttallBouwkampKernel t ^ (1 / 2 : ℝ)) =
      Real.sqrt (2 * Real.pi) := by
  rw [nuttall_bouwkamp_integral_kernel (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hG : Real.Gamma (1 + (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hrpow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
  rw [hG, hrpow, Real.sqrt_mul zero_le_two]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrtpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [hsqrt2_pos.ne', hsqrtpi_pos.ne']
  nlinarith [hsq2, hsqpi]

end Papers.arxiv_2012_02480
