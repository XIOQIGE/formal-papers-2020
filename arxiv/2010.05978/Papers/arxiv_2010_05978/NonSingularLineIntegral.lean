module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex H. Barnett, "Efficient high-order
   accurate Fresnel diffraction via areal quadrature and the nonuniform FFT", arXiv:2010.05978
   (v2), https://arxiv.org/abs/2010.05978. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import Mathlib.Analysis.Calculus.DSlope
public import Papers.arxiv_2010_05978.DilationQuadrature
public import Papers.arxiv_2010_05978.EdgeIntegrals

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ClusterPt
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# Non-Singular Line Integral (NSLI) Formulation and Floating-Point Error Analysis

This module formalizes Appendix A.2 of `arXiv:2010.05978v2`
(`paper_resub.tex`, lines 1465–1590) under standard Lean axioms:

1. **Geometric shadow winding integral (Eq. `(21)`, lines 1492–1495)**:
   `nsliGeomIntegrand`, `nsliGeomIntegral`, and `nsliGeomIntegral_eq_geometricShadow`, proving
   that $\frac{1}{2\pi}\int_{\partial\Omega} \frac{\mathbf{r} \times d\mathbf{s}}{r^2} =
   \uap_{\mathrm{geom}}(w)$ for any positively oriented closed absolutely continuous Jordan curve
   and off-boundary target $w \notin \partial\Omega$.
2. **Desingularized NSLI radial factor, entire smoothness, and uniform bounds (lines 1498–1509)**:
   `nsliRadialFactor` defined via `dslope`, `nsliRadialFactor_of_ne_zero`,
   `nsliRadialFactor_zero`, `contDiff_nsliRadialFactor`, `norm_nsliRadialFactor_le`,
   `nsliFluxCoeff`, `nsliVecReX`, `nsliVecReY`, `nsliVecImX`, `nsliVecImY`, `nsliIntegrand`,
   `nsliLineIntegral`, `contDiff_nsliVec`, and `norm_nsliFluxCoeff_mul_sub_le`.
3. **Global divergence identity and Main NSLI Theorem (Eq. `(22)`, lines 1498–1508)**:
   `planarDiv_nsliVec_eq` on all of $\mathbb{C}$ (including at $\zeta = w$),
   `fresnelPotential_eq_nsliLineIntegral` for every target $w \in \mathbb{C}$ (interior,
   exterior, and on the boundary $\partial\Omega$), and `fresnelPotential_ball_boundary_eq_nsli`.
4. **Discrete 5-line NSLI quadrature and zero-guard invariance (lines 1517–1523)**:
   `nsliDiscreteQuad`, `nsliDiscreteQuadZeroGuard`, and `nsliDiscreteQuadZeroGuard_eq`.
5. **IEEE-754 floating-point forward error analysis: uniform $O(\varepsilon_{\mathrm{mach}}^{3/4})$
   bound (lines 1530–1561)**:
   `nsli_imag_part_forward_error_le`, `rnBinade_one_sub_eq_one_of_le`, `rnBinade_cos_eq_one_of_le`,
   `nsli_real_part_small_r_error_le`, `nsli_real_part_large_r_error_le`,
   `nsli_real_part_uniform_error_le`, `nsli_real_part_binary64_uniform_error_le`,
   `abs_cross2D_sub_le_norm_mul_norm`, `nsli_node_imag_part_forward_error_le`,
   `nsli_node_real_part_uniform_error_le`, and `nsli_node_binary64_forward_error_le`.
6. **Deep-shadow Remark `7` (lines 1572–1590)**:
   `occulter_cash_vs_nsli_shadow_error`, `hybridLineIntegral`, and
   `hybridLineIntegral_eq_nsliLineIntegral`.

## Main declarations

- `Papers.arxiv_2010_05978.nsliGeomIntegrand`, `Papers.arxiv_2010_05978.nsliGeomIntegral`,
  `Papers.arxiv_2010_05978.nsliGeomIntegral_eq_geometricShadow`
- `Papers.arxiv_2010_05978.nsliRadialFactor`,
  `Papers.arxiv_2010_05978.nsliRadialFactor_of_ne_zero`,
  `Papers.arxiv_2010_05978.nsliRadialFactor_zero`,
  `Papers.arxiv_2010_05978.contDiff_nsliRadialFactor`,
  `Papers.arxiv_2010_05978.norm_nsliRadialFactor_le`,
  `Papers.arxiv_2010_05978.nsliFluxCoeff`, `Papers.arxiv_2010_05978.nsliVecReX`,
  `Papers.arxiv_2010_05978.nsliVecReY`, `Papers.arxiv_2010_05978.nsliVecImX`,
  `Papers.arxiv_2010_05978.nsliVecImY`, `Papers.arxiv_2010_05978.nsliIntegrand`,
  `Papers.arxiv_2010_05978.nsliLineIntegral`, `Papers.arxiv_2010_05978.contDiff_nsliVec`,
  `Papers.arxiv_2010_05978.norm_nsliFluxCoeff_mul_sub_le`
- `Papers.arxiv_2010_05978.planarDiv_nsliVec_eq`,
  `Papers.arxiv_2010_05978.fresnelPotential_eq_nsliLineIntegral`,
  `Papers.arxiv_2010_05978.fresnelPotential_ball_boundary_eq_nsli`
- `Papers.arxiv_2010_05978.nsliDiscreteQuad`,
  `Papers.arxiv_2010_05978.nsliDiscreteQuadZeroGuard`,
  `Papers.arxiv_2010_05978.nsliDiscreteQuadZeroGuard_eq`
- `Papers.arxiv_2010_05978.nsli_imag_part_forward_error_le`,
  `Papers.arxiv_2010_05978.rnBinade_cos_eq_one_of_le`,
  `Papers.arxiv_2010_05978.nsli_real_part_small_r_error_le`,
  `Papers.arxiv_2010_05978.nsli_real_part_large_r_error_le`,
  `Papers.arxiv_2010_05978.nsli_real_part_uniform_error_le`,
  `Papers.arxiv_2010_05978.nsli_real_part_binary64_uniform_error_le`,
  `Papers.arxiv_2010_05978.abs_cross2D_sub_le_norm_mul_norm`,
  `Papers.arxiv_2010_05978.nsli_node_imag_part_forward_error_le`,
  `Papers.arxiv_2010_05978.nsli_node_real_part_uniform_error_le`,
  `Papers.arxiv_2010_05978.nsli_node_binary64_forward_error_le`
- `Papers.arxiv_2010_05978.occulter_cash_vs_nsli_shadow_error`,
  `Papers.arxiv_2010_05978.hybridLineIntegral`,
  `Papers.arxiv_2010_05978.hybridLineIntegral_eq_nsliLineIntegral`

## Source correspondence

In `paper_resub.tex` (`arXiv:2010.05978v2`):
- Appendix A.2, Eq. `(21)` (lines 1492–1495): `nsliGeomIntegrand`,
  `nsliGeomIntegral`, `nsliGeomIntegral_eq_geometricShadow`.
- Appendix A.2, Eq. `(22)` (lines 1498–1509): `nsliRadialFactor`,
  `nsliRadialFactor_of_ne_zero`, `nsliRadialFactor_zero`, `contDiff_nsliRadialFactor`,
  `norm_nsliRadialFactor_le`, `nsliFluxCoeff`, `nsliVecReX`, `nsliVecReY`, `nsliVecImX`,
  `nsliVecImY`, `nsliIntegrand`, `nsliLineIntegral`, `contDiff_nsliVec`,
  `norm_nsliFluxCoeff_mul_sub_le`, `planarDiv_nsliVec_eq`,
  `fresnelPotential_eq_nsliLineIntegral`, `fresnelPotential_ball_boundary_eq_nsli`.
- Appendix A.2, MATLAB listing (lines 1517–1523): `nsliDiscreteQuad`,
  `nsliDiscreteQuadZeroGuard`, `nsliDiscreteQuadZeroGuard_eq`.
- Appendix A.2, forward error analysis (lines 1530–1561): `nsli_imag_part_forward_error_le`,
  `rnBinade_one_sub_eq_one_of_le`, `rnBinade_cos_eq_one_of_le`,
  `nsli_real_part_small_r_error_le`, `nsli_real_part_large_r_error_le`,
  `nsli_real_part_uniform_error_le`, `nsli_real_part_binary64_uniform_error_le`,
  `abs_cross2D_sub_le_norm_mul_norm`, `nsli_node_imag_part_forward_error_le`,
  `nsli_node_real_part_uniform_error_le`, `nsli_node_binary64_forward_error_le`.
- Appendix A.2, Remark `7` (lines 1572–1590): `occulter_cash_vs_nsli_shadow_error`,
  `hybridLineIntegral`, `hybridLineIntegral_eq_nsliLineIntegral`.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Metric
open scoped Topology Real

namespace Papers.arxiv_2010_05978

/-! ### 1. Geometric shadow winding integral Eq. `(21)` -/

/-- Geometric optics angular boundary integrand
$\frac{1}{2\pi} \frac{\mathbf{r} \times \gamma'(t)}{r^2}$ where $\mathbf{r} = \gamma(t) - w$
(Appendix A.2, Eq. `(21)`). -/
def nsliGeomIntegrand (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ((((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ) /
      (Complex.normSq (γ t - w) : ℂ))

theorem nsliGeomIntegrand_def (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    nsliGeomIntegrand w γ t =
      (1 / (2 * Real.pi : ℂ)) *
        ((((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ) /
          (Complex.normSq (γ t - w) : ℂ)) := by rfl

@[simp, grind =]
theorem nsliGeomIntegrand_apply (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    nsliGeomIntegrand w γ t =
      (1 / (2 * Real.pi : ℂ)) *
        ((((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ) /
          (Complex.normSq (γ t - w) : ℂ)) := by rfl

/-- Geometric optics boundary line integral
$\frac{1}{2\pi} \int_{\partial\Omega} \frac{\mathbf{r} \times d\mathbf{s}}{r^2}$
(Appendix A.2, Eq. `(21)`). -/
def nsliGeomIntegral (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) : ℂ :=
  ∫ t in a..b, nsliGeomIntegrand w γ t

theorem nsliGeomIntegral_def (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    nsliGeomIntegral γ a b w = ∫ t in a..b, nsliGeomIntegrand w γ t := by rfl

@[simp, grind =]
theorem nsliGeomIntegral_apply (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    nsliGeomIntegral γ a b w = ∫ t in a..b, nsliGeomIntegrand w γ t := by rfl

private lemma nsliGeomIntegrand_eq_re_cauchy (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    nsliGeomIntegrand w γ t =
      ((((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((γ t - w)⁻¹ * deriv γ t)).re : ℝ) : ℂ) := by
  rw [nsliGeomIntegrand_apply]
  set r : ℂ := γ t - w
  set ds : ℂ := deriv γ t
  set nsq : ℝ := Complex.normSq r
  have hre_cauchy :
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (r⁻¹ * ds)).re =
        (1 / (2 * Real.pi)) * ((r.re * ds.im - r.im * ds.re) / nsq) := by
    have hinv : r⁻¹ = ((r.re / nsq : ℝ) : ℂ) + ((-r.im / nsq : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.inv_re, nsq]
      · simp [Complex.inv_im, nsq]
    have hpref : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ =
        ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.inv_re]
      · simp [Complex.inv_im]
    rw [hpref, hinv]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_sub]
    ring
  rw [hre_cauchy]
  push_cast
  ring

private lemma nsliGeomIntegral_eq_re_windingNumber {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) {w : ℂ} (hw : w ∉ γ '' Set.uIcc a b) :
    nsliGeomIntegral γ a b w =
      (((TauCeti.Contour.windingNumber γ a b w).re : ℝ) : ℂ) := by
  have hoff : ∀ t ∈ Set.uIcc a b, γ t ≠ w := fun t ht htw ↦ hw ⟨t, ht, htw⟩
  have hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hinv_int : IntervalIntegrable (fun t ↦ (γ t - w)⁻¹ * deriv γ t) volume a b :=
    TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn hoff hderiv_int
  have hcauchy_int : IntervalIntegrable
      (fun t ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((γ t - w)⁻¹ * deriv γ t)) volume a b :=
    hinv_int.const_mul _
  have hre_int : IntervalIntegrable
      (fun t ↦ ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((γ t - w)⁻¹ * deriv γ t)).re) volume a b :=
    ⟨Complex.reCLM.integrable_comp hcauchy_int.1, Complex.reCLM.integrable_comp hcauchy_int.2⟩
  have hw_eq := TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ.continuousOn hoff hinv_int
  rw [nsliGeomIntegral_apply]
  simp_rw [nsliGeomIntegrand_eq_re_cauchy]
  rw [← Complex.ofRealCLM_apply]
  have h1 := Complex.ofRealCLM.intervalIntegral_comp_comm hre_int
  have h2 := Complex.reCLM.intervalIntegral_comp_comm hcauchy_int
  simp only [Complex.ofRealCLM_apply, Complex.reCLM_apply] at h1 h2 ⊢
  rw [h1, h2, intervalIntegral.integral_const_mul, ← hw_eq]

/-- **Geometric shadow winding theorem** (Appendix A.2, Eq. `(21)`, lines 1492–1495): for any
positively oriented closed absolutely continuous Jordan curve $\gamma$ on $[a, b]$ bounding
$\Omega = \mathrm{filledHull}(\Gamma) \setminus \Gamma$ and any off-boundary target
$w \notin \Gamma$,
$\frac{1}{2\pi} \int_{\partial\Omega} \frac{\mathbf{r} \times d\mathbf{s}}{r^2} =
\uap_{\mathrm{geom}}(w)$. -/
theorem nsliGeomIntegral_eq_geometricShadow {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Set.Ico a b)) (hsign : TauCeti.Contour.jordanSign γ a b = 1)
    {w : ℂ} (hw : w ∉ γ '' Set.uIcc a b) :
    let Ω := TauCeti.filledHull (γ '' Set.uIcc a b) \ (γ '' Set.uIcc a b)
    nsliGeomIntegral γ a b w = geometricShadow Ω w := by
  intro Ω
  rw [nsliGeomIntegral_eq_re_windingNumber hγ hw]
  by_cases hwΩ : w ∈ Ω
  · have hw1 : TauCeti.Contour.windingNumber γ a b w = 1 := by
      rw [hγ.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hclosed hinj hwΩ, hsign]
      simp
    rw [hw1, Complex.one_re, Complex.ofReal_one, geometricShadow_of_mem hwΩ]
  · have hwFH : w ∉ TauCeti.filledHull (γ '' Set.uIcc a b) := fun h ↦ hwΩ ⟨h, hw⟩
    have hw0 : TauCeti.Contour.windingNumber γ a b w = 0 :=
      hγ.windingNumber_eq_zero_of_notMem_filledHull hclosed hwFH
    rw [hw0, Complex.zero_re, Complex.ofReal_zero, geometricShadow_of_notMem hwΩ]

/-! ### 2. Desingularized NSLI radial factor, smoothness, and uniform bounds -/

/-- Desingularized NSLI radial factor
$f(r^2) = \frac{1 - e^{\frac{i\pi}{\lambda z} r^2}}{r^2}$ ($r^2 \ne 0$), extended smoothly to
$f(0) = -\frac{i\pi}{\lambda z}$ via `dslope` (Appendix A.2, Eq. `(22)`, lines 1498–1509). -/
def nsliRadialFactor (lam z r2 : ℝ) : ℂ :=
  -dslope (fun u : ℂ ↦ Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * u)) 0 (r2 : ℂ)

theorem nsliRadialFactor_def (lam z r2 : ℝ) :
    nsliRadialFactor lam z r2 =
      -dslope (fun u : ℂ ↦ Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * u))
        0 (r2 : ℂ) := by rfl

@[simp, grind =]
theorem nsliRadialFactor_apply (lam z r2 : ℝ) :
    nsliRadialFactor lam z r2 =
      -dslope (fun u : ℂ ↦ Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * u))
        0 (r2 : ℂ) := by rfl

/-- Evaluation of `nsliRadialFactor` away from the removable singularity `r2 = 0`. -/
theorem nsliRadialFactor_of_ne_zero {lam z r2 : ℝ} (hr2 : r2 ≠ 0) :
    nsliRadialFactor lam z r2 =
      (1 - Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (r2 : ℂ))) / (r2 : ℂ) := by
  have hr2C : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2
  rw [nsliRadialFactor_apply, dslope_of_ne _ hr2C, slope_def_field]
  simp only [mul_zero, Complex.exp_zero, sub_zero]
  field_simp [hr2C]
  ring

/-- Removable-singularity value of `nsliRadialFactor` at `r2 = 0`:
$f(0) = -\frac{i\pi}{\lambda z}$. -/
theorem nsliRadialFactor_zero (lam z : ℝ) :
    nsliRadialFactor lam z 0 = -Complex.I * Real.pi / ((lam : ℂ) * z) := by
  set c : ℂ := Complex.I * Real.pi / ((lam : ℂ) * z)
  have hderiv : deriv (fun u : ℂ ↦ Complex.exp (c * u)) 0 = c := by
    have h1 : HasDerivAt (fun u : ℂ ↦ c * u) (c * 1) 0 := (hasDerivAt_id (0 : ℂ)).const_mul c
    simpa using h1.cexp.deriv
  rw [nsliRadialFactor_apply, Complex.ofReal_zero, dslope_same, hderiv]
  dsimp [c]
  ring

/-- **Entire real-analytic smoothness of the NSLI radial factor** (Appendix A.2, lines 1505–1508):
`nsliRadialFactor lam z` is `ContDiff ℝ n` (in particular `ContDiff ℝ ⊤` and `ContDiff ℝ ω`) on all
of $\mathbb{R}$, with zero singularity at $r^2 = 0$. -/
theorem contDiff_nsliRadialFactor (lam z : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nsliRadialFactor lam z) := by
  set c : ℂ := Complex.I * Real.pi / ((lam : ℂ) * z)
  have hg_an : ∀ u : ℂ, AnalyticAt ℂ (fun v : ℂ ↦ Complex.exp (c * v)) u := fun u ↦
    analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)
  have hd_an : ∀ u : ℂ, AnalyticAt ℂ (fun v : ℂ ↦
      -dslope (fun w : ℂ ↦ Complex.exp (c * w)) 0 v) u := fun u ↦
    ((hg_an u).dslope 0).neg
  have hd_cd : ContDiff ℝ n (fun v : ℂ ↦ -dslope (fun w : ℂ ↦ Complex.exp (c * w)) 0 v) :=
    contDiff_iff_contDiffAt.mpr fun u ↦ ((hd_an u).restrictScalars).contDiffAt
  exact hd_cd.comp Complex.ofRealCLM.contDiff

private lemma norm_cexp_real_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) t :=
      ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
    simpa using h1.cexp
  have hcont : Continuous (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) * Complex.I) := by
    fun_prop
  have hftc : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ∫ s in (0 : ℝ)..θ, Complex.exp ((s : ℂ) * Complex.I) * Complex.I := by
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)).symm
  rw [hftc]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) θ,
      ‖Complex.exp ((s : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := by
    intro s _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- **Uniform bound on the NSLI radial factor**: for all $\lambda, z, r^2 \in \mathbb{R}$,
$\|f(r^2)\| \le \frac{\pi}{|\lambda z|}$. -/
theorem norm_nsliRadialFactor_le (lam z r2 : ℝ) :
    ‖nsliRadialFactor lam z r2‖ ≤ Real.pi / |lam * z| := by
  by_cases hκ : lam * z = 0
  · have hκC : (lam : ℂ) * z = 0 := by exact_mod_cast hκ
    have hfun : (fun u : ℂ ↦ Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * u)) =
        fun _ ↦ (1 : ℂ) := by
      ext u; simp [hκC]
    rw [nsliRadialFactor_apply, hfun]
    by_cases hr2 : r2 = 0
    · subst hr2; simp [hκ]
    · rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hr2), slope_def_field]
      simp [hκ]
  · have hκ_pos : 0 < |lam * z| := abs_pos.mpr hκ
    by_cases hr2 : r2 = 0
    · subst hr2
      rw [nsliRadialFactor_zero, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs]
    · rw [nsliRadialFactor_of_ne_zero hr2, norm_div, Complex.norm_real, Real.norm_eq_abs]
      set θ : ℝ := Real.pi / (lam * z) * r2
      have harg : Complex.I * Real.pi / ((lam : ℂ) * z) * (r2 : ℂ) = (θ : ℂ) * Complex.I := by
        dsimp [θ]; push_cast; ring
      rw [harg, ← norm_neg, neg_sub]
      have hnum : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ (Real.pi / |lam * z|) * |r2| := by
        calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
            ≤ |θ| := norm_cexp_real_mul_I_sub_one_le θ
          _ = (Real.pi / |lam * z|) * |r2| := by
              dsimp [θ]
              rw [abs_mul, abs_div, abs_of_pos Real.pi_pos]
      exact (div_le_iff₀ (abs_pos.mpr hr2)).mpr hnum

/-- Scalar radial prefactor $\frac{1}{2\pi} f(\|\zeta - w\|^2)$ of the NSLI vector field. -/
def nsliFluxCoeff (lam z : ℝ) (w ζ : ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * nsliRadialFactor lam z (Complex.normSq (ζ - w))

theorem nsliFluxCoeff_def (lam z : ℝ) (w ζ : ℂ) :
    nsliFluxCoeff lam z w ζ =
      (1 / (2 * Real.pi : ℂ)) * nsliRadialFactor lam z (Complex.normSq (ζ - w)) := by rfl

@[simp, grind =]
theorem nsliFluxCoeff_apply (lam z : ℝ) (w ζ : ℂ) :
    nsliFluxCoeff lam z w ζ =
      (1 / (2 * Real.pi : ℂ)) * nsliRadialFactor lam z (Complex.normSq (ζ - w)) := by rfl

/-- Real part of the $x$-component of the desingularized NSLI vector field. -/
def nsliVecReX (lam z : ℝ) (w ζ : ℂ) : ℝ :=
  (nsliFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).re

theorem nsliVecReX_def (lam z : ℝ) (w ζ : ℂ) :
    nsliVecReX lam z w ζ = (nsliFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).re := by rfl

@[simp, grind =]
theorem nsliVecReX_apply (lam z : ℝ) (w ζ : ℂ) :
    nsliVecReX lam z w ζ = (nsliFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).re := by rfl

/-- Real part of the $y$-component of the desingularized NSLI vector field. -/
def nsliVecReY (lam z : ℝ) (w ζ : ℂ) : ℝ :=
  (nsliFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).re

theorem nsliVecReY_def (lam z : ℝ) (w ζ : ℂ) :
    nsliVecReY lam z w ζ = (nsliFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).re := by rfl

@[simp, grind =]
theorem nsliVecReY_apply (lam z : ℝ) (w ζ : ℂ) :
    nsliVecReY lam z w ζ = (nsliFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).re := by rfl

/-- Imaginary part of the $x$-component of the desingularized NSLI vector field. -/
def nsliVecImX (lam z : ℝ) (w ζ : ℂ) : ℝ :=
  (nsliFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).im

theorem nsliVecImX_def (lam z : ℝ) (w ζ : ℂ) :
    nsliVecImX lam z w ζ = (nsliFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).im := by rfl

@[simp, grind =]
theorem nsliVecImX_apply (lam z : ℝ) (w ζ : ℂ) :
    nsliVecImX lam z w ζ = (nsliFluxCoeff lam z w ζ * ((ζ - w).re : ℂ)).im := by rfl

/-- Imaginary part of the $y$-component of the desingularized NSLI vector field. -/
def nsliVecImY (lam z : ℝ) (w ζ : ℂ) : ℝ :=
  (nsliFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).im

theorem nsliVecImY_def (lam z : ℝ) (w ζ : ℂ) :
    nsliVecImY lam z w ζ = (nsliFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).im := by rfl

@[simp, grind =]
theorem nsliVecImY_apply (lam z : ℝ) (w ζ : ℂ) :
    nsliVecImY lam z w ζ = (nsliFluxCoeff lam z w ζ * ((ζ - w).im : ℂ)).im := by rfl

/-- Desingularized NSLI boundary integrand
$\frac{1}{2\pi} f(r^2) (\mathbf{r} \times \gamma'(t))$
(Appendix A.2, Eq. `(22)`). -/
def nsliIntegrand (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) : ℂ :=
  nsliFluxCoeff lam z w (γ t) *
    ((((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ))

theorem nsliIntegrand_def (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    nsliIntegrand lam z w γ t =
      nsliFluxCoeff lam z w (γ t) *
        ((((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem nsliIntegrand_apply (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    nsliIntegrand lam z w γ t =
      nsliFluxCoeff lam z w (γ t) *
        ((((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ)) := by rfl

/-- Desingularized NSLI boundary line integral over $[a, b]$
(Appendix A.2, Eq. `(22)`). -/
def nsliLineIntegral (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) : ℂ :=
  ∫ t in a..b, nsliIntegrand lam z w γ t

theorem nsliLineIntegral_def (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    nsliLineIntegral lam z γ a b w = ∫ t in a..b, nsliIntegrand lam z w γ t := by rfl

@[simp, grind =]
theorem nsliLineIntegral_apply (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    nsliLineIntegral lam z γ a b w = ∫ t in a..b, nsliIntegrand lam z w γ t := by rfl

private lemma contDiff_normSq_sub_nsli (w : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun ζ : ℂ ↦ Complex.normSq (ζ - w)) := by
  have h1 : ContDiff ℝ n (fun ζ : ℂ ↦ (ζ - w).re * (ζ - w).re + (ζ - w).im * (ζ - w).im) := by
    have hsub : ContDiff ℝ n (fun ζ : ℂ ↦ ζ - w) := contDiff_id.sub contDiff_const
    exact (Complex.reCLM.contDiff.comp hsub |>.mul (Complex.reCLM.contDiff.comp hsub)).add
      (Complex.imCLM.contDiff.comp hsub |>.mul (Complex.imCLM.contDiff.comp hsub))
  convert h1 using 1
  ext ζ; simp [Complex.normSq_apply]

private lemma contDiff_nsliFluxCoeff (lam z : ℝ) (w : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nsliFluxCoeff lam z w) :=
  contDiff_const.mul ((contDiff_nsliRadialFactor lam z).comp (contDiff_normSq_sub_nsli w))

/-- **Global smoothness of the NSLI vector field** (Appendix A.2, lines 1505–1508): all four
spatial components `nsliVecReX`, `nsliVecReY`, `nsliVecImX`, `nsliVecImY` are `ContDiff ℝ n` (in
particular `ContDiff ℝ ⊤` and `ContDiff ℝ 1`) on **all of $\mathbb{C}$**, including at $\zeta = w$.
-/
theorem contDiff_nsliVec (lam z : ℝ) (w : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nsliVecReX lam z w) ∧
      ContDiff ℝ n (nsliVecReY lam z w) ∧
      ContDiff ℝ n (nsliVecImX lam z w) ∧
      ContDiff ℝ n (nsliVecImY lam z w) := by
  have hA := contDiff_nsliFluxCoeff (n := n) lam z w
  have hsub : ContDiff ℝ n (fun ζ : ℂ ↦ ζ - w) := contDiff_id.sub contDiff_const
  have hrx : ContDiff ℝ n (fun ζ : ℂ ↦ ((ζ - w).re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hsub)
  have hry : ContDiff ℝ n (fun ζ : ℂ ↦ ((ζ - w).im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp hsub)
  exact ⟨Complex.reCLM.contDiff.comp (hA.mul hrx),
    Complex.reCLM.contDiff.comp (hA.mul hry),
    Complex.imCLM.contDiff.comp (hA.mul hrx),
    Complex.imCLM.contDiff.comp (hA.mul hry)⟩

/-- **$O(r)$ vanishing bound for the NSLI vector field near $\zeta = w$**:
$\|\mathrm{nsliFluxCoeff}(\lambda, z, w, \zeta) (\zeta - w)\| \le
\frac{\|\zeta - w\|}{2|\lambda z|}$. -/
theorem norm_nsliFluxCoeff_mul_sub_le (lam z : ℝ) (w ζ : ℂ) :
    ‖nsliFluxCoeff lam z w ζ * (ζ - w)‖ ≤ ‖ζ - w‖ / (2 * |lam * z|) := by
  rw [nsliFluxCoeff_apply, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hrad := norm_nsliRadialFactor_le lam z (Complex.normSq (ζ - w))
  have hfac : 1 / (2 * Real.pi) * ‖nsliRadialFactor lam z (Complex.normSq (ζ - w))‖ ≤
      1 / (2 * |lam * z|) := by
    calc 1 / (2 * Real.pi) * ‖nsliRadialFactor lam z (Complex.normSq (ζ - w))‖
        ≤ 1 / (2 * Real.pi) * (Real.pi / |lam * z|) := by gcongr
      _ = 1 / (2 * |lam * z|) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]
  calc 1 / (2 * Real.pi) * ‖nsliRadialFactor lam z (Complex.normSq (ζ - w))‖ * ‖ζ - w‖
      ≤ (1 / (2 * |lam * z|)) * ‖ζ - w‖ := by gcongr
    _ = ‖ζ - w‖ / (2 * |lam * z|) := by ring

/-- Pointwise additive decomposition of `nsliIntegrand` into `nsliGeomIntegrand` and
`cashBoundaryIntegrand` on all of $\mathbb{R}$ (including at $\gamma(t) = w$, where both sides
vanish). -/
theorem nsliIntegrand_eq_geom_add_cash (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    nsliIntegrand lam z w γ t =
      nsliGeomIntegrand w γ t + cashBoundaryIntegrand lam z w γ t := by
  simp only [nsliIntegrand_apply, nsliFluxCoeff_apply, nsliGeomIntegrand_apply,
    cashBoundaryIntegrand_apply, fresnelKernel_def]
  set r : ℂ := γ t - w
  set nsq : ℝ := Complex.normSq r
  set cross : ℝ := r.re * (deriv γ t).im - r.im * (deriv γ t).re
  by_cases hnsq : nsq = 0
  · have hr0 : r = 0 := Complex.normSq_eq_zero.mp hnsq
    have hcross0 : cross = 0 := by simp [cross, hr0]
    simp [hcross0]
  · have hnsqC : (nsq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnsq
    have hnsq_rev : (Complex.normSq (w - γ t) : ℂ) = (nsq : ℂ) := by
      rw [Complex.normSq_eq_norm_sq, norm_sub_rev, ← Complex.normSq_eq_norm_sq]
    rw [nsliRadialFactor_of_ne_zero hnsq, hnsq_rev]
    field_simp [hnsqC]
    ring

/-- Integral decomposition `nsliLineIntegral = nsliGeomIntegral + cashLineIntegral` for any closed
absolutely continuous curve avoiding $w$. -/
theorem nsliLineIntegral_eq_geom_add_cash (lam z : ℝ) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) {w : ℂ} (hw : w ∉ γ '' Set.uIcc a b) :
    nsliLineIntegral lam z γ a b w =
      nsliGeomIntegral γ a b w + cashLineIntegral lam z γ a b w := by
  have hoff : ∀ t ∈ Set.uIcc a b, γ t ≠ w := fun t ht htw ↦ hw ⟨t, ht, htw⟩
  have hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hgeom_int : IntervalIntegrable (nsliGeomIntegrand w γ) volume a b := by
    have hinv_int : IntervalIntegrable
        (fun t ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((γ t - w)⁻¹ * deriv γ t)) volume a b :=
      (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
        hγ.continuousOn hoff hderiv_int).const_mul _
    have hre_int : IntervalIntegrable
        (fun t ↦ (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((γ t - w)⁻¹ * deriv γ t)).re : ℝ))
        volume a b :=
      ⟨Complex.reCLM.integrable_comp hinv_int.1, Complex.reCLM.integrable_comp hinv_int.2⟩
    have hceq : nsliGeomIntegrand w γ = fun t ↦
        ((((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((γ t - w)⁻¹ * deriv γ t)).re : ℝ) : ℂ) :=
      funext (nsliGeomIntegrand_eq_re_cauchy w γ)
    rw [hceq]
    exact ⟨Complex.ofRealCLM.integrable_comp hre_int.1,
      Complex.ofRealCLM.integrable_comp hre_int.2⟩
  have hnsli_int : IntervalIntegrable (nsliIntegrand lam z w γ) volume a b := by
    have hcont : ContinuousOn (fun t ↦ nsliFluxCoeff lam z w (γ t)) (Set.uIcc a b) :=
      (contDiff_nsliFluxCoeff (n := 1) lam z w).continuous.comp_continuousOn hγ.continuousOn
    have hcross_int : IntervalIntegrable
        (fun t ↦ ((((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ)))
        volume a b := by
      have hre_g : IntervalIntegrable (fun t ↦ (deriv γ t).re) volume a b :=
        ⟨Complex.reCLM.integrable_comp hderiv_int.1, Complex.reCLM.integrable_comp hderiv_int.2⟩
      have him_g : IntervalIntegrable (fun t ↦ (deriv γ t).im) volume a b :=
        ⟨Complex.imCLM.integrable_comp hderiv_int.1, Complex.imCLM.integrable_comp hderiv_int.2⟩
      have hcr1 : ContinuousOn (fun t ↦ (γ t - w).re) (Set.uIcc a b) :=
        Complex.continuous_re.comp_continuousOn (hγ.continuousOn.sub continuousOn_const)
      have hcr2 : ContinuousOn (fun t ↦ (γ t - w).im) (Set.uIcc a b) :=
        Complex.continuous_im.comp_continuousOn (hγ.continuousOn.sub continuousOn_const)
      have hreal : IntervalIntegrable
          (fun t ↦ (γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re) volume a b :=
        (him_g.continuousOn_mul hcr1).sub (hre_g.continuousOn_mul hcr2)
      exact ⟨Complex.ofRealCLM.integrable_comp hreal.1,
        Complex.ofRealCLM.integrable_comp hreal.2⟩
    have hmul := hcross_int.continuousOn_mul hcont
    have heq_fn : nsliIntegrand lam z w γ = fun t ↦
        nsliFluxCoeff lam z w (γ t) *
          ((((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ)) :=
      funext (nsliIntegrand_apply lam z w γ)
    rw [heq_fn]
    exact hmul
  have hcash_int : IntervalIntegrable (cashBoundaryIntegrand lam z w γ) volume a b := by
    have heq : cashBoundaryIntegrand lam z w γ =
        fun t ↦ nsliIntegrand lam z w γ t - nsliGeomIntegrand w γ t := by
      ext t; rw [nsliIntegrand_eq_geom_add_cash]; ring
    rw [heq]
    exact hnsli_int.sub hgeom_int
  rw [nsliLineIntegral_apply, nsliGeomIntegral_apply, cashLineIntegral_apply]
  simp_rw [nsliIntegrand_eq_geom_add_cash]
  exact intervalIntegral.integral_add hgeom_int hcash_int

/-! ### 3. Global divergence identity and Main NSLI Theorem Eq. `(22)` -/

private lemma hasFDerivAt_normSq_sub_geom (w ζ : ℂ) :
    HasFDerivAt (fun u : ℂ ↦ Complex.normSq (u - w))
      ((2 * (ζ - w).re) • Complex.reCLM + (2 * (ζ - w).im) • Complex.imCLM) ζ := by
  have hsub : HasFDerivAt (fun u : ℂ ↦ u - w) (ContinuousLinearMap.id ℝ ℂ) ζ :=
    (hasFDerivAt_id ζ).sub_const w
  have hre : HasFDerivAt (fun u : ℂ ↦ (u - w).re) Complex.reCLM ζ :=
    Complex.reCLM.hasFDerivAt.comp ζ hsub
  have him : HasFDerivAt (fun u : ℂ ↦ (u - w).im) Complex.imCLM ζ :=
    Complex.imCLM.hasFDerivAt.comp ζ hsub
  have hsq : HasFDerivAt (fun u : ℂ ↦ (u - w).re * (u - w).re + (u - w).im * (u - w).im)
      (((ζ - w).re • Complex.reCLM + (ζ - w).re • Complex.reCLM) +
        ((ζ - w).im • Complex.imCLM + (ζ - w).im • Complex.imCLM)) ζ :=
    (hre.mul hre).add (him.mul him)
  have heq : (fun u : ℂ ↦ Complex.normSq (u - w)) =
      fun u : ℂ ↦ (u - w).re * (u - w).re + (u - w).im * (u - w).im := by
    ext u; simp [Complex.normSq_apply]
  rw [heq]
  exact (congrArg (HasFDerivAt _ · ζ) (by ext v; simp; ring)).mpr hsq

private lemma planarDiv_radial_geom_eq_zero {w ζ : ℂ} (hζ : ζ ≠ w) :
    PaperLib.Green.planarDiv
      (fun u : ℂ ↦ (1 / (2 * Real.pi)) / Complex.normSq (u - w) * (u - w).re)
      (fun u : ℂ ↦ (1 / (2 * Real.pi)) / Complex.normSq (u - w) * (u - w).im) ζ = 0 := by
  set r : ℂ := ζ - w
  set φ : ℝ := Complex.normSq r
  have hφ_ne : φ ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hζ)).ne'
  let Lφ : ℂ →L[ℝ] ℝ := (2 * r.re) • Complex.reCLM + (2 * r.im) • Complex.imCLM
  have hφ_fd : HasFDerivAt (fun u : ℂ ↦ Complex.normSq (u - w)) Lφ ζ :=
    hasFDerivAt_normSq_sub_geom w ζ
  have hinv_fd : HasFDerivAt (fun u : ℂ ↦ (Complex.normSq (u - w))⁻¹)
      (-(φ ^ 2)⁻¹ • Lφ) ζ := by
    have hinvR : HasFDerivAt (fun x : ℝ ↦ x⁻¹)
        (ContinuousLinearMap.toSpanSingleton ℝ (-(φ ^ 2)⁻¹))
        (Complex.normSq (ζ - w)) := by
      simpa [φ, r] using hasFDerivAt_inv hφ_ne
    have hclm : -(φ ^ 2)⁻¹ • Lφ =
        (ContinuousLinearMap.toSpanSingleton ℝ (-(φ ^ 2)⁻¹)).comp Lφ := by
      ext v; simp; ring
    rw [hclm]
    exact hinvR.comp ζ hφ_fd
  have hg_fd : HasFDerivAt (fun u : ℂ ↦ (1 / (2 * Real.pi)) / Complex.normSq (u - w))
      ((1 / (2 * Real.pi)) • (-(φ ^ 2)⁻¹ • Lφ)) ζ := by
    simpa [div_eq_mul_inv] using hinv_fd.const_mul (1 / (2 * Real.pi))
  have hsub : HasFDerivAt (fun u : ℂ ↦ u - w) (ContinuousLinearMap.id ℝ ℂ) ζ :=
    (hasFDerivAt_id ζ).sub_const w
  have hrx_fd : HasFDerivAt (fun u : ℂ ↦ (u - w).re)
      (Complex.reCLM.comp (ContinuousLinearMap.id ℝ ℂ)) ζ :=
    Complex.reCLM.hasFDerivAt.comp ζ hsub
  have hry_fd : HasFDerivAt (fun u : ℂ ↦ (u - w).im)
      (Complex.imCLM.comp (ContinuousLinearMap.id ℝ ℂ)) ζ :=
    Complex.imCLM.hasFDerivAt.comp ζ hsub
  have hX_fd : fderiv ℝ
      (fun u : ℂ ↦ (1 / (2 * Real.pi)) / Complex.normSq (u - w) * (u - w).re) ζ =
      ((1 / (2 * Real.pi)) / Complex.normSq (ζ - w)) •
        (Complex.reCLM.comp (ContinuousLinearMap.id ℝ ℂ)) +
      (ζ - w).re • ((1 / (2 * Real.pi)) • (-(φ ^ 2)⁻¹ • Lφ)) := (hg_fd.mul hrx_fd).fderiv
  have hY_fd : fderiv ℝ
      (fun u : ℂ ↦ (1 / (2 * Real.pi)) / Complex.normSq (u - w) * (u - w).im) ζ =
      ((1 / (2 * Real.pi)) / Complex.normSq (ζ - w)) •
        (Complex.imCLM.comp (ContinuousLinearMap.id ℝ ℂ)) +
      (ζ - w).im • ((1 / (2 * Real.pi)) • (-(φ ^ 2)⁻¹ • Lφ)) := (hg_fd.mul hry_fd).fderiv
  rw [PaperLib.Green.planarDiv_apply, hX_fd, hY_fd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Lφ]
  have hφ_id : r.re ^ 2 + r.im ^ 2 = φ := by simp [φ, Complex.normSq_apply, sq]
  calc ((1 / (2 * Real.pi)) / φ + r.re * ((1 / (2 * Real.pi)) * (-(φ ^ 2)⁻¹ * (2 * r.re)))) +
        ((1 / (2 * Real.pi)) / φ + r.im * ((1 / (2 * Real.pi)) * (-(φ ^ 2)⁻¹ * (2 * r.im))))
      = (2 * (1 / (2 * Real.pi)) / φ ^ 2) * (φ - (r.re ^ 2 + r.im ^ 2)) := by
          field_simp [hφ_ne]; ring
    _ = 0 := by rw [hφ_id]; ring

private lemma planarDiv_nsliVec_eq_of_ne {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0) {w ζ : ℂ}
    (hζ : ζ ≠ w) :
    (PaperLib.Green.planarDiv (nsliVecReX lam z w) (nsliVecReY lam z w) ζ : ℂ) +
      Complex.I *
        (PaperLib.Green.planarDiv (nsliVecImX lam z w) (nsliVecImY lam z w) ζ : ℂ) =
      (1 / (Complex.I * lam * z)) * fresnelKernel lam z w ζ := by
  let gX : ℂ → ℝ := fun u ↦ (1 / (2 * Real.pi)) / Complex.normSq (u - w) * (u - w).re
  let gY : ℂ → ℝ := fun u ↦ (1 / (2 * Real.pi)) / Complex.normSq (u - w) * (u - w).im
  have hnsd : ({w}ᶜ : Set ℂ) ∈ 𝓝 ζ := isOpen_compl_singleton.mem_nhds hζ
  have heqReX : nsliVecReX lam z w =ᶠ[𝓝 ζ] fun u ↦ gX u + fresnelVecReX lam z w u := by
    filter_upwards [hnsd] with u hu
    have hnsq : Complex.normSq (u - w) ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hu)).ne'
    simp only [nsliVecReX_apply, nsliFluxCoeff_apply, nsliRadialFactor_of_ne_zero hnsq, gX,
      fresnelVecReX_apply, fresnelFluxCoeff_apply, fresnelKernel_def]
    have hnsq_rev : (Complex.normSq (w - u) : ℂ) = (Complex.normSq (u - w) : ℂ) := by
      rw [Complex.normSq_eq_norm_sq, norm_sub_rev, ← Complex.normSq_eq_norm_sq]
    rw [hnsq_rev]
    have hsplit : (1 / (2 * Real.pi : ℂ)) *
        ((1 - Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (Complex.normSq (u - w) : ℂ))) /
          (Complex.normSq (u - w) : ℂ)) * ((u - w).re : ℂ) =
        (((1 / (2 * Real.pi)) / Complex.normSq (u - w) * (u - w).re : ℝ) : ℂ) +
          (-1 / (2 * Real.pi : ℂ)) / (Complex.normSq (u - w) : ℂ) *
            Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (Complex.normSq (u - w) : ℂ)) *
            ((u - w).re : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.add_re, Complex.ofReal_re]
  have heqReY : nsliVecReY lam z w =ᶠ[𝓝 ζ] fun u ↦ gY u + fresnelVecReY lam z w u := by
    filter_upwards [hnsd] with u hu
    have hnsq : Complex.normSq (u - w) ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hu)).ne'
    simp only [nsliVecReY_apply, nsliFluxCoeff_apply, nsliRadialFactor_of_ne_zero hnsq, gY,
      fresnelVecReY_apply, fresnelFluxCoeff_apply, fresnelKernel_def]
    have hnsq_rev : (Complex.normSq (w - u) : ℂ) = (Complex.normSq (u - w) : ℂ) := by
      rw [Complex.normSq_eq_norm_sq, norm_sub_rev, ← Complex.normSq_eq_norm_sq]
    rw [hnsq_rev]
    have hsplit : (1 / (2 * Real.pi : ℂ)) *
        ((1 - Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (Complex.normSq (u - w) : ℂ))) /
          (Complex.normSq (u - w) : ℂ)) * ((u - w).im : ℂ) =
        (((1 / (2 * Real.pi)) / Complex.normSq (u - w) * (u - w).im : ℝ) : ℂ) +
          (-1 / (2 * Real.pi : ℂ)) / (Complex.normSq (u - w) : ℂ) *
            Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (Complex.normSq (u - w) : ℂ)) *
            ((u - w).im : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.add_re, Complex.ofReal_re]
  have heqImX : nsliVecImX lam z w =ᶠ[𝓝 ζ] fresnelVecImX lam z w := by
    filter_upwards [hnsd] with u hu
    have hnsq : Complex.normSq (u - w) ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hu)).ne'
    simp only [nsliVecImX_apply, nsliFluxCoeff_apply, nsliRadialFactor_of_ne_zero hnsq,
      fresnelVecImX_apply, fresnelFluxCoeff_apply, fresnelKernel_def]
    have hnsq_rev : (Complex.normSq (w - u) : ℂ) = (Complex.normSq (u - w) : ℂ) := by
      rw [Complex.normSq_eq_norm_sq, norm_sub_rev, ← Complex.normSq_eq_norm_sq]
    rw [hnsq_rev]
    have hsplit : (1 / (2 * Real.pi : ℂ)) *
        ((1 - Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (Complex.normSq (u - w) : ℂ))) /
          (Complex.normSq (u - w) : ℂ)) * ((u - w).re : ℂ) =
        (((1 / (2 * Real.pi)) / Complex.normSq (u - w) * (u - w).re : ℝ) : ℂ) +
          (-1 / (2 * Real.pi : ℂ)) / (Complex.normSq (u - w) : ℂ) *
            Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (Complex.normSq (u - w) : ℂ)) *
            ((u - w).re : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.add_im, Complex.ofReal_im, zero_add]
  have heqImY : nsliVecImY lam z w =ᶠ[𝓝 ζ] fresnelVecImY lam z w := by
    filter_upwards [hnsd] with u hu
    have hnsq : Complex.normSq (u - w) ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hu)).ne'
    simp only [nsliVecImY_apply, nsliFluxCoeff_apply, nsliRadialFactor_of_ne_zero hnsq,
      fresnelVecImY_apply, fresnelFluxCoeff_apply, fresnelKernel_def]
    have hnsq_rev : (Complex.normSq (w - u) : ℂ) = (Complex.normSq (u - w) : ℂ) := by
      rw [Complex.normSq_eq_norm_sq, norm_sub_rev, ← Complex.normSq_eq_norm_sq]
    rw [hnsq_rev]
    have hsplit : (1 / (2 * Real.pi : ℂ)) *
        ((1 - Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (Complex.normSq (u - w) : ℂ))) /
          (Complex.normSq (u - w) : ℂ)) * ((u - w).im : ℂ) =
        (((1 / (2 * Real.pi)) / Complex.normSq (u - w) * (u - w).im : ℝ) : ℂ) +
          (-1 / (2 * Real.pi : ℂ)) / (Complex.normSq (u - w) : ℂ) *
            Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (Complex.normSq (u - w) : ℂ)) *
            ((u - w).im : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.add_im, Complex.ofReal_im, zero_add]
  have hdivRe : PaperLib.Green.planarDiv (nsliVecReX lam z w) (nsliVecReY lam z w) ζ =
      PaperLib.Green.planarDiv (fresnelVecReX lam z w) (fresnelVecReY lam z w) ζ := by
    have hfd_eq : PaperLib.Green.planarDiv (nsliVecReX lam z w) (nsliVecReY lam z w) ζ =
        PaperLib.Green.planarDiv (gX + fresnelVecReX lam z w) (gY + fresnelVecReY lam z w) ζ := by
      simp only [PaperLib.Green.planarDiv_apply]
      rw [heqReX.fderiv_eq, heqReY.fderiv_eq]; rfl
    have hgX_diff : DifferentiableAt ℝ gX ζ := by
      refine DifferentiableAt.mul ?_
        (Complex.reCLM.differentiableAt.comp ζ ((differentiableAt_id).sub_const w))
      exact ((hasFDerivAt_normSq_sub_geom w ζ).differentiableAt.inv
        (Complex.normSq_pos.mpr (sub_ne_zero.mpr hζ)).ne').const_mul _
    have hgY_diff : DifferentiableAt ℝ gY ζ := by
      refine DifferentiableAt.mul ?_
        (Complex.imCLM.differentiableAt.comp ζ ((differentiableAt_id).sub_const w))
      exact ((hasFDerivAt_normSq_sub_geom w ζ).differentiableAt.inv
        (Complex.normSq_pos.mpr (sub_ne_zero.mpr hζ)).ne').const_mul _
    have hsm := contDiffOn_fresnelVec lam z w
    have hfX_diff : DifferentiableAt ℝ (fresnelVecReX lam z w) ζ :=
      hsm.1.differentiableOn one_ne_zero |>.differentiableAt hnsd
    have hfY_diff : DifferentiableAt ℝ (fresnelVecReY lam z w) ζ :=
      hsm.2.1.differentiableOn one_ne_zero |>.differentiableAt hnsd
    rw [hfd_eq, PaperLib.Green.planarDiv_add hgX_diff hgY_diff hfX_diff hfY_diff,
      planarDiv_radial_geom_eq_zero hζ, zero_add]
  have hdivIm : PaperLib.Green.planarDiv (nsliVecImX lam z w) (nsliVecImY lam z w) ζ =
      PaperLib.Green.planarDiv (fresnelVecImX lam z w) (fresnelVecImY lam z w) ζ := by
    simp only [PaperLib.Green.planarDiv_apply]
    rw [heqImX.fderiv_eq, heqImY.fderiv_eq]
  rw [hdivRe, hdivIm]
  exact planarDiv_fresnelVec_eq hlam hz hζ

/-- **Global divergence identity for the NSLI vector field** (Appendix A.2, Eq. `(22)`):
for $\lambda \ne 0$, $z \ne 0$, and **every** $\zeta \in \mathbb{C}$ (including at the target
$\zeta = w$),
$\nabla \cdot \mathbf{F}_{\mathrm{NSLI}}(\zeta) =
\frac{1}{i\lambda z} e^{\frac{i\pi}{\lambda z}\|\zeta - w\|^2}$. -/
theorem planarDiv_nsliVec_eq {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0) (w ζ : ℂ) :
    (PaperLib.Green.planarDiv (nsliVecReX lam z w) (nsliVecReY lam z w) ζ : ℂ) +
      Complex.I *
        (PaperLib.Green.planarDiv (nsliVecImX lam z w) (nsliVecImY lam z w) ζ : ℂ) =
      (1 / (Complex.I * lam * z)) * fresnelKernel lam z w ζ := by
  have hsm := contDiff_nsliVec (n := 2) lam z w
  have hcont_div : ∀ X Y : ℂ → ℝ, ContDiff ℝ 2 X → ContDiff ℝ 2 Y →
      Continuous (PaperLib.Green.planarDiv X Y) := by
    intro X Y hX hY
    have heq : PaperLib.Green.planarDiv X Y =
        fun u ↦ fderiv ℝ X u 1 + fderiv ℝ Y u Complex.I :=
      funext (PaperLib.Green.planarDiv_apply X Y)
    rw [heq]
    exact ((hX.continuous_fderiv (by decide)).clm_apply continuous_const).add
      ((hY.continuous_fderiv (by decide)).clm_apply continuous_const)
  have hLHS_cont : Continuous (fun u : ℂ ↦
      (PaperLib.Green.planarDiv (nsliVecReX lam z w) (nsliVecReY lam z w) u : ℂ) +
        Complex.I *
          (PaperLib.Green.planarDiv (nsliVecImX lam z w) (nsliVecImY lam z w) u : ℂ)) :=
    (Complex.continuous_ofReal.comp (hcont_div _ _ hsm.1 hsm.2.1)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hcont_div _ _ hsm.2.2.1 hsm.2.2.2)))
  have hRHS_cont : Continuous (fun u : ℂ ↦
      (1 / (Complex.I * lam * z)) * fresnelKernel lam z w u) :=
    continuous_const.mul
      ((continuous_fresnelKernel lam z).comp (continuous_const.prodMk continuous_id))
  exact congrFun
    (Continuous.ext_on (dense_compl_singleton w) hLHS_cont hRHS_cont
      fun u hu ↦ planarDiv_nsliVec_eq_of_ne hlam hz hu) ζ

private lemma nsliIntegrand_eq_fluxFun (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    nsliIntegrand lam z w γ t =
      (PaperLib.Green.fluxFun (nsliVecReX lam z w) (nsliVecReY lam z w) γ t : ℂ) +
        Complex.I *
          (PaperLib.Green.fluxFun (nsliVecImX lam z w) (nsliVecImY lam z w) γ t : ℂ) := by
  simp only [nsliIntegrand_apply, PaperLib.Green.fluxFun_apply, nsliVecReX_apply, nsliVecReY_apply,
    nsliVecImX_apply, nsliVecImY_apply]
  set A : ℂ := nsliFluxCoeff lam z w (γ t)
  set rx : ℝ := (γ t - w).re
  set ry : ℝ := (γ t - w).im
  set dx : ℝ := (deriv γ t).re
  set dy : ℝ := (deriv γ t).im
  have hre : ∀ (z₀ : ℂ) (r : ℝ), (z₀ * (r : ℂ)).re = z₀.re * r := fun z₀ r ↦ by simp
  have him : ∀ (z₀ : ℂ) (r : ℝ), (z₀ * (r : ℂ)).im = z₀.im * r := fun z₀ r ↦ by simp
  rw [hre, hre, him, him]
  apply Complex.ext <;> simp <;> ring

/-- **Main NSLI Theorem** (Appendix A.2, Eq. `(22)`, lines 1498–1508): for any positively oriented
closed absolutely continuous Jordan curve $\gamma$ on $[a, b]$ bounding the interior aperture
$\Omega = \mathrm{filledHull}(\Gamma) \setminus \Gamma$ and **every target $w \in \mathbb{C}$
(including $w \in \Omega$, $w \notin \overline{\Omega}$, and $w \in \partial\Omega$)**,
$\uap_\Omega(w) = \frac{1}{2\pi}\int_{\partial\Omega} [1 - e^{\frac{i\pi}{\lambda z}r^2}]
\frac{\mathbf{r}\times d\mathbf{s}}{r^2}$. -/
theorem fresnelPotential_eq_nsliLineIntegral {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Set.Ico a b))
    (hsign : TauCeti.Contour.jordanSign γ a b = 1) (w : ℂ) :
    let Ω := TauCeti.filledHull (γ '' Set.uIcc a b) \ (γ '' Set.uIcc a b)
    fresnelPotential lam z Ω w = nsliLineIntegral lam z γ a b w := by
  intro Ω
  let Γ : Set ℂ := γ '' Set.uIcc a b
  have hΓ_compact : IsCompact Γ := isCompact_uIcc.image_of_continuousOn hγ.continuousOn
  have hΩ_meas : MeasurableSet Ω := hΓ_compact.isClosed.isOpen_filledHull_sdiff.measurableSet
  have hsm := contDiff_nsliVec (n := 1) lam z w
  have hg1 := TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj isOpen_univ
    (Set.subset_univ _) hsm.1.contDiffOn hsm.2.1.contDiffOn
  have hg2 := TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj isOpen_univ
    (Set.subset_univ _) hsm.2.2.1.contDiffOn hsm.2.2.2.contDiffOn
  have h1_int : IntervalIntegrable
      (PaperLib.Green.fluxFun (nsliVecReX lam z w) (nsliVecReY lam z w) γ) volume a b := by
    rw [show PaperLib.Green.fluxFun (nsliVecReX lam z w) (nsliVecReY lam z w) γ =
        fun t ↦ nsliVecReX lam z w (γ t) * (deriv γ t).im -
          nsliVecReY lam z w (γ t) * (deriv γ t).re from
      funext (PaperLib.Green.fluxFun_apply _ _ γ)]
    exact hg1.1
  have h2_int : IntervalIntegrable
      (PaperLib.Green.fluxFun (nsliVecImX lam z w) (nsliVecImY lam z w) γ) volume a b := by
    rw [show PaperLib.Green.fluxFun (nsliVecImX lam z w) (nsliVecImY lam z w) γ =
        fun t ↦ nsliVecImX lam z w (γ t) * (deriv γ t).im -
          nsliVecImY lam z w (γ t) * (deriv γ t).re from
      funext (PaperLib.Green.fluxFun_apply _ _ γ)]
    exact hg2.1
  have hc1 : IntervalIntegrable (fun t ↦
      (PaperLib.Green.fluxFun (nsliVecReX lam z w) (nsliVecReY lam z w) γ t : ℂ)) volume a b :=
    ⟨Complex.ofRealCLM.integrable_comp h1_int.1, Complex.ofRealCLM.integrable_comp h1_int.2⟩
  have hc2 : IntervalIntegrable (fun t ↦
      (PaperLib.Green.fluxFun (nsliVecImX lam z w) (nsliVecImY lam z w) γ t : ℂ)) volume a b :=
    ⟨Complex.ofRealCLM.integrable_comp h2_int.1, Complex.ofRealCLM.integrable_comp h2_int.2⟩
  rw [nsliLineIntegral_apply]
  simp_rw [nsliIntegrand_eq_fluxFun]
  rw [intervalIntegral.integral_add hc1 (hc2.const_mul _), intervalIntegral.integral_const_mul]
  simp_rw [← Complex.ofRealCLM_apply]
  rw [Complex.ofRealCLM.intervalIntegral_comp_comm h1_int,
    Complex.ofRealCLM.intervalIntegral_comp_comm h2_int,
    Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
  simp only [PaperLib.Green.fluxFun_apply]
  rw [hg1.2.2, hg2.2.2]
  simp only [hsign, Int.cast_one, one_mul]
  rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.integral_comp_comm hg1.2.1,
    ← Complex.ofRealCLM.integral_comp_comm hg2.2.1,
    ← integral_const_mul,
    ← integral_add (Complex.ofRealCLM.integrable_comp hg1.2.1)
      ((Complex.ofRealCLM.integrable_comp hg2.2.1).const_mul _),
    fresnelPotential_apply, ← integral_const_mul]
  refine setIntegral_congr_fun hΩ_meas fun ζ _ ↦ ?_
  simpa using (planarDiv_nsliVec_eq hlam hz w ζ).symm

/-- **Boundary non-vacuity instantiation of NSLI (Eq. `(22)`)**: for any `R > 0` and any target
`w : ℂ` — in particular on the boundary `w = (R : ℂ) ∈ ∂B_R(0)` where the classical Cash line
integral (Eq. `(19)`) has a `1 / r^2` singularity — `fresnelPotential` equals `nsliLineIntegral`
around `circleMap 0 R`. -/
theorem fresnelPotential_ball_boundary_eq_nsli {lam z R : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    (hR : 0 < R) (w : ℂ) :
    fresnelPotential lam z (Metric.ball 0 R) w =
      nsliLineIntegral lam z (circleMap 0 R) 0 (2 * Real.pi) w := by
  have hcirc_ac : AbsolutelyContinuousOnInterval (circleMap 0 R) 0 (2 * Real.pi) :=
    TauCeti.absolutelyContinuousOnInterval_circleMap 0 R 0 (2 * Real.pi)
  have hcirc_closed : circleMap 0 R 0 = circleMap 0 R (2 * Real.pi) := by
    simpa using ((periodic_circleMap 0 R) 0).symm
  have hcirc_inj : InjOn (circleMap 0 R) (Set.Ico 0 (2 * Real.pi)) :=
    injOn_circleMap_of_abs_sub_le' hR.ne' (by linarith)
  have hcirc_sign : TauCeti.Contour.jordanSign (circleMap 0 R) 0 (2 * Real.pi) = 1 :=
    TauCeti.Contour.jordanSign_circleMap 0 hR.ne'
  have hcirc_img : circleMap 0 R '' Set.uIcc 0 (2 * Real.pi) = Metric.sphere (0 : ℂ) R := by
    rw [Set.uIcc_of_le Real.two_pi_pos.le]
    apply Set.Subset.antisymm
    · rintro _ ⟨t, _, rfl⟩
      exact circleMap_mem_sphere 0 hR.le t
    · have himg := image_circleMap_Ioc (0 : ℂ) R
      rw [abs_of_pos hR] at himg
      rw [← himg]
      exact Set.image_mono Set.Ioc_subset_Icc_self
  have hcirc_fh : TauCeti.filledHull (circleMap 0 R '' Set.uIcc 0 (2 * Real.pi)) \
      (circleMap 0 R '' Set.uIcc 0 (2 * Real.pi)) = Metric.ball (0 : ℂ) R := by
    rw [hcirc_img, TauCeti.filledHull_sphere 0 hR.le, Metric.closedBall_sdiff_sphere]
  have hnsli := fresnelPotential_eq_nsliLineIntegral hlam hz Real.two_pi_pos hcirc_ac
    hcirc_closed hcirc_inj hcirc_sign w
  dsimp only at hnsli
  rwa [hcirc_fh] at hnsli

/-! ### 4. Discrete 5-line NSLI quadrature rule & `r2 == 0` zero-guard invariance -/

/-- Discrete boundary quadrature approximation of the NSLI formula (Appendix A.2, lines
1517–1523): $\frac{1}{2\pi}\sum_{j \in s} (r_{x,j} w_{y,j} - r_{y,j} w_{x,j}) f(r_j^2)$. -/
def nsliDiscreteQuad {ι : Type*} (s : Finset ι) (lam z : ℝ) (bx wb : ι → ℂ) (w : ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∑ j ∈ s,
      ((((bx j - w).re * (wb j).im - (bx j - w).im * (wb j).re : ℝ) : ℂ)) *
        nsliRadialFactor lam z (Complex.normSq (bx j - w))

theorem nsliDiscreteQuad_def {ι : Type*} (s : Finset ι) (lam z : ℝ) (bx wb : ι → ℂ) (w : ℂ) :
    nsliDiscreteQuad s lam z bx wb w =
      (1 / (2 * Real.pi : ℂ)) *
        ∑ j ∈ s,
          ((((bx j - w).re * (wb j).im - (bx j - w).im * (wb j).re : ℝ) : ℂ)) *
            nsliRadialFactor lam z (Complex.normSq (bx j - w)) := by rfl

@[simp, grind =]
theorem nsliDiscreteQuad_apply {ι : Type*} (s : Finset ι) (lam z : ℝ) (bx wb : ι → ℂ) (w : ℂ) :
    nsliDiscreteQuad s lam z bx wb w =
      (1 / (2 * Real.pi : ℂ)) *
        ∑ j ∈ s,
          ((((bx j - w).re * (wb j).im - (bx j - w).im * (wb j).re : ℝ) : ℂ)) *
            nsliRadialFactor lam z (Complex.normSq (bx j - w)) := by rfl

/-- Zero-guarded discrete NSLI quadrature matching line 4 (`f(r2==0.0) = 0.0`) of the MATLAB
listing in Appendix A.2 (`paper_resub.tex:1521`). -/
def nsliDiscreteQuadZeroGuard {ι : Type*} (s : Finset ι) (lam z : ℝ)
    (bx wb : ι → ℂ) (w : ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∑ j ∈ s,
      ((((bx j - w).re * (wb j).im - (bx j - w).im * (wb j).re : ℝ) : ℂ)) *
        (if Complex.normSq (bx j - w) = 0 then 0
          else nsliRadialFactor lam z (Complex.normSq (bx j - w)))

theorem nsliDiscreteQuadZeroGuard_def {ι : Type*} (s : Finset ι) (lam z : ℝ)
    (bx wb : ι → ℂ) (w : ℂ) :
    nsliDiscreteQuadZeroGuard s lam z bx wb w =
      (1 / (2 * Real.pi : ℂ)) *
        ∑ j ∈ s,
          ((((bx j - w).re * (wb j).im - (bx j - w).im * (wb j).re : ℝ) : ℂ)) *
            (if Complex.normSq (bx j - w) = 0 then 0
              else nsliRadialFactor lam z (Complex.normSq (bx j - w))) := by rfl

@[simp, grind =]
theorem nsliDiscreteQuadZeroGuard_apply {ι : Type*} (s : Finset ι) (lam z : ℝ)
    (bx wb : ι → ℂ) (w : ℂ) :
    nsliDiscreteQuadZeroGuard s lam z bx wb w =
      (1 / (2 * Real.pi : ℂ)) *
        ∑ j ∈ s,
          ((((bx j - w).re * (wb j).im - (bx j - w).im * (wb j).re : ℝ) : ℂ)) *
            (if Complex.normSq (bx j - w) = 0 then 0
              else nsliRadialFactor lam z (Complex.normSq (bx j - w))) := by rfl

/-- **Exact `r2 == 0` zero-guard invariance** (Appendix A.2, line 1521): setting `f = 0` when
`r2 = 0` (when the target `w` coincides with a quadrature node `bx j`) does not change the discrete
sum, because the cross-product weight `(bx j - w) × wb j` vanishes identically at `bx j = w`. -/
theorem nsliDiscreteQuadZeroGuard_eq {ι : Type*} (s : Finset ι) (lam z : ℝ)
    (bx wb : ι → ℂ) (w : ℂ) :
    nsliDiscreteQuadZeroGuard s lam z bx wb w = nsliDiscreteQuad s lam z bx wb w := by
  simp only [nsliDiscreteQuadZeroGuard_apply, nsliDiscreteQuad_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hnsq : Complex.normSq (bx j - w) = 0
  · have hbw : bx j - w = 0 := Complex.normSq_eq_zero.mp hnsq
    simp [hbw]
  · simp [hnsq]

/-! ### 5. IEEE-754 floating-point forward error analysis: `O(ε_mach^(3/4))` bound -/

/-- **Imaginary-part forward error bound** (Appendix A.2, lines 1537–1547): for any rounded
$\hat{r}_2 \ge 0$ and computed $\hat{s}$ satisfying `FloatingPoint.IsFloatRound eps (sin(α r2_hat))`
with $0 \le \mathrm{eps}$, after dividing by $\hat{r}_2$ and multiplying by a cross-product weight
$cw$ with $|cw| \le C_w r$, the error is bounded by $C_w |\alpha| \mathrm{eps} \, r$. -/
theorem nsli_imag_part_forward_error_le {α eps r2_hat s_hat cw Cw r : ℝ}
    (heps : 0 ≤ eps) (hr2 : 0 ≤ r2_hat) (hCw : 0 ≤ Cw) (hr : 0 ≤ r)
    (hcw : |cw| ≤ Cw * r)
    (hs : FloatingPoint.IsFloatRound eps (Real.sin (α * r2_hat)) s_hat) :
    |cw * (-(s_hat / r2_hat)) - cw * (-Real.sin (α * r2_hat) / r2_hat)| ≤
      Cw * |α| * eps * r := by
  rcases eq_or_lt_of_le hr2 with rfl | hr2_pos
  · simp only [div_zero, neg_zero, mul_zero, sub_self, abs_zero]
    positivity
  · have hsub : cw * (-(s_hat / r2_hat)) - cw * (-Real.sin (α * r2_hat) / r2_hat) =
        -(cw * ((s_hat - Real.sin (α * r2_hat)) / r2_hat)) := by ring
    rw [hsub, abs_neg, abs_mul, abs_div, abs_of_pos hr2_pos]
    have hs_err : |s_hat - Real.sin (α * r2_hat)| ≤ eps * |α| * r2_hat := by
      calc |s_hat - Real.sin (α * r2_hat)|
          ≤ eps * |Real.sin (α * r2_hat)| := hs.abs_sub_le
        _ ≤ eps * |α * r2_hat| :=
            mul_le_mul_of_nonneg_left Real.abs_sin_le_abs heps
        _ = eps * |α| * r2_hat := by
            rw [abs_mul, abs_of_pos hr2_pos]; ring
    have hdiv_le : |s_hat - Real.sin (α * r2_hat)| / r2_hat ≤ eps * |α| :=
      (div_le_iff₀ hr2_pos).mpr hs_err
    calc |cw| * (|s_hat - Real.sin (α * r2_hat)| / r2_hat)
        ≤ (Cw * r) * (eps * |α|) := by gcongr
      _ = Cw * |α| * eps * r := by ring

/-- Below-`1` absorption in IEEE-754 round-to-nearest ties-to-even: for precision `2 ≤ p` and
`0 ≤ δ ≤ unitRoundoff p / 2`, `rnBinade p (1 - δ) = 1`. -/
theorem rnBinade_one_sub_eq_one_of_le {p : ℕ} (hp : 2 ≤ p) {δ : ℝ}
    (h0 : 0 ≤ δ) (hδ : δ ≤ FloatingPoint.unitRoundoff p / 2) :
    FloatingPoint.rnBinade p (1 - δ) = 1 := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · simpa using FloatingPoint.rnBinade_one (by omega)
  · set u : ℝ := FloatingPoint.unitRoundoff p
    have hu_pos : 0 < u := FloatingPoint.unitRoundoff_pos p
    have hu_le : u ≤ 1 / 4 := by
      dsimp [u]
      rw [FloatingPoint.unitRoundoff_def]
      calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hlo : (2 : ℝ) ^ (-1 : ℤ) ≤ 1 - δ := by norm_num; linarith
    have hlt1 : 1 - δ < (2 : ℝ) ^ (0 : ℤ) := by norm_num; linarith
    have hx_pos : 0 < 1 - δ := by linarith
    have hexp : FloatingPoint.binadeExponent (1 - δ) = -1 := by
      rw [FloatingPoint.binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos]
      exact ⟨hlo, hlt1⟩
    have hulp : FloatingPoint.binadeUlp p (1 - δ) = u := by
      rw [FloatingPoint.binadeUlp_of_ne_zero p hx_pos.ne', hexp]
      dsimp [u]
      rw [FloatingPoint.unitRoundoff_def]
      congr 1; ring
    have h2p_mul : ((2 ^ p : ℤ) : ℝ) * u = 1 := by
      dsimp [u]
      rw [FloatingPoint.unitRoundoff_def, Int.cast_pow, Int.cast_ofNat,
        ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp
    have hdiff : |(1 - δ) / u - ((2 ^ p : ℤ) : ℝ)| ≤ 1 / 2 := by
      have hdiv : (1 - δ) / u - ((2 ^ p : ℤ) : ℝ) = -(δ / u) := by
        rw [sub_div, show (1 : ℝ) / u = ((2 ^ p : ℤ) : ℝ) by rw [div_eq_iff hu_pos.ne', h2p_mul]]
        ring
      rw [hdiv, abs_neg, abs_of_nonneg (div_nonneg hpos.le hu_pos.le), div_le_iff₀ hu_pos]
      linarith
    have heven : Even ((2 ^ p : ℤ)) := by
      rw [show p = (p - 1) + 1 by omega, pow_succ']
      exact ⟨(2 ^ (p - 1) : ℤ), by ring⟩
    rw [FloatingPoint.rnBinade_of_ne_zero p hx_pos.ne', hulp,
      FloatingPoint.roundEven_eq_of_even_of_abs_sub_le_half heven hdiff, h2p_mul]

/-- Exact cosine absorption to `1` in IEEE-754 round-to-nearest for `|α| * r ^ 2 ≤ √u`. -/
theorem rnBinade_cos_eq_one_of_le {p : ℕ} (hp : 2 ≤ p) {α r : ℝ}
    (hr_small : |α| * r ^ 2 ≤ Real.sqrt (FloatingPoint.unitRoundoff p)) :
    FloatingPoint.rnBinade p (Real.cos (α * r ^ 2)) = 1 := by
  set u : ℝ := FloatingPoint.unitRoundoff p
  set δ : ℝ := 1 - Real.cos (α * r ^ 2)
  have hcos_eq : Real.cos (α * r ^ 2) = 1 - δ := by dsimp [δ]; ring
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith [Real.cos_le_one (α * r ^ 2)]
  have hsq : (α * r ^ 2) ^ 2 ≤ u := by
    have habs_sq : (|α| * r ^ 2) ^ 2 ≤ Real.sqrt u ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity),
        abs_of_nonneg (Real.sqrt_nonneg u)]; exact hr_small)
    rw [Real.sq_sqrt (FloatingPoint.unitRoundoff_pos p).le] at habs_sq
    calc (α * r ^ 2) ^ 2 = (|α| * r ^ 2) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      _ ≤ u := habs_sq
  have hδ_le : δ ≤ u / 2 := by
    dsimp [δ]
    linarith [Real.one_sub_sq_div_two_le_cos (x := α * r ^ 2)]
  rw [hcos_eq]
  exact rnBinade_one_sub_eq_one_of_le hp hδ0 hδ_le

private lemma rnBinade_one_sub_mid_eq {p : ℕ} (hp : 2 ≤ p) {δ : ℝ}
    (hlo_d : FloatingPoint.unitRoundoff p / 2 < δ) (hhi_d : δ ≤ FloatingPoint.unitRoundoff p) :
    FloatingPoint.rnBinade p (1 - δ) = 1 - FloatingPoint.unitRoundoff p := by
  set u : ℝ := FloatingPoint.unitRoundoff p
  have hu_pos : 0 < u := FloatingPoint.unitRoundoff_pos p
  have hu_le : u ≤ 1 / 4 := by
    dsimp [u]; rw [FloatingPoint.unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have h1u_bin : FloatingPoint.IsBinaryFloat p (1 - u) := by
    rw [FloatingPoint.isBinaryFloat_iff]
    refine Or.inr ⟨-1, (2 ^ p : ℤ) - 1, ?_, ?_, ?_⟩
    · have h2p : (2 ^ (p - 1) : ℤ) + 1 ≤ (2 ^ p : ℤ) := by
        have h1 : (2 : ℤ) ≤ (2 ^ (p - 1) : ℤ) := by
          have hpow : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (p - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          simpa using hpow
        have h2 : (2 ^ p : ℤ) = 2 * (2 ^ (p - 1) : ℤ) := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
        omega
      have hpos : (0 : ℤ) ≤ (2 ^ p : ℤ) - 1 := by
        have : (1 : ℤ) ≤ (2 ^ p : ℤ) := one_le_pow₀ (by norm_num)
        omega
      exact_mod_cast (show (2 ^ (p - 1) : ℤ) ≤ ((2 ^ p : ℤ) - 1).natAbs by
        rw [Int.natAbs_of_nonneg hpos]; omega)
    · have hpos : (0 : ℤ) ≤ (2 ^ p : ℤ) - 1 := by
        have : (1 : ℤ) ≤ (2 ^ p : ℤ) := one_le_pow₀ (by norm_num)
        omega
      exact_mod_cast (show (((2 ^ p : ℤ) - 1).natAbs : ℤ) < 2 ^ p by
        rw [Int.natAbs_of_nonneg hpos]; omega)
    · push_cast
      dsimp [u]
      rw [FloatingPoint.unitRoundoff_def, show (0 : ℤ) - (p : ℤ) = -(p : ℤ) by ring,
        sub_mul, one_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp
  have hx_pos : 0 < 1 - δ := by linarith
  have hexp : FloatingPoint.binadeExponent (1 - δ) = -1 := by
    rw [FloatingPoint.binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hulp : FloatingPoint.binadeUlp p (1 - δ) = u := by
    rw [FloatingPoint.binadeUlp_of_ne_zero p hx_pos.ne', hexp]
    dsimp [u]
    rw [FloatingPoint.unitRoundoff_def]
    congr 1; ring
  have hfix := FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (by omega) h1u_bin
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_exp : FloatingPoint.binadeExponent (1 - u) = -1 := by
    rw [FloatingPoint.binadeExponent_eq_iff h1u_pos.ne', abs_of_pos h1u_pos]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  have h1u_ulp : FloatingPoint.binadeUlp p (1 - u) = u := by
    rw [FloatingPoint.binadeUlp_of_ne_zero p h1u_pos.ne', h1u_exp]
    dsimp [u]
    rw [FloatingPoint.unitRoundoff_def]
    congr 1; ring
  rw [FloatingPoint.rnBinade_of_ne_zero p h1u_pos.ne', h1u_ulp] at hfix
  set m : ℤ := FloatingPoint.roundEven ((1 - u) / u)
  have hm_eq : (m : ℝ) = (1 - u) / u := eq_div_of_mul_eq hu_pos.ne' hfix
  have hdiv_sub : (1 - δ) / u - (m : ℝ) = (u - δ) / u := by
    rw [hm_eq]; ring
  have hdist : |(1 - δ) / u - (m : ℝ)| < 1 / 2 := by
    rw [hdiv_sub, abs_of_nonneg (div_nonneg (by linarith) hu_pos.le), div_lt_iff₀ hu_pos]
    linarith
  rw [FloatingPoint.rnBinade_of_ne_zero p hx_pos.ne', hulp,
    FloatingPoint.roundEven_eq_of_abs_sub_lt_half hdist, hfix]

private lemma rpow_three_quarters_identity (α u : ℝ) (hu : 0 ≤ u) :
    |α| ^ ((1 : ℝ) / 2) * (2 * u) ^ ((3 : ℝ) / 4) =
      (|α| ^ ((1 : ℝ) / 2) * ((2 * u) ^ ((1 : ℝ) / 2)) ^ ((3 : ℝ) / 2)) := by
  congr 1
  rw [← Real.rpow_mul (by positivity)]
  norm_num

/-- **Real-part small-`r` regime error bound** (Appendix A.2, lines 1549–1554): for `2 ≤ p`,
$u = \mathrm{unitRoundoff}\ p$, and $|\alpha| r^2 \le \sqrt{2 u}$ ($r > 0$), the real-part NSLI
rounding error is bounded by $\frac{C_w \alpha^2}{2} r^3 \le
\frac{C_w |\alpha|^{1/2}}{2} (2 u)^{3/4}$. -/
theorem nsli_real_part_small_r_error_le {p : ℕ} (hp : 2 ≤ p) {α cw Cw r : ℝ}
    (hCw : 0 ≤ Cw) (hr : 0 < r) (hcw : |cw| ≤ Cw * r)
    (hr_small : |α| * r ^ 2 ≤ Real.sqrt (2 * FloatingPoint.unitRoundoff p)) :
    let u := FloatingPoint.unitRoundoff p
    let c_hat := FloatingPoint.rnBinade p (Real.cos (α * r ^ 2))
    |cw * ((1 - c_hat) / r ^ 2) - cw * ((1 - Real.cos (α * r ^ 2)) / r ^ 2)| ≤
      (Cw * |α| ^ ((1 : ℝ) / 2) / 2) * (2 * u) ^ ((3 : ℝ) / 4) := by
  intro u c_hat
  set δ : ℝ := 1 - Real.cos (α * r ^ 2)
  have hcos_eq : Real.cos (α * r ^ 2) = 1 - δ := by dsimp [δ]; ring
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith [Real.cos_le_one (α * r ^ 2)]
  have hu_pos : 0 < u := FloatingPoint.unitRoundoff_pos p
  have hsq : (α * r ^ 2) ^ 2 ≤ 2 * u := by
    have habs_sq : (|α| * r ^ 2) ^ 2 ≤ Real.sqrt (2 * u) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity),
        abs_of_nonneg (Real.sqrt_nonneg _)]; exact hr_small)
    rw [Real.sq_sqrt (by positivity)] at habs_sq
    calc (α * r ^ 2) ^ 2 = (|α| * r ^ 2) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      _ ≤ 2 * u := habs_sq
  have hδ_le_quad : δ ≤ (α * r ^ 2) ^ 2 / 2 := by
    dsimp [δ]; linarith [Real.one_sub_sq_div_two_le_cos (x := α * r ^ 2)]
  have hδ_le_u : δ ≤ u := by linarith
  have hnum_le : |(1 - c_hat) - (1 - Real.cos (α * r ^ 2))| ≤ (α * r ^ 2) ^ 2 / 2 := by
    by_cases hhalf : δ ≤ u / 2
    · have hchat1 : c_hat = 1 := by
        dsimp [c_hat]; rw [hcos_eq]; exact rnBinade_one_sub_eq_one_of_le hp hδ0 hhalf
      rw [hchat1, sub_self, zero_sub, abs_neg, abs_of_nonneg hδ0]
      exact hδ_le_quad
    · push Not at hhalf
      have hchatu : c_hat = 1 - u := by
        dsimp [c_hat]; rw [hcos_eq]; exact rnBinade_one_sub_mid_eq hp hhalf hδ_le_u
      have hdiff : (1 - c_hat) - (1 - Real.cos (α * r ^ 2)) = u - δ := by
        rw [hchatu, hcos_eq]; ring
      rw [hdiff, abs_of_nonneg (by linarith)]
      linarith
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsub : cw * ((1 - c_hat) / r ^ 2) - cw * ((1 - Real.cos (α * r ^ 2)) / r ^ 2) =
      cw * (((1 - c_hat) - (1 - Real.cos (α * r ^ 2))) / r ^ 2) := by ring
  rw [hsub, abs_mul, abs_div, abs_of_pos hr2_pos]
  have hpoly : |cw| * (((α * r ^ 2) ^ 2 / 2) / r ^ 2) ≤ (Cw * α ^ 2 / 2) * r ^ 3 := by
    have hsimp : ((α * r ^ 2) ^ 2 / 2) / r ^ 2 = (α ^ 2 / 2) * r ^ 2 := by
      field_simp [hr.ne']
    rw [hsimp]
    calc |cw| * ((α ^ 2 / 2) * r ^ 2)
        ≤ (Cw * r) * ((α ^ 2 / 2) * r ^ 2) := by gcongr
      _ = (Cw * α ^ 2 / 2) * r ^ 3 := by ring
  have hstep1 : |cw| * (|(1 - c_hat) - (1 - Real.cos (α * r ^ 2))| / r ^ 2) ≤
      (Cw * α ^ 2 / 2) * r ^ 3 := by
    calc |cw| * (|(1 - c_hat) - (1 - Real.cos (α * r ^ 2))| / r ^ 2)
        ≤ |cw| * (((α * r ^ 2) ^ 2 / 2) / r ^ 2) := by gcongr
      _ ≤ (Cw * α ^ 2 / 2) * r ^ 3 := hpoly
  have hr_small_rpow : |α| * r ^ 2 ≤ (2 * u) ^ ((1 : ℝ) / 2) := by
    simpa [Real.sqrt_eq_rpow] using hr_small
  have hpow32 : (|α| * r ^ 2) ^ ((3 : ℝ) / 2) ≤ ((2 * u) ^ ((1 : ℝ) / 2)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hr_small_rpow (by norm_num)
  have hαr3 : α ^ 2 * r ^ 3 = |α| ^ ((1 : ℝ) / 2) * (|α| * r ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (abs_nonneg α) (sq_nonneg r), ← mul_assoc,
      ← Real.rpow_add_of_nonneg (abs_nonneg α) (by norm_num) (by norm_num),
      show ((1 : ℝ) / 2 + (3 : ℝ) / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs,
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  calc |cw| * (|(1 - c_hat) - (1 - Real.cos (α * r ^ 2))| / r ^ 2)
      ≤ (Cw * α ^ 2 / 2) * r ^ 3 := hstep1
    _ = (Cw / 2) * (α ^ 2 * r ^ 3) := by ring
    _ = (Cw / 2) * (|α| ^ ((1 : ℝ) / 2) * (|α| * r ^ 2) ^ ((3 : ℝ) / 2)) := by rw [hαr3]
    _ ≤ (Cw / 2) * (|α| ^ ((1 : ℝ) / 2) * ((2 * u) ^ ((1 : ℝ) / 2)) ^ ((3 : ℝ) / 2)) := by
        gcongr
    _ = (Cw * |α| ^ ((1 : ℝ) / 2) / 2) * (2 * u) ^ ((3 : ℝ) / 4) := by
        rw [← rpow_three_quarters_identity α u hu_pos.le]; ring

/-- **Real-part larger-`r` regime error bound** (Appendix A.2, lines 1555–1557): when
$\sqrt{2 u} \le |\alpha| r^2$ ($u > 0$, $r > 0$) and $|\hat{c} - \cos(\alpha r^2)| \le u$,
the real-part NSLI rounding error is bounded by
$\frac{C_w u}{r} \le \frac{C_w |\alpha|^{1/2}}{\sqrt{2}} (2 u)^{3/4}$. -/
theorem nsli_real_part_large_r_error_le {u α c_hat cw Cw r : ℝ}
    (hu : 0 < u) (hCw : 0 ≤ Cw) (hr : 0 < r) (hcw : |cw| ≤ Cw * r)
    (hc : |c_hat - Real.cos (α * r ^ 2)| ≤ u)
    (hr_large : Real.sqrt (2 * u) ≤ |α| * r ^ 2) :
    |cw * ((1 - c_hat) / r ^ 2) - cw * ((1 - Real.cos (α * r ^ 2)) / r ^ 2)| ≤
      (Cw * |α| ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (2 * u) ^ ((3 : ℝ) / 4) := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsub : cw * ((1 - c_hat) / r ^ 2) - cw * ((1 - Real.cos (α * r ^ 2)) / r ^ 2) =
      -(cw * ((c_hat - Real.cos (α * r ^ 2)) / r ^ 2)) := by ring
  rw [hsub, abs_neg, abs_mul, abs_div, abs_of_pos hr2_pos]
  have hstep1 : |cw| * (|c_hat - Real.cos (α * r ^ 2)| / r ^ 2) ≤ Cw * u / r := by
    have h1 : |cw| * (|c_hat - Real.cos (α * r ^ 2)| / r ^ 2) ≤ (Cw * r) * (u / r ^ 2) := by
      gcongr
    have h2 : (Cw * r) * (u / r ^ 2) = Cw * u / r := by field_simp [hr.ne']
    linarith
  have h2u_pos : 0 < 2 * u := by linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * u) := Real.sqrt_pos.mpr h2u_pos
  have hα_pos : 0 < |α| := by
    by_contra hle; push Not at hle
    have : |α| = 0 := le_antisymm hle (abs_nonneg α)
    rw [this, zero_mul] at hr_large
    linarith
  have hinv_r : 1 / r ≤ |α| ^ ((1 : ℝ) / 2) / (2 * u) ^ ((1 : ℝ) / 4) := by
    have hsq : Real.sqrt (2 * u) ^ 2 ≤ (|α| * r ^ 2) ^ 2 :=
      sq_le_sq.mpr
        (by rw [abs_of_nonneg hsqrt_pos.le, abs_of_nonneg (by positivity)]; exact hr_large)
    rw [Real.sq_sqrt h2u_pos.le] at hsq
    have h1 : (1 / r) ^ 4 ≤ (|α| ^ ((1 : ℝ) / 2) / (2 * u) ^ ((1 : ℝ) / 4)) ^ 4 := by
      have hlhs : (1 / r) ^ 4 = 1 / (r ^ 2) ^ 2 := by ring
      have hrhs : (|α| ^ ((1 : ℝ) / 2) / (2 * u) ^ ((1 : ℝ) / 4)) ^ 4 = |α| ^ 2 / (2 * u) := by
        rw [div_pow, ← Real.rpow_natCast (|α| ^ _), ← Real.rpow_mul (abs_nonneg α),
          show ((1 : ℝ) / 2) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
          ← Real.rpow_natCast ((2 * u) ^ _), ← Real.rpow_mul h2u_pos.le,
          show ((1 : ℝ) / 4) * (4 : ℕ) = (1 : ℕ) by norm_num, Real.rpow_natCast, pow_one]
      rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) h2u_pos]
      calc 1 * (2 * u) = 2 * u := one_mul _
        _ ≤ (|α| * r ^ 2) ^ 2 := hsq
        _ = |α| ^ 2 * (r ^ 2) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h1
  have hu_rpow : u / (2 * u) ^ ((1 : ℝ) / 4) = (1 / 2) * (2 * u) ^ ((3 : ℝ) / 4) := by
    have h2u_ne : (2 * u) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos h2u_pos _).ne'
    rw [div_eq_iff h2u_ne]
    calc u = (1 / 2) * (2 * u) := by ring
      _ = (1 / 2) * (2 * u) ^ ((1 : ℝ)) := by simp
      _ = (1 / 2) * ((2 * u) ^ ((3 : ℝ) / 4) * (2 * u) ^ ((1 : ℝ) / 4)) := by
          rw [← Real.rpow_add h2u_pos]; norm_num
      _ = (1 / 2) * (2 * u) ^ ((3 : ℝ) / 4) * (2 * u) ^ ((1 : ℝ) / 4) := by ring
  have hhalf_le : (1 : ℝ) / 2 ≤ 1 / Real.sqrt 2 := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_div_iff₀ (by norm_num) hs2_pos, one_mul, one_mul]
    have hsq2 : Real.sqrt 2 ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hsq2
  calc |cw| * (|c_hat - Real.cos (α * r ^ 2)| / r ^ 2)
      ≤ Cw * u / r := hstep1
    _ = Cw * u * (1 / r) := by ring
    _ ≤ Cw * u * (|α| ^ ((1 : ℝ) / 2) / (2 * u) ^ ((1 : ℝ) / 4)) := by gcongr
    _ = Cw * |α| ^ ((1 : ℝ) / 2) * (u / (2 * u) ^ ((1 : ℝ) / 4)) := by ring
    _ = (Cw * |α| ^ ((1 : ℝ) / 2)) * ((1 / 2) * (2 * u) ^ ((3 : ℝ) / 4)) := by rw [hu_rpow]
    _ = (Cw * |α| ^ ((1 : ℝ) / 2)) * (1 / 2) * (2 * u) ^ ((3 : ℝ) / 4) := by ring
    _ ≤ (Cw * |α| ^ ((1 : ℝ) / 2)) * (1 / Real.sqrt 2) * (2 * u) ^ ((3 : ℝ) / 4) := by gcongr
    _ = (Cw * |α| ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (2 * u) ^ ((3 : ℝ) / 4) := by ring

/-- **Uniform $O(\varepsilon_{\mathrm{mach}}^{3/4})$ forward error bound across all $r > 0$**
(Appendix A.2, lines 1558–1561): for any precision `2 ≤ p` with unit roundoff
$u = \mathrm{unitRoundoff}\ p$ ($\varepsilon_{\mathrm{mach}} = 2 u$), any $\alpha \in \mathbb{R}$,
any $r > 0$, and any cross-product weight $cw$ with $|cw| \le C_w r$ ($C_w \ge 0$),
$\left| cw \frac{1 - \mathrm{rnBinade}\ p\ (\cos(\alpha r^2))}{r^2} -
cw \frac{1 - \cos(\alpha r^2)}{r^2} \right| \le C_w |\alpha|^{1/2} (2 u)^{3/4}$. -/
theorem nsli_real_part_uniform_error_le {p : ℕ} (hp : 2 ≤ p) {α cw Cw r : ℝ}
    (hCw : 0 ≤ Cw) (hr : 0 < r) (hcw : |cw| ≤ Cw * r) :
    let u := FloatingPoint.unitRoundoff p
    let c_hat := FloatingPoint.rnBinade p (Real.cos (α * r ^ 2))
    |cw * ((1 - c_hat) / r ^ 2) - cw * ((1 - Real.cos (α * r ^ 2)) / r ^ 2)| ≤
      Cw * |α| ^ ((1 : ℝ) / 2) * (2 * u) ^ ((3 : ℝ) / 4) := by
  intro u c_hat
  have hu_pos : 0 < u := FloatingPoint.unitRoundoff_pos p
  rcases le_total (|α| * r ^ 2) (Real.sqrt (2 * u)) with hsmall | hlarge
  · have hb := nsli_real_part_small_r_error_le hp hCw hr hcw hsmall
    dsimp only at hb
    calc |cw * ((1 - c_hat) / r ^ 2) - cw * ((1 - Real.cos (α * r ^ 2)) / r ^ 2)|
        ≤ (Cw * |α| ^ ((1 : ℝ) / 2) / 2) * (2 * u) ^ ((3 : ℝ) / 4) := hb
      _ ≤ (Cw * |α| ^ ((1 : ℝ) / 2)) * (2 * u) ^ ((3 : ℝ) / 4) := by
          have hnonneg : 0 ≤ Cw * |α| ^ ((1 : ℝ) / 2) * (2 * u) ^ ((3 : ℝ) / 4) := by positivity
          linarith
  · have hc_err : |c_hat - Real.cos (α * r ^ 2)| ≤ u := by
      calc |c_hat - Real.cos (α * r ^ 2)|
          ≤ u * |Real.cos (α * r ^ 2)| := (FloatingPoint.isFloatRound_rnBinade p _).abs_sub_le
        _ ≤ u * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hu_pos.le
        _ = u := mul_one u
    have hb := nsli_real_part_large_r_error_le hu_pos hCw hr hcw hc_err hlarge
    have hs2 : 1 ≤ Real.sqrt 2 := by
      have h1 : (1 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by decide) (Real.sqrt_nonneg 2) h1
    have hdiv_le : Cw * |α| ^ ((1 : ℝ) / 2) / Real.sqrt 2 ≤ Cw * |α| ^ ((1 : ℝ) / 2) :=
      div_le_self (by positivity) hs2
    calc |cw * ((1 - c_hat) / r ^ 2) - cw * ((1 - Real.cos (α * r ^ 2)) / r ^ 2)|
        ≤ (Cw * |α| ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (2 * u) ^ ((3 : ℝ) / 4) := hb
      _ ≤ (Cw * |α| ^ ((1 : ℝ) / 2)) * (2 * u) ^ ((3 : ℝ) / 4) := by gcongr

/-- **IEEE-754 binary64 (`p = 53`) uniform $O(\varepsilon_{\mathrm{mach}}^{3/4})$ bound**:
specializing `nsli_real_part_uniform_error_le` to `p = 53` (`binary64UnitRoundoff = 2 ^ (-53)`,
`binary64MachineEps = 2 ^ (-52)`) yields the uniform error bound
$C_w |\alpha|^{1/2} (2 \cdot \mathrm{binary64UnitRoundoff})^{3/4} = C_w |\alpha|^{1/2} 2^{-39}$. -/
theorem nsli_real_part_binary64_uniform_error_le {α cw Cw r : ℝ}
    (hCw : 0 ≤ Cw) (hr : 0 < r) (hcw : |cw| ≤ Cw * r) :
    let c_hat := FloatingPoint.rnBinade FloatingPoint.binary64Precision (Real.cos (α * r ^ 2))
    |cw * ((1 - c_hat) / r ^ 2) - cw * ((1 - Real.cos (α * r ^ 2)) / r ^ 2)| ≤
      Cw * |α| ^ ((1 : ℝ) / 2) * (2 * FloatingPoint.binary64UnitRoundoff) ^ ((3 : ℝ) / 4) ∧
    Cw * |α| ^ ((1 : ℝ) / 2) * (2 * FloatingPoint.binary64UnitRoundoff) ^ ((3 : ℝ) / 4) =
      Cw * |α| ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-39 : ℤ) := by
  refine ⟨?_, ?_⟩
  · simpa [FloatingPoint.binary64Precision_def, FloatingPoint.binary64UnitRoundoff_def] using
      nsli_real_part_uniform_error_le (p := 53) (by omega) hCw hr hcw
  · rw [FloatingPoint.binary64UnitRoundoff_eq]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) = (2 : ℝ) ^ (-52 : ℤ) := by norm_num
    rw [h2, ← Real.rpow_intCast (2 : ℝ) (-52), ← Real.rpow_mul (by norm_num)]
    have hexp : ((-52 : ℤ) : ℝ) * ((3 : ℝ) / 4) = ((-39 : ℤ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_intCast]

/-- **Cauchy–Schwarz cross-product weight bound**: for any boundary node `bx`, target `w`, and
vector quadrature weight `wb`, `|cross2D (bx - w) wb| ≤ ‖wb‖ * ‖bx - w‖`, supplying the linear
`O(r)` bound `|cw| ≤ C_w r` used in the NSLI forward error analysis. -/
theorem abs_cross2D_sub_le_norm_mul_norm (bx w wb : ℂ) :
    |cross2D (bx - w) wb| ≤ ‖wb‖ * ‖bx - w‖ := by
  have hsq : cross2D (bx - w) wb ^ 2 ≤ (‖wb‖ * ‖bx - w‖) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, cross2D_apply]
    nlinarith [sq_nonneg ((bx - w).re * wb.re + (bx - w).im * wb.im)]
  rw [← abs_of_nonneg (mul_nonneg (norm_nonneg wb) (norm_nonneg (bx - w)))]
  exact sq_le_sq.mp hsq

/-- **Nodewise imaginary-part NSLI forward error bound** (Appendix A.2, lines 1537–1547):
specializing `nsli_imag_part_forward_error_le` to a discrete boundary node `(bx, wb)` with
`cw = cross2D (bx - w) wb`, `Cw = ‖wb‖`, and `r = ‖bx - w‖`. -/
theorem nsli_node_imag_part_forward_error_le {α eps r2_hat s_hat : ℝ} (bx w wb : ℂ)
    (heps : 0 ≤ eps) (hr2 : 0 ≤ r2_hat)
    (hs : FloatingPoint.IsFloatRound eps (Real.sin (α * r2_hat)) s_hat) :
    let cw := cross2D (bx - w) wb
    |cw * (-(s_hat / r2_hat)) - cw * (-Real.sin (α * r2_hat) / r2_hat)| ≤
      ‖wb‖ * |α| * eps * ‖bx - w‖ :=
  nsli_imag_part_forward_error_le heps hr2 (norm_nonneg wb) (norm_nonneg (bx - w))
    (abs_cross2D_sub_le_norm_mul_norm bx w wb) hs

/-- **Nodewise real-part uniform $O(\varepsilon_{\mathrm{mach}}^{3/4})$ error bound**
(Appendix A.2, lines 1549–1561): specializing `nsli_real_part_uniform_error_le` to `(bx, wb)`
for any precision `2 ≤ p` and target `w : ℂ`. -/
theorem nsli_node_real_part_uniform_error_le {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (bx w wb : ℂ) :
    let cw := cross2D (bx - w) wb
    let r := ‖bx - w‖
    let u := FloatingPoint.unitRoundoff p
    let c_hat := FloatingPoint.rnBinade p (Real.cos (α * r ^ 2))
    |cw * ((1 - c_hat) / r ^ 2) - cw * ((1 - Real.cos (α * r ^ 2)) / r ^ 2)| ≤
      ‖wb‖ * |α| ^ ((1 : ℝ) / 2) * (2 * u) ^ ((3 : ℝ) / 4) := by
  by_cases hbw : bx = w
  · simp only [hbw, sub_self, cross2D_apply, Complex.zero_re, Complex.zero_im, zero_mul,
      abs_zero]
    have hu : 0 ≤ FloatingPoint.unitRoundoff p := (FloatingPoint.unitRoundoff_pos p).le
    positivity
  · exact nsli_real_part_uniform_error_le hp (norm_nonneg wb)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hbw)) (abs_cross2D_sub_le_norm_mul_norm bx w wb)

/-- **Nodewise IEEE-754 binary64 forward error bound** (Appendix A.2, lines 1558–1561): at a
discrete node `(bx, wb)` in double precision (`p = 53`), the real-part cancellation error is bounded
uniformly in `w` by `‖wb‖ * |α| ^ (1/2) * 2 ^ (-39 : ℤ)`. -/
theorem nsli_node_binary64_forward_error_le {α : ℝ} (bx w wb : ℂ) :
    let cw := cross2D (bx - w) wb
    let r := ‖bx - w‖
    let c_hat := FloatingPoint.rnBinade FloatingPoint.binary64Precision (Real.cos (α * r ^ 2))
    |cw * ((1 - c_hat) / r ^ 2) - cw * ((1 - Real.cos (α * r ^ 2)) / r ^ 2)| ≤
      ‖wb‖ * |α| ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (-39 : ℤ) := by
  by_cases hbw : bx = w
  · simp only [hbw, sub_self, cross2D_apply, Complex.zero_re, Complex.zero_im, zero_mul,
      abs_zero]
    positivity
  · have hb := nsli_real_part_binary64_uniform_error_le (α := α) (norm_nonneg wb)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hbw)) (abs_cross2D_sub_le_norm_mul_norm bx w wb)
    exact hb.1.trans_eq hb.2

/-! ### 6. Deep-shadow Remark `7` and hybrid exterior switch -/

/-- **Deep-shadow cancellation analysis** (Appendix A.2, Remark `7`, lines 1572–1590;
Section 3.2.1, Remark `5`, lines 1021–1035): for an occulter $\Omega$
and an interior deep-shadow point $w \in \Omega$ (`geometricShadow Ω w = 1`, so
$\uoc_{\mathrm{geom}}(w) = 1 - \uap_{\mathrm{geom}}(w) = 0$ and $\uoc(w) = -I_{\mathrm{li}}$),
if a boundary quadrature approximates $I_{\mathrm{li}} = \mathrm{cashLineIntegral}$ with error
$\delta_{\mathrm{li}}$ and $I_{\mathrm{geom}} = \mathrm{nsliGeomIntegral}$ with error
$\delta_{\mathrm{geom}}$, then:
- `I_geom = 1` (the `'1'` term in Eq. `(22)`) and `fresnelOcculterPotential lam z Ω w = -I_li`;
- Cash's formula (Eq. `(19)`) combined with Babinet's principle (Eq. `(3)`) cancels $1 - 1 = 0$
  analytically and yields $-(I_{\mathrm{li}} + \delta_{\mathrm{li}}) = u_{\mathrm{oc}}(w) -
  \delta_{\mathrm{li}}$ (preserving relative accuracy whenever $|\delta_{\mathrm{li}}| \le \eta
  |I_{\mathrm{li}}| = \eta |u_{\mathrm{oc}}(w)|$ even when $|u_{\mathrm{oc}}(w)| \ll 1$); whereas
- NSLI (Eq. `(22)`) combined with Eq. `(3)` yields $1 - ((I_{\mathrm{geom}} +
  \delta_{\mathrm{geom}}) + (I_{\mathrm{li}} + \delta_{\mathrm{li}})) = u_{\mathrm{oc}}(w) -
  \delta_{\mathrm{geom}} - \delta_{\mathrm{li}}$ (canceling the `'1'` term numerically and
  polluting deep shadows with $\delta_{\mathrm{geom}}$). -/
theorem occulter_cash_vs_nsli_shadow_error {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Set.Ico a b))
    (hsign : TauCeti.Contour.jordanSign γ a b = 1)
    {w : ℂ} (hw_mem : w ∈ TauCeti.filledHull (γ '' Set.uIcc a b) \ (γ '' Set.uIcc a b))
    (δ_li δ_geom : ℂ) :
    let Ω := TauCeti.filledHull (γ '' Set.uIcc a b) \ (γ '' Set.uIcc a b)
    let I_li := cashLineIntegral lam z γ a b w
    let I_geom := nsliGeomIntegral γ a b w
    I_geom = 1 ∧
    1 - geometricShadow Ω w = 0 ∧
    fresnelOcculterPotential lam z Ω w = -I_li ∧
    -(I_li + δ_li) = fresnelOcculterPotential lam z Ω w - δ_li ∧
    1 - ((I_geom + δ_geom) + (I_li + δ_li)) =
      fresnelOcculterPotential lam z Ω w - δ_geom - δ_li ∧
    (∀ {η : ℝ}, ‖δ_li‖ ≤ η * ‖I_li‖ →
      ‖-(I_li + δ_li) - fresnelOcculterPotential lam z Ω w‖ ≤
        η * ‖fresnelOcculterPotential lam z Ω w‖) := by
  intro Ω I_li I_geom
  have hw : w ∉ γ '' Set.uIcc a b := hw_mem.2
  have hshad : geometricShadow Ω w = 1 := geometricShadow_of_mem hw_mem
  have hcash : fresnelPotential lam z Ω w = I_li + 1 := by
    have h := fresnelPotential_eq_cashLineIntegral hlam hz hab hγ hclosed hinj hsign hw
    dsimp only at h
    rw [h, hshad]
  have hgeom : I_geom = 1 := by
    have h := nsliGeomIntegral_eq_geometricShadow hab hγ hclosed hinj hsign hw
    dsimp only [I_geom] at h ⊢
    rw [h, hshad]
  have hoc : fresnelOcculterPotential lam z Ω w = -I_li := by
    rw [fresnelOcculterPotential_apply, hcash]; ring
  refine ⟨hgeom, by rw [hshad, sub_self], hoc, by rw [hoc]; ring, by rw [hoc, hgeom]; ring, ?_⟩
  intro η hrel
  rw [hoc, norm_neg]
  simpa [show -(I_li + δ_li) - -I_li = -δ_li by ring, norm_neg] using hrel

/-- Hybrid boundary line integral switching to Cash's formula (Eq. `(19)`) + `geometricShadow`
when `far w = true` and using NSLI (Eq. `(22)`) near $\partial\Omega$ when `far w = false`
(Appendix A.2, Remark `7`, lines 1585–1588). -/
def hybridLineIntegral (far : ℂ → Bool) (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) : ℂ :=
  let Ω := TauCeti.filledHull (γ '' Set.uIcc a b) \ (γ '' Set.uIcc a b)
  if far w then cashLineIntegral lam z γ a b w + geometricShadow Ω w
  else nsliLineIntegral lam z γ a b w

theorem hybridLineIntegral_def (far : ℂ → Bool) (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    hybridLineIntegral far lam z γ a b w =
      let Ω := TauCeti.filledHull (γ '' Set.uIcc a b) \ (γ '' Set.uIcc a b)
      if far w then cashLineIntegral lam z γ a b w + geometricShadow Ω w
      else nsliLineIntegral lam z γ a b w := by rfl

@[simp, grind =]
theorem hybridLineIntegral_apply (far : ℂ → Bool) (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    hybridLineIntegral far lam z γ a b w =
      let Ω := TauCeti.filledHull (γ '' Set.uIcc a b) \ (γ '' Set.uIcc a b)
      if far w then cashLineIntegral lam z γ a b w + geometricShadow Ω w
      else nsliLineIntegral lam z γ a b w := by rfl

/-- Exact equivalence of `hybridLineIntegral` and `nsliLineIntegral` for any off-boundary target
$w \notin \partial\Omega$ regardless of the switching predicate `far`. -/
theorem hybridLineIntegral_eq_nsliLineIntegral (far : ℂ → Bool) {lam z : ℝ} (hlam : lam ≠ 0)
    (hz : z ≠ 0) {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Set.Ico a b)) (hsign : TauCeti.Contour.jordanSign γ a b = 1)
    {w : ℂ} (hw : w ∉ γ '' Set.uIcc a b) :
    hybridLineIntegral far lam z γ a b w = nsliLineIntegral lam z γ a b w := by
  rw [hybridLineIntegral_apply]
  split_ifs with hfar
  · have hcash := fresnelPotential_eq_cashLineIntegral hlam hz hab hγ hclosed hinj hsign hw
    have hnsli := fresnelPotential_eq_nsliLineIntegral hlam hz hab hγ hclosed hinj hsign w
    dsimp only at hcash hnsli
    rw [← hcash, hnsli]
  · rfl

end Papers.arxiv_2010_05978
