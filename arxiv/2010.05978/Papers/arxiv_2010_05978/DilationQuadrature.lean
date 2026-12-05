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

public import PaperLib.Analysis.PDE.Green.FluxDivergence
public import PaperLib.NumericalAnalysis.Quadrature.CircleTrapezoidal
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2010_05978.FresnelKernel
public import Papers.arxiv_2010_05978.NUFFT
public import TauCeti.Analysis.Green.Examples.CurveArea.SignedArea

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Green.Examples.CurveArea.Jordan

/-!
# Radial Dilation Areal Quadrature and Smooth Kite Domain

This module formalizes Section 3.1 of `arXiv:2010.05978v2`:

1. **Radial dilation divergence identity and boundary-integral reduction**: 2D scalar cross
   product `cross2D`, radial dilation coefficients `radialDilationCoeff` and
   `radialDilationCoeffC`, smoothness and planar divergence `planarDiv (g x, g y) = f` on `ℂ`,
   and reduction of interior integrals over Jordan domains to boundary line integrals.
2. **Product Gauss–Legendre / periodic trapezoidal areal quadrature**: vector line quadrature
   `vectorLineQuad`, radial-boundary tensor nodes `dilationArealNode` and weights
   `dilationArealWeight`, periodic trapezoidal boundary rules `periodicTrapezoidNode` and
   `periodicTrapezoidWeight`, connection to `fresnelDirectSum`, and exactness for monomials on
   trigonometric-polynomial Jordan curves.
3. **Smooth kite domain**: parametrization `kiteCurve`, smoothness, periodicity, Jordan
   simplicity on `[0, 2π)`, exact signed area `π / 2`, positive orientation `jordanSign = 1`,
   maximum radius enclosure `R ∈ (1.13, 1.14)`, and negative quadrature weight witness at
   `t = 2π / 3`.

## Main declarations

- `Papers.arxiv_2010_05978.cross2D`, `Papers.arxiv_2010_05978.radialDilationCoeff`,
  `Papers.arxiv_2010_05978.radialDilationCoeffC`,
  `Papers.arxiv_2010_05978.contDiff_radialDilationCoeff`,
  `Papers.arxiv_2010_05978.planarDiv_radialDilation`,
  `Papers.arxiv_2010_05978.integral_windingWeight_mul_eq_dilationBoundary`,
  `Papers.arxiv_2010_05978.integral_filledHull_sdiff_eq_dilationBoundary_real`,
  `Papers.arxiv_2010_05978.integral_filledHull_sdiff_eq_dilationBoundary`,
  `Papers.arxiv_2010_05978.fresnelPotential_filledHull_sdiff_eq_dilationBoundary`,
  `Papers.arxiv_2010_05978.signedArea_eq_half_integral_cross2D`
- `Papers.arxiv_2010_05978.vectorLineQuad`, `Papers.arxiv_2010_05978.dilationArealNode`,
  `Papers.arxiv_2010_05978.dilationArealWeight`,
  `Papers.arxiv_2010_05978.dilationArealQuadR`, `Papers.arxiv_2010_05978.dilationArealQuad`,
  `Papers.arxiv_2010_05978.periodicTrapezoidNode`,
  `Papers.arxiv_2010_05978.periodicTrapezoidWeight`,
  `Papers.arxiv_2010_05978.dilationArealQuadR_monomial_exact`
- `Papers.arxiv_2010_05978.kiteCurve`, `Papers.arxiv_2010_05978.injOn_kiteCurve_Ico`,
  `Papers.arxiv_2010_05978.signedArea_kiteCurve`,
  `Papers.arxiv_2010_05978.jordanSign_kiteCurve`,
  `Papers.arxiv_2010_05978.volume_filledHull_kiteCurve`,
  `Papers.arxiv_2010_05978.norm_kiteCurve_lt`,
  `Papers.arxiv_2010_05978.exists_norm_kiteCurve_gt`,
  `Papers.arxiv_2010_05978.dilationArealWeight_kiteCurve_neg`,
  `Papers.arxiv_2010_05978.dilationArealQuadR_kiteCurve_monomial_exact`

## Source correspondence

In `paper_resub.tex` (`arXiv:2010.05978v2`, Section 3.1):
- Eq. `(10)`: `vectorLineQuad`.
- Eqs. `(11)`–`(12)`: `dilationArealNode`, `dilationArealWeight`,
  `dilationArealQuadR`, `dilationArealQuad`, `dilationArealQuadR_eq_vectorLineQuad`.
- Dilation boundary-integral identity (text following Eq. `(12)`): `cross2D`,
  `radialDilationCoeff`, `radialDilationCoeffC`, `planarDiv_radialDilation`,
  `integral_windingWeight_mul_eq_dilationBoundary`,
  `integral_filledHull_sdiff_eq_dilationBoundary`,
  `fresnelPotential_filledHull_sdiff_eq_dilationBoundary`.
- Eqs. `(13)`–`(14)`: `periodicTrapezoidNode`, `periodicTrapezoidWeight`,
  `vectorLineQuad_periodicTrapezoid`, `dilationArealQuadR_monomial_exact`.
- Kite parametrization and properties (Section 3.1): `kiteCurve`, `injOn_kiteCurve_Ico`,
  `signedArea_kiteCurve`, `jordanSign_kiteCurve`, `volume_filledHull_kiteCurve`,
  `norm_kiteCurve_lt`, `exists_norm_kiteCurve_gt`, `dilationArealWeight_kiteCurve_neg`,
  `dilationArealQuadR_kiteCurve_monomial_exact`.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology Real Interval

namespace Papers.arxiv_2010_05978

/-! ### Part 1: 2D cross product and radial dilation divergence identity -/

/-- Two-dimensional scalar cross product `a.re * b.im - a.im * b.re` for planar vectors `a, b : ℂ`.
-/
def cross2D (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem cross2D_def (a b : ℂ) : cross2D a b = a.re * b.im - a.im * b.re := by rfl

/-- Evaluation formula for `cross2D`. -/
@[simp, grind =]
theorem cross2D_apply (a b : ℂ) : cross2D a b = a.re * b.im - a.im * b.re := by rfl

/-- The 2D scalar cross product of a vector with itself vanishes. -/
theorem cross2D_self (a : ℂ) : cross2D a a = 0 := by rw [cross2D_apply]; ring

/-- Skew-symmetry of the 2D scalar cross product. -/
theorem cross2D_skew (a b : ℂ) : cross2D a b = -cross2D b a := by simp only [cross2D_apply]; ring

/-- Left real-scalar homogeneity of `cross2D`. -/
theorem cross2D_smul_left (c : ℝ) (a b : ℂ) : cross2D ((c : ℂ) * a) b = c * cross2D a b := by
  simp only [cross2D_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Right real-scalar homogeneity of `cross2D`. -/
theorem cross2D_smul_right (c : ℝ) (a b : ℂ) : cross2D a ((c : ℂ) * b) = c * cross2D a b := by
  simp only [cross2D_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Outward flux integrand of a radial vector field `z ↦ g z * z` along `γ`. -/
theorem fluxFun_eq_cross2D (g : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    PaperLib.Green.fluxFun (fun z ↦ g z * z.re) (fun z ↦ g z * z.im) γ t =
      g (γ t) * cross2D (γ t) (deriv γ t) := by
  rw [PaperLib.Green.fluxFun_apply, cross2D_apply]; ring

/-- Radial dilation antiderivative coefficient $\int_0^1 \alpha\, f(\alpha x)\,d\alpha$ for a
real-valued planar integrand `f : ℂ → ℝ`. -/
def radialDilationCoeff (f : ℂ → ℝ) (x : ℂ) : ℝ := ∫ α in (0 : ℝ)..1, α * f ((α : ℂ) * x)

theorem radialDilationCoeff_def (f : ℂ → ℝ) (x : ℂ) :
    radialDilationCoeff f x = ∫ α in (0 : ℝ)..1, α * f ((α : ℂ) * x) := by rfl

/-- Evaluation formula for `radialDilationCoeff`. -/
@[simp, grind =]
theorem radialDilationCoeff_apply (f : ℂ → ℝ) (x : ℂ) :
    radialDilationCoeff f x = ∫ α in (0 : ℝ)..1, α * f ((α : ℂ) * x) := by rfl

/-- Complex-valued radial dilation coefficient $\int_0^1 \alpha\, f(\alpha x)\,d\alpha$ for
`f : ℂ → ℂ`. -/
def radialDilationCoeffC (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∫ α in (0 : ℝ)..1, (α : ℂ) * f ((α : ℂ) * x)

theorem radialDilationCoeffC_def (f : ℂ → ℂ) (x : ℂ) :
    radialDilationCoeffC f x = ∫ α in (0 : ℝ)..1, (α : ℂ) * f ((α : ℂ) * x) := by rfl

/-- Evaluation formula for `radialDilationCoeffC`. -/
@[simp, grind =]
theorem radialDilationCoeffC_apply (f : ℂ → ℂ) (x : ℂ) :
    radialDilationCoeffC f x = ∫ α in (0 : ℝ)..1, (α : ℂ) * f ((α : ℂ) * x) := by rfl

private lemma intervalIntegrable_radialDilationC {f : ℂ → ℂ} (hf : Continuous f) (x : ℂ) :
    IntervalIntegrable (fun α : ℝ ↦ (α : ℂ) * f ((α : ℂ) * x)) volume 0 1 :=
  (by fun_prop : Continuous fun α : ℝ ↦ (α : ℂ) * f ((α : ℂ) * x)).intervalIntegrable 0 1

/-- Real part of `radialDilationCoeffC` for continuous `f : ℂ → ℂ`. -/
theorem re_radialDilationCoeffC {f : ℂ → ℂ} (hf : Continuous f) (x : ℂ) :
    (radialDilationCoeffC f x).re = radialDilationCoeff (fun z ↦ (f z).re) x := by
  rw [radialDilationCoeffC_apply, radialDilationCoeff_apply]
  have h := Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_radialDilationC hf x)
  simpa [Complex.reCLM_apply] using h.symm

/-- Imaginary part of `radialDilationCoeffC` for continuous `f : ℂ → ℂ`. -/
theorem im_radialDilationCoeffC {f : ℂ → ℂ} (hf : Continuous f) (x : ℂ) :
    (radialDilationCoeffC f x).im = radialDilationCoeff (fun z ↦ (f z).im) x := by
  rw [radialDilationCoeffC_apply, radialDilationCoeff_apply]
  have h := Complex.imCLM.intervalIntegral_comp_comm (intervalIntegrable_radialDilationC hf x)
  simpa [Complex.imCLM_apply] using h.symm

private lemma contDiff_radialIntegrand {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun p : ℂ × ℝ ↦ p.2 * f ((p.2 : ℂ) * p.1)) :=
  contDiff_snd.mul (hf.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_fst))

/-- If `f : ℂ → ℝ` is `C¹`, then `radialDilationCoeff f` is `C¹` on `ℂ`. -/
theorem contDiff_radialDilationCoeff {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (radialDilationCoeff f) :=
  (contDiff_radialIntegrand hf).parametric_intervalIntegral (a := (0 : ℝ)) (b := 1)

/-- **Dilation divergence identity**: for any `C¹` function `f : ℂ → ℝ`, the planar vector field
`x ↦ (radialDilationCoeff f x * x.re, radialDilationCoeff f x * x.im)` has divergence `f x` at
every point `x ∈ ℂ`. -/
theorem planarDiv_radialDilation {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (x : ℂ) :
    PaperLib.Green.planarDiv
        (fun z ↦ radialDilationCoeff f z * z.re)
        (fun z ↦ radialDilationCoeff f z * z.im) x = f x := by
  set g : ℂ → ℝ := radialDilationCoeff f
  have hg_diff : DifferentiableAt ℝ g x :=
    ((contDiff_radialDilationCoeff hf).differentiable one_ne_zero).differentiableAt
  change PaperLib.Green.planarDiv (fun z ↦ g z * Complex.reCLM z)
    (fun z ↦ g z * Complex.imCLM z) x = f x
  rw [PaperLib.Green.planarDiv_mul_left hg_diff Complex.reCLM.differentiableAt
    Complex.imCLM.differentiableAt]
  have hrad_div : PaperLib.Green.planarDiv Complex.reCLM Complex.imCLM x = 2 := by
    change PaperLib.Green.planarDiv Complex.re Complex.im x = 2
    exact PaperLib.Green.planarDiv_radial x
  rw [hrad_div]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply]
  have hlin : fderiv ℝ g x 1 * x.re + fderiv ℝ g x Complex.I * x.im = fderiv ℝ g x x := by
    have hx : x = x.re • (1 : ℂ) + x.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    have hl : (fderiv ℝ g x) (x.re • (1 : ℂ) + x.im • Complex.I) =
        x.re * (fderiv ℝ g x) 1 + x.im * (fderiv ℝ g x) Complex.I := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [← hx] at hl; linarith
  rw [hlin]
  let F : ℂ → ℝ → ℝ := fun z α ↦ α * f ((α : ℂ) * z)
  have hderiv_g : HasFDerivAt g (∫ α in (0 : ℝ)..1, fderiv ℝ (fun z ↦ F z α) x) x :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem
      (contDiff_radialIntegrand hf).contDiffOn
  have hF_cont : Continuous fun α : ℝ ↦ fderiv ℝ (fun z ↦ F z α) x := by
    have hjoint : ContDiff ℝ 1 (fun p : ℝ × ℂ ↦ p.1 * f ((p.1 : ℂ) * p.2)) :=
      contDiff_fst.mul
        (hf.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd))
    have heq : ∀ α : ℝ, fderiv ℝ (fun z ↦ F z α) x =
        (fderiv ℝ (fun q : ℝ × ℂ ↦ q.1 * f ((q.1 : ℂ) * q.2)) (α, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℂ) := fun α ↦ by
      have hc := ((hjoint.differentiable one_ne_zero).differentiableAt
        (x := (α, x))).hasFDerivAt.comp x ((hasFDerivAt_const α x).prodMk (hasFDerivAt_id x))
      exact hc.fderiv
    simp_rw [heq]
    have hcomp_cont : Continuous (fun L : ℝ × ℂ →L[ℝ] ℝ ↦
        L.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) :=
      ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℂ) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ ℂ)).continuous
    exact hcomp_cont.comp ((hjoint.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk continuous_const))
  have hF_int_Ioc : IntegrableOn (fun α ↦ fderiv ℝ (fun z ↦ F z α) x) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hF_cont.intervalIntegrable 0 1)
  have h_apply_int : (∫ α in (0 : ℝ)..1, fderiv ℝ (fun z ↦ F z α) x) x =
      ∫ α in (0 : ℝ)..1, fderiv ℝ (fun z ↦ F z α) x x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact ContinuousLinearMap.integral_apply hF_int_Ioc x
  rw [hderiv_g.fderiv, h_apply_int]
  have hpoint : ∀ α : ℝ, fderiv ℝ (fun z ↦ F z α) x x =
      α ^ 2 * fderiv ℝ f ((α : ℂ) * x) x := fun α ↦ by
    have hlin_α : HasFDerivAt (fun z : ℂ ↦ (α : ℂ) * z) (α • ContinuousLinearMap.id ℝ ℂ) x := by
      convert (hasFDerivAt_id x).const_smul α using 1
      ext z; simp [Complex.real_smul]
    have hf_at : HasFDerivAt f (fderiv ℝ f ((α : ℂ) * x)) ((α : ℂ) * x) :=
      ((hf.differentiable one_ne_zero).differentiableAt).hasFDerivAt
    have hcomp : HasFDerivAt (fun z : ℂ ↦ F z α)
        (α • ((fderiv ℝ f ((α : ℂ) * x)).comp (α • ContinuousLinearMap.id ℝ ℂ))) x :=
      (hf_at.comp x hlin_α).const_mul α
    rw [hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul]
    ring
  simp_rw [hpoint]
  have hf_cont : Continuous f := hf.continuous
  have hint1 : IntervalIntegrable (fun α : ℝ ↦ α * f ((α : ℂ) * x)) volume 0 1 :=
    (by fun_prop : Continuous fun α : ℝ ↦ α * f ((α : ℂ) * x)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun α : ℝ ↦ α ^ 2 * fderiv ℝ f ((α : ℂ) * x) x) volume 0 1 := by
    have hc : Continuous fun α : ℝ ↦ α ^ 2 * fderiv ℝ f ((α : ℂ) * x) x :=
      (continuous_pow 2).mul (((ContinuousLinearMap.apply ℝ ℝ x).continuous).comp
        ((hf.continuous_fderiv one_ne_zero).comp
          ((Complex.continuous_ofReal).mul continuous_const)))
    exact hc.intervalIntegrable 0 1
  have hsum_int :
      g x * 2 + ∫ α in (0 : ℝ)..1, α ^ 2 * fderiv ℝ f ((α : ℂ) * x) x =
        ∫ α in (0 : ℝ)..1, (2 * (α * f ((α : ℂ) * x)) + α ^ 2 * fderiv ℝ f ((α : ℂ) * x) x) := by
    rw [intervalIntegral.integral_add (hint1.const_mul 2) hint2,
      intervalIntegral.integral_const_mul]
    simp only [g, radialDilationCoeff_apply]; ring
  rw [hsum_int]
  have hftc : ∀ α ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 2 * f ((s : ℂ) * x))
        (2 * (α * f ((α : ℂ) * x)) + α ^ 2 * fderiv ℝ f ((α : ℂ) * x) x) α := fun α _ ↦ by
    have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * α) α := by simpa using (hasDerivAt_pow 2 α)
    have hray : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * x) x α := by
      simpa [Complex.real_smul] using (hasDerivAt_id α).smul_const x
    have hf_at : HasFDerivAt f (fderiv ℝ f ((α : ℂ) * x)) ((α : ℂ) * x) :=
      ((hf.differentiable one_ne_zero).differentiableAt).hasFDerivAt
    have hprod : HasDerivAt (fun s : ℝ ↦ s ^ 2 * f ((s : ℂ) * x))
        (2 * α * f ((α : ℂ) * x) + α ^ 2 * fderiv ℝ f ((α : ℂ) * x) x) α :=
      hs2.mul (hf_at.comp_hasDerivAt α hray)
    have hder_eq : 2 * (α * f ((α : ℂ) * x)) + α ^ 2 * fderiv ℝ f ((α : ℂ) * x) x =
        2 * α * f ((α : ℂ) * x) + α ^ 2 * fderiv ℝ f ((α : ℂ) * x) x := by ring
    rwa [hder_eq]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hftc ((hint1.const_mul 2).add hint2)

/-- **Winding-weighted dilation boundary-integral identity** for any closed AC curve `γ`. -/
theorem integral_windingWeight_mul_eq_dilationBoundary
    {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hf : ContDiff ℝ 1 f) :
    (∫ z : ℂ, TauCeti.Green.windingWeight γ a b z * f z) =
      ∫ t in a..b, radialDilationCoeff f (γ t) * cross2D (γ t) (deriv γ t) := by
  have hg_cd : ContDiff ℝ 1 (radialDilationCoeff f) := contDiff_radialDilationCoeff hf
  have hX : ContDiff ℝ 1 (fun z : ℂ ↦ radialDilationCoeff f z * z.re) :=
    hg_cd.mul Complex.reCLM.contDiff
  have hY : ContDiff ℝ 1 (fun z : ℂ ↦ radialDilationCoeff f z * z.im) :=
    hg_cd.mul Complex.imCLM.contDiff
  have hgreen := (PaperLib.Green.green_ac_flux_global hab hγ hclosed hX hY).2.2
  have hdiv := planarDiv_radialDilation hf
  simp_rw [fluxFun_eq_cross2D, hdiv] at hgreen
  exact hgreen.symm

/-- **Real dilation boundary-integral identity on positively oriented Jordan domains**. -/
theorem integral_filledHull_sdiff_eq_dilationBoundary_real
    {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hsign : TauCeti.Contour.jordanSign γ a b = 1)
    (hf : ContDiff ℝ 1 f) :
    (∫ z in TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b), f z) =
      ∫ t in a..b, radialDilationCoeff f (γ t) * cross2D (γ t) (deriv γ t) := by
  have hg_cd : ContDiff ℝ 1 (radialDilationCoeff f) := contDiff_radialDilationCoeff hf
  have hX : ContDiff ℝ 1 (fun z : ℂ ↦ radialDilationCoeff f z * z.re) :=
    hg_cd.mul Complex.reCLM.contDiff
  have hY : ContDiff ℝ 1 (fun z : ℂ ↦ radialDilationCoeff f z * z.im) :=
    hg_cd.mul Complex.imCLM.contDiff
  have hgreen := (TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj isOpen_univ
    (subset_univ _) hX.contDiffOn hY.contDiffOn).2.2
  have hdiv : ∀ x : ℂ, fderiv ℝ (fun z ↦ radialDilationCoeff f z * z.re) x 1 +
      fderiv ℝ (fun z ↦ radialDilationCoeff f z * z.im) x Complex.I = f x := fun x ↦ by
    rw [← PaperLib.Green.planarDiv_apply]; exact planarDiv_radialDilation hf x
  simp_rw [hdiv] at hgreen
  rw [hsign, Int.cast_one, one_mul] at hgreen
  have hflux : (∫ t in a..b, (radialDilationCoeff f (γ t) * (γ t).re) * (deriv γ t).im -
      (radialDilationCoeff f (γ t) * (γ t).im) * (deriv γ t).re) =
      ∫ t in a..b, radialDilationCoeff f (γ t) * cross2D (γ t) (deriv γ t) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [cross2D_apply]; ring
  rw [hflux] at hgreen
  exact hgreen.symm

/-- **Complex dilation boundary-integral identity on positively oriented Jordan domains**:
$\iint_\Omega f(x)\,dx =
\int_{\partial\Omega} (\int_0^1 \alpha f(\alpha x)\,d\alpha)\,(x \times ds)$. -/
theorem integral_filledHull_sdiff_eq_dilationBoundary
    {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hsign : TauCeti.Contour.jordanSign γ a b = 1)
    (hf : ContDiff ℝ 1 f) :
    (∫ z in TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b), f z) =
      ∫ t in a..b, radialDilationCoeffC f (γ t) * (cross2D (γ t) (deriv γ t) : ℂ) := by
  let D := TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  have hre_cd : ContDiff ℝ 1 (fun z ↦ (f z).re) := Complex.reCLM.contDiff.comp hf
  have him_cd : ContDiff ℝ 1 (fun z ↦ (f z).im) := Complex.imCLM.contDiff.comp hf
  have hint_re : IntegrableOn (fun z ↦ (f z).re) D := by
    have hX : ContDiff ℝ 1 (fun z : ℂ ↦ radialDilationCoeff (fun z ↦ (f z).re) z * z.re) :=
      (contDiff_radialDilationCoeff hre_cd).mul Complex.reCLM.contDiff
    have hY : ContDiff ℝ 1 (fun z : ℂ ↦ radialDilationCoeff (fun z ↦ (f z).re) z * z.im) :=
      (contDiff_radialDilationCoeff hre_cd).mul Complex.imCLM.contDiff
    have hg := (TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj isOpen_univ (subset_univ _)
      hX.contDiffOn hY.contDiffOn).2.1
    have hdiv : ∀ x : ℂ, fderiv ℝ (fun z ↦ radialDilationCoeff (fun z ↦ (f z).re) z * z.re) x 1 +
        fderiv ℝ (fun z ↦ radialDilationCoeff (fun z ↦ (f z).re) z * z.im) x Complex.I =
        (f x).re := fun x ↦ by
      rw [← PaperLib.Green.planarDiv_apply]; exact planarDiv_radialDilation hre_cd x
    simp_rw [hdiv] at hg; exact hg
  have hint_im : IntegrableOn (fun z ↦ (f z).im) D := by
    have hX : ContDiff ℝ 1 (fun z : ℂ ↦ radialDilationCoeff (fun z ↦ (f z).im) z * z.re) :=
      (contDiff_radialDilationCoeff him_cd).mul Complex.reCLM.contDiff
    have hY : ContDiff ℝ 1 (fun z : ℂ ↦ radialDilationCoeff (fun z ↦ (f z).im) z * z.im) :=
      (contDiff_radialDilationCoeff him_cd).mul Complex.imCLM.contDiff
    have hg := (TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj isOpen_univ (subset_univ _)
      hX.contDiffOn hY.contDiffOn).2.1
    have hdiv : ∀ x : ℂ, fderiv ℝ (fun z ↦ radialDilationCoeff (fun z ↦ (f z).im) z * z.re) x 1 +
        fderiv ℝ (fun z ↦ radialDilationCoeff (fun z ↦ (f z).im) z * z.im) x Complex.I =
        (f x).im := fun x ↦ by
      rw [← PaperLib.Green.planarDiv_apply]; exact planarDiv_radialDilation him_cd x
    simp_rw [hdiv] at hg; exact hg
  have hint_f : IntegrableOn f D := by
    have hdecomp : f = fun z ↦ ((f z).re : ℂ) + ((f z).im : ℂ) * Complex.I :=
      funext fun z ↦ (Complex.re_add_im (f z)).symm
    rw [hdecomp]
    exact (Complex.ofRealCLM.integrable_comp hint_re).add
      ((Complex.ofRealCLM.integrable_comp hint_im).mul_const Complex.I)
  have hint_bnd : IntervalIntegrable
      (fun t ↦ radialDilationCoeffC f (γ t) * (cross2D (γ t) (deriv γ t) : ℂ)) volume a b := by
    have hcoeff_cont : Continuous (radialDilationCoeffC f) := by
      have hdecomp : radialDilationCoeffC f = fun z ↦
          (radialDilationCoeff (fun w ↦ (f w).re) z : ℂ) +
            (radialDilationCoeff (fun w ↦ (f w).im) z : ℂ) * Complex.I :=
        funext fun z ↦ by
          rw [← re_radialDilationCoeffC hf.continuous z, ← im_radialDilationCoeffC hf.continuous z]
          exact (Complex.re_add_im (radialDilationCoeffC f z)).symm
      rw [hdecomp]
      have hc1 := (contDiff_radialDilationCoeff hre_cd).continuous
      have hc2 := (contDiff_radialDilationCoeff him_cd).continuous
      fun_prop
    have hd := hγ.intervalIntegrable_deriv_of_finiteDimensional
    have hcross_int : IntervalIntegrable (fun t ↦ cross2D (γ t) (deriv γ t)) volume a b := by
      have hre_d : IntervalIntegrable (fun t ↦ (deriv γ t).re) volume a b :=
        ⟨Complex.reCLM.integrable_comp hd.1, Complex.reCLM.integrable_comp hd.2⟩
      have him_d : IntervalIntegrable (fun t ↦ (deriv γ t).im) volume a b :=
        ⟨Complex.imCLM.integrable_comp hd.1, Complex.imCLM.integrable_comp hd.2⟩
      exact (him_d.continuousOn_mul (Complex.continuous_re.comp_continuousOn hγ.continuousOn)).sub
        (hre_d.continuousOn_mul (Complex.continuous_im.comp_continuousOn hγ.continuousOn))
    have hcross_c : IntervalIntegrable (fun t ↦ (cross2D (γ t) (deriv γ t) : ℂ)) volume a b :=
      ⟨Complex.ofRealCLM.integrable_comp hcross_int.1,
        Complex.ofRealCLM.integrable_comp hcross_int.2⟩
    exact hcross_c.continuousOn_mul (hcoeff_cont.comp_continuousOn hγ.continuousOn)
  apply Complex.ext
  · have hL : (∫ z in D, f z).re = ∫ z in D, (f z).re :=
      (Complex.reCLM.integral_comp_comm hint_f).symm
    have hR : (∫ t in a..b, radialDilationCoeffC f (γ t) * (cross2D (γ t) (deriv γ t) : ℂ)).re =
        ∫ t in a..b, (radialDilationCoeffC f (γ t) * (cross2D (γ t) (deriv γ t) : ℂ)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint_bnd).symm
    change (∫ z in D, f z).re = _
    rw [hL, hR, integral_filledHull_sdiff_eq_dilationBoundary_real hab hγ hclosed hinj hsign hre_cd]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      re_radialDilationCoeffC hf.continuous]
  · have hL : (∫ z in D, f z).im = ∫ z in D, (f z).im :=
      (Complex.imCLM.integral_comp_comm hint_f).symm
    have hR : (∫ t in a..b, radialDilationCoeffC f (γ t) * (cross2D (γ t) (deriv γ t) : ℂ)).im =
        ∫ t in a..b, (radialDilationCoeffC f (γ t) * (cross2D (γ t) (deriv γ t) : ℂ)).im :=
      (Complex.imCLM.intervalIntegral_comp_comm hint_bnd).symm
    change (∫ z in D, f z).im = _
    rw [hL, hR, integral_filledHull_sdiff_eq_dilationBoundary_real hab hγ hclosed hinj hsign him_cd]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      im_radialDilationCoeffC hf.continuous]

private lemma contDiff_fresnelKernel_right_dq (lam z : ℝ) (w : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fresnelKernel lam z w) := by
  have hnsq : ContDiff ℝ n (fun ζ : ℂ ↦ (ζ - w).re * (ζ - w).re + (ζ - w).im * (ζ - w).im) := by
    have hsub : ContDiff ℝ n (fun ζ : ℂ ↦ ζ - w) := contDiff_id.sub contDiff_const
    exact (Complex.reCLM.contDiff.comp hsub |>.mul (Complex.reCLM.contDiff.comp hsub)).add
      (Complex.imCLM.contDiff.comp hsub |>.mul (Complex.imCLM.contDiff.comp hsub))
  have heq : fresnelKernel lam z w = fun ζ : ℂ ↦
      Complex.exp ((Complex.I * Real.pi / ((lam : ℂ) * z)) *
        (((ζ - w).re * (ζ - w).re + (ζ - w).im * (ζ - w).im : ℝ) : ℂ)) := by
    ext ζ
    rw [fresnelKernel_def, Complex.normSq_eq_norm_sq, norm_sub_rev w ζ,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [heq]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hnsq)).cexp

/-- **Fresnel potential dilation boundary reduction** (Section 3.1, Eqs. `(1)` and `(11)`–`(12)`):
for a positively oriented simple closed AC curve `γ` on `[a, b]`, the 2D Fresnel diffraction
integral over the interior `Ω = filledHull Γ \ Γ` equals `(1 / (I * lam * z))` times the
radial-dilation boundary integral of `fresnelKernel lam z w`. -/
theorem fresnelPotential_filledHull_sdiff_eq_dilationBoundary
    {lam z : ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hsign : TauCeti.Contour.jordanSign γ a b = 1) (w : ℂ) :
    fresnelPotential lam z
        (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) w =
      (1 / (Complex.I * lam * z)) *
        ∫ t in a..b,
          radialDilationCoeffC (fresnelKernel lam z w) (γ t) *
            (cross2D (γ t) (deriv γ t) : ℂ) := by
  rw [fresnelPotential_apply, integral_filledHull_sdiff_eq_dilationBoundary hab hγ hclosed hinj
    hsign (contDiff_fresnelKernel_right_dq lam z w)]

/-- **Signed area via cross product**: `TauCeti.signedArea γ a b = (1 / 2) * ∫ t in a..b, cross2D`.
-/
theorem signedArea_eq_half_integral_cross2D (γ : ℝ → ℂ) (a b : ℝ) :
    TauCeti.signedArea γ a b = (1 / 2 : ℝ) * ∫ t in a..b, cross2D (γ t) (deriv γ t) := by
  rw [TauCeti.signedArea_def]; simp_rw [cross2D_apply]; ring

/-! ### Part 2: Dilation areal quadrature rule and polynomial / trig-poly exactness -/

/-- Discrete vector line quadrature rule $\sum_{i=1}^n \mathbf{f}(X_i, Y_i) \cdot (W_i, V_i)$. -/
def vectorLineQuad {n : ℕ} (X W : Fin n → ℂ) (F₁ F₂ : ℂ → ℝ) : ℝ :=
  ∑ i : Fin n, (F₁ (X i) * (W i).re + F₂ (X i) * (W i).im)

theorem vectorLineQuad_def {n : ℕ} (X W : Fin n → ℂ) (F₁ F₂ : ℂ → ℝ) :
    vectorLineQuad X W F₁ F₂ = ∑ i : Fin n, (F₁ (X i) * (W i).re + F₂ (X i) * (W i).im) := by rfl

/-- Evaluation formula for `vectorLineQuad`. -/
@[simp, grind =]
theorem vectorLineQuad_apply {n : ℕ} (X W : Fin n → ℂ) (F₁ F₂ : ℂ → ℝ) :
    vectorLineQuad X W F₁ F₂ = ∑ i : Fin n, (F₁ (X i) * (W i).re + F₂ (X i) * (W i).im) := by rfl

/-- Radial-boundary areal quadrature node $\alpha_l (X_i, Y_i)$ with `m = M + 1`
Gauss–Legendre nodes on `(0, 1)`. -/
def dilationArealNode (M : ℕ) {n : ℕ} (X : Fin n → ℂ) (l : Fin (M + 1)) (i : Fin n) : ℂ :=
  (Quadrature.gaussLegendreUnitNodes M l : ℝ) • X i

theorem dilationArealNode_def (M : ℕ) {n : ℕ} (X : Fin n → ℂ) (l : Fin (M + 1)) (i : Fin n) :
    dilationArealNode M X l i = (Quadrature.gaussLegendreUnitNodes M l : ℝ) • X i := by rfl

/-- Evaluation formula for `dilationArealNode`. -/
@[simp, grind =]
theorem dilationArealNode_apply (M : ℕ) {n : ℕ} (X : Fin n → ℂ) (l : Fin (M + 1)) (i : Fin n) :
    dilationArealNode M X l i = (Quadrature.gaussLegendreUnitNodes M l : ℝ) • X i := by rfl

/-- Radial-boundary areal quadrature weight $\alpha_l \tilde{w}_l (X_i V_i - Y_i W_i)$. -/
def dilationArealWeight (M : ℕ) {n : ℕ} (X W : Fin n → ℂ) (l : Fin (M + 1)) (i : Fin n) : ℝ :=
  Quadrature.gaussLegendreUnitNodes M l * (Quadrature.gaussLegendreUnitRule M).weights l *
    cross2D (X i) (W i)

theorem dilationArealWeight_def (M : ℕ) {n : ℕ} (X W : Fin n → ℂ)
    (l : Fin (M + 1)) (i : Fin n) :
    dilationArealWeight M X W l i =
      Quadrature.gaussLegendreUnitNodes M l * (Quadrature.gaussLegendreUnitRule M).weights l *
        cross2D (X i) (W i) := by rfl

/-- Evaluation formula for `dilationArealWeight`. -/
@[simp, grind =]
theorem dilationArealWeight_apply (M : ℕ) {n : ℕ} (X W : Fin n → ℂ)
    (l : Fin (M + 1)) (i : Fin n) :
    dilationArealWeight M X W l i =
      Quadrature.gaussLegendreUnitNodes M l * (Quadrature.gaussLegendreUnitRule M).weights l *
        cross2D (X i) (W i) := by rfl

/-- Real-valued tensor-product dilation areal quadrature sum over `(M + 1) * n` nodes. -/
def dilationArealQuadR (M : ℕ) {n : ℕ} (X W : Fin n → ℂ) (f : ℂ → ℝ) : ℝ :=
  ∑ l : Fin (M + 1), ∑ i : Fin n, dilationArealWeight M X W l i * f (dilationArealNode M X l i)

theorem dilationArealQuadR_def (M : ℕ) {n : ℕ} (X W : Fin n → ℂ) (f : ℂ → ℝ) :
    dilationArealQuadR M X W f =
      ∑ l : Fin (M + 1), ∑ i : Fin n,
        dilationArealWeight M X W l i * f (dilationArealNode M X l i) := by rfl

/-- Evaluation formula for `dilationArealQuadR`. -/
@[simp, grind =]
theorem dilationArealQuadR_apply (M : ℕ) {n : ℕ} (X W : Fin n → ℂ) (f : ℂ → ℝ) :
    dilationArealQuadR M X W f =
      ∑ l : Fin (M + 1), ∑ i : Fin n,
        dilationArealWeight M X W l i * f (dilationArealNode M X l i) := by rfl

/-- Complex-valued tensor-product dilation areal quadrature sum over `(M + 1) * n` nodes. -/
def dilationArealQuad (M : ℕ) {n : ℕ} (X W : Fin n → ℂ) (f : ℂ → ℂ) : ℂ :=
  ∑ l : Fin (M + 1), ∑ i : Fin n,
    (dilationArealWeight M X W l i : ℂ) * f (dilationArealNode M X l i)

theorem dilationArealQuad_def (M : ℕ) {n : ℕ} (X W : Fin n → ℂ) (f : ℂ → ℂ) :
    dilationArealQuad M X W f =
      ∑ l : Fin (M + 1), ∑ i : Fin n,
        (dilationArealWeight M X W l i : ℂ) * f (dilationArealNode M X l i) := by rfl

/-- Evaluation formula for `dilationArealQuad`. -/
@[simp, grind =]
theorem dilationArealQuad_apply (M : ℕ) {n : ℕ} (X W : Fin n → ℂ) (f : ℂ → ℂ) :
    dilationArealQuad M X W f =
      ∑ l : Fin (M + 1), ∑ i : Fin n,
        (dilationArealWeight M X W l i : ℂ) * f (dilationArealNode M X l i) := by rfl

/-- Flattened `N = (M + 1) * n` areal quadrature nodes indexed by `Fin ((M + 1) * n)`. -/
def dilationArealFlatNode (M : ℕ) {n : ℕ} (X : Fin n → ℂ) (j : Fin ((M + 1) * n)) : ℂ :=
  let p := finProdFinEquiv.symm j
  dilationArealNode M X p.1 p.2

/-- Flattened `N = (M + 1) * n` areal quadrature weights indexed by `Fin ((M + 1) * n)`. -/
def dilationArealFlatWeight (M : ℕ) {n : ℕ} (X W : Fin n → ℂ) (j : Fin ((M + 1) * n)) : ℝ :=
  let p := finProdFinEquiv.symm j
  dilationArealWeight M X W p.1 p.2

/-- Direct Fresnel sum `fresnelDirectSum` evaluated on the flattened dilation areal quadrature rule
coincides with `(1 / (I * lam * z)) * dilationArealQuad`. -/
theorem fresnelDirectSum_dilationAreal_eq (M : ℕ) {n : ℕ} (lam z : ℝ)
    (X W : Fin n → ℂ) (ζ : ℂ) :
    fresnelDirectSum lam z (dilationArealFlatNode M X) (dilationArealFlatWeight M X W) ζ =
      (1 / (Complex.I * lam * z)) *
        dilationArealQuad M X W (fun x ↦ fresnelKernel lam z ζ x) := by
  rw [fresnelDirectSum_apply, dilationArealQuad_apply]
  congr 1
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [dilationArealFlatNode, dilationArealFlatWeight, mul_comm]

/-- **Iterated quadrature decomposition**: `dilationArealQuadR` applies `vectorLineQuad` to the
rotated radial vector field `(-G(x) y, G(x) x)` integrated via Gauss–Legendre on `(0, 1)`. -/
theorem dilationArealQuadR_eq_vectorLineQuad (M : ℕ) {n : ℕ} (X W : Fin n → ℂ) (f : ℂ → ℝ) :
    dilationArealQuadR M X W f =
      vectorLineQuad X W
        (fun z ↦ -((Quadrature.gaussLegendreUnitRule M).eval
          (fun α ↦ α * f ((α : ℂ) * z))) * z.im)
        (fun z ↦ (Quadrature.gaussLegendreUnitRule M).eval
          (fun α ↦ α * f ((α : ℂ) * z)) * z.re) := by
  rw [dilationArealQuadR_apply, vectorLineQuad_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dilationArealWeight_apply, dilationArealNode_apply, cross2D_apply,
    Quadrature.UnitRule.eval_apply (E := ℝ), Quadrature.gaussLegendreUnitRule_nodes]
  simp only [Complex.real_smul, smul_eq_mul (α := ℝ), Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- $n$-point periodic trapezoidal boundary nodes $X_i = \gamma(2\pi i / n)$ on $[0, 2\pi)$. -/
def periodicTrapezoidNode (γ : ℝ → ℂ) (n : ℕ) (i : Fin n) : ℂ :=
  γ (Quadrature.circleTrapezoidalNode n i)

theorem periodicTrapezoidNode_def (γ : ℝ → ℂ) (n : ℕ) (i : Fin n) :
    periodicTrapezoidNode γ n i = γ (Quadrature.circleTrapezoidalNode n i) := by rfl

/-- Evaluation formula for `periodicTrapezoidNode`. -/
@[simp, grind =]
theorem periodicTrapezoidNode_apply (γ : ℝ → ℂ) (n : ℕ) (i : Fin n) :
    periodicTrapezoidNode γ n i = γ (Quadrature.circleTrapezoidalNode n i) := by rfl

/-- $n$-point periodic trapezoidal boundary vector weights
$(W_i, V_i) = \frac{2\pi}{n} \gamma'(2\pi i / n)$. -/
def periodicTrapezoidWeight (γ : ℝ → ℂ) (n : ℕ) (i : Fin n) : ℂ :=
  (2 * Real.pi / (n : ℝ)) • deriv γ (Quadrature.circleTrapezoidalNode n i)

theorem periodicTrapezoidWeight_def (γ : ℝ → ℂ) (n : ℕ) (i : Fin n) :
    periodicTrapezoidWeight γ n i =
      (2 * Real.pi / (n : ℝ)) • deriv γ (Quadrature.circleTrapezoidalNode n i) := by rfl

/-- Evaluation formula for `periodicTrapezoidWeight`. -/
@[simp, grind =]
theorem periodicTrapezoidWeight_apply (γ : ℝ → ℂ) (n : ℕ) (i : Fin n) :
    periodicTrapezoidWeight γ n i =
      (2 * Real.pi / (n : ℝ)) • deriv γ (Quadrature.circleTrapezoidalNode n i) := by rfl

/-- Evaluation of `vectorLineQuad` on `periodicTrapezoidNode` and `periodicTrapezoidWeight`. -/
theorem vectorLineQuad_periodicTrapezoid (γ : ℝ → ℂ) (n : ℕ) (F₁ F₂ : ℂ → ℝ) :
    vectorLineQuad (periodicTrapezoidNode γ n) (periodicTrapezoidWeight γ n) F₁ F₂ =
      (2 * Real.pi / (n : ℝ)) * ∑ i : Fin n,
        (F₁ (γ (Quadrature.circleTrapezoidalNode n i)) *
            (deriv γ (Quadrature.circleTrapezoidalNode n i)).re +
          F₂ (γ (Quadrature.circleTrapezoidalNode n i)) *
            (deriv γ (Quadrature.circleTrapezoidalNode n i)).im) := by
  rw [vectorLineQuad_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [periodicTrapezoidNode_apply, periodicTrapezoidWeight_apply, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma differentiable_of_isTrigPolyDeg {d : ℕ} {w : ℝ → ℝ}
    (hw : Quadrature.IsTrigPolyDeg d w) : Differentiable ℝ w := by
  induction hw with
  | monomial _ _ => fun_prop
  | add _ _ ih1 ih2 => exact ih1.add ih2

private lemma contDiff_of_isTrigPolyDeg {d : ℕ} {w : ℝ → ℝ}
    (hw : Quadrature.IsTrigPolyDeg d w) : ContDiff ℝ 1 w := by
  induction hw with
  | monomial _ _ => fun_prop
  | add _ _ ih1 ih2 => exact ih1.add ih2

private lemma isTrigPolyDeg_pow {D : ℕ} {w : ℝ → ℝ}
    (hw : Quadrature.IsTrigPolyDeg D w) :
    ∀ k : ℕ, Quadrature.IsTrigPolyDeg (k * D) (fun t ↦ w t ^ k)
  | 0 => by simpa using Quadrature.isTrigPolyDeg_const 1 0
  | k + 1 => by
    have hpow : (fun t ↦ w t ^ (k + 1)) = fun t ↦ w t ^ k * w t := by ext t; rw [pow_succ]
    rw [hpow, show (k + 1) * D = k * D + D by ring]
    exact (isTrigPolyDeg_pow hw k).mul hw

/-- Derivatives of trigonometric polynomials of degree `≤ d` have degree `≤ d`. -/
theorem isTrigPolyDeg_deriv {d : ℕ} {w : ℝ → ℝ} (hw : Quadrature.IsTrigPolyDeg d w) :
    Quadrature.IsTrigPolyDeg d (deriv w) := by
  induction hw with
  | monomial hab c =>
    rename_i a b
    have hderiv : deriv (fun θ : ℝ ↦ c * (Real.cos θ ^ a * Real.sin θ ^ b)) =
        fun θ : ℝ ↦
          (c * (b : ℝ)) * (Real.cos θ ^ (a + 1) * Real.sin θ ^ (b - 1)) +
            (-(c * (a : ℝ))) * (Real.cos θ ^ (a - 1) * Real.sin θ ^ (b + 1)) := by
      ext θ
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos s ^ a)
          (-(a : ℝ) * Real.cos θ ^ (a - 1) * Real.sin θ) θ := by
        convert (Real.hasDerivAt_cos θ).pow a using 1
        ring
      have hs : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ b)
          ((b : ℝ) * Real.sin θ ^ (b - 1) * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).pow b
      have hmul : HasDerivAt (fun s : ℝ ↦ c * (Real.cos s ^ a * Real.sin s ^ b))
          (c * ((-(a : ℝ) * Real.cos θ ^ (a - 1) * Real.sin θ) * Real.sin θ ^ b +
            Real.cos θ ^ a * ((b : ℝ) * Real.sin θ ^ (b - 1) * Real.cos θ))) θ :=
        (hc.mul hs).const_mul c
      rw [hmul.deriv]
      cases a <;> cases b <;> simp [pow_succ] <;> ring
    rw [hderiv]
    refine Quadrature.IsTrigPolyDeg.add ?_ ?_
    · by_cases hb : b = 0
      · subst hb; simp [Quadrature.isTrigPolyDeg_const]
      · exact Quadrature.IsTrigPolyDeg.monomial (by omega) _
    · by_cases ha : a = 0
      · subst ha; simp [Quadrature.isTrigPolyDeg_const]
      · exact Quadrature.IsTrigPolyDeg.monomial (by omega) _
  | add h₁ h₂ ih₁ ih₂ =>
    rename_i w₁ w₂
    have hdiff1 := differentiable_of_isTrigPolyDeg h₁
    have hdiff2 := differentiable_of_isTrigPolyDeg h₂
    have hadd : deriv (fun θ ↦ w₁ θ + w₂ θ) = fun θ ↦ deriv w₁ θ + deriv w₂ θ := by
      ext θ; exact deriv_add (hdiff1 θ) (hdiff2 θ)
    rw [hadd]
    exact ih₁.add ih₂

/-- If `γ : ℝ → ℂ` has coordinates of trigonometric degree `≤ D`, then
`t ↦ cross2D (γ t) (deriv γ t)` has trigonometric degree `≤ 2 * D`. -/
theorem isTrigPolyDeg_cross2D {D : ℕ} {γ : ℝ → ℂ}
    (hre : Quadrature.IsTrigPolyDeg D (fun t ↦ (γ t).re))
    (him : Quadrature.IsTrigPolyDeg D (fun t ↦ (γ t).im)) :
    Quadrature.IsTrigPolyDeg (2 * D) (fun t ↦ cross2D (γ t) (deriv γ t)) := by
  have hd_re : Differentiable ℝ (fun t ↦ (γ t).re) := differentiable_of_isTrigPolyDeg hre
  have hd_im : Differentiable ℝ (fun t ↦ (γ t).im) := differentiable_of_isTrigPolyDeg him
  have hγ_diff : Differentiable ℝ γ := fun t ↦ by
    have hdecomp : γ = fun s ↦ ((γ s).re : ℂ) + ((γ s).im : ℂ) * Complex.I :=
      funext fun s ↦ (Complex.re_add_im (γ s)).symm
    rw [hdecomp]
    exact ((Complex.ofRealCLM.differentiable.comp hd_re) t).add
      (((Complex.ofRealCLM.differentiable.comp hd_im) t).mul_const Complex.I)
  have hderiv_re : (fun t ↦ (deriv γ t).re) = deriv (fun t ↦ (γ t).re) := by
    ext t
    have h := (Complex.reCLM.hasFDerivAt.comp t (hγ_diff t).hasFDerivAt).hasDerivAt.deriv
    simpa [Function.comp_def] using h.symm
  have hderiv_im : (fun t ↦ (deriv γ t).im) = deriv (fun t ↦ (γ t).im) := by
    ext t
    have h := (Complex.imCLM.hasFDerivAt.comp t (hγ_diff t).hasFDerivAt).hasDerivAt.deriv
    simpa [Function.comp_def] using h.symm
  have hcross_eq : (fun t ↦ cross2D (γ t) (deriv γ t)) =
      fun t ↦ (γ t).re * deriv (fun s ↦ (γ s).im) t - (γ t).im * deriv (fun s ↦ (γ s).re) t := by
    ext t; rw [cross2D_apply, ← hderiv_re, ← hderiv_im]
  rw [hcross_eq, show 2 * D = D + D by omega]
  exact (hre.mul (isTrigPolyDeg_deriv him)).sub (him.mul (isTrigPolyDeg_deriv hre))

/-- **Polynomial–trigonometric exactness of dilation areal quadrature**: if `γ` is a positively
oriented simple closed curve on `[0, 2π]` whose Cartesian coordinates are trigonometric
polynomials of degree `≤ D`, then `dilationArealQuadR` integrates `z.re ^ a * z.im ^ b`
with zero error whenever `a + b ≤ 2 * M` and `(a + b + 2) * D < n`. -/
theorem dilationArealQuadR_monomial_exact
    {M n D a b : ℕ} {γ : ℝ → ℂ}
    (hclosed : γ 0 = γ (2 * Real.pi)) (hinj : InjOn γ (Ico 0 (2 * Real.pi)))
    (hsign : TauCeti.Contour.jordanSign γ 0 (2 * Real.pi) = 1)
    (hre : Quadrature.IsTrigPolyDeg D (fun t ↦ (γ t).re))
    (him : Quadrature.IsTrigPolyDeg D (fun t ↦ (γ t).im))
    (hab_rad : a + b ≤ 2 * M) (hab_bdry : (a + b + 2) * D < n) :
    (∫ z in TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \ (γ '' uIcc 0 (2 * Real.pi)),
        z.re ^ a * z.im ^ b) =
      dilationArealQuadR M (periodicTrapezoidNode γ n) (periodicTrapezoidWeight γ n)
        (fun z ↦ z.re ^ a * z.im ^ b) := by
  have hγ_cd : ContDiff ℝ 1 γ := by
    have hdecomp : γ = fun s ↦ ((γ s).re : ℂ) + ((γ s).im : ℂ) * Complex.I :=
      funext fun s ↦ (Complex.re_add_im (γ s)).symm
    rw [hdecomp]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_of_isTrigPolyDeg hre)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_of_isTrigPolyDeg him)).mul contDiff_const)
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn hγ_cd.contDiffOn).absolutelyContinuousOnInterval
  have hf_cd : ContDiff ℝ 1 (fun z : ℂ ↦ z.re ^ a * z.im ^ b) :=
    (Complex.reCLM.contDiff.pow a).mul (Complex.imCLM.contDiff.pow b)
  rw [integral_filledHull_sdiff_eq_dilationBoundary_real Real.two_pi_pos hγ_ac hclosed hinj hsign
    hf_cd]
  have hrad_val : ∀ x : ℂ, radialDilationCoeff (fun z : ℂ ↦ z.re ^ a * z.im ^ b) x =
      (∫ α in (0 : ℝ)..1, α ^ (a + b + 1)) * (x.re ^ a * x.im ^ b) := fun x ↦ by
    rw [radialDilationCoeff_apply, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, mul_pow]
    rw [pow_add, pow_add]; ring
  have hgl_exact : (Quadrature.gaussLegendreUnitRule M).eval (fun α ↦ α ^ (a + b + 1)) =
      ∫ α in (0 : ℝ)..1, α ^ (a + b + 1) := by
    have hpow : (Quadrature.gaussLegendreUnitRule M).eval (fun α : ℝ ↦ α ^ (a + b + 1)) =
        ((a + b + 1 : ℕ) + 1 : ℝ)⁻¹ :=
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule M).eval_pow (k := a + b + 1) (by omega)
    have hint : (∫ α in (0 : ℝ)..1, α ^ (a + b + 1)) = ((a + b + 1 : ℕ) + 1 : ℝ)⁻¹ := by
      rw [integral_pow]; simp [one_div]
    exact hpow.trans hint.symm
  have hgl_point : ∀ x : ℂ,
      (Quadrature.gaussLegendreUnitRule M).eval
        (fun α ↦ α * (((α : ℂ) * x).re ^ a * ((α : ℂ) * x).im ^ b)) =
      radialDilationCoeff (fun z : ℂ ↦ z.re ^ a * z.im ^ b) x := fun x ↦ by
    rw [hrad_val, ← hgl_exact]
    simp only [Quadrature.UnitRule.eval_apply (E := ℝ), smul_eq_mul (α := ℝ), Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_pow,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pow_add, pow_add]; ring
  have htrig_prod : Quadrature.IsTrigPolyDeg ((a + b + 2) * D)
      (fun t ↦ ((γ t).re ^ a * (γ t).im ^ b) * cross2D (γ t) (deriv γ t)) := by
    rw [show (a + b + 2) * D = (a * D + b * D) + 2 * D by ring]
    exact ((isTrigPolyDeg_pow hre a).mul (isTrigPolyDeg_pow him b)).mul
      (isTrigPolyDeg_cross2D hre him)
  have htrap := Quadrature.integral_trigPoly_eq_trapezoidal htrig_prod hab_bdry
  simp_rw [hrad_val]
  have hint_factor :
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        ((∫ α in (0 : ℝ)..1, α ^ (a + b + 1)) * ((γ t).re ^ a * (γ t).im ^ b)) *
          cross2D (γ t) (deriv γ t)) =
      (∫ α in (0 : ℝ)..1, α ^ (a + b + 1)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), ((γ t).re ^ a * (γ t).im ^ b) * cross2D (γ t) (deriv γ t) :=
    by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hint_factor, htrap, dilationArealQuadR_eq_vectorLineQuad, vectorLineQuad_periodicTrapezoid]
  simp_rw [hgl_point, hrad_val]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cross2D_apply]; ring

/-! ### Part 3: Smooth kite domain analysis (Section 3.1) -/

/-- Smooth `2π`-periodic kite boundary parametrization
`(X(t), Y(t)) = (0.5 cos t + 0.5 cos 2t, sin t)` (Section 3.1 of `arXiv:2010.05978v2`). -/
def kiteCurve (t : ℝ) : ℂ :=
  ⟨(1 / 2 : ℝ) * Real.cos t + (1 / 2 : ℝ) * Real.cos (2 * t), Real.sin t⟩

theorem kiteCurve_def (t : ℝ) :
    kiteCurve t = ⟨(1 / 2 : ℝ) * Real.cos t + (1 / 2 : ℝ) * Real.cos (2 * t), Real.sin t⟩ := by
  rfl

/-- Evaluation formula for `kiteCurve`. -/
@[simp, grind =]
theorem kiteCurve_apply (t : ℝ) :
    kiteCurve t = ⟨(1 / 2 : ℝ) * Real.cos t + (1 / 2 : ℝ) * Real.cos (2 * t), Real.sin t⟩ := by
  rfl

theorem kiteCurve_re (t : ℝ) :
    (kiteCurve t).re = (1 / 2 : ℝ) * Real.cos t + (1 / 2 : ℝ) * Real.cos (2 * t) := by rfl

theorem kiteCurve_im (t : ℝ) : (kiteCurve t).im = Real.sin t := by rfl

/-- `kiteCurve` is infinitely differentiable on `ℝ`. -/
theorem contDiff_kiteCurve {n : WithTop ℕ∞} : ContDiff ℝ n kiteCurve := by
  have hdecomp : kiteCurve = fun t : ℝ ↦
      (((1 / 2 : ℝ) * Real.cos t + (1 / 2 : ℝ) * Real.cos (2 * t) : ℝ) : ℂ) +
        (Real.sin t : ℂ) * Complex.I :=
    funext fun t ↦ (Complex.re_add_im (kiteCurve t)).symm
  rw [hdecomp]
  exact (Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul Real.contDiff_cos).add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))).add
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const)

/-- `kiteCurve` is `2π`-periodic. -/
theorem kiteCurve_periodic : Function.Periodic kiteCurve (2 * Real.pi) := fun t ↦ by
  apply Complex.ext
  · simp only [kiteCurve_re, Real.cos_add_two_pi,
      show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring]
  · simp only [kiteCurve_im, Real.sin_add_two_pi]

/-- Endpoint closure `kiteCurve 0 = kiteCurve (2 * π)`. -/
theorem kiteCurve_zero_eq_two_pi : kiteCurve 0 = kiteCurve (2 * Real.pi) := by
  simpa using (kiteCurve_periodic 0).symm

/-- `kiteCurve` is absolutely continuous on every closed interval `[a, b]`. -/
theorem absolutelyContinuousOnInterval_kiteCurve (a b : ℝ) :
    AbsolutelyContinuousOnInterval kiteCurve a b :=
  (TauCeti.IsPiecewiseC1On.of_contDiffOn
    (contDiff_kiteCurve (n := 1)).contDiffOn).absolutelyContinuousOnInterval

/-- Exact derivative of `kiteCurve`. -/
theorem deriv_kiteCurve (t : ℝ) :
    deriv kiteCurve t = ⟨-(1 / 2 : ℝ) * Real.sin t - Real.sin (2 * t), Real.cos t⟩ := by
  have hre : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos s + (1 / 2 : ℝ) * Real.cos (2 * s))
      (-(1 / 2 : ℝ) * Real.sin t - Real.sin (2 * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos s)
        ((1 / 2 : ℝ) * (-Real.sin t)) t := (Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * s))
        ((1 / 2 : ℝ) * (-Real.sin (2 * t) * (2 * 1))) t :=
      ((Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul (2 : ℝ))).const_mul
        (1 / 2 : ℝ)
    convert h1.add h2 using 1; ring
  have him : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
  have hdecomp : kiteCurve = fun s : ℝ ↦
      (((1 / 2 : ℝ) * Real.cos s + (1 / 2 : ℝ) * Real.cos (2 * s) : ℝ) : ℂ) +
        (Real.sin s : ℂ) * Complex.I :=
    funext fun s ↦ (Complex.re_add_im (kiteCurve s)).symm
  have hfull : HasDerivAt kiteCurve
      ⟨-(1 / 2 : ℝ) * Real.sin t - Real.sin (2 * t), Real.cos t⟩ t := by
    rw [hdecomp]
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t him).mul_const Complex.I
    convert h1.add h2 using 1
    · ext s; simp
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      · simp only [Complex.add_im, Complex.ofRealCLM_apply, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
  exact hfull.deriv

private lemma cos_sin_injOn_Ico {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ico 0 (2 * Real.pi))
    (ht₂ : t₂ ∈ Ico 0 (2 * Real.pi))
    (hcos : Real.cos t₁ = Real.cos t₂) (hsin : Real.sin t₁ = Real.sin t₂) : t₁ = t₂ := by
  have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk_real : t₁ = t₂ + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    have h1 : ((t₁ : ℂ) * Complex.I).im = t₁ := by simp
    have h2 : ((t₂ : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
        t₂ + (k : ℝ) * (2 * Real.pi) := by
      simp [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    linarith
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [ht₁.1, ht₂.2, Real.two_pi_pos]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hpos
      nlinarith [ht₁.2, ht₂.1, Real.two_pi_pos]
  rw [hk0] at hk_real
  simpa using hk_real

/-- **Jordan simplicity of `kiteCurve`**: `kiteCurve` is injective on `[0, 2π)`. -/
theorem injOn_kiteCurve_Ico : InjOn kiteCurve (Ico 0 (2 * Real.pi)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have him : Real.sin t₁ = Real.sin t₂ := congrArg Complex.im heq
  have hre : (1 / 2 : ℝ) * Real.cos t₁ + (1 / 2 : ℝ) * Real.cos (2 * t₁) =
      (1 / 2 : ℝ) * Real.cos t₂ + (1 / 2 : ℝ) * Real.cos (2 * t₂) := congrArg Complex.re heq
  have hcos2_1 : Real.cos (2 * t₁) = 1 - 2 * Real.sin t₁ ^ 2 := by
    linarith [Real.cos_two_mul t₁, Real.sin_sq_add_cos_sq t₁]
  have hcos2_2 : Real.cos (2 * t₂) = 1 - 2 * Real.sin t₂ ^ 2 := by
    linarith [Real.cos_two_mul t₂, Real.sin_sq_add_cos_sq t₂]
  rw [hcos2_1, hcos2_2, him] at hre
  exact cos_sin_injOn_Ico ht₁ ht₂ (by linarith) him

/-- Exact cross-product boundary density `cross2D (kiteCurve t) (deriv kiteCurve t)`. -/
theorem cross2D_kiteCurve_deriv (t : ℝ) :
    cross2D (kiteCurve t) (deriv kiteCurve t) =
      (1 / 2 : ℝ) + (3 / 2 : ℝ) * Real.cos t - Real.cos t ^ 3 := by
  rw [cross2D_apply, kiteCurve_re, kiteCurve_im, deriv_kiteCurve, Real.cos_two_mul,
    Real.sin_two_mul]
  have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  calc ((1 / 2 : ℝ) * Real.cos t + (1 / 2 : ℝ) * (2 * Real.cos t ^ 2 - 1)) * Real.cos t -
        Real.sin t * (-(1 / 2 : ℝ) * Real.sin t - 2 * Real.sin t * Real.cos t)
      = (1 / 2 : ℝ) * Real.cos t ^ 2 + Real.cos t ^ 3 - (1 / 2 : ℝ) * Real.cos t +
          ((1 / 2 : ℝ) + 2 * Real.cos t) * Real.sin t ^ 2 := by ring
    _ = (1 / 2 : ℝ) * Real.cos t ^ 2 + Real.cos t ^ 3 - (1 / 2 : ℝ) * Real.cos t +
          ((1 / 2 : ℝ) + 2 * Real.cos t) * (1 - Real.cos t ^ 2) := by rw [hsc]
    _ = (1 / 2 : ℝ) + (3 / 2 : ℝ) * Real.cos t - Real.cos t ^ 3 := by ring

/-- **Exact signed area of the smooth kite domain**: `signedArea kiteCurve 0 (2 * π) = π / 2`. -/
theorem signedArea_kiteCurve :
    TauCeti.signedArea kiteCurve 0 (2 * Real.pi) = Real.pi / 2 := by
  rw [signedArea_eq_half_integral_cross2D]
  simp_rw [cross2D_kiteCurve_deriv]
  have hc1 : Continuous (fun _ : ℝ ↦ (1 / 2 : ℝ)) := continuous_const
  have hc2 : Continuous (fun t : ℝ ↦ (3 / 2 : ℝ) * Real.cos t) := by fun_prop
  have hc3 : Continuous (fun t : ℝ ↦ Real.cos t ^ 3) := by fun_prop
  have h12 : (∫ t in (0 : ℝ)..(2 * Real.pi),
      ((1 / 2 : ℝ) + (3 / 2 : ℝ) * Real.cos t - Real.cos t ^ 3)) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), ((1 / 2 : ℝ) + (3 / 2 : ℝ) * Real.cos t)) -
        (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 3) :=
    intervalIntegral.integral_sub (E := ℝ) ((hc1.add hc2).intervalIntegrable 0 (2 * Real.pi))
      (hc3.intervalIntegrable 0 (2 * Real.pi))
  have h1 : (∫ t in (0 : ℝ)..(2 * Real.pi), ((1 / 2 : ℝ) + (3 / 2 : ℝ) * Real.cos t)) =
      (∫ _t in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ)) +
        (∫ t in (0 : ℝ)..(2 * Real.pi), (3 / 2 : ℝ) * Real.cos t) :=
    intervalIntegral.integral_add (E := ℝ) (hc1.intervalIntegrable 0 (2 * Real.pi))
      (hc2.intervalIntegrable 0 (2 * Real.pi))
  rw [h12, h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    Quadrature.integral_cos_two_pi, Quadrature.integral_cos_cube_two_pi]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  ring

/-- The smooth kite boundary `kiteCurve` on `[0, 2π]` is positively oriented (`jordanSign = 1`). -/
theorem jordanSign_kiteCurve :
    TauCeti.Contour.jordanSign kiteCurve 0 (2 * Real.pi) = 1 := by
  have harea := AbsolutelyContinuousOnInterval.signedArea_eq_jordanSign_mul_volume_real
    Real.two_pi_pos (absolutelyContinuousOnInterval_kiteCurve 0 (2 * Real.pi))
    kiteCurve_zero_eq_two_pi injOn_kiteCurve_Ico
  rw [signedArea_kiteCurve] at harea
  rcases AbsolutelyContinuousOnInterval.jordanSign_eq_one_or_neg_one
    Real.two_pi_pos (absolutelyContinuousOnInterval_kiteCurve 0 (2 * Real.pi))
    kiteCurve_zero_eq_two_pi injOn_kiteCurve_Ico with hpos | hneg
  · exact hpos
  · rw [hneg, Int.cast_neg, Int.cast_one, neg_one_mul] at harea
    have hvol : 0 ≤ MeasureTheory.volume.real
        (TauCeti.filledHull (kiteCurve '' uIcc 0 (2 * Real.pi)) \
          (kiteCurve '' uIcc 0 (2 * Real.pi))) := MeasureTheory.measureReal_nonneg
    linarith [Real.pi_pos]

/-- The enclosed area of the smooth kite domain equals `π / 2`. -/
theorem volume_filledHull_kiteCurve :
    MeasureTheory.volume.real
      (TauCeti.filledHull (kiteCurve '' uIcc 0 (2 * Real.pi)) \
        (kiteCurve '' uIcc 0 (2 * Real.pi))) = Real.pi / 2 := by
  have harea := AbsolutelyContinuousOnInterval.signedArea_eq_jordanSign_mul_volume_real
    Real.two_pi_pos (absolutelyContinuousOnInterval_kiteCurve 0 (2 * Real.pi))
    kiteCurve_zero_eq_two_pi injOn_kiteCurve_Ico
  rw [signedArea_kiteCurve, jordanSign_kiteCurve, Int.cast_one, one_mul] at harea
  exact harea.symm

/-- The real coordinate `(kiteCurve t).re` is a trigonometric polynomial of degree `≤ 2`. -/
theorem isTrigPolyDeg_kiteCurve_re :
    Quadrature.IsTrigPolyDeg 2 (fun t ↦ (kiteCurve t).re) := by
  have h : (fun t ↦ (kiteCurve t).re) =
      fun t ↦ (1 / 2 : ℝ) * (Real.cos t ^ 1 * Real.sin t ^ 0) +
        (1 * (Real.cos t ^ 2 * Real.sin t ^ 0) + (-(1 / 2 : ℝ))) := by
    ext t; simp only [kiteCurve_re, Real.cos_two_mul, pow_one, pow_zero, mul_one]; ring
  rw [h]
  exact (Quadrature.IsTrigPolyDeg.monomial (by omega) _).add
    ((Quadrature.IsTrigPolyDeg.monomial (by omega) _).add (Quadrature.isTrigPolyDeg_const _ 2))

/-- The imaginary coordinate `(kiteCurve t).im` is a trigonometric polynomial of degree `≤ 2`. -/
theorem isTrigPolyDeg_kiteCurve_im :
    Quadrature.IsTrigPolyDeg 2 (fun t ↦ (kiteCurve t).im) := by
  have h : (fun t ↦ (kiteCurve t).im) = fun t ↦ 1 * (Real.cos t ^ 0 * Real.sin t ^ 1) := by
    ext t; simp
  rw [h]
  exact Quadrature.IsTrigPolyDeg.monomial (by omega) 1

private lemma normSq_kiteCurve (t : ℝ) :
    Complex.normSq (kiteCurve t) =
      Real.cos t ^ 4 + Real.cos t ^ 3 - (7 / 4 : ℝ) * Real.cos t ^ 2 -
        (1 / 2 : ℝ) * Real.cos t + 5 / 4 := by
  rw [Complex.normSq_apply, kiteCurve_re, kiteCurve_im, Real.cos_two_mul]
  have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  calc ((1 / 2 : ℝ) * Real.cos t + (1 / 2 : ℝ) * (2 * Real.cos t ^ 2 - 1)) *
          ((1 / 2 : ℝ) * Real.cos t + (1 / 2 : ℝ) * (2 * Real.cos t ^ 2 - 1)) +
        Real.sin t * Real.sin t
      = (Real.cos t ^ 2 + (1 / 2 : ℝ) * Real.cos t - 1 / 2) ^ 2 + Real.sin t ^ 2 := by ring
    _ = (Real.cos t ^ 2 + (1 / 2 : ℝ) * Real.cos t - 1 / 2) ^ 2 + (1 - Real.cos t ^ 2) := by
          rw [hsc]
    _ = Real.cos t ^ 4 + Real.cos t ^ 3 - (7 / 4 : ℝ) * Real.cos t ^ 2 -
          (1 / 2 : ℝ) * Real.cos t + 5 / 4 := by ring

/-- **Upper radius bound for the smooth kite**: `‖kiteCurve t‖ < 1.14` for every `t : ℝ`. -/
theorem norm_kiteCurve_lt (t : ℝ) : ‖kiteCurve t‖ < (114 / 100 : ℝ) := by
  have hsq : ‖kiteCurve t‖ ^ 2 < (114 / 100 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_kiteCurve]
    set c : ℝ := Real.cos t
    have hc1 : -1 ≤ c := Real.neg_one_le_cos t
    have hc2 : c ≤ 1 := Real.cos_le_one t
    have hpoly : c ^ 4 + c ^ 3 - (7 / 4 : ℝ) * c ^ 2 - (1 / 2 : ℝ) * c + 5 / 4 ≤ 259 / 200 := by
      rcases le_total c 0 with hneg | hpos
      · have h1 : c ^ 2 ≤ -c := by nlinarith
        have h2 : (1 / 4 : ℝ) - c - c ^ 2 ≥ 1 / 4 := by linarith
        have h3 : 0 ≤ (3 / 2 : ℝ) * (c + 1 / 6) ^ 2 + 1 / 300 := by positivity
        have h4 : 0 ≤ c ^ 2 * ((1 / 4 : ℝ) - c - c ^ 2) :=
          mul_nonneg (sq_nonneg c) (by linarith)
        linarith [show (259 / 200 : ℝ) - (c ^ 4 + c ^ 3 - (7 / 4 : ℝ) * c ^ 2 -
            (1 / 2 : ℝ) * c + 5 / 4) =
          ((3 / 2 : ℝ) * (c + 1 / 6) ^ 2 + 1 / 300) +
            c ^ 2 * ((1 / 4 : ℝ) - c - c ^ 2) by ring]
      · have hfac : c ^ 3 + c ^ 2 - (7 / 4 : ℝ) * c - 1 / 2 ≤ -1 / 4 := by
          have hq : 0 ≤ c ^ 2 + 2 * c + 1 / 4 := by positivity
          have hm : (c - 1) * (c ^ 2 + 2 * c + 1 / 4) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hq
          linarith [show c ^ 3 + c ^ 2 - (7 / 4 : ℝ) * c - 1 / 2 =
            (c - 1) * (c ^ 2 + 2 * c + 1 / 4) - 1 / 4 by ring]
        have hm2 : c * (c ^ 3 + c ^ 2 - (7 / 4 : ℝ) * c - 1 / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpos (by linarith)
        linarith [show c ^ 4 + c ^ 3 - (7 / 4 : ℝ) * c ^ 2 - (1 / 2 : ℝ) * c + 5 / 4 =
          5 / 4 + c * (c ^ 3 + c ^ 2 - (7 / 4 : ℝ) * c - 1 / 2) by ring]
    linarith
  nlinarith [norm_nonneg (kiteCurve t)]

/-- **Lower radius bound for the smooth kite**: there exists `t ∈ [0, π]` with
`1.13 < ‖kiteCurve t‖` (matching the maximum radius `R ≈ 1.13`). -/
theorem exists_norm_kiteCurve_gt : ∃ t : ℝ, (113 / 100 : ℝ) < ‖kiteCurve t‖ := by
  have hmem : (-1 / 10 : ℝ) ∈ Icc (Real.cos Real.pi) (Real.cos 0) := by
    rw [Real.cos_pi, Real.cos_zero]; constructor <;> norm_num
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' Real.pi_pos.le Real.continuous_cos.continuousOn hmem
  refine ⟨t, ?_⟩
  have hsq : (113 / 100 : ℝ) ^ 2 < ‖kiteCurve t‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_kiteCurve, ht]; norm_num
  nlinarith [norm_nonneg (kiteCurve t)]

/-- At `t = 2π / 3`, the outward cross-product density of `kiteCurve` is strictly negative
(`-1 / 8 < 0`), reflecting the non-star-shaped indentation of the kite about the origin. -/
theorem cross2D_kiteCurve_two_pi_div_three :
    cross2D (kiteCurve (2 * Real.pi / 3)) (deriv kiteCurve (2 * Real.pi / 3)) = -(1 / 8 : ℝ) := by
  rw [cross2D_kiteCurve_deriv]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  rw [hcos]; norm_num

/-- **Negative areal quadrature weight witness**: for `6`-point periodic trapezoidal boundary
sampling of `kiteCurve`, the node at `i = 2` (`θ₂ = 2π / 3`) produces strictly negative radial
quadrature weights `dilationArealWeight M _ _ l ⟨2, _⟩ < 0` for every radial order `M` and every
radial index `l : Fin (M + 1)`. -/
theorem dilationArealWeight_kiteCurve_neg (M : ℕ) (l : Fin (M + 1)) :
    dilationArealWeight M (periodicTrapezoidNode kiteCurve 6)
      (periodicTrapezoidWeight kiteCurve 6) l ⟨2, by omega⟩ < 0 := by
  rw [dilationArealWeight_apply, periodicTrapezoidNode_apply, periodicTrapezoidWeight_apply]
  have hnode : Quadrature.circleTrapezoidalNode 6 ⟨2, by omega⟩ = 2 * Real.pi / 3 := by
    rw [Quadrature.circleTrapezoidalNode_def]; norm_num; ring
  rw [hnode, Complex.real_smul, cross2D_smul_right, cross2D_kiteCurve_two_pi_div_three]
  have hgl_node : 0 < Quadrature.gaussLegendreUnitNodes M l :=
    (Quadrature.gaussLegendreUnitNodes_mem_Ioo M l).1
  have hgl_wt : 0 < (Quadrature.gaussLegendreUnitRule M).weights l :=
    Quadrature.isPositive_gaussLegendreUnitRule M l
  have hpi : 0 < 2 * Real.pi / (6 : ℝ) := by positivity
  have hprod : 0 < Quadrature.gaussLegendreUnitNodes M l *
      (Quadrature.gaussLegendreUnitRule M).weights l * (2 * Real.pi / (6 : ℝ)) :=
    mul_pos (mul_pos hgl_node hgl_wt) hpi
  linarith

/-- **Concrete kite-domain monomial exactness** (Section 3.1): since `kiteCurve` is a
trigonometric polynomial of degree `2`, `(M + 1) × n` dilation areal quadrature integrates
`z.re ^ a * z.im ^ b` over the kite interior exactly whenever `a + b ≤ 2 * M` and
`2 * (a + b + 2) < n`. -/
theorem dilationArealQuadR_kiteCurve_monomial_exact
    {M n a b : ℕ} (hab_rad : a + b ≤ 2 * M) (hab_bdry : (a + b + 2) * 2 < n) :
    (∫ z in TauCeti.filledHull (kiteCurve '' uIcc 0 (2 * Real.pi)) \
        (kiteCurve '' uIcc 0 (2 * Real.pi)), z.re ^ a * z.im ^ b) =
      dilationArealQuadR M (periodicTrapezoidNode kiteCurve n)
        (periodicTrapezoidWeight kiteCurve n) (fun z ↦ z.re ^ a * z.im ^ b) :=
  dilationArealQuadR_monomial_exact kiteCurve_zero_eq_two_pi injOn_kiteCurve_Ico
    jordanSign_kiteCurve isTrigPolyDeg_kiteCurve_re isTrigPolyDeg_kiteCurve_im
    hab_rad hab_bdry

end Papers.arxiv_2010_05978
