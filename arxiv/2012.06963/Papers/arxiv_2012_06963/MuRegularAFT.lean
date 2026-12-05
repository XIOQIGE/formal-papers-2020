module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel L. Schiff, "The Arithmetic Fourier
   Transform", arXiv:2012.06963, https://arxiv.org/abs/2012.06963v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# $\mu$-Regular Functions and the Arithmetic Fourier Transform

This module formalizes Section 7 of Joel L. Schiff, "The Arithmetic Fourier Transform"
(`arXiv:2012.06963`), in Lean with standard axioms.

## Main declarations

* `IsPanharmonic`, `isPanharmonic_def`: $C^2$ solutions to $\Delta u = \mu^2 u$ on
  $U \subseteq \mathbb{C}$.
* `IsMuRegular`, `isMuRegular_def`, `isMuRegular_iff_complex_pde`: $\mu$-regular functions
  $f = u + iv$ satisfying the $\mu$-Cauchy–Riemann system and its complex form
  $\partial_x f + i \partial_y f = \mu \overline{f}$.
* `IsMuRegular.isPanharmonic_re`, `IsMuRegular.isPanharmonic_im`,
  `isMuRegular_zero_iff_differentiableOn`: panharmonicity of real and imaginary parts and
  reduction to holomorphicity at $\mu = 0$.
* `muRegularCoeff`, `muRegularCoeff_def`, `muRegularCoeff_natCast`: canonical Duffin–Bessel
  coefficients $c_n$.
* `muRegularCoeff_neg`: negative-index conjugate relation $c_{-n} = \overline{c_{n-1}}$
  for $n \ge 1$.
* `exists_norm_muRegularCoeff_mul_besselI_le`: uniform geometric decay of $c_n I_{|n|}(\mu r)$.
* `theorem7_duffin_series`: Duffin Fourier–Bessel expansion for $|z| = r \le 1$.
* `muRegular_mean_value`: $I_0$-weighted circle mean-value property.
* `theorem7_aft_recursive`, `muRegularCoeff_eq_tsum_sub`: recursive Arithmetic Fourier Transform
  sampling formula for $\mu$-regular functions with $f(0) = 0$.
* `exists_isMuRegular_witness_zero`: non-degenerate $\mu$-regular witness on the disk $B(0, 2)$
  vanishing at the origin with nonzero first value and nonzero first Duffin–Bessel coefficient.

## Source correspondence

* `main.tex`, Section 7 (lines 630–682):
  * Equation (15) ($\Delta u = \mu^2 u$): `IsPanharmonic`, `IsMuRegular.isPanharmonic_re`,
    `IsMuRegular.isPanharmonic_im`.
  * $\mu$-regular Cauchy–Riemann equations and $\mu \to 0$: `IsMuRegular`,
    `isMuRegular_zero_iff_differentiableOn`.
  * Theorem 7: `theorem7_duffin_series`, `muRegularCoeff`, `muRegularCoeff_neg`.
  * Mean-value property: `muRegular_mean_value`.
  * Equation (16) (recursive AFT for $\mu$-regular functions): `theorem7_aft_recursive`,
    `muRegularCoeff_eq_tsum_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Laplacian Real Topology

namespace Papers.arxiv_2012_06963

/-! ### Panharmonic and $\mu$-regular functions -/

/-- A real-valued function on `U ⊆ ℂ` is `μ`-panharmonic if it is `C²` on `U` and satisfies
`Δ u z = μ ^ 2 * u z` at every point `z ∈ U`. -/
@[expose]
def IsPanharmonic (μ : ℝ) (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ContDiffOn ℝ 2 u U ∧ ∀ z ∈ U, Δ u z = μ ^ 2 * u z

/-- Definitional unfolding of `IsPanharmonic`. -/
theorem isPanharmonic_def (μ : ℝ) (u : ℂ → ℝ) (U : Set ℂ) :
    IsPanharmonic μ u U ↔ ContDiffOn ℝ 2 u U ∧ ∀ z ∈ U, Δ u z = μ ^ 2 * u z :=
  Iff.rfl

/-- A complex-valued function `f = u + i v` on `U ⊆ ℂ` is `μ`-regular if it is `C²` on `U` and
satisfies the `μ`-regular Cauchy–Riemann system `∂ₓ u = ∂ᵧ v + μ u` and
`∂ᵧ u = -∂ₓ v - μ v` at every `z ∈ U`. -/
@[expose]
def IsMuRegular (μ : ℝ) (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ContDiffOn ℝ 2 f U ∧
    ∀ z ∈ U,
      fderiv ℝ (fun w ↦ (f w).re) z 1 = fderiv ℝ (fun w ↦ (f w).im) z Complex.I + μ * (f z).re ∧
        fderiv ℝ (fun w ↦ (f w).re) z Complex.I =
          -fderiv ℝ (fun w ↦ (f w).im) z 1 - μ * (f z).im

/-- Definitional unfolding of `IsMuRegular`. -/
theorem isMuRegular_def (μ : ℝ) (f : ℂ → ℂ) (U : Set ℂ) :
    IsMuRegular μ f U ↔
      ContDiffOn ℝ 2 f U ∧
        ∀ z ∈ U,
          fderiv ℝ (fun w ↦ (f w).re) z 1 =
              fderiv ℝ (fun w ↦ (f w).im) z Complex.I + μ * (f z).re ∧
            fderiv ℝ (fun w ↦ (f w).re) z Complex.I =
              -fderiv ℝ (fun w ↦ (f w).im) z 1 - μ * (f z).im :=
  Iff.rfl

private lemma fderiv_re_apply {f : ℂ → ℂ} {z v : ℂ} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun w ↦ (f w).re) z v = (fderiv ℝ f z v).re := by
  have h : HasFDerivAt (fun w ↦ (f w).re) (Complex.reCLM.comp (fderiv ℝ f z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]; rfl

private lemma fderiv_im_apply {f : ℂ → ℂ} {z v : ℂ} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun w ↦ (f w).im) z v = (fderiv ℝ f z v).im := by
  have h : HasFDerivAt (fun w ↦ (f w).im) (Complex.imCLM.comp (fderiv ℝ f z)) z :=
    Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]; rfl

/-- On an open set `U`, a `C²` function `f` is `μ`-regular if and only if it satisfies the complex
partial differential equation `∂ₓ f + I * ∂ᵧ f = μ * starRingEnd ℂ (f z)` on `U`. -/
theorem isMuRegular_iff_complex_pde {μ : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    IsMuRegular μ f U ↔
      ∀ z ∈ U,
        fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I =
          (μ : ℂ) * starRingEnd ℂ (f z) := by
  rw [isMuRegular_def]
  refine ⟨fun ⟨_, hcr⟩ z hz ↦ ?_, fun hpde ↦ ⟨hf, fun z hz ↦ ?_⟩⟩
  · have hdz := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
    obtain ⟨h1, h2⟩ := hcr z hz
    rw [fderiv_re_apply hdz, fderiv_im_apply hdz] at h1
    rw [fderiv_re_apply hdz, fderiv_im_apply hdz] at h2
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, sub_zero, one_mul, zero_sub, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re]
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, add_zero, one_mul, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im]
      linarith
  · have hdz := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
    have hre := congrArg Complex.re (hpde z hz)
    have him := congrArg Complex.im (hpde z hz)
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
      one_mul, zero_sub, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.add_im, Complex.mul_im, add_zero, Complex.conj_im] at hre him
    rw [fderiv_re_apply hdz, fderiv_re_apply hdz, fderiv_im_apply hdz, fderiv_im_apply hdz]
    constructor <;> linarith

private lemma fderiv_snd_symm_eq {v : ℂ → ℝ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z) :
    fderiv ℝ (fun w ↦ fderiv ℝ v w Complex.I) z 1 =
      fderiv ℝ (fun w ↦ fderiv ℝ v w 1) z Complex.I := by
  have hv_f' : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hv_f' (differentiableAt_const Complex.I),
    fderiv_clm_apply hv_f' (differentiableAt_const 1),
    (hasFDerivAt_const Complex.I z).fderiv, (hasFDerivAt_const (1 : ℂ) z).fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add]
  exact (hv.isSymmSndFDerivAt (by simp)).eq 1 Complex.I

/-- The real part of a `μ`-regular function on an open set is `μ`-panharmonic. -/
theorem IsMuRegular.isPanharmonic_re {μ : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : IsMuRegular μ f U) :
    IsPanharmonic μ (fun z ↦ (f z).re) U := by
  let u : ℂ → ℝ := fun w ↦ (f w).re
  let v : ℂ → ℝ := fun w ↦ (f w).im
  have hu2 : ContDiffOn ℝ 2 u U := Complex.reCLM.contDiff.comp_contDiffOn hf.1
  have hv2 : ContDiffOn ℝ 2 v U := Complex.imCLM.contDiff.comp_contDiffOn hf.1
  refine ⟨hu2, fun z hz ↦ ?_⟩
  have hu_at := hu2.contDiffAt (hU.mem_nhds hz)
  have hv_at := hv2.contDiffAt (hU.mem_nhds hz)
  have hu_d := hu_at.differentiableAt (by norm_num)
  have hv_d := hv_at.differentiableAt (by norm_num)
  have hu_f' := (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv_f' := (hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq1 : (fun w ↦ fderiv ℝ u w 1) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ v w Complex.I + μ * u w := by
    filter_upwards [hU.mem_nhds hz] with w hw; exact (hf.2 w hw).1
  have heq2 : (fun w ↦ fderiv ℝ u w Complex.I) =ᶠ[𝓝 z]
      fun w ↦ -fderiv ℝ v w 1 - μ * v w := by
    filter_upwards [hU.mem_nhds hz] with w hw; exact (hf.2 w hw).2
  have hd1 : fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 =
      fderiv ℝ (fun w ↦ fderiv ℝ v w Complex.I) z 1 + μ * fderiv ℝ u z 1 := by
    rw [heq1.fderiv_eq, fderiv_fun_add (hv_f'.clm_apply (differentiableAt_const _))
      (hu_d.const_mul μ), fderiv_const_mul hu_d]
    simp
  have hd2 : fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I =
      -fderiv ℝ (fun w ↦ fderiv ℝ v w 1) z Complex.I - μ * fderiv ℝ v z Complex.I := by
    rw [heq2.fderiv_eq, fderiv_fun_sub (hv_f'.clm_apply (differentiableAt_const _)).fun_neg
      (hv_d.const_mul μ), fderiv_fun_neg, fderiv_const_mul hv_d]
    simp
  change Δ u z = μ ^ 2 * u z
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hu_f',
    hd1, hd2, fderiv_snd_symm_eq hv_at]
  have hcr : fderiv ℝ u z 1 = fderiv ℝ v z Complex.I + μ * u z := (hf.2 z hz).1
  linear_combination μ * hcr

/-- The imaginary part of a `μ`-regular function on an open set is `μ`-panharmonic. -/
theorem IsMuRegular.isPanharmonic_im {μ : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : IsMuRegular μ f U) :
    IsPanharmonic μ (fun z ↦ (f z).im) U := by
  let u : ℂ → ℝ := fun w ↦ (f w).re
  let v : ℂ → ℝ := fun w ↦ (f w).im
  have hu2 : ContDiffOn ℝ 2 u U := Complex.reCLM.contDiff.comp_contDiffOn hf.1
  have hv2 : ContDiffOn ℝ 2 v U := Complex.imCLM.contDiff.comp_contDiffOn hf.1
  refine ⟨hv2, fun z hz ↦ ?_⟩
  have hu_at := hu2.contDiffAt (hU.mem_nhds hz)
  have hv_at := hv2.contDiffAt (hU.mem_nhds hz)
  have hu_d := hu_at.differentiableAt (by norm_num)
  have hv_d := hv_at.differentiableAt (by norm_num)
  have hu_f' := (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv_f' := (hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq1 : (fun w ↦ fderiv ℝ v w 1) =ᶠ[𝓝 z] fun w ↦ -fderiv ℝ u w Complex.I - μ * v w := by
    filter_upwards [hU.mem_nhds hz] with w hw; linarith [(hf.2 w hw).2]
  have heq2 : (fun w ↦ fderiv ℝ v w Complex.I) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ u w 1 - μ * u w := by
    filter_upwards [hU.mem_nhds hz] with w hw; linarith [(hf.2 w hw).1]
  have hd1 : fderiv ℝ (fun w ↦ fderiv ℝ v w 1) z 1 =
      -fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z 1 - μ * fderiv ℝ v z 1 := by
    rw [heq1.fderiv_eq, fderiv_fun_sub (hu_f'.clm_apply (differentiableAt_const _)).fun_neg
      (hv_d.const_mul μ), fderiv_fun_neg, fderiv_const_mul hv_d]
    simp
  have hd2 : fderiv ℝ (fun w ↦ fderiv ℝ v w Complex.I) z Complex.I =
      fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z Complex.I - μ * fderiv ℝ u z Complex.I := by
    rw [heq2.fderiv_eq, fderiv_fun_sub (hu_f'.clm_apply (differentiableAt_const _))
      (hu_d.const_mul μ), fderiv_const_mul hu_d]
    simp
  change Δ v z = μ ^ 2 * v z
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hv_f',
    hd1, hd2, fderiv_snd_symm_eq hu_at]
  have hcr : fderiv ℝ u z Complex.I = -fderiv ℝ v z 1 - μ * v z := (hf.2 z hz).2
  linear_combination -μ * hcr

/-- A `C²` function on an open set `U` is `0`-regular if and only if it is complex differentiable on
`U`. -/
theorem isMuRegular_zero_iff_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    IsMuRegular 0 f U ↔ DifferentiableOn ℂ f U := by
  rw [isMuRegular_iff_complex_pde hU hf]
  have hiff : DifferentiableOn ℂ f U ↔ ∀ z ∈ U, DifferentiableAt ℂ f z :=
    ⟨fun h z hz ↦ h.differentiableAt (hU.mem_nhds hz), fun h z hz ↦ (h z hz).differentiableWithinAt⟩
  rw [hiff]
  refine forall₂_congr fun z hz ↦ ?_
  have hdz := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  rw [differentiableAt_complex_iff_differentiableAt_real]
  simp only [Complex.ofReal_zero, zero_mul, smul_eq_mul, hdz, true_and]
  constructor <;> intro h
  · have h' := congrArg (fun w ↦ -Complex.I * w) h
    simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_mul, one_mul, neg_neg, mul_zero] at h'
    linear_combination h'
  · rw [h]; ring_nf; simp [Complex.I_sq]

/-! ### Duffin–Bessel coefficients and polar Fourier mode ODEs -/

/-- The `n`-th canonical Duffin–Bessel coefficient of a function `f : ℂ → ℂ` with parameter `μ`,
defined uniformly for all `n : ℤ` by circle integration against `e^{-i n θ}` and normalization by
`2π I_{|n|}(μ)`. -/
@[expose]
def muRegularCoeff (μ : ℝ) (f : ℂ → ℂ) (n : ℤ) : ℂ :=
  (2 * Real.pi * Real.besselI (n.natAbs : ℝ) μ)⁻¹ *
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      f (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))

/-- Definitional unfolding of `muRegularCoeff`. -/
theorem muRegularCoeff_def (μ : ℝ) (f : ℂ → ℂ) (n : ℤ) :
    muRegularCoeff μ f n =
      (2 * Real.pi * Real.besselI (n.natAbs : ℝ) μ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          f (Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) :=
  rfl

/-- Evaluation of `muRegularCoeff` at a natural-number index `n : ℕ`. -/
theorem muRegularCoeff_natCast (μ : ℝ) (f : ℂ → ℂ) (n : ℕ) :
    muRegularCoeff μ f (n : ℤ) =
      (2 * Real.pi * Real.besselI (n : ℝ) μ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          f (Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) := by
  simp [muRegularCoeff_def]

private def polarMode (f : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))

private lemma muRegularCoeff_eq_inv_besselI_mul_polarMode (μ : ℝ) (f : ℂ → ℂ) (n : ℤ) :
    muRegularCoeff μ f n = (Real.besselI (n.natAbs : ℝ) μ : ℂ)⁻¹ * polarMode f n 1 := by
  rw [muRegularCoeff_def, polarMode]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [mul_inv, mul_comm (2 * (Real.pi : ℂ))⁻¹ _, mul_assoc]

private lemma norm_polar_mem_ball {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) R := by
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hrR

private lemma polarMode_continuousOn {f : ℂ → ℂ} {R : ℝ}
    (hf : ContinuousOn f (Metric.ball 0 R)) (n : ℤ) :
    ContinuousOn (polarMode f n) (Ico 0 R) := by
  intro r₀ hr₀
  have hr₀r₁ : r₀ < (r₀ + R) / 2 := by linarith [hr₀.2]
  have hr₁R : (r₀ + R) / 2 < R := by linarith [hr₀.2]
  let r₁ : ℝ := (r₀ + R) / 2
  have hsub : Icc (0 : ℝ) r₁ ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ Ico 0 R ×ˢ univ := by
    rintro ⟨r, θ⟩ ⟨⟨hr0, hrr1⟩, _⟩
    exact ⟨⟨hr0, hrr1.trans_lt hr₁R⟩, mem_univ _⟩
  have hcont_polar : ContinuousOn
      (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
      (Ico 0 R ×ˢ univ) :=
    hf.comp (by fun_prop) fun p hp ↦ norm_polar_mem_ball hp.1.1 hp.1.2 p.2
  have hcont_prod : ContinuousOn
      (fun p : ℝ × ℝ ↦
        f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) *
          Complex.exp (-((n : ℂ) * (p.2 : ℂ) * Complex.I)))
      (Icc (0 : ℝ) r₁ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    (hcont_polar.mono hsub).mul (by fun_prop)
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).bddAbove_image hcont_prod.norm).exists_ge 0
  have h_ev : ∀ᶠ r : ℝ in 𝓝[Ico 0 R] r₀, r ∈ Icc 0 r₁ := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr₀r₁), self_mem_nhdsWithin] with r hr1 hr2
    exact ⟨hr2.1, hr1.le⟩
  have h_tendsto : Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi,
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)))
      (𝓝[Ico 0 R] r₀)
      (𝓝 (∫ θ in (0 : ℝ)..2 * Real.pi,
        f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (fun _ ↦ C) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [h_ev] with r hr
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      rw [uIoc_of_le (by positivity)]
      exact hcont_prod.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦
        ⟨hr, Ioc_subset_Icc_self hθ⟩
    · filter_upwards [h_ev] with r hr
      filter_upwards with θ hθ
      rw [uIoc_of_le (by positivity)] at hθ
      exact hC.2 _ ⟨(r, θ), ⟨hr, Ioc_subset_Icc_self hθ⟩, rfl⟩
    · filter_upwards with θ hθ
      rw [uIoc_of_le (by positivity)] at hθ
      refine ((hcont_prod.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ ⟨hr, Ioc_subset_Icc_self hθ⟩).continuousWithinAt
          ⟨hr₀.1, hr₀r₁.le⟩ |>.mono_of_mem_nhdsWithin h_ev).tendsto
  exact tendsto_const_nhds.mul h_tendsto

private lemma polarMode_zero_at_zero (f : ℂ → ℂ) : polarMode f 0 0 = f 0 := by
  rw [polarMode]
  simp only [Complex.ofReal_zero, zero_mul, Int.cast_zero, neg_zero, Complex.exp_zero, mul_one,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp

private lemma hasDerivAt_polar_radial {f : ℂ → ℂ} {R r : ℝ}
    (hr : r ∈ Ioo 0 R) (hf : ContDiffOn ℝ 2 f (Metric.ball 0 R)) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I))) r := by
  have hz := norm_polar_mem_ball hr.1.le hr.2 θ
  have hdf := (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have hpath : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I)) r := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
      (Complex.exp ((θ : ℂ) * Complex.I))
  exact hdf.hasFDerivAt.comp_hasDerivAt r hpath

private lemma hasDerivAt_polar_angular {f : ℂ → ℂ} {R r : ℝ}
    (hr : r ∈ Ioo 0 R) (hf : ContDiffOn ℝ 2 f (Metric.ball 0 R)) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ f ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
      (fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) θ := by
  have hz := norm_polar_mem_ball hr.1.le hr.2 θ
  have hdf := (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have harg : HasDerivAt (fun φ : ℝ ↦ (φ : ℂ) * Complex.I) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  have hexp : HasDerivAt (fun φ : ℝ ↦ Complex.exp ((φ : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ :=
    (Complex.hasDerivAt_exp _).comp θ harg
  have hpath : HasDerivAt (fun φ : ℝ ↦ (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
      (Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
    convert hexp.const_mul (r : ℂ) using 1
    ring
  exact hdf.hasFDerivAt.comp_hasDerivAt θ hpath

private lemma polar_pde_identity {μ R r : ℝ} {f : ℂ → ℂ} (hr : r ∈ Ioo 0 R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) (θ : ℝ) :
    fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I)) +
      (Complex.I / (r : ℂ)) *
        fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      (μ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) *
        starRingEnd ℂ (f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
  let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hpde := (isMuRegular_iff_complex_pde Metric.isOpen_ball hf.1).1 hf z
    (norm_polar_mem_ball hr.1.le hr.2 θ)
  let hL : ℂ →L[ℝ] ℂ := fderiv ℝ f z
  change hL (Complex.exp ((θ : ℂ) * Complex.I)) + (Complex.I / (r : ℂ)) * hL (Complex.I * z) =
    (μ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) * starRingEnd ℂ (f z)
  have hexp1 : Complex.exp ((θ : ℂ) * Complex.I) =
      Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    rw [Complex.exp_ofReal_mul_I]; simp [Complex.real_smul]
  have hexp2 : Complex.I * z = (-r * Real.sin θ) • (1 : ℂ) + (r * Real.cos θ) • Complex.I := by
    dsimp [z]; rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, mul_one]
    ring_nf; simp [Complex.I_sq]; ring
  have hneg : Complex.exp (-((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp1, hexp2, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  calc
    (Real.cos θ : ℂ) * hL 1 + (Real.sin θ : ℂ) * hL Complex.I +
        Complex.I / (r : ℂ) * ((-r * Real.sin θ : ℝ) * hL 1 + (r * Real.cos θ : ℝ) * hL Complex.I)
      = ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) * (hL 1 + Complex.I * hL Complex.I) := by
        push_cast; field_simp; ring_nf; simp [Complex.I_sq]
    _ = _ := by rw [← hneg, hpde]; ring

private lemma hasDerivAt_polarMode {μ R r₀ : ℝ} {f : ℂ → ℂ} (hr₀ : r₀ ∈ Ioo 0 R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) (n : ℤ) :
    HasDerivAt (polarMode f n)
      (((n : ℂ) / (r₀ : ℂ)) * polarMode f n r₀ +
        (μ : ℂ) * starRingEnd ℂ (polarMode f (-(n + 1)) r₀)) r₀ := by
  let F : ℝ → ℝ → ℂ := fun r θ ↦
    f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))
  let F' : ℝ → ℝ → ℂ := fun r θ ↦
    fderiv ℝ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I)) *
      Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))
  have ha0 : 0 < r₀ / 2 := by linarith [hr₀.1]
  have har₀ : r₀ / 2 < r₀ := by linarith [hr₀.1]
  have hr₀b : r₀ < (r₀ + R) / 2 := by linarith [hr₀.2]
  have hbR : (r₀ + R) / 2 < R := by linarith [hr₀.2]
  let a : ℝ := r₀ / 2
  let b : ℝ := (r₀ + R) / 2
  have hs_mem : Icc a b ∈ 𝓝 r₀ := Icc_mem_nhds har₀ hr₀b
  have h_sub : Icc a b ⊆ Ioo 0 R := fun r hr ↦ ⟨ha0.trans_le hr.1, hr.2.trans_lt hbR⟩
  have hf'_cont : ContinuousOn (fderiv ℝ f) (Metric.ball 0 R) :=
    hf.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  let path : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hpath_cont : Continuous path := by fun_prop
  have hpath_maps : MapsTo path (Icc a b ×ˢ Icc 0 (2 * Real.pi)) (Metric.ball 0 R) :=
    fun p hp ↦ norm_polar_mem_ball (h_sub hp.1).1.le (h_sub hp.1).2 p.2
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
    (hf.1.continuousOn.comp hpath_cont.continuousOn hpath_maps).mul (by fun_prop)
  have hF'_cont : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
    ((hf'_cont.comp hpath_cont.continuousOn hpath_maps).clm_apply (by fun_prop)).mul (by fun_prop)
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cont.norm).exists_ge 0
  have h_diff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := r₀) (a := 0) (b := 2 * Real.pi)
    (bound := fun _ ↦ C) hs_mem
    (by
      filter_upwards [hs_mem] with r hr
      refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc)
      rw [uIoc_of_le (by positivity)]
      exact (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦
        ⟨hr, Ioc_subset_Icc_self hθ⟩))
    (ContinuousOn.intervalIntegrable_of_Icc (by positivity)
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦
        ⟨⟨har₀.le, hr₀b.le⟩, hθ⟩))
    (by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      rw [uIoc_of_le (by positivity)]
      exact hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦
        ⟨⟨har₀.le, hr₀b.le⟩, Ioc_subset_Icc_self hθ⟩)
    (by
      filter_upwards with θ hθ r hr
      rw [uIoc_of_le (by positivity)] at hθ
      exact hC.2 _ ⟨(r, θ), ⟨hr, Ioc_subset_Icc_self hθ⟩, rfl⟩)
    intervalIntegrable_const
    (by
      filter_upwards with θ _ r hr
      exact (hasDerivAt_polar_radial (h_sub hr) hf.1 θ).mul_const _)
  have h_deriv_mode := h_diff_int.2.const_mul (2 * Real.pi : ℂ)⁻¹
  let u : ℝ → ℂ := fun θ ↦ f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let u' : ℝ → ℂ := fun θ ↦
    fderiv ℝ f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.I * ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
  let v : ℝ → ℂ := fun θ ↦ Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))
  let v' : ℝ → ℂ := fun θ ↦
    -((n : ℂ) * Complex.I) * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))
  have hv : ∀ θ ∈ uIcc 0 (2 * Real.pi), HasDerivAt v (v' θ) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun φ : ℝ ↦ -((n : ℂ) * (φ : ℂ) * Complex.I))
        (-((n : ℂ) * Complex.I)) θ := by
      convert (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-(n : ℂ) * Complex.I) using 1
      · funext φ; dsimp; ring
      · simp
    convert (Complex.hasDerivAt_exp _).comp θ hlin using 1
    · ext φ; rfl
    · ring
  have hu'_int : IntervalIntegrable u' volume 0 (2 * Real.pi) :=
    ((hf'_cont.comp_continuous (by fun_prop) fun θ ↦
      norm_polar_mem_ball hr₀.1.le hr₀.2 θ).clm_apply (by fun_prop)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun θ _ ↦ hasDerivAt_polar_angular hr₀ hf.1 θ) hv hu'_int
    ((by fun_prop : Continuous v').intervalIntegrable _ _)
  have hper_uv : u (2 * Real.pi) * v (2 * Real.pi) - u 0 * v 0 = 0 := by
    have hexp_n : Complex.exp (-((n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 1 := by
      have : -((n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [u, v, Complex.exp_two_pi_mul_I, hexp_n]
  have hibp' : ∫ θ in (0 : ℝ)..2 * Real.pi, u' θ * v θ =
      (n : ℂ) * Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, u θ * v θ := by
    have h1 : (fun θ ↦ u θ * v' θ) = fun θ ↦ (-(n : ℂ) * Complex.I) * (u θ * v θ) := by
      ext θ; dsimp [u, v, v']; ring
    rw [hper_uv, zero_sub, h1, intervalIntegral.integral_const_mul] at hibp
    calc
      ∫ θ in (0 : ℝ)..2 * Real.pi, u' θ * v θ
        = -(-∫ θ in (0 : ℝ)..2 * Real.pi, u' θ * v θ) := (neg_neg _).symm
      _ = -((-(n : ℂ) * Complex.I) * ∫ θ in (0 : ℝ)..2 * Real.pi, u θ * v θ) := by
          rw [← hibp]
      _ = (n : ℂ) * Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, u θ * v θ := by ring
  have hint_eq : (∫ θ in (0 : ℝ)..2 * Real.pi, F' r₀ θ) +
      (Complex.I / (r₀ : ℂ)) * ((n : ℂ) * Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, u θ * v θ) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, (μ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) *
        starRingEnd ℂ (f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * v θ := by
    rw [← hibp', ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h_diff_int.1
        ((hu'_int.mul_continuousOn (by fun_prop : Continuous v).continuousOn).const_mul _)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hp := polar_pde_identity hr₀ hf θ
    calc
      F' r₀ θ + (Complex.I / (r₀ : ℂ)) * (u' θ * v θ)
        = (fderiv ℝ f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              (Complex.exp ((θ : ℂ) * Complex.I)) + (Complex.I / (r₀ : ℂ)) * u' θ) * v θ := by
          dsimp [F', u', v]; ring
      _ = _ := by rw [hp]
  have hrhs : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (μ : ℂ) *
      Complex.exp (-((θ : ℂ) * Complex.I)) *
      starRingEnd ℂ (f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * v θ =
      (μ : ℂ) * starRingEnd ℂ (polarMode f (-(n + 1)) r₀) := by
    have hconj_int : starRingEnd ℂ (∫ θ in (0 : ℝ)..2 * Real.pi,
        f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(((-(n + 1) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) =
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          Complex.exp (-((θ : ℂ) * Complex.I)) *
            starRingEnd ℂ (f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * v θ := by
      rw [← intervalIntegral.intervalIntegral_conj]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, v]
      have hexp_conj : Complex.exp (-(((-(n + 1) : ℤ) : ℂ) * (θ : ℂ) * -Complex.I)) =
          Complex.exp (-((θ : ℂ) * Complex.I)) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hconj_n : starRingEnd ℂ ((-(n + 1) : ℤ) : ℂ) = ((-(n + 1) : ℤ) : ℂ) := by simp
      rw [hconj_n, hexp_conj]
      ring
    have h1 : (fun θ : ℝ ↦ (μ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) *
        starRingEnd ℂ (f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * v θ) =
        fun θ : ℝ ↦ (μ : ℂ) * (Complex.exp (-((θ : ℂ) * Complex.I)) *
          starRingEnd ℂ (f ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * v θ) := by
      ext θ; ring
    rw [h1, intervalIntegral.integral_const_mul, ← hconj_int, polarMode, map_mul]
    have h2pi_conj : starRingEnd ℂ (2 * Real.pi : ℂ)⁻¹ = (2 * Real.pi : ℂ)⁻¹ := by
      simp [map_ofNat]
    rw [h2pi_conj]
    ring
  have hfinal : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, F' r₀ θ =
      ((n : ℂ) / (r₀ : ℂ)) * polarMode f n r₀ +
        (μ : ℂ) * starRingEnd ℂ (polarMode f (-(n + 1)) r₀) := by
    have hI2 : (2 * Real.pi : ℂ)⁻¹ *
        (Complex.I / (r₀ : ℂ) * ((n : ℂ) * Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, u θ * v θ)) =
        -((n : ℂ) / (r₀ : ℂ) * polarMode f n r₀) := by
      calc
        (2 * Real.pi : ℂ)⁻¹ *
            (Complex.I / (r₀ : ℂ) * ((n : ℂ) * Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, u θ * v θ))
          = (Complex.I * Complex.I) * ((n : ℂ) / (r₀ : ℂ) *
              ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, u θ * v θ)) := by ring
        _ = -((n : ℂ) / (r₀ : ℂ) * polarMode f n r₀) := by
          rw [Complex.I_mul_I, neg_one_mul]; rfl
    have hmul := congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) hint_eq
    rw [mul_add, hI2, hrhs] at hmul
    linear_combination hmul
  exact hfinal ▸ h_deriv_mode

private lemma hasDerivAt_besselI_mul {μ r : ℝ} (n : ℕ) (hμ : 0 < μ) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ (Real.besselI (n : ℝ) (μ * s) : ℂ))
      ((μ : ℂ) * (Real.besselI ((n + 1 : ℕ) : ℝ) (μ * r) : ℂ) +
        ((n : ℂ) / (r : ℂ)) * (Real.besselI (n : ℝ) (μ * r) : ℂ)) r := by
  have hreal := (Real.hasDerivAt_besselI (n : ℝ) (mul_pos hμ hr).ne').comp r
    ((hasDerivAt_id' r).const_mul μ)
  convert hreal.ofReal_comp using 1
  · ext s; rfl
  · push_cast
    have hμne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp

private lemma hasDerivAt_besselI_succ_mul {μ r : ℝ} (n : ℕ) (hμ : 0 < μ) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ (Real.besselI ((n + 1 : ℕ) : ℝ) (μ * s) : ℂ))
      ((μ : ℂ) * (Real.besselI (n : ℝ) (μ * r) : ℂ) -
        (((n + 1 : ℕ) : ℂ) / (r : ℂ)) * (Real.besselI ((n + 1 : ℕ) : ℝ) (μ * r) : ℂ)) r := by
  have hrec := Real.besselI_sub_besselI ((n + 1 : ℕ) : ℝ) (mul_pos hμ hr).ne'
  have hsub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hsub] at hrec
  have hI2 : Real.besselI (((n + 1 : ℕ) : ℝ) + 1) (μ * r) =
      Real.besselI (n : ℝ) (μ * r) - 2 * ((n + 1 : ℕ) : ℝ) / (μ * r) *
        Real.besselI ((n + 1 : ℕ) : ℝ) (μ * r) := by linarith
  have hreal := (Real.hasDerivAt_besselI ((n + 1 : ℕ) : ℝ) (mul_pos hμ hr).ne').comp r
    ((hasDerivAt_id' r).const_mul μ)
  rw [hI2] at hreal
  convert hreal.ofReal_comp using 1
  · ext s; rfl
  · push_cast
    have hμne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp; ring

private lemma wronskian_eq_zero {μ R : ℝ} {f : ℂ → ℂ} (hμ : 0 < μ) (hR : 0 < R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) (n : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    (Real.besselI (n : ℝ) (μ * r) : ℂ) * starRingEnd ℂ (polarMode f (-((n : ℤ) + 1)) r) -
      (Real.besselI ((n + 1 : ℕ) : ℝ) (μ * r) : ℂ) * polarMode f (n : ℤ) r = 0 := by
  let a : ℝ → ℂ := polarMode f (n : ℤ)
  let b : ℝ → ℂ := fun s ↦ starRingEnd ℂ (polarMode f (-((n : ℤ) + 1)) s)
  let I0 : ℝ → ℂ := fun s ↦ (Real.besselI (n : ℝ) (μ * s) : ℂ)
  let I1 : ℝ → ℂ := fun s ↦ (Real.besselI ((n + 1 : ℕ) : ℝ) (μ * s) : ℂ)
  let W : ℝ → ℂ := fun s ↦ (s : ℂ) * (I0 s * b s - I1 s * a s)
  have ha_cont := polarMode_continuousOn hf.1.continuousOn (n : ℤ)
  have hb_cont := Complex.conjCLE.continuous.comp_continuousOn
    (polarMode_continuousOn hf.1.continuousOn (-((n : ℤ) + 1)))
  have hI0_cont : Continuous I0 :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_besselI_natCast n).comp (continuous_const_mul μ))
  have hI1_cont : Continuous I1 :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_besselI_natCast (n + 1)).comp (continuous_const_mul μ))
  have hW_cont : ContinuousOn W (Ico 0 R) :=
    (Complex.continuous_ofReal.continuousOn).mul
      ((hI0_cont.continuousOn.mul hb_cont).sub (hI1_cont.continuousOn.mul ha_cont))
  have hW_deriv : ∀ s ∈ Ioo 0 R, HasDerivAt W 0 s := fun s hs ↦ by
    have ha_d := hasDerivAt_polarMode hs hf (n : ℤ)
    have hb_raw := hasDerivAt_polarMode hs hf (-((n : ℤ) + 1))
    have hidx : -(-((n : ℤ) + 1) + 1) = (n : ℤ) := by ring
    rw [hidx] at hb_raw
    have hb_d : HasDerivAt b ((-(((n + 1 : ℕ) : ℂ) / (s : ℂ))) * b s + (μ : ℂ) * a s) s := by
      convert (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hb_raw) using 1
      · ext t; rfl
      · simp [b, a]
        ring
    have hP_d := ((hasDerivAt_besselI_mul n hμ hs.1).mul hb_d).sub
      ((hasDerivAt_besselI_succ_mul n hμ hs.1).mul ha_d)
    convert (Complex.ofRealCLM.hasDerivAt (x := s)).mul hP_d using 1
    · ext t; simp [W, I0, I1, a, b]
    · have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
      dsimp [I0, I1, a, b]
      push_cast; field_simp; ring
  have hW_eq : ∀ ε ∈ Ioo 0 r, W r = W ε := fun ε hε ↦ by
    have hcc : Icc ε r ⊆ Ico 0 R := fun s hs ↦ ⟨hε.1.le.trans hs.1, hs.2.trans_lt hr.2⟩
    exact constant_of_has_deriv_right_zero (hW_cont.mono hcc)
      (fun s hs ↦ (hW_deriv s ⟨hε.1.trans_le hs.1, hs.2.trans hr.2⟩).hasDerivWithinAt)
      r (right_mem_Icc.mpr hε.2.le)
  have hnebot : (𝓝[Ioo 0 r] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hr.1.ne]; exact left_mem_Icc.mpr hr.1.le)
  have hW_tendsto : Tendsto W (𝓝[Ioo 0 r] 0) (𝓝 (W 0)) :=
    (hW_cont 0 ⟨le_rfl, hR⟩).tendsto.mono_left
      (nhdsWithin_mono 0 fun _ hs ↦ ⟨hs.1.le, hs.2.trans hr.2⟩)
  have hW_const_tendsto : Tendsto W (𝓝[Ioo 0 r] 0) (𝓝 (W r)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ hW_eq ε hε)
  have hWr0 : W r = 0 := (tendsto_nhds_unique hW_const_tendsto hW_tendsto).trans (by simp [W])
  exact mul_eq_zero.mp hWr0 |>.resolve_left (Complex.ofReal_ne_zero.mpr hr.1.ne')

private lemma polarMode_eq_natCast {μ R : ℝ} {f : ℂ → ℂ} (hμ : 0 < μ) (hR : 1 < R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) (n : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    polarMode f (n : ℤ) r = muRegularCoeff μ f (n : ℤ) * (Real.besselI (n : ℝ) (μ * r) : ℂ) := by
  let q : ℝ → ℂ := fun s ↦ polarMode f (n : ℤ) s / (Real.besselI (n : ℝ) (μ * s) : ℂ)
  have hI_pos : ∀ s ∈ Ioo 0 R, 0 < Real.besselI (n : ℝ) (μ * s) := fun s hs ↦
    Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (mul_pos hμ hs.1)
  have hq_deriv : ∀ s ∈ Ioo 0 R, HasDerivAt q 0 s := fun s hs ↦ by
    have hI_ne : (Real.besselI (n : ℝ) (μ * s) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hI_pos s hs).ne'
    have hq_d := (hasDerivAt_polarMode hs hf (n : ℤ)).div (hasDerivAt_besselI_mul n hμ hs.1) hI_ne
    convert hq_d using 1
    have hwr := wronskian_eq_zero hμ (zero_lt_one.trans hR) hf n hs
    have hsub : starRingEnd ℂ (polarMode f (-((n : ℤ) + 1)) s) *
        (Real.besselI (n : ℝ) (μ * s) : ℂ) =
        polarMode f (n : ℤ) s * (Real.besselI ((n + 1 : ℕ) : ℝ) (μ * s) : ℂ) := by
      have := eq_add_of_sub_eq hwr
      rw [zero_add] at this
      linear_combination this
    symm
    rw [div_eq_zero_iff]
    left
    linear_combination (μ : ℂ) * hsub
  have hq_eq : q r = q 1 := by
    rcases le_total r 1 with hr1 | h1r
    · have hcc : Icc r 1 ⊆ Ioo 0 R := fun s hs ↦ ⟨hr.1.trans_le hs.1, hs.2.trans_lt hR⟩
      exact (constant_of_has_deriv_right_zero
        (fun s hs ↦ (hq_deriv s (hcc hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hq_deriv s (hcc (Ico_subset_Icc_self hs))).hasDerivWithinAt)
        1 (right_mem_Icc.mpr hr1)).symm
    · have hcc : Icc 1 r ⊆ Ioo 0 R := fun s hs ↦ ⟨zero_lt_one.trans_le hs.1, hs.2.trans_lt hr.2⟩
      exact constant_of_has_deriv_right_zero
        (fun s hs ↦ (hq_deriv s (hcc hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hq_deriv s (hcc (Ico_subset_Icc_self hs))).hasDerivWithinAt)
        r (right_mem_Icc.mpr h1r)
  have hI_r : (Real.besselI (n : ℝ) (μ * r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hI_pos r hr).ne'
  have hq_1 : q 1 = muRegularCoeff μ f (n : ℤ) := by
    simp only [q, mul_one, muRegularCoeff_eq_inv_besselI_mul_polarMode, Int.natAbs_natCast,
      div_eq_inv_mul]
  rw [hq_1] at hq_eq
  dsimp [q] at hq_eq
  exact (div_eq_iff hI_r).mp hq_eq

private lemma polarMode_eq_neg_succ {μ R : ℝ} {f : ℂ → ℂ} (hμ : 0 < μ) (hR : 1 < R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) (n : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    polarMode f (-((n : ℤ) + 1)) r =
      starRingEnd ℂ (muRegularCoeff μ f (n : ℤ)) *
        (Real.besselI ((n + 1 : ℕ) : ℝ) (μ * r) : ℂ) := by
  have hwr := wronskian_eq_zero hμ (zero_lt_one.trans hR) hf n hr
  rw [polarMode_eq_natCast hμ hR hf n hr] at hwr
  have hI_pos : 0 < Real.besselI (n : ℝ) (μ * r) :=
    Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (mul_pos hμ hr.1)
  have hI_ne : (Real.besselI (n : ℝ) (μ * r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI_pos.ne'
  have hconj : (Real.besselI (n : ℝ) (μ * r) : ℂ) *
      starRingEnd ℂ (polarMode f (-((n : ℤ) + 1)) r) =
      (Real.besselI (n : ℝ) (μ * r) : ℂ) *
        (muRegularCoeff μ f (n : ℤ) * (Real.besselI ((n + 1 : ℕ) : ℝ) (μ * r) : ℂ)) := by
    linear_combination hwr
  simpa using congrArg (starRingEnd ℂ) (mul_left_cancel₀ hI_ne hconj)

/-- Negative-index Duffin–Bessel coefficients satisfy `c_{-n} = starRingEnd ℂ (c_{n - 1})` for
every `n ≥ 1`. -/
theorem muRegularCoeff_neg {μ R : ℝ} {f : ℂ → ℂ} (hμ : 0 < μ) (hR : 1 < R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) {n : ℕ} (hn : 1 ≤ n) :
    muRegularCoeff μ f (-(n : ℤ)) = starRingEnd ℂ (muRegularCoeff μ f ((n - 1 : ℕ) : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hp := polarMode_eq_neg_succ hμ hR hf m ⟨zero_lt_one, hR⟩
  have hI_pos : 0 < Real.besselI ((m + 1 : ℕ) : ℝ) μ :=
    Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]) hμ
  have hI_ne : (Real.besselI ((m + 1 : ℕ) : ℝ) μ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hI_pos.ne'
  rw [muRegularCoeff_eq_inv_besselI_mul_polarMode]
  have hidx : -(m.succ : ℤ) = -((m : ℤ) + 1) := by push_cast; ring
  have hnatabs : (-(m.succ : ℤ)).natAbs = m + 1 := Int.natAbs_neg _ ▸ Int.natAbs_natCast _
  rw [hnatabs, hidx, hp, Nat.succ_sub_one, mul_one, mul_comm (starRingEnd ℂ _),
    ← mul_assoc, inv_mul_cancel₀ hI_ne, one_mul]

private lemma polarMode_eq_all {μ R : ℝ} {f : ℂ → ℂ} (hμ : 0 < μ) (hR : 1 < R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) (n : ℤ) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    polarMode f n r = muRegularCoeff μ f n * (Real.besselI (n.natAbs : ℝ) (μ * r) : ℂ) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using polarMode_eq_natCast hμ hR hf m hr
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using polarMode_eq_natCast hμ hR hf 0 hr
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hidx : -((k.succ : ℕ) : ℤ) = -((k : ℤ) + 1) := by push_cast; ring
      have hnatabs : (-((k.succ : ℕ) : ℤ)).natAbs = k + 1 :=
        Int.natAbs_neg _ ▸ Int.natAbs_natCast _
      rw [hnatabs, muRegularCoeff_neg hμ hR hf hm, Nat.succ_sub_one, hidx,
        polarMode_eq_neg_succ hμ hR hf k hr]

private lemma muRegularCoeff_zero_eq_eval_zero {μ R : ℝ} {f : ℂ → ℂ} (hμ : 0 < μ) (hR : 1 < R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) :
    muRegularCoeff μ f 0 = f 0 := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hcont := polarMode_continuousOn hf.1.continuousOn (R := R) 0
  have hnebot : (𝓝[Ioo 0 R] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hR0.ne]; exact left_mem_Icc.mpr hR0.le)
  have h_lhs : Tendsto (polarMode f 0) (𝓝[Ioo 0 R] 0) (𝓝 (f 0)) := by
    rw [← polarMode_zero_at_zero f]
    exact (hcont 0 ⟨le_rfl, hR0⟩).tendsto.mono_left (nhdsWithin_mono 0 fun _ hs ↦ ⟨hs.1.le, hs.2⟩)
  have hcontI : Continuous fun r : ℝ ↦
      muRegularCoeff μ f 0 * (Real.besselI ((0 : ℕ) : ℝ) (μ * r) : ℂ) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp
        ((Real.continuous_besselI_natCast 0).comp (continuous_const_mul μ)))
  have h_rhs : Tendsto
      (fun r : ℝ ↦ muRegularCoeff μ f 0 * (Real.besselI ((0 : ℕ) : ℝ) (μ * r) : ℂ))
      (𝓝[Ioo 0 R] 0) (𝓝 (muRegularCoeff μ f 0)) := by
    have hval : muRegularCoeff μ f 0 * (Real.besselI ((0 : ℕ) : ℝ) (μ * 0) : ℂ) =
        muRegularCoeff μ f 0 := by simp
    simpa [hval] using (hcontI.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have heq := h_rhs.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ by
    simpa using (polarMode_eq_natCast hμ hR hf 0 hr).symm)
  exact tendsto_nhds_unique heq h_lhs

/-! ### Geometric decay and Duffin Fourier–Bessel series -/

private lemma besselI_ratio_le {n : ℕ} {μ r r₁ : ℝ} (hμ : 0 < μ) (hr0 : 0 ≤ r) (hr1 : r ≤ r₁)
    (hr₁0 : 0 < r₁) :
    Real.besselI (n : ℝ) (μ * r) ≤ (r / r₁) ^ n * Real.besselI (n : ℝ) (μ * r₁) := by
  refine hasSum_le (fun j ↦ ?_) (Real.hasSum_besselI_natCast n (μ * r))
    ((Real.hasSum_besselI_natCast n (μ * r₁)).mul_left ((r / r₁) ^ n))
  have hpow : (μ * r / 2) ^ (2 * j + n) = (r / r₁) ^ (2 * j + n) * (μ * r₁ / 2) ^ (2 * j + n) := by
    rw [← mul_pow]; congr 1; field_simp
  have hpow_le : (r / r₁) ^ (2 * j + n) ≤ (r / r₁) ^ n :=
    pow_le_pow_of_le_one (div_nonneg hr0 hr₁0.le) ((div_le_one hr₁0).mpr hr1)
      (Nat.le_add_left n (2 * j))
  rw [hpow]
  have hterm_nonneg : 0 ≤ (μ * r₁ / 2) ^ (2 * j + n) /
      ((Nat.factorial j : ℝ) * (Nat.factorial (j + n) : ℝ)) := by positivity
  calc
    (r / r₁) ^ (2 * j + n) * (μ * r₁ / 2) ^ (2 * j + n) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (j + n) : ℝ))
      = (r / r₁) ^ (2 * j + n) * ((μ * r₁ / 2) ^ (2 * j + n) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (j + n) : ℝ))) := by ring
    _ ≤ (r / r₁) ^ n * ((μ * r₁ / 2) ^ (2 * j + n) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (j + n) : ℝ))) :=
      mul_le_mul_of_nonneg_right hpow_le hterm_nonneg

/-- Uniform geometric decay of the Duffin–Bessel series terms on the closed unit disk `r ≤ 1` when
`f` is `μ`-regular on `B(0, R)` with `R > 1`. -/
theorem exists_norm_muRegularCoeff_mul_besselI_le {μ R : ℝ} {f : ℂ → ℂ}
    (hμ : 0 < μ) (hR : 1 < R) (hf : IsMuRegular μ f (Metric.ball 0 R)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ n : ℤ,
      ‖muRegularCoeff μ f n * (Real.besselI (n.natAbs : ℝ) (μ * r) : ℂ)‖ ≤
        C * ((1 + R) / 2)⁻¹ ^ n.natAbs := by
  let r₁ : ℝ := (1 + R) / 2
  have hr₁_gt : 1 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < R := by dsimp [r₁]; linarith
  have hr₁_mem : r₁ ∈ Ioo 0 R := ⟨zero_lt_one.trans hr₁_gt, hr₁_lt⟩
  let g : ℝ → ℂ := fun θ ↦ f ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hg2 : ContDiff ℝ 2 g := by
    have hmap : MapsTo (fun θ : ℝ ↦ (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        univ (Metric.ball 0 R) := fun θ _ ↦
      norm_polar_mem_ball (zero_lt_one.trans hr₁_gt).le hr₁_lt θ
    have hpath : ContDiff ℝ 2 fun θ : ℝ ↦ (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_id).mul contDiff_const).cexp
    rw [← contDiffOn_univ]
    exact hf.1.comp hpath.contDiffOn hmap
  have hg1 : ContDiff ℝ 1 (deriv g) := hg2.deriv'
  have hg''_cont : Continuous (deriv (deriv g)) := hg1.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image hg''_cont.norm.continuousOn).exists_ge 0
  let C : ℝ := max ‖polarMode f 0 r₁‖ M
  refine ⟨C, le_trans (norm_nonneg _) (le_max_left _ _), fun r hr0 hr1 n ↦ ?_⟩
  have hI_r₁_pos : 0 < Real.besselI (n.natAbs : ℝ) (μ * r₁) :=
    Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) n.natAbs])
      (mul_pos hμ (zero_lt_one.trans hr₁_gt))
  have hI_r_nonneg : 0 ≤ Real.besselI (n.natAbs : ℝ) (μ * r) := by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · rw [mul_zero, Real.besselI_zero]; split_ifs <;> norm_num
    · exact (Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) n.natAbs])
        (mul_pos hμ hrpos)).le
  have hratio : Real.besselI (n.natAbs : ℝ) (μ * r) ≤
      r₁⁻¹ ^ n.natAbs * Real.besselI (n.natAbs : ℝ) (μ * r₁) := by
    have h1 := besselI_ratio_le (n := n.natAbs) hμ hr0 (hr1.trans hr₁_gt.le)
      (zero_lt_one.trans hr₁_gt)
    have h2 : (r / r₁) ^ n.natAbs ≤ r₁⁻¹ ^ n.natAbs := by
      refine pow_le_pow_left₀ (div_nonneg hr0 (zero_lt_one.trans hr₁_gt).le) ?_ _
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hr1 (zero_lt_one.trans hr₁_gt).le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hI_r₁_pos.le)
  have hmode_r₁ := polarMode_eq_all hμ hR hf n hr₁_mem
  have hnorm_eq : ‖muRegularCoeff μ f n * (Real.besselI (n.natAbs : ℝ) (μ * r) : ℂ)‖ ≤
      ‖polarMode f n r₁‖ * r₁⁻¹ ^ n.natAbs := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hI_r_nonneg]
    calc
      ‖muRegularCoeff μ f n‖ * Real.besselI (n.natAbs : ℝ) (μ * r)
        ≤ ‖muRegularCoeff μ f n‖ * (r₁⁻¹ ^ n.natAbs * Real.besselI (n.natAbs : ℝ) (μ * r₁)) :=
          mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
      _ = (‖muRegularCoeff μ f n‖ * Real.besselI (n.natAbs : ℝ) (μ * r₁)) * r₁⁻¹ ^ n.natAbs := by
          ring
      _ = ‖polarMode f n r₁‖ * r₁⁻¹ ^ n.natAbs := by
          rw [hmode_r₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg hI_r₁_pos.le]
  refine hnorm_eq.trans ?_
  change ‖polarMode f n r₁‖ * r₁⁻¹ ^ n.natAbs ≤ C * r₁⁻¹ ^ n.natAbs
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hr₁_gt).le) _)
  rcases eq_or_ne n 0 with rfl | hn0
  · exact le_max_left _ _
  · have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hcoeff_eq : polarMode f n r₁ = fourierCoeffOn h2pi g n := by
      rw [polarMode, fourierCoeffOn_eq_integral]
      simp only [sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [fourier_coe_apply, sub_zero]
      have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ)) = Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) := by
        congr 1; push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp
      rw [smul_eq_mul, hexp, mul_comm]
    have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
      dsimp [g]; rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [mul_comm] using Complex.exp_two_pi_mul_I
      rw [this, mul_one]
    have hg_per : g (2 * Real.pi) = g 0 := by simpa using hper 0
    have hg'_per : deriv g (2 * Real.pi) = deriv g 0 := by
      have hper_fun : (fun θ : ℝ ↦ g (θ + 2 * Real.pi)) = g := funext hper
      rw [← zero_add (2 * Real.pi),
        ← deriv_comp_add_const (f := g) (a := 2 * Real.pi) (x := 0), hper_fun]
    have hibp1 := fourierCoeffOn_of_hasDerivAt h2pi hn0
      (fun θ _ ↦ ((hg2.differentiable (by norm_num)) θ).hasDerivAt)
      (hg1.continuous.intervalIntegrable 0 (2 * Real.pi))
    have hibp2 := fourierCoeffOn_of_hasDerivAt h2pi hn0
      (fun θ _ ↦ ((hg1.differentiable (by norm_num)) θ).hasDerivAt)
      (hg''_cont.intervalIntegrable 0 (2 * Real.pi))
    rw [hg_per, sub_self, mul_zero, zero_sub] at hibp1
    rw [hg'_per, sub_self, mul_zero, zero_sub] at hibp2
    simp only [Complex.ofReal_zero, sub_zero] at hibp1 hibp2
    rw [hcoeff_eq, hibp1, hibp2]
    have hnorm_g'' : ‖fourierCoeffOn h2pi (deriv (deriv g)) n‖ ≤ M := by
      rw [fourierCoeffOn_eq_integral, sub_zero, one_div, Complex.real_smul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2pi.le)]
      have hint_norm : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          fourier (-n) (θ : AddCircle (2 * Real.pi)) • deriv (deriv g) θ‖ ≤
          M * (2 * Real.pi) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
          (C := M) (f := fun θ ↦ fourier (-n) (θ : AddCircle (2 * Real.pi)) • deriv (deriv g) θ)
          fun θ hθ ↦ by
            rw [uIoc_of_le h2pi.le] at hθ
            rw [smul_eq_mul, norm_mul, fourier_coe_apply]
            have h1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) /
                ((2 * Real.pi : ℝ) : ℂ))‖ = 1 := by
              have : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) /
                  ((2 * Real.pi : ℝ) : ℂ) = (((-n : ℤ) * θ : ℝ) : ℂ) * Complex.I := by
                push_cast
                have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
                field_simp
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [h1, one_mul]
            exact hM.2 _ ⟨θ, Ioc_subset_Icc_self hθ, rfl⟩
        simpa [sub_zero, abs_of_pos h2pi] using h
      calc
        (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi, _‖
          ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr h2pi.le)
        _ = M := by field_simp
    have hn_ge_one : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn0
    have hnorm_fac :
        ‖1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * -((2 * Real.pi : ℝ) : ℂ)‖ =
        (n.natAbs : ℝ)⁻¹ := by
      have hsimpl : 1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * -((2 * Real.pi : ℝ) : ℂ) =
          Complex.I⁻¹ * (n : ℂ)⁻¹ := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn0
        push_cast; field_simp
      rw [hsimpl, norm_mul, norm_inv, norm_inv, Complex.norm_I, inv_one, one_mul,
        Complex.norm_intCast, ← Int.cast_abs (R := ℝ), Int.abs_eq_natAbs]
      simp only [Int.cast_natCast]
    have hnorm_final : ‖1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
        (-((2 * Real.pi : ℝ) : ℂ) * (1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
          (-((2 * Real.pi : ℝ) : ℂ) * fourierCoeffOn h2pi (deriv (deriv g)) n)))‖ ≤ M := by
      have hassoc1 : ∀ a b c : ℂ, a * (b * c) = (a * b) * c := fun a b c ↦ (mul_assoc a b c).symm
      rw [hassoc1, norm_mul, hnorm_fac, hassoc1, norm_mul, hnorm_fac]
      calc
        (n.natAbs : ℝ)⁻¹ * ((n.natAbs : ℝ)⁻¹ * ‖fourierCoeffOn h2pi (deriv (deriv g)) n‖)
          ≤ 1 * (1 * M) :=
            mul_le_mul (inv_le_one_of_one_le₀ hn_ge_one)
              (mul_le_mul (inv_le_one_of_one_le₀ hn_ge_one) hnorm_g'' (norm_nonneg _) zero_le_one)
              (mul_nonneg (inv_nonneg.mpr (by positivity)) (norm_nonneg _)) zero_le_one
        _ = M := by ring
    have hneg1 (x : ℂ) : -(((2 * Real.pi : ℝ) : ℂ) * x) = -((2 * Real.pi : ℝ) : ℂ) * x :=
      (neg_mul _ _).symm
    rw [hneg1, hneg1]
    exact hnorm_final.trans (le_max_right _ _)

/-- **Duffin's Fourier–Bessel series.** For `μ > 0` and a `μ`-regular function `f` on `B(0, R)`
with `R > 1`, the Fourier–Bessel series `∑_{n ∈ ℤ} c_n I_{|n|}(μ r) e^{i n θ}` converges to
`f(r e^{iθ})` for all `0 ≤ r ≤ 1` and `θ : ℝ`. -/
theorem theorem7_duffin_series {μ R : ℝ} {f : ℂ → ℂ} (hμ : 0 < μ) (hR : 1 < R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    HasSum (fun n : ℤ ↦
      muRegularCoeff μ f n * (Real.besselI (n.natAbs : ℝ) (μ * r) : ℂ) *
        Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))
      (f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · have hc0 := muRegularCoeff_zero_eq_eval_zero hμ hR hf
    have h0 : (fun n : ℤ ↦
        muRegularCoeff μ f n * (Real.besselI (n.natAbs : ℝ) (μ * 0) : ℂ) *
          Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) =
        fun n : ℤ ↦ if n = 0 then f 0 else 0 := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hc0]
      · simp [hn0, Real.besselI_zero]
    rw [h0]
    simpa using hasSum_ite_eq (0 : ℤ) (f 0)
  · have h2pi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    let φ_raw : ℝ → ℂ := fun t ↦ f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hper : Function.Periodic φ_raw (2 * Real.pi) := fun t ↦ by
      have h2pi_exp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [mul_comm] using Complex.exp_two_pi_mul_I
      dsimp [φ_raw]; rw [Complex.ofReal_add, add_mul, Complex.exp_add, h2pi_exp, mul_one]
    have hcont : Continuous φ_raw :=
      hf.1.continuousOn.comp_continuous (by fun_prop) fun t ↦
        norm_polar_mem_ball hr0 (hr1.trans_lt hR) t
    let Φ : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩
    have hcoeff : ∀ n : ℤ, fourierCoeff Φ n =
        muRegularCoeff μ f n * (Real.besselI (n.natAbs : ℝ) (μ * r) : ℂ) := fun n ↦ by
      rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, one_div, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hint : ∫ t in (0 : ℝ)..2 * Real.pi,
          fourier (-n) (t : AddCircle (2 * Real.pi)) • Φ t =
          ∫ t in (0 : ℝ)..2 * Real.pi,
            f ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) *
              Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [smul_eq_mul, fourier_coe_apply,
          show Φ t = φ_raw t from Function.Periodic.lift_coe hper t]
        have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ) /
            ((2 * Real.pi : ℝ) : ℂ)) = Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) := by
          congr 1; push_cast
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          field_simp
        rw [hexp, mul_comm]
      rw [hint]
      exact polarMode_eq_all hμ hR hf n ⟨hrpos, hr1.trans_lt hR⟩
    obtain ⟨C, _, hC⟩ := exists_norm_muRegularCoeff_mul_besselI_le hμ hR hf
    let q : ℝ := ((1 + R) / 2)⁻¹
    have hsum_nat : Summable (fun m : ℕ ↦ C * q ^ m) :=
      (summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith))
        (inv_lt_one_of_one_lt₀ (by linarith))).mul_left C
    have hsum_int : Summable (fun n : ℤ ↦ C * q ^ n.natAbs) :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨hsum_nat, by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hsum_nat⟩
    have hsum_coeff : Summable (fourierCoeff Φ) :=
      Summable.of_norm_bounded hsum_int fun n ↦ by rw [hcoeff n]; exact hC r hr0 hr1 n
    have hpoint := has_pointwise_sum_fourier_series_of_summable hsum_coeff
      (θ : AddCircle (2 * Real.pi))
    rw [show Φ (θ : AddCircle (2 * Real.pi)) = φ_raw θ from Function.Periodic.lift_coe hper θ]
      at hpoint
    convert hpoint using 2 with n
    rw [hcoeff n, smul_eq_mul, fourier_coe_apply]
    congr 2; push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp

/-! ### Mean-value property and recursive AFT formula -/

/-- Circle mean-value property for `μ`-regular functions: `f 0` equals `(2π I₀(μ ρ))⁻¹` times the
integral of `f(ρ e^{iθ})` over `[0, 2π]` for `0 ≤ ρ < R`. -/
theorem muRegular_mean_value {μ R : ℝ} {f : ℂ → ℂ} (hμ : 0 < μ) (hR : 1 < R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρR : ρ < R) :
    f 0 = (2 * Real.pi * Real.besselI 0 (μ * ρ))⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hc0 := muRegularCoeff_zero_eq_eval_zero hμ hR hf
  rcases eq_or_lt_of_le hρ0 with rfl | hρpos
  · simp only [mul_zero, Real.besselI_zero, ↓reduceIte, mul_one, Complex.ofReal_zero, zero_mul,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp
  · have hmode := polarMode_eq_natCast hμ hR hf 0 ⟨hρpos, hρR⟩
    simp only [Nat.cast_zero] at hmode
    rw [hc0] at hmode
    dsimp only [polarMode] at hmode
    have hI0C : (Real.besselI 0 (μ * ρ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.besselI_zero_left_pos (μ * ρ)).ne'
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hmode0 : (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        f 0 * (Real.besselI 0 (μ * ρ) : ℂ) := by
      simpa using hmode
    rw [(inv_mul_eq_iff_eq_mul₀ h2pi).mp hmode0]
    push_cast
    field_simp

private lemma sum_exp_root_of_unity (j : ℤ) {N : ℕ} (hN : 0 < N) :
    ∑ m ∈ Finset.Icc 1 N,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ j then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ)) = ζ ^ m := fun m _ ↦ by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hIcc : ∑ m ∈ Finset.Icc 1 N, ζ ^ m = ζ * ∑ m ∈ Finset.range N, ζ ^ m := by
    have hbij : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hm1, hmN⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, hk'⟩ ↦ by omega⟩
    rw [hbij, Finset.sum_map]
    simp_rw [Function.Embedding.coeFn_mk, pow_succ', ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, hIcc]
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hζ_pow : ζ ^ N = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) =
        (j : ℂ) * (2 * Real.pi * Complex.I) := by field_simp
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have harg : 2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := fun hζ1 ↦ by
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨q, hq⟩ := hζ1
      apply hdvd
      refine ⟨q, ?_⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hq' := congrArg (fun w ↦ w * (N : ℂ)) hq
      rw [div_mul_cancel₀ _ hNC] at hq'
      have hqC : (j : ℂ) = (q : ℂ) * (N : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hq')
      exact Int.cast_injective
        (by push_cast; rw [hqC]; ring : ((j : ℤ) : ℂ) = (((N : ℤ) * q : ℤ) : ℂ))
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]

private lemma duffin_sample_avg_hasSum {μ R : ℝ} {f : ℂ → ℂ} (hμ : 0 < μ) (hR : 1 < R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) (hf0 : f 0 = 0) {N : ℕ} (hN : 0 < N) :
    HasSum (fun m : ℕ+ ↦
      (muRegularCoeff μ f ((m : ℕ) * N : ℤ) + muRegularCoeff μ f (-(((m : ℕ) * N : ℕ) : ℤ))) *
        (Real.besselI (((m : ℕ) * N : ℕ) : ℝ) μ : ℂ))
      (((N : ℂ))⁻¹ * ∑ m ∈ Finset.Icc 1 N,
        f (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)))) := by
  let a : ℤ → ℂ := fun j ↦ muRegularCoeff μ f j * (Real.besselI (j.natAbs : ℝ) μ : ℂ)
  have hseries : ∀ m ∈ Finset.Icc 1 N,
      HasSum (fun j : ℤ ↦
        a j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ)))
        (f (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)))) := fun m _ ↦ by
    have hs := theorem7_duffin_series hμ hR hf zero_le_one le_rfl (2 * Real.pi * m / N)
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    convert hs using 2 with j
    · simp only [a, mul_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast]
      congr 2; field_simp
    · simp only [Complex.ofReal_one, one_mul, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_natCast]
      congr 2; field_simp
  have hsum_int : HasSum (fun j : ℤ ↦ if (N : ℤ) ∣ j then a j else 0)
      ((N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N,
        f (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)))) := by
    convert (hasSum_sum fun m hm ↦ hseries m hm).mul_left (N : ℂ)⁻¹ using 1
    ext j
    have h1 : (N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N,
        a j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ)) =
        a j * ((N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ))) := by
      rw [← Finset.mul_sum]; ring
    rw [h1, sum_exp_root_of_unity j hN]
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    split_ifs <;> simp [hNC]
  have ha0 : a 0 = 0 := by simp [a, muRegularCoeff_zero_eq_eval_zero hμ hR hf, hf0]
  let e : ℕ+ × Bool → ℤ := fun p ↦ if p.2 then ((p.1 : ℕ) * N : ℤ) else -((p.1 : ℕ) * N : ℤ)
  have he_inj : Function.Injective e := by
    rintro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ hab
    dsimp [e] at hab
    have hNZ : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hN.ne'
    have hm1 := Int.natCast_pos.mpr m₁.pos; have hm2 := Int.natCast_pos.mpr m₂.pos
    have hNp := Int.natCast_pos.mpr hN
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hab
    · exact Prod.ext (PNat.coe_injective (Nat.cast_injective
        (Int.eq_of_mul_eq_mul_right hNZ (neg_inj.mp hab)))) rfl
    · exfalso; linarith [mul_pos hm1 hNp, mul_pos hm2 hNp]
    · exfalso; linarith [mul_pos hm1 hNp, mul_pos hm2 hNp]
    · exact Prod.ext (PNat.coe_injective (Nat.cast_injective
        (Int.eq_of_mul_eq_mul_right hNZ hab))) rfl
  have he_range : ∀ j ∉ Set.range e, (if (N : ℤ) ∣ j then a j else 0) = 0 := fun j hj ↦ by
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      rcases lt_trichotomy q 0 with hq | rfl | hq
      · exfalso; apply hj; refine ⟨⟨⟨(-q).toNat, by omega⟩, false⟩, ?_⟩
        dsimp [e]; have : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg (by omega)
        push_cast [this]; ring
      · simp [ha0]
      · exfalso; apply hj; refine ⟨⟨⟨q.toNat, by omega⟩, true⟩, ?_⟩
        dsimp [e]; have : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
        push_cast [this]; ring
    · rfl
  have hsum_pnat := ((he_inj.hasSum_iff he_range).mpr hsum_int).prod_fiberwise fun m : ℕ+ ↦
    hasSum_fintype (fun b : Bool ↦ if (N : ℤ) ∣ e (m, b) then a (e (m, b)) else 0)
  convert hsum_pnat using 1
  ext m
  have hdvd_pos : (N : ℤ) ∣ ((m : ℕ) * N : ℤ) := ⟨(m : ℤ), by ring⟩
  have hdvd_neg : (N : ℤ) ∣ -((m : ℕ) * N : ℤ) := ⟨-(m : ℤ), by ring⟩
  simp only [Fintype.sum_bool, e, ↓reduceIte, Bool.false_eq_true, hdvd_pos, hdvd_neg, a,
    Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  push_cast; ring

private def pnatMulFiberEquiv (j : ℕ+) :
    (j : ℕ).divisors ≃ { p : ℕ+ × ℕ+ // p.1 * p.2 = j } where
  toFun x := ⟨(⟨x.1, Nat.pos_of_mem_divisors x.2⟩,
      ⟨(j : ℕ) / x.1, Nat.div_pos (Nat.le_of_dvd j.pos (Nat.dvd_of_mem_divisors x.2))
        (Nat.pos_of_mem_divisors x.2)⟩),
    PNat.coe_injective (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors x.2))⟩
  invFun p := ⟨(p.1.1 : ℕ), Nat.mem_divisors.mpr ⟨⟨(p.1.2 : ℕ),
    (congrArg PNat.val p.2).symm⟩, j.pos.ne'⟩⟩
  left_inv x := Subtype.ext rfl
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply PNat.coe_injective
      have hmul : (p.1.1 : ℕ) * (p.1.2 : ℕ) = j := congrArg PNat.val p.2
      exact Nat.div_eq_of_eq_mul_left p.1.1.pos (by linarith)

/-- **Recursive Arithmetic Fourier Transform for `μ`-regular functions.** For `μ > 0`, `R > 1`,
and a `μ`-regular function `f` on `B(0, R)` satisfying `f 0 = 0`, for every `n ≥ 1` the
Möbius-weighted equidistant boundary averages sum to `c_n + starRingEnd ℂ (c_{n - 1})`. -/
theorem theorem7_aft_recursive {μ R : ℝ} {f : ℂ → ℂ} (hμ : 0 < μ) (hR : 1 < R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) (hf0 : f 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ+ ↦
      (Real.besselI (n : ℝ) μ : ℂ)⁻¹ *
        ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / ((k : ℂ) * (n : ℂ))) *
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * n),
          f (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / ((k : ℂ) * (n : ℂ)))))
      (muRegularCoeff μ f n + starRingEnd ℂ (muRegularCoeff μ f ((n - 1 : ℕ) : ℤ))) := by
  let d : ℕ → ℂ := fun N ↦
    (muRegularCoeff μ f (N : ℤ) + muRegularCoeff μ f (-(N : ℤ))) *
      (Real.besselI (N : ℝ) μ : ℂ)
  let G : ℕ+ × ℕ+ → ℂ := fun p ↦
    (ArithmeticFunction.moebius (p.1 : ℕ) : ℂ) * d ((p.1 : ℕ) * (p.2 : ℕ) * n)
  obtain ⟨C, _, hC⟩ := exists_norm_muRegularCoeff_mul_besselI_le hμ hR hf
  let q : ℝ := ((1 + R) / 2)⁻¹
  have hq_nonneg : 0 ≤ q := inv_nonneg.mpr (by linarith)
  have hq_lt_one : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hd_bound : ∀ N : ℕ, ‖d N‖ ≤ 2 * C * q ^ N := fun N ↦ by
    have hp := hC 1 zero_le_one le_rfl (N : ℤ)
    have hm := hC 1 zero_le_one le_rfl (-(N : ℤ))
    simp only [mul_one, Int.natAbs_natCast, Int.natAbs_neg] at hp hm
    calc
      ‖d N‖ = ‖muRegularCoeff μ f (N : ℤ) * (Real.besselI (N : ℝ) μ : ℂ) +
          muRegularCoeff μ f (-(N : ℤ)) * (Real.besselI (N : ℝ) μ : ℂ)‖ := by
        dsimp [d]; rw [add_mul]
      _ ≤ C * q ^ N + C * q ^ N := (norm_add_le _ _).trans (add_le_add hp hm)
      _ = 2 * C * q ^ N := by ring
  have hG_bound : ∀ p : ℕ+ × ℕ+, ‖G p‖ ≤ 2 * C * q ^ ((p.1 : ℕ) * (p.2 : ℕ)) := fun p ↦ by
    have hμ_le : ‖(ArithmeticFunction.moebius (p.1 : ℕ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hpow := pow_le_pow_of_le_one hq_nonneg hq_lt_one.le
      (Nat.le_mul_of_pos_right ((p.1 : ℕ) * (p.2 : ℕ)) hn)
    calc
      ‖G p‖ = ‖(ArithmeticFunction.moebius (p.1 : ℕ) : ℂ)‖ * ‖d ((p.1 : ℕ) * (p.2 : ℕ) * n)‖ :=
        norm_mul _ _
      _ ≤ 1 * (2 * C * q ^ ((p.1 : ℕ) * (p.2 : ℕ) * n)) :=
        mul_le_mul hμ_le (hd_bound _) (norm_nonneg _) zero_le_one
      _ ≤ 2 * C * q ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
  let φ : ℕ+ × ℕ+ → ℕ+ := fun p ↦ p.1 * p.2
  have hfin : ∀ j : ℕ+, Finite { p : ℕ+ × ℕ+ // φ p = j } := fun j ↦
    Finite.of_equiv (j : ℕ).divisors (pnatMulFiberEquiv j)
  have hsum_norm_j : Summable (fun j : ℕ+ ↦ 2 * C * ((j : ℕ) : ℝ) * q ^ (j : ℕ)) := by
    have hq_norm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq_nonneg]; exact hq_lt_one
    have hnat := (summable_norm_pow_mul_geometric_of_norm_lt_one 1 hq_norm).mul_left (2 * C)
    refine Summable.comp_injective (f := fun m : ℕ ↦ 2 * C * (m : ℝ) * q ^ m) ?_
      PNat.coe_injective
    convert hnat using 1; ext m; simp [Real.norm_of_nonneg hq_nonneg]; ring
  have hsum_sigma : Summable (fun p : (Σ j : ℕ+, { p : ℕ+ × ℕ+ // φ p = j }) ↦ ‖G p.2‖) := by
    refine summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _) |>.2 ⟨fun j ↦ ?_, ?_⟩
    · let _ := hfin j; exact Summable.of_finite
    · refine Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) hsum_norm_j
      let _ := Fintype.ofFinite { p : ℕ+ × ℕ+ // φ p = j }
      have hcard : Fintype.card { p : ℕ+ × ℕ+ // φ p = j } ≤ (j : ℕ) := by
        rw [← Fintype.card_congr (pnatMulFiberEquiv j), Fintype.card_coe]
        exact (Finset.card_le_card (s := (j : ℕ).divisors) (t := Finset.Icc 1 (j : ℕ))
          fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hk,
            Nat.le_of_dvd j.pos (Nat.dvd_of_mem_divisors hk)⟩).trans (by simp)
      have hle1 : ∑' p : { p : ℕ+ × ℕ+ // φ p = j }, ‖G p‖ ≤
          ∑' _ : { p : ℕ+ × ℕ+ // φ p = j }, (2 * C * q ^ (j : ℕ)) :=
        Summable.tsum_le_tsum (fun p ↦ by simpa [φ, ← p.2] using hG_bound p.1)
          Summable.of_finite Summable.of_finite
      calc
        ∑' p : { p : ℕ+ × ℕ+ // φ p = j }, ‖G p‖
          ≤ (Fintype.card { p : ℕ+ × ℕ+ // φ p = j } : ℝ) * (2 * C * q ^ (j : ℕ)) := by
            refine hle1.trans_eq ?_
            rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((j : ℕ) : ℝ) * (2 * C * q ^ (j : ℕ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ = 2 * C * ((j : ℕ) : ℝ) * q ^ (j : ℕ) := by ring
  have hG_summable : Summable G :=
    Summable.of_norm ((Equiv.sigmaFiberEquiv φ).summable_iff.mp hsum_sigma)
  have hfib_sum : ∀ j : ℕ+, ∑' p : { p : ℕ+ × ℕ+ // φ p = j }, G p =
      if (j : ℕ) = 1 then d n else 0 := fun j ↦ by
    rw [← (pnatMulFiberEquiv j).tsum_eq, tsum_fintype, Finset.univ_eq_attach]
    have hsum_div : ∑ x ∈ (j : ℕ).divisors.attach, G (pnatMulFiberEquiv j x) =
        (∑ k ∈ (j : ℕ).divisors, (ArithmeticFunction.moebius k : ℂ)) * d ((j : ℕ) * n) := by
      have hcongr : ∀ x ∈ (j : ℕ).divisors.attach,
          G (pnatMulFiberEquiv j x) = (ArithmeticFunction.moebius x.1 : ℂ) * d ((j : ℕ) * n) :=
        fun x _ ↦ by
          have hmul : ((pnatMulFiberEquiv j x).1.1 : ℕ) * ((pnatMulFiberEquiv j x).1.2 : ℕ) = j :=
            congrArg PNat.val (pnatMulFiberEquiv j x).2
          dsimp [G]; rw [hmul]; rfl
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul,
        Finset.sum_attach (j : ℕ).divisors (fun k ↦ (ArithmeticFunction.moebius k : ℂ))]
    have hmoeb : ∑ k ∈ (j : ℕ).divisors, ArithmeticFunction.moebius k =
        if (j : ℕ) = 1 then 1 else 0 := by
      have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (j : ℕ)
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
      exact h
    have hmoebC : ∑ k ∈ (j : ℕ).divisors, (ArithmeticFunction.moebius k : ℂ) =
        if (j : ℕ) = 1 then 1 else 0 := by exact_mod_cast hmoeb
    rw [hsum_div, hmoebC]
    split_ifs with hj1 <;> simp [hj1]
  have hcol : HasSum G (d n) := by
    have htf := hG_summable.hasSum.tsum_fiberwise φ
    have htf' : HasSum (fun j : ℕ+ ↦ if (j : ℕ) = 1 then d n else 0) (∑' p, G p) := by
      convert htf using 2 with j
      exact (hfib_sum j).symm
    have hsum_j : HasSum (fun j : ℕ+ ↦ if (j : ℕ) = 1 then d n else 0) (d n) := by
      convert hasSum_ite_eq (1 : ℕ+) (d n) using 1
      ext j; simp
    rw [← htf'.unique hsum_j]
    exact hG_summable.hasSum
  have hrow : ∀ k : ℕ+, HasSum (fun m : ℕ+ ↦ G (k, m))
      ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / ((k : ℂ) * (n : ℂ)) *
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * n),
          f (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / ((k : ℂ) * (n : ℂ))))) := fun k ↦ by
    have h_avg := (duffin_sample_avg_hasSum hμ hR hf hf0 (mul_pos k.pos hn)).mul_left
      (ArithmeticFunction.moebius (k : ℕ) : ℂ)
    convert h_avg using 1
    · ext m; dsimp [G, d]
      have h1 : ((k : ℕ) : ℤ) * ((m : ℕ) : ℤ) * (n : ℤ) =
          ((m : ℕ) : ℤ) * (((k : ℕ) : ℤ) * (n : ℤ)) := by ring
      have h2 : (k : ℕ) * (m : ℕ) * n = (m : ℕ) * ((k : ℕ) * n) := by ring
      rw [h1, h2]
    · push_cast; ring
  have h_prod := (hcol.prod_fiberwise hrow).mul_left (Real.besselI (n : ℝ) μ : ℂ)⁻¹
  have hI_pos : 0 < Real.besselI (n : ℝ) μ :=
    Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) hμ
  have hI_ne : (Real.besselI (n : ℝ) μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI_pos.ne'
  have hlhs : (Real.besselI (n : ℝ) μ : ℂ)⁻¹ * d n =
      muRegularCoeff μ f n + starRingEnd ℂ (muRegularCoeff μ f ((n - 1 : ℕ) : ℤ)) := by
    dsimp [d]
    rw [muRegularCoeff_neg hμ hR hf hn]
    field_simp
  rw [hlhs] at h_prod
  convert h_prod using 2 with k
  ring

/-- Rearranged form of the recursive Arithmetic Fourier Transform formula expressing `c_n` as the
Möbius-weighted boundary series minus `starRingEnd ℂ (c_{n - 1})`. -/
theorem muRegularCoeff_eq_tsum_sub {μ R : ℝ} {f : ℂ → ℂ} (hμ : 0 < μ) (hR : 1 < R)
    (hf : IsMuRegular μ f (Metric.ball 0 R)) (hf0 : f 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    muRegularCoeff μ f n =
      (∑' k : ℕ+,
        (Real.besselI (n : ℝ) μ : ℂ)⁻¹ *
          ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / ((k : ℂ) * (n : ℂ))) *
          ∑ m ∈ Finset.Icc 1 ((k : ℕ) * n),
            f (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / ((k : ℂ) * (n : ℂ))))) -
        starRingEnd ℂ (muRegularCoeff μ f ((n - 1 : ℕ) : ℤ)) :=
  eq_sub_of_add_eq (theorem7_aft_recursive hμ hR hf hf0 hn).tsum_eq.symm

/-! ### Non-degenerate witness -/

private lemma hasFDerivAt_exp_mul_re (c : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ Real.exp (c * w.re))
      ((c * Real.exp (c * z.re)) • Complex.reCLM) z := by
  simpa [smul_smul, mul_comm] using (Complex.reCLM.hasFDerivAt.const_smul c).exp

private lemma hasFDerivAt_exp_mul_im (c : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ Real.exp (c * w.im))
      ((c * Real.exp (c * z.im)) • Complex.imCLM) z := by
  simpa [smul_smul, mul_comm] using (Complex.imCLM.hasFDerivAt.const_smul c).exp

/-- For every `μ > 0`, there exists a `μ`-regular function on `B(0, 2)` vanishing at `0` with
`f 1 ≠ 0` and nonzero first Duffin–Bessel coefficient `muRegularCoeff μ f 1 ≠ 0`. -/
theorem exists_isMuRegular_witness_zero {μ : ℝ} (hμ : 0 < μ) :
    ∃ f : ℂ → ℂ, IsMuRegular μ f (Metric.ball 0 2) ∧ f 0 = 0 ∧ f 1 ≠ 0 ∧
      muRegularCoeff μ f 1 ≠ 0 := by
  let u : ℂ → ℝ := fun z ↦ Real.exp (μ * z.re) - Real.exp (-μ * z.im)
  let v : ℂ → ℝ := fun z ↦ Real.exp (-μ * z.re) - Real.exp (-μ * z.im)
  let f : ℂ → ℂ := fun z ↦ (u z : ℂ) + Complex.I * (v z : ℂ)
  have hu_cd : ContDiff ℝ 2 u :=
    (Complex.reCLM.contDiff.const_smul μ).exp.sub (Complex.imCLM.contDiff.const_smul (-μ)).exp
  have hv_cd : ContDiff ℝ 2 v :=
    (Complex.reCLM.contDiff.const_smul (-μ)).exp.sub (Complex.imCLM.contDiff.const_smul (-μ)).exp
  have hf_cd : ContDiff ℝ 2 f :=
    (Complex.ofRealCLM.contDiff.comp hu_cd).add
      ((Complex.ofRealCLM.contDiff.comp hv_cd).const_smul Complex.I)
  have hf_reg : IsMuRegular μ f (Metric.ball 0 2) := by
    refine ⟨hf_cd.contDiffOn, fun z _ ↦ ?_⟩
    rw [show (fun w ↦ (f w).re) = u from funext fun w ↦ by simp [f],
      show (fun w ↦ (f w).im) = v from funext fun w ↦ by simp [f]]
    have hL_u : HasFDerivAt u ((μ * Real.exp (μ * z.re)) • Complex.reCLM +
        (μ * Real.exp (-μ * z.im)) • Complex.imCLM) z := by
      convert (hasFDerivAt_exp_mul_re μ z).sub (hasFDerivAt_exp_mul_im (-μ) z) using 1
      ext w; simp [sub_eq_add_neg, neg_mul]
    have hL_v : HasFDerivAt v ((-μ * Real.exp (-μ * z.re)) • Complex.reCLM +
        (μ * Real.exp (-μ * z.im)) • Complex.imCLM) z := by
      convert (hasFDerivAt_exp_mul_re (-μ) z).sub (hasFDerivAt_exp_mul_im (-μ) z) using 1
      ext w; simp [sub_eq_add_neg, neg_mul]
    rw [hL_u.fderiv, hL_v.fderiv]; simp [f, u, v, -Complex.ofReal_exp]; constructor <;> ring
  have hf0 : f 0 = 0 := by simp [f, u, v]
  have hf1 : f 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp [f, u, v, -Complex.ofReal_exp] at hre
    linarith [Real.one_lt_exp_iff.mpr hμ]
  have hc1 : muRegularCoeff μ f 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [muRegularCoeff_def, Complex.re_ofReal_mul] at hre
    have hI1_pos : 0 < Real.besselI (1 : ℝ) μ := Real.besselI_pos (by norm_num) hμ
    have hnorm_pos : 0 < (2 * Real.pi * Real.besselI ((1 : ℤ).natAbs : ℝ) μ)⁻¹ := by
      simp only [Int.natAbs_one, Nat.cast_one]; positivity
    have hint_zero : (∫ θ in (0 : ℝ)..2 * Real.pi,
        f (Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re = 0 :=
      (mul_eq_zero.mp (by simpa using hre)).resolve_left hnorm_pos.ne'
    have hre_int : (∫ θ in (0 : ℝ)..2 * Real.pi,
        f (Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re =
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ((Real.exp (μ * Real.cos θ) - Real.exp (-μ * Real.sin θ)) * Real.cos θ +
            (Real.exp (-μ * Real.cos θ) - Real.exp (-μ * Real.sin θ)) * Real.sin θ) := by
      rw [← RCLike.re_to_complex,
        ← intervalIntegral.intervalIntegral_re (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hexp1 : Complex.exp ((θ : ℂ) * Complex.I) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := Complex.exp_ofReal_mul_I θ
      have hexp2 : Complex.exp (-((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        simp only [Int.cast_one, neg_mul, one_mul]
        rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [RCLike.re_to_complex, hexp1, hexp2]
      simp [f, u, v, -Complex.ofReal_exp, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hi1 : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (μ * Real.cos θ) * Real.cos θ =
        2 * Real.pi * Real.besselI 1 μ := by
      have hper : Function.Periodic (fun θ : ℝ ↦ Real.exp (μ * Real.cos θ) * Real.cos θ)
          (2 * Real.pi) := fun θ ↦ by simp [Real.cos_add_two_pi]
      have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
      rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
      rw [hshift]; simpa using Real.integral_exp_mul_cos_mul_cos μ 1
    have hi2 : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-μ * Real.sin θ) * Real.cos θ = 0 := by
      have hd : ∀ θ ∈ uIcc 0 (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦ -μ⁻¹ * Real.exp (-μ * Real.sin t))
            (Real.exp (-μ * Real.sin θ) * Real.cos θ) θ := fun θ _ ↦ by
        convert ((Real.hasDerivAt_sin θ).const_mul (-μ)).exp.const_mul (-μ⁻¹) using 1
        field_simp [hμ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [Real.sin_two_pi]
    have hi3 : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-μ * Real.cos θ) * Real.sin θ = 0 := by
      have hd : ∀ θ ∈ uIcc 0 (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦ μ⁻¹ * Real.exp (-μ * Real.cos t))
            (Real.exp (-μ * Real.cos θ) * Real.sin θ) θ := fun θ _ ↦ by
        convert ((Real.hasDerivAt_cos θ).const_mul (-μ)).exp.const_mul μ⁻¹ using 1
        field_simp [hμ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [Real.cos_two_pi]
    have hi4 : ∫ θ in (0 : ℝ)..2 * Real.pi, (-Real.exp (-μ * Real.sin θ)) * Real.sin θ =
        2 * Real.pi * Real.besselI 1 μ := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun t : ℝ ↦ (-Real.exp (-μ * Real.sin t)) * Real.sin t) (Real.pi / 2)
        (a := 0) (b := 2 * Real.pi)
      have hper : Function.Periodic
          (fun t : ℝ ↦ (-Real.exp (-μ * Real.sin t)) * Real.sin t) (2 * Real.pi) := fun t ↦ by
        simp [Real.sin_add_two_pi]
      have hper_eq := hper.intervalIntegral_add_eq (0 : ℝ) (0 - Real.pi / 2)
      rw [zero_add, show 0 - Real.pi / 2 + 2 * Real.pi = 2 * Real.pi - Real.pi / 2 by ring,
        ← hsub] at hper_eq
      have heq_int : (fun θ : ℝ ↦ (-Real.exp (-μ * Real.sin (θ - Real.pi / 2))) *
          Real.sin (θ - Real.pi / 2)) = fun θ : ℝ ↦ Real.exp (μ * Real.cos θ) * Real.cos θ := by
        ext θ; rw [Real.sin_sub_pi_div_two]; ring_nf
      rw [hper_eq, heq_int, hi1]
    have hsplit : ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((Real.exp (μ * Real.cos θ) - Real.exp (-μ * Real.sin θ)) * Real.cos θ +
          (Real.exp (-μ * Real.cos θ) - Real.exp (-μ * Real.sin θ)) * Real.sin θ) =
        (∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (μ * Real.cos θ) * Real.cos θ) -
          (∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-μ * Real.sin θ) * Real.cos θ) +
          (∫ θ in (0 : ℝ)..2 * Real.pi, Real.exp (-μ * Real.cos θ) * Real.sin θ) +
          (∫ θ in (0 : ℝ)..2 * Real.pi, (-Real.exp (-μ * Real.sin θ)) * Real.sin θ) := by
      have hcongr : (fun θ : ℝ ↦
          (Real.exp (μ * Real.cos θ) - Real.exp (-μ * Real.sin θ)) * Real.cos θ +
            (Real.exp (-μ * Real.cos θ) - Real.exp (-μ * Real.sin θ)) * Real.sin θ) =
          fun θ : ℝ ↦
            ((Real.exp (μ * Real.cos θ) * Real.cos θ - Real.exp (-μ * Real.sin θ) * Real.cos θ) +
              Real.exp (-μ * Real.cos θ) * Real.sin θ) +
              (-Real.exp (-μ * Real.sin θ)) * Real.sin θ := by ext θ; ring
      have hc : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume 0 (2 * Real.pi) :=
        fun _ hg ↦ hg.intervalIntegrable _ _
      rw [hcongr, intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
        intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
        intervalIntegral.integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop))]
    rw [hre_int, hsplit, hi1, hi2, hi3, hi4] at hint_zero
    linarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hI1_pos]
  exact ⟨f, hf_reg, hf0, hf1, hc1⟩

end Papers.arxiv_2012_06963
