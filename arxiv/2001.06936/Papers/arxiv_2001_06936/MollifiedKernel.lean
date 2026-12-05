module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "Lp-improving properties of
   certain singular measures on the Heisenberg group", arXiv:2001.06936v2,
   https://arxiv.org/abs/2001.06936v2. Original paper copyright (c) 2020 Pablo Rocha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_06936.HomogeneousDistribution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Vertical Gaussian Mollifier and Smoothed Homogeneous Kernel

This module formalizes the normalized vertical Gaussian Schwartz mollifier $\phi_\varepsilon$
(`gaussSchwartz`), its translates (`shiftGauss`), and the smoothed homogeneous kernel
$K_{w,\varepsilon}(u) = I_w(\phi_\varepsilon(\cdot - u))$ (`homKer`) together with its Fourier
representation, entire analyticity, continuity, vertical-strip growth, and derivative bounds,
supporting Section 3 of Pablo Rocha, *"$L^p$-improving properties of certain singular measures on
the Heisenberg group"* (`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.gaussSchwartz`, `Papers.arxiv_2001_06936.shiftGauss`.
- `Papers.arxiv_2001_06936.homKer`, `Papers.arxiv_2001_06936.norm_homKer_one_add_im_le`,
  `Papers.arxiv_2001_06936.homKer_eq_fourierInv_of_re_lt_one`,
  `Papers.arxiv_2001_06936.differentiable_homKer`,
  `Papers.arxiv_2001_06936.continuous_homKer`,
  `Papers.arxiv_2001_06936.homKer_strip_growth`,
  `Papers.arxiv_2001_06936.hasDerivAt_homKer_lt_one`.
- `Papers.arxiv_2001_06936.integrable_rpow_abs_exp_neg_sq`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 3 (`L265–L297`): smoothed homogeneous kernel $I_w * \phi_\varepsilon$ for the
    vertically mollified analytic operator family.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real FourierTransform SchwartzMap

namespace Papers.arxiv_2001_06936

section MollifiedKernel

/-- Normalized Gaussian Schwartz mollifier
$\phi_\varepsilon(s) = (2\pi \varepsilon^2)^{-1/2} e^{-s^2 / (2\varepsilon^2)}$
in $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
noncomputable def gaussSchwartz {ε : ℝ} (hε : 0 < ε) : 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ : ℂ) •
    SchwartzMap.gaussian (V := ℝ) (b := (((2 * ε ^ 2)⁻¹ : ℝ) : ℂ))
      (by simp only [Complex.ofReal_re]; positivity)

theorem gaussSchwartz_def {ε : ℝ} (hε : 0 < ε) :
    gaussSchwartz hε = ((Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ : ℂ) •
      SchwartzMap.gaussian (V := ℝ) (b := (((2 * ε ^ 2)⁻¹ : ℝ) : ℂ))
        (by simp only [Complex.ofReal_re]; positivity) := by rfl

@[simp] theorem gaussSchwartz_apply {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    gaussSchwartz hε s =
      ((Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ : ℝ) * Real.exp (-(2 * ε ^ 2)⁻¹ * s ^ 2) := by
  rw [gaussSchwartz_def, smul_apply, smul_eq_mul, SchwartzMap.gaussian_apply]
  simp only [Real.norm_eq_abs, sq_abs, ← Complex.ofReal_pow, Complex.ofReal_inv]
  push_cast; ring

theorem gaussSchwartz_neg {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    gaussSchwartz hε (-s) = gaussSchwartz hε s := by simp [gaussSchwartz_apply]

/-- Nonnegativity of the real part of `gaussSchwartz hε s`. -/
theorem gaussSchwartz_re_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 ≤ (gaussSchwartz hε s).re := by
  rw [gaussSchwartz_apply, ← Complex.ofReal_mul, Complex.ofReal_re]; positivity

/-- Norm identity `‖gaussSchwartz hε s‖ = (gaussSchwartz hε s).re`. -/
theorem norm_gaussSchwartz {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ‖gaussSchwartz hε s‖ = (gaussSchwartz hε s).re := by
  rw [gaussSchwartz_apply, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_of_nonneg]
  positivity

/-- Unit total integral $\int_{\mathbb{R}} \phi_\varepsilon(s)\, ds = 1$. -/
theorem integral_gaussSchwartz {ε : ℝ} (hε : 0 < ε) :
    ∫ s : ℝ, gaussSchwartz hε s = 1 := by
  have hreal : ∫ s : ℝ, (Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ *
      Real.exp (-(2 * ε ^ 2)⁻¹ * s ^ 2) = 1 := by
    rw [integral_const_mul, integral_gaussian,
      show Real.pi / (2 * ε ^ 2)⁻¹ = 2 * Real.pi * ε ^ 2 by field_simp]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))
  have heq : (fun s : ℝ ↦ gaussSchwartz hε s) = fun s : ℝ ↦
      (((Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ * Real.exp (-(2 * ε ^ 2)⁻¹ * s ^ 2) : ℝ) : ℂ) := by
    ext s; rw [gaussSchwartz_apply]; push_cast; rfl
  rw [heq, integral_complex_ofReal, hreal, Complex.ofReal_one]

/-- Unit $L^1$ norm $\int_{\mathbb{R}} \|\phi_\varepsilon(s)\|\, ds = 1$. -/
theorem integral_norm_gaussSchwartz {ε : ℝ} (hε : 0 < ε) :
    ∫ s : ℝ, ‖gaussSchwartz hε s‖ = 1 := by
  have h1 := congrArg Complex.re (integral_gaussSchwartz hε)
  rw [← RCLike.re_eq_complex_re, ← integral_re (gaussSchwartz hε).integrable,
    RCLike.re_eq_complex_re, Complex.one_re] at h1
  simpa only [norm_gaussSchwartz hε] using h1

/-- Angular-frequency Fourier transform of `gaussSchwartz hε`. -/
theorem rawFourierSchwartz_gaussSchwartz {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    rawFourierSchwartz (gaussSchwartz hε) ξ =
      Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [rawFourierSchwartz_apply, rawFourier_def]
  have hrew : (∫ x : ℝ, gaussSchwartz hε x * Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))) =
      ((Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ : ℂ) *
        ∫ x : ℝ, Complex.exp (Complex.I * (-(ξ : ℂ)) * x) *
          Complex.exp (-(((2 * ε ^ 2)⁻¹ : ℝ) : ℂ) * x ^ 2) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [gaussSchwartz_apply, RCLike.inner_apply, conj_trivial]; push_cast; ring_nf
  rw [hrew, fourierIntegral_gaussian (by simp only [Complex.ofReal_re]; positivity) (-(ξ : ℂ))]
  have hpi : (Real.pi : ℂ) / (((2 * ε ^ 2)⁻¹ : ℝ) : ℂ) = ((2 * Real.pi * ε ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, div_inv_eq_mul]; push_cast; ring
  have hsqrt : ((2 * Real.pi * ε ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.pi * ε ^ 2) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  rw [hpi, hsqrt, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), Complex.ofReal_one, one_mul]
  congr 1; push_cast
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  field_simp [hε0]; ring

/-- Translated Gaussian Schwartz mollifier $s \mapsto \phi_\varepsilon(s - u)$. -/
noncomputable def shiftGauss {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 𝓢(ℝ, ℂ) :=
  (gaussSchwartz hε).compSubConstCLM ℂ u

theorem shiftGauss_def {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    shiftGauss hε u = (gaussSchwartz hε).compSubConstCLM ℂ u := by rfl

@[simp] theorem shiftGauss_apply {ε : ℝ} (hε : 0 < ε) (u s : ℝ) :
    shiftGauss hε u s = gaussSchwartz hε (s - u) :=
  (gaussSchwartz hε).compSubConstCLM_apply (𝕜 := ℂ) u s

/-- Unit $L^1$ norm of `shiftGauss hε u`. -/
theorem integral_norm_shiftGauss {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    ∫ s : ℝ, ‖shiftGauss hε u s‖ = 1 := by
  simp_rw [shiftGauss_apply]
  rw [integral_sub_right_eq_self (fun s ↦ ‖gaussSchwartz hε s‖) u, integral_norm_gaussSchwartz]

/-- Inverse angular-frequency Fourier transform of `shiftGauss hε u`. -/
theorem rawFourierInvSchwartz_shiftGauss {ε : ℝ} (hε : 0 < ε) (u ξ : ℝ) :
    rawFourierInvSchwartz (shiftGauss hε u) ξ =
      ((2 * Real.pi : ℂ)⁻¹) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) *
        Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [rawFourierInvSchwartz_apply, ← integral_sub_right_eq_self _ (-u)]
  have hrew : (∫ x : ℝ, shiftGauss hε u (x - -u) *
        Complex.exp (Complex.I * ((x - -u : ℝ) : ℂ) * ξ)) =
      Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) *
        ∫ x : ℝ, gaussSchwartz hε x * Complex.exp (-Complex.I * (inner ℝ x (-ξ) : ℂ)) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [shiftGauss_apply, sub_neg_eq_add, add_sub_cancel_right,
      RCLike.inner_apply, conj_trivial, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hraw := rawFourierSchwartz_gaussSchwartz hε (-ξ)
  rw [rawFourierSchwartz_apply, rawFourier_def] at hraw
  simp only [neg_sq] at hraw; rw [hrew, hraw]; push_cast; ring

/-- Vertically mollified homogeneous kernel
$K_{w,\varepsilon}(u) = I_w(\phi_\varepsilon(\cdot - u))$. -/
noncomputable def homKer {ε : ℝ} (hε : 0 < ε) (w : ℂ) (u : ℝ) : ℂ :=
  homDist w (shiftGauss hε u)

theorem homKer_def {ε : ℝ} (hε : 0 < ε) (w : ℂ) (u : ℝ) :
    homKer hε w u = homDist w (shiftGauss hε u) := by rfl

@[simp] theorem homKer_zero {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    homKer hε 0 u = gaussSchwartz hε u := by
  rw [homKer_def, homDist_zero, shiftGauss_apply, zero_sub, gaussSchwartz_neg]

private lemma ae_ne_zero : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp

/-- Uniform pointwise bound on `homKer` along the vertical line $\mathrm{Re}(w) = 1$. -/
theorem norm_homKer_one_add_im_le {ε : ℝ} (hε : 0 < ε) (b u : ℝ) :
    ‖homKer hε (1 + Complex.I * b) u‖ ≤ ‖homFactor (1 + Complex.I * b)‖ := by
  rw [homKer_def, homDist_apply_of_re_pos (by simp), norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  calc ‖∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ (1 + Complex.I * (b : ℂ) - 1) * shiftGauss hε u s‖
      ≤ ∫ s : ℝ, ‖((|s| : ℝ) : ℂ) ^ (1 + Complex.I * (b : ℂ) - 1) * shiftGauss hε u s‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ s : ℝ, ‖shiftGauss hε u s‖ := integral_congr_ae (by
        filter_upwards [ae_ne_zero] with s hs
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hs),
          show (1 + Complex.I * (b : ℂ) - 1).re = 0 by simp, Real.rpow_zero, one_mul])
    _ = 1 := integral_norm_shiftGauss hε u

/-- Fourier representation of `homKer hε w u` for $\mathrm{Re}(w) < 1$. -/
theorem homKer_eq_fourierInv_of_re_lt_one {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : w.re < 1) (u : ℝ) :
    homKer hε w u = (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * homFactor (1 - w) *
      ∫ ξ : ℝ, ((|ξ| : ℝ) : ℂ) ^ (-w) * Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) := by
  rw [homKer_def, homDist_eq_inv_fourier, homDist_apply_of_re_pos (by simp; linarith)]
  have hrew : (∫ ξ : ℝ, ((|ξ| : ℝ) : ℂ) ^ (1 - w - 1) *
        rawFourierInvSchwartz (shiftGauss hε u) ξ) =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ ξ : ℝ, ((|ξ| : ℝ) : ℂ) ^ (-w) *
        Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [rawFourierInvSchwartz_shiftGauss, show 1 - w - 1 = -w by ring]; ring
  have hpi : (Real.sqrt (2 * Real.pi) : ℂ) * ((2 * Real.pi : ℂ)⁻¹) =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) := by
    have hsq : (2 * Real.pi : ℂ) =
        (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    rw [hsq, Complex.ofReal_inv]; field_simp [hne]
  rw [hrew, ← mul_assoc _ (homFactor _), mul_comm _ (homFactor _),
    mul_assoc (homFactor _), ← mul_assoc _ (2 * Real.pi : ℂ)⁻¹ _,
    ← mul_assoc (homFactor _), mul_comm (homFactor _), hpi]

/-- Entire complex differentiability of $w \mapsto K_{w,\varepsilon}(u)$. -/
theorem differentiable_homKer {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    Differentiable ℂ (fun w ↦ homKer hε w u) :=
  differentiable_homDist_apply (shiftGauss hε u)

private lemma abs_rpow_le_two {ξ a r R₀ : ℝ} (hξ : 0 < |ξ|) (hr : a ≤ r) (hR : R₀ ≤ a) :
    |ξ| ^ (-a) ≤ |ξ| ^ (-r) + |ξ| ^ (-R₀) := by
  by_cases h1 : |ξ| < 1
  · exact (Real.rpow_le_rpow_of_exponent_ge hξ h1.le (neg_le_neg hr)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hξ.le _))
  · exact (Real.rpow_le_rpow_of_exponent_le (not_lt.mp h1) (neg_le_neg hR)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hξ.le _))

private lemma norm_cpow_mul_exp_gauss {ε : ℝ} (w : ℂ) {ξ : ℝ} (hξ : ξ ≠ 0) (u : ℝ) :
    ‖((|ξ| : ℝ) : ℂ) ^ (-w) * Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))‖ =
      |ξ| ^ (-w.re) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2)) := by
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hξ), Complex.neg_re,
    Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Complex.norm_exp,
    show (Complex.I * (ξ : ℂ) * (u : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]

/-- Gaussian-damped power integrability $\int_{\mathbb{R}} |\xi|^{-a}
e^{-\varepsilon^2 \xi^2 / 2}\, d\xi < \infty$ for $a < 1$. -/
theorem integrable_rpow_abs_exp_neg_sq {ε : ℝ} (hε : 0 < ε) {a : ℝ} (ha : a < 1) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ (-a) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) := by
  have hpos : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ (-a) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (b := ε ^ 2 / 2) (by positivity)
      (by linarith : -1 < -a)).congr_fun
      (fun ξ (hξ : 0 < ξ) ↦ by rw [abs_of_pos hξ]; ring_nf) measurableSet_Ioi
  have hneg : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ (-a) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) (Iio 0) :=
    (((show (Homeomorph.neg ℝ : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext x; simp) ▸
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).2 hpos)).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Iio
  have hcompl : (({0} : Set ℝ)ᶜ) = Iio 0 ∪ Ioi 0 := by
    ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [← integrableOn_univ, ← Set.union_compl_self ({0} : Set ℝ), hcompl]
  exact (IntegrableOn.of_measure_zero (by simp)).union (hneg.union hpos)

private lemma integrable_rpow_abs_exp_neg_sq_log {ε : ℝ} (hε : 0 < ε) {a : ℝ} (ha : a < 1) :
    Integrable (fun ξ : ℝ ↦ |Real.log (|ξ|)| * |ξ| ^ (-a) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) := by
  let b : ℝ := (a + 1) / 2
  let C : ℝ := max (2 / (1 - a)) 1
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ |Real.log (|ξ|)| * |ξ| ^ (-a) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) volume :=
    (((Real.measurable_log.comp continuous_abs.measurable).norm.mul
      (continuous_abs.measurable.pow_const (-a))).mul
      (Real.continuous_exp.comp (by fun_prop)).measurable).aestronglyMeasurable
  refine (((integrable_rpow_abs_exp_neg_sq hε (a := b) (by dsimp [b]; linarith)).const_mul C).add
    (integrable_rpow_abs_exp_neg_sq hε (a := a - 1) (by linarith))).mono' hmeas ?_
  filter_upwards [ae_ne_zero] with ξ hξ0
  have hξp : 0 < |ξ| := abs_pos.mpr hξ0
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases h1 : |ξ| < 1
  · have hlog : |Real.log (|ξ|)| ≤ (2 / (1 - a)) * |ξ| ^ (-((1 - a) / 2)) := by
      rw [abs_of_nonpos (Real.log_nonpos hξp.le h1.le), ← Real.log_inv]
      have hinv := Real.log_le_rpow_div (inv_nonneg.mpr hξp.le) (by linarith : 0 < (1 - a) / 2)
      rw [Real.inv_rpow hξp.le, ← Real.rpow_neg hξp.le] at hinv
      exact hinv.trans_eq (by have hne : 1 - a ≠ 0 := sub_ne_zero.mpr ha.ne'; field_simp [hne])
    have hmul : |ξ| ^ (-((1 - a) / 2)) * |ξ| ^ (-a) = |ξ| ^ (-b) := by
      rw [← Real.rpow_add hξp]; dsimp [b]; ring_nf
    exact (calc |Real.log (|ξ|)| * |ξ| ^ (-a) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))
        ≤ ((2 / (1 - a)) * |ξ| ^ (-((1 - a) / 2))) * |ξ| ^ (-a) *
            Real.exp (-(ε ^ 2 * ξ ^ 2 / 2)) := by gcongr
      _ = (2 / (1 - a)) * (|ξ| ^ (-b) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) := by
          rw [mul_assoc, mul_assoc, ← mul_assoc (|ξ| ^ (-((1 - a) / 2))), hmul]
      _ ≤ C * (|ξ| ^ (-b) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) := by
          gcongr; exact le_max_left _ _
      ).trans (le_add_of_nonneg_right (by positivity))
  · have hlog : |Real.log (|ξ|)| ≤ |ξ| := by
      rw [abs_of_nonneg (Real.log_nonneg (not_lt.mp h1))]; linarith [Real.log_le_sub_one_of_pos hξp]
    have hmul : |ξ| * |ξ| ^ (-a) = |ξ| ^ (-(a - 1)) := by
      conv_lhs => lhs; rw [← Real.rpow_one |ξ|]
      rw [← Real.rpow_add hξp]; ring_nf
    exact (calc |Real.log (|ξ|)| * |ξ| ^ (-a) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))
        ≤ |ξ| * |ξ| ^ (-a) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2)) := by gcongr
      _ = |ξ| ^ (-(a - 1)) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2)) := by rw [hmul]
      ).trans (le_add_of_nonneg_left (by positivity))

private lemma continuous_homKer_lt_one {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : ℂ × ℝ ↦ homKer hε p.1 p.2) {p : ℂ × ℝ | p.1.re < 1} := by
  intro p₀ (hp₀_re : p₀.1.re < 1)
  let r : ℝ := (p₀.1.re + 1) / 2
  let R₀ : ℝ := p₀.1.re - 1
  have hr_hi : r < 1 := by dsimp [r]; linarith
  let U : Set (ℂ × ℝ) := {p : ℂ × ℝ | R₀ < p.1.re ∧ p.1.re < r}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const)
  have hU_mem : p₀ ∈ U := ⟨by dsimp [R₀]; linarith, by dsimp [r]; linarith⟩
  have hbound_int : Integrable (fun ξ : ℝ ↦
      (|ξ| ^ (-r) + |ξ| ^ (-R₀)) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) :=
    ((integrable_rpow_abs_exp_neg_sq hε hr_hi).add
      (integrable_rpow_abs_exp_neg_sq hε (by dsimp [R₀]; linarith : R₀ < 1))).congr
      (ae_of_all _ fun ξ ↦ by simp [add_mul])
  have hcont_I : ContinuousOn (fun p : ℂ × ℝ ↦ ∫ ξ : ℝ, ((|ξ| : ℝ) : ℂ) ^ (-p.1) *
      Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (ξ : ℂ) * (p.2 : ℂ))) U :=
    continuousOn_of_dominated
      (fun p _ ↦ (((((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const
        (-p.1)).mul (Continuous.measurable (by fun_prop))).mul
        (Continuous.measurable (by fun_prop)))).aestronglyMeasurable)
      (fun p hp ↦ by
        filter_upwards [ae_ne_zero] with ξ hξ0
        rw [norm_cpow_mul_exp_gauss p.1 hξ0 p.2]
        exact mul_le_mul_of_nonneg_right
          (abs_rpow_le_two (abs_pos.mpr hξ0) hp.2.le hp.1.le) (Real.exp_pos _).le)
      hbound_int
      (by
        filter_upwards [ae_ne_zero] with ξ hξ0
        have h0 : ((|ξ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hξ0)
        exact (Continuous.mul (Continuous.mul (continuous_fst.neg.const_cpow (Or.inl h0))
          continuous_const) (Complex.continuous_exp.comp ((continuous_const.mul
            (continuous_const (y := (ξ : ℂ)))).mul
              (Complex.continuous_ofReal.comp continuous_snd)))).continuousOn)
  have hcont_full : ContinuousOn (fun p : ℂ × ℝ ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
      homFactor (1 - p.1) * ∫ ξ : ℝ, ((|ξ| : ℝ) : ℂ) ^ (-p.1) *
      Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (ξ : ℂ) * (p.2 : ℂ))) U :=
    (continuousOn_const.mul ((differentiable_homFactor.continuous.comp
      (continuous_const.sub continuous_fst)).continuousOn)).mul hcont_I
  refine ((hcont_full.continuousAt (hU_open.mem_nhds hU_mem)).congr ?_).continuousWithinAt
  filter_upwards [hU_open.mem_nhds hU_mem] with p hp
  exact (homKer_eq_fourierInv_of_re_lt_one hε (hp.2.trans hr_hi) p.2).symm

private lemma continuous_homKer_pos {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : ℂ × ℝ ↦ homKer hε p.1 p.2) {p : ℂ × ℝ | 0 < p.1.re} := by
  intro p₀ (hp₀_re : 0 < p₀.1.re)
  let a : ℝ := p₀.1.re / 2; let b : ℝ := p₀.1.re + 1
  have ha_pos : 0 < a := by dsimp [a]; linarith
  let U : Set (ℂ × ℝ) := {p : ℂ × ℝ | a < p.1.re ∧ p.1.re < b ∧ |p.2 - p₀.2| < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      ((isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const))
  have hU_mem : p₀ ∈ U := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith, by simp⟩
  let M₀ : ℝ := (Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ *
    Real.exp ((2 * ε ^ 2)⁻¹ * (|p₀.2| + 1) ^ 2)
  let bound : ℝ → ℝ := fun s ↦ M₀ * (|s| ^ (a - 1) + |s| ^ (b - 1)) *
    Real.exp (-((4 * ε ^ 2)⁻¹ * s ^ 2))
  have hbound_int : Integrable bound volume := by
    have h₁ := integrable_rpow_abs_exp_neg_sq (ε := (Real.sqrt 2 * ε)⁻¹) (by positivity)
      (a := 1 - a) (by dsimp [a]; linarith)
    have h₂ := integrable_rpow_abs_exp_neg_sq (ε := (Real.sqrt 2 * ε)⁻¹) (by positivity)
      (a := 1 - b) (by dsimp [b]; linarith)
    refine ((h₁.add h₂).const_mul M₀).congr (ae_of_all _ fun s ↦ ?_)
    have heq : -((4 * ε ^ 2)⁻¹ * s ^ 2) = -((Real.sqrt 2 * ε)⁻¹ ^ 2 * s ^ 2 / 2) := by
      rw [inv_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
    dsimp [bound]; rw [heq, show -(1 - a) = a - 1 by ring, show -(1 - b) = b - 1 by ring]; ring
  have hcont_I : ContinuousOn (fun p : ℂ × ℝ ↦ ∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ (p.1 - 1) *
      shiftGauss hε p.2 s) U :=
    continuousOn_of_dominated
      (fun p _ ↦ (((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const
        (p.1 - 1)).mul (shiftGauss hε p.2).continuous.measurable).aestronglyMeasurable)
      (fun p hp ↦ by
        filter_upwards [ae_ne_zero] with s hs0
        have hsp : 0 < |s| := abs_pos.mpr hs0
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hsp, Complex.sub_re, Complex.one_re,
          shiftGauss_apply, gaussSchwartz_apply, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hpow : |s| ^ (p.1.re - 1) ≤ |s| ^ (a - 1) + |s| ^ (b - 1) := by
          simpa only [neg_sub] using abs_rpow_le_two hsp
            (a := 1 - p.1.re) (r := 1 - a) (R₀ := 1 - b) (by linarith [hp.1]) (by linarith [hp.2.1])
        have hexp_le : Real.exp (-(2 * ε ^ 2)⁻¹ * (s - p.2) ^ 2) ≤
            Real.exp ((2 * ε ^ 2)⁻¹ * (|p₀.2| + 1) ^ 2) * Real.exp (-((4 * ε ^ 2)⁻¹ * s ^ 2)) := by
          have : |p.2| ≤ |p₀.2| + 1 := by linarith [abs_sub_abs_le_abs_sub p.2 p₀.2, hp.2.2]
          have : p.2 ^ 2 ≤ (|p₀.2| + 1) ^ 2 := by nlinarith [abs_nonneg p.2, sq_abs p.2]
          have hq : (2 * ε ^ 2)⁻¹ * (s ^ 2 / 2 - (|p₀.2| + 1) ^ 2) ≤
              (2 * ε ^ 2)⁻¹ * (s - p.2) ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (s - 2 * p.2)]) (by positivity)
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          linarith [show (2 * ε ^ 2)⁻¹ * (s ^ 2 / 2 - (|p₀.2| + 1) ^ 2) =
            -((2 * ε ^ 2)⁻¹ * (|p₀.2| + 1) ^ 2) + (4 * ε ^ 2)⁻¹ * s ^ 2 by ring]
        calc _ ≤ (|s| ^ (a - 1) + |s| ^ (b - 1)) * ((Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ *
              (Real.exp ((2 * ε ^ 2)⁻¹ * (|p₀.2| + 1) ^ 2) *
                Real.exp (-((4 * ε ^ 2)⁻¹ * s ^ 2)))) := by gcongr
          _ = bound s := by simp [bound, M₀]; ring)
      hbound_int
      (by
        filter_upwards [ae_ne_zero] with s hs0
        have h0 : ((|s| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hs0)
        have hgcont : Continuous fun p : ℂ × ℝ ↦ (((Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ : ℝ) : ℂ) *
            ((Real.exp (-(2 * ε ^ 2)⁻¹ * (s - p.2) ^ 2) : ℝ) : ℂ) := by fun_prop
        exact (Continuous.mul ((continuous_fst.sub continuous_const).const_cpow (Or.inl h0))
          (hgcont.congr fun p ↦ by simp [shiftGauss_apply, gaussSchwartz_apply])).continuousOn)
  have hcont_full : ContinuousOn (fun p : ℂ × ℝ ↦ homFactor p.1 *
      ∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ (p.1 - 1) * shiftGauss hε p.2 s) U :=
    ((differentiable_homFactor.continuous.comp continuous_fst).continuousOn).mul hcont_I
  refine ((hcont_full.continuousAt (hU_open.mem_nhds hU_mem)).congr ?_).continuousWithinAt
  filter_upwards [hU_open.mem_nhds hU_mem] with p hp
  exact (homDist_apply_of_re_pos (ha_pos.trans hp.1) (shiftGauss hε p.2)).symm

/-- Joint continuity of $(w, u) \mapsto K_{w,\varepsilon}(u)$ on $\mathbb{C} \times \mathbb{R}$. -/
theorem continuous_homKer {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : ℂ × ℝ ↦ homKer hε p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro p
  rcases lt_or_ge p.1.re 1 with hp1 | hp1
  · exact (continuous_homKer_lt_one hε).continuousAt
      ((isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const).mem_nhds hp1)
  · exact (continuous_homKer_pos hε).continuousAt
      ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).mem_nhds
        (zero_lt_one.trans_le hp1))

/-- Vertical-strip exponential-in-$|\mathrm{Im}(w)|$ and polynomial-in-$|u|$ growth bound for
`homKer`. -/
theorem homKer_strip_growth {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ∀ u : ℝ,
        ‖homKer hε w u‖ ≤ C * Real.exp (Real.pi * |w.im|) * (1 + |u|) ^ N := by
  obtain ⟨s, C₀, hC₀, hgrow⟩ := homDist_strip_growth a b
  let N : ℕ := s.sup Prod.fst
  have hsemi : ∀ (k m : ℕ), ∃ Ckm : ℝ, 0 ≤ Ckm ∧ ∀ u : ℝ,
      SchwartzMap.seminorm ℂ k m (shiftGauss hε u) ≤ Ckm * (1 + |u|) ^ k := fun k m ↦ by
    let Mk := SchwartzMap.seminorm ℂ 0 m (gaussSchwartz hε)
    let Mn := SchwartzMap.seminorm ℂ k m (gaussSchwartz hε)
    have hMn : 0 ≤ Mn := apply_nonneg _ _
    refine ⟨2 ^ k * (Mk + Mn), by positivity, fun u ↦ ?_⟩
    refine SchwartzMap.seminorm_le_bound' ℂ k m _ (by positivity) fun x ↦ ?_
    have hderiv : iteratedDeriv m (shiftGauss hε u) x =
        iteratedDeriv m (gaussSchwartz hε) (x - u) := by
      rw [show (shiftGauss hε u : ℝ → ℂ) = fun y ↦ (gaussSchwartz hε) (y - u) from
        funext (shiftGauss_apply hε u), iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDeriv_comp_sub, ← iteratedDeriv_eq_iteratedFDeriv]
    have hx_le : |x| ^ k ≤ 2 ^ k * (|x - u| ^ k + |u| ^ k) := by
      have h1 : |x| ≤ 2 * max |x - u| |u| :=
        (by simpa using abs_add_le (x - u) u : |x| ≤ |x - u| + |u|).trans
          (by linarith [le_max_left |x - u| |u|, le_max_right |x - u| |u|])
      calc |x| ^ k ≤ (2 * max |x - u| |u|) ^ k := pow_le_pow_left₀ (abs_nonneg _) h1 k
        _ = 2 ^ k * (max |x - u| |u|) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (|x - u| ^ k + |u| ^ k) := by
            gcongr; rcases le_total |x - u| |u| with h | h
            · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
            · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    have h0m : ‖iteratedDeriv m (gaussSchwartz hε) (x - u)‖ ≤ Mk := by
      simpa using SchwartzMap.le_seminorm' ℂ 0 m (gaussSchwartz hε) (x - u)
    have hkm := SchwartzMap.le_seminorm' ℂ k m (gaussSchwartz hε) (x - u)
    have hu1 : |u| ^ k ≤ (1 + |u|) ^ k := pow_le_pow_left₀ (abs_nonneg _) (by linarith) k
    have h1u : (1 : ℝ) ≤ (1 + |u|) ^ k := one_le_pow₀ (by linarith [abs_nonneg u])
    rw [hderiv]
    calc |x| ^ k * ‖iteratedDeriv m (gaussSchwartz hε) (x - u)‖
        ≤ 2 ^ k * (|x - u| ^ k * ‖iteratedDeriv m (gaussSchwartz hε) (x - u)‖ +
            |u| ^ k * ‖iteratedDeriv m (gaussSchwartz hε) (x - u)‖) := by
          calc _ ≤ (2 ^ k * (|x - u| ^ k + |u| ^ k)) * _ := by gcongr
            _ = _ := by ring
      _ ≤ 2 ^ k * (Mn + (1 + |u|) ^ k * Mk) := by gcongr
      _ ≤ 2 ^ k * ((1 + |u|) ^ k * Mn + (1 + |u|) ^ k * Mk) := by
          gcongr; exact le_mul_of_one_le_left hMn h1u
      _ = 2 ^ k * (Mk + Mn) * (1 + |u|) ^ k := by ring
  choose Ckm hCkm_nonneg hCkm using hsemi
  let C_sup : ℝ := (s.sup fun p ↦ (⟨Ckm p.1 p.2, hCkm_nonneg p.1 p.2⟩ : ℝ≥0) : ℝ≥0)
  refine ⟨N, C₀ * C_sup, by positivity, fun w hwa hwb u ↦ ?_⟩
  have hsup_le : (s.sup fun p : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ p.1 p.2) (shiftGauss hε u) ≤
      C_sup * (1 + |u|) ^ N :=
    Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ (hCkm p.1 p.2 u).trans
      (mul_le_mul (Finset.le_sup (f := fun q : ℕ × ℕ ↦ (⟨Ckm q.1 q.2, hCkm_nonneg q.1 q.2⟩ : ℝ≥0))
        hp) (pow_le_pow_right₀ (by linarith [abs_nonneg u]) (Finset.le_sup (f := Prod.fst) hp))
        (by positivity) (by positivity))
  exact ((hgrow w hwa hwb (shiftGauss hε u)).trans (mul_le_mul_of_nonneg_left hsup_le
    (by positivity))).trans_eq (by ring)

/-- Local uniform derivative bound on $w \mapsto K_{w,\varepsilon}(u)$ for
$\mathrm{Re}(w_0) < 1$. -/
theorem hasDerivAt_homKer_lt_one {ε : ℝ} (hε : 0 < ε) {w₀ : ℂ} (hw₀ : w₀.re < 1) :
    ∃ (δ D : ℝ), 0 < δ ∧ 0 ≤ D ∧ ∀ w ∈ ball w₀ δ, w.re < 1 ∧
      ∀ u : ℝ, ‖deriv (fun z ↦ homKer hε z u) w‖ ≤ D := by
  let δ : ℝ := (1 - w₀.re) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  let r : ℝ := w₀.re + δ; let R₀ : ℝ := w₀.re - δ
  have hr_lt1 : r < 1 := by dsimp [r, δ]; linarith
  have hint_I : Integrable (fun ξ : ℝ ↦ (|ξ| ^ (-r) + |ξ| ^ (-R₀)) *
      Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) :=
    ((integrable_rpow_abs_exp_neg_sq hε hr_lt1).add
      (integrable_rpow_abs_exp_neg_sq hε (by dsimp [R₀, δ]; linarith : R₀ < 1))).congr
      (ae_of_all _ fun _ ↦ by simp [add_mul])
  have hint_dI : Integrable (fun ξ : ℝ ↦
      |Real.log (|ξ|)| * (|ξ| ^ (-r) + |ξ| ^ (-R₀)) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))) :=
    ((integrable_rpow_abs_exp_neg_sq_log hε hr_lt1).add
      (integrable_rpow_abs_exp_neg_sq_log hε (by dsimp [R₀, δ]; linarith : R₀ < 1))).congr
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  let hf_fun : ℂ → ℂ := fun z ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * homFactor (1 - z)
  have hf_diff : Differentiable ℂ hf_fun :=
    (differentiable_const _).mul (differentiable_homFactor.comp ((differentiable_const 1).sub
      differentiable_id))
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall w₀ δ).bddAbove_image
    hf_diff.continuous.norm.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall w₀ δ).bddAbove_image
    ((hf_diff.contDiff (n := 1)).continuous_deriv le_rfl).norm.continuousOn
  let C_I : ℝ := ∫ ξ : ℝ, (|ξ| ^ (-r) + |ξ| ^ (-R₀)) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))
  let C_dI : ℝ := ∫ ξ : ℝ, |Real.log (|ξ|)| * (|ξ| ^ (-r) + |ξ| ^ (-R₀)) *
    Real.exp (-(ε ^ 2 * ξ ^ 2 / 2))
  refine ⟨δ, max 0 M₂ * max 0 C_I + max 0 M₁ * max 0 C_dI, hδ, by positivity, fun w hw ↦ ?_⟩
  have h_re_ball : ∀ z ∈ ball w₀ δ, R₀ < z.re ∧ z.re < r := fun z hz ↦ by
    have hlt := abs_lt.mp (by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (z - w₀)).trans_lt
        (mem_ball_iff_norm.mp hz))
    constructor <;> dsimp [R₀, r] <;> linarith
  refine ⟨(h_re_ball w hw).2.trans hr_lt1, fun u ↦ ?_⟩
  let F : ℂ → ℝ → ℂ := fun z ξ ↦ ((|ξ| : ℝ) : ℂ) ^ (-z) *
    Complex.exp (-((ε ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z ξ ↦ -Complex.log (|ξ| : ℝ) * F z ξ
  have hF_meas_m : ∀ z, Measurable (F z) := fun z ↦
    (((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const (-z)).mul
      (Continuous.measurable (by fun_prop))).mul (Continuous.measurable (by fun_prop))
  have hF'_meas : AEStronglyMeasurable (F' w) volume :=
    ((Complex.measurable_log.comp (Complex.continuous_ofReal.comp continuous_abs).measurable
      ).neg.mul (hF_meas_m w)).aestronglyMeasurable
  have hF_norm_le : ∀ z ∈ ball w₀ δ, ∀ ξ ≠ 0,
      ‖F z ξ‖ ≤ (|ξ| ^ (-r) + |ξ| ^ (-R₀)) * Real.exp (-(ε ^ 2 * ξ ^ 2 / 2)) :=
    fun z hz ξ hξ0 ↦ by
      dsimp only [F]; rw [norm_cpow_mul_exp_gauss z hξ0 u]
      exact mul_le_mul_of_nonneg_right
        (abs_rpow_le_two (abs_pos.mpr hξ0) (h_re_ball z hz).2.le (h_re_ball z hz).1.le)
        (Real.exp_pos _).le
  have hF_int : Integrable (F w) volume := hint_I.mono' (hF_meas_m w).aestronglyMeasurable
    (by filter_upwards [ae_ne_zero] with ξ hξ0; exact hF_norm_le w hw ξ hξ0)
  have h_bound : ∀ᵐ ξ ∂volume, ∀ z ∈ ball w₀ δ,
      ‖F' z ξ‖ ≤ |Real.log (|ξ|)| * (|ξ| ^ (-r) + |ξ| ^ (-R₀)) *
        Real.exp (-(ε ^ 2 * ξ ^ 2 / 2)) := by
    filter_upwards [ae_ne_zero] with ξ hξ0 z hz
    have hlog : ‖-Complex.log (|ξ| : ℝ)‖ = |Real.log (|ξ|)| := by
      rw [norm_neg, ← Complex.ofReal_log (abs_nonneg ξ), Complex.norm_real, Real.norm_eq_abs]
    dsimp only [F']; rw [norm_mul, hlog]
    exact (mul_le_mul_of_nonneg_left (hF_norm_le z hz ξ hξ0) (abs_nonneg _)).trans_eq (by ring)
  have h_diff : ∀ᵐ ξ ∂volume, ∀ z ∈ ball w₀ δ, HasDerivAt (fun s ↦ F s ξ) (F' z ξ) z := by
    filter_upwards [ae_ne_zero] with ξ hξ0 z _
    have h0 : ((|ξ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hξ0)
    convert (((hasDerivAt_id' z).neg.const_cpow (Or.inl h0)).mul_const _).mul_const _ using 1
    dsimp [F', F]; ring
  have hw_ball : ball w₀ δ ∈ 𝓝 w := isOpen_ball.mem_nhds hw
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hw_ball
    (Filter.Eventually.of_forall fun z ↦ (hF_meas_m z).aestronglyMeasurable)
    hF_int hF'_meas h_bound hint_dI h_diff).2
  have hev_eq : (fun z ↦ homKer hε z u) =ᶠ[𝓝 w] (fun z ↦ hf_fun z * ∫ ξ : ℝ, F z ξ) := by
    filter_upwards [hw_ball] with z hz
    exact homKer_eq_fourierInv_of_re_lt_one hε ((h_re_ball z hz).2.trans hr_lt1) u
  rw [hev_eq.deriv_eq, ((hf_diff w).hasDerivAt.fun_mul hint_deriv).deriv]
  have hfw_le : ‖hf_fun w‖ ≤ max 0 M₁ :=
    (hM₁ ⟨w, ball_subset_closedBall hw, rfl⟩).trans (le_max_right _ _)
  have hdfw_le : ‖deriv hf_fun w‖ ≤ max 0 M₂ :=
    (hM₂ ⟨w, ball_subset_closedBall hw, rfl⟩).trans (le_max_right _ _)
  have hI_le : ‖∫ ξ : ℝ, F w ξ‖ ≤ max 0 C_I :=
    (norm_integral_le_integral_norm _).trans ((integral_mono_ae hF_int.norm hint_I
      (by filter_upwards [ae_ne_zero] with ξ hξ0; exact hF_norm_le w hw ξ hξ0)).trans
        (le_max_right _ _))
  have hdI_le : ‖∫ ξ : ℝ, F' w ξ‖ ≤ max 0 C_dI := by
    have hF'w_int : Integrable (F' w) volume :=
      hint_dI.mono' hF'_meas (by filter_upwards [h_bound] with ξ hξ; exact hξ w hw)
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae hF'w_int.norm hint_dI
      (by filter_upwards [h_bound] with ξ hξ; exact hξ w hw)).trans (le_max_right _ _))
  exact ((norm_add_le _ _).trans_eq (by simp only [norm_mul])).trans
    (add_le_add (mul_le_mul hdfw_le hI_le (norm_nonneg _) (by positivity))
      (mul_le_mul hfw_le hdI_le (norm_nonneg _) (by positivity)))

end MollifiedKernel

end Papers.arxiv_2001_06936
