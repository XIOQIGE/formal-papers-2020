module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Stephen Coombes, Pedro
   M. Lima, "Numerical investigation of a neural field model including dendritic processing",
   arXiv:2003.12761, https://arxiv.org/abs/2003.12761. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2003_12761.TravellingWaves

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Turing Instability, Dispersion Relation, and Dynamic Hopf Condition

This module formalizes Section 4 of Avitabile, Coombes, and Lima (`arXiv:2003.12761v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering homogeneous steady
states `V ≡ 0`, the spatial Fourier and cosine transforms of symmetric somatic connectivity
kernels, the complex and real Turing dispersion functions `\mathcal{E}(\lambda, p)` linked to the
cable Green's function Laplace transform, the static Turing stability threshold `w_*` and real
unstable root uniqueness, the Mexican-hat kernel and centered sigmoid with critical steepness
bounds, and the dynamic Turing-Hopf Jacobian condition.

## Main declarations

* `Papers.arxiv_2003_12761.IsHomogeneousSteadyState`, `isHomogeneousSteadyState_zero`,
  `eq_zero_of_isHomogeneousSteadyState_of_antitone`,
  `eq_zero_of_isHomogeneousSteadyState_of_lip`,
  `existsUnique_isHomogeneousSteadyState_of_lip`: homogeneous steady state `V ≡ 0` and uniqueness.
* `Papers.arxiv_2003_12761.somaticFourierTransform`, `somaticCosineTransform`,
  `somaticFourierTransform_eq_ofReal_cosine`, `integral_somatic_conv_exp_I`,
  `complexDispersionSqrt`, `turingDispersion`, `realTuringDispersion`,
  `turingDispersion_ofReal`, `realTuringDispersion_eq_cableGreen_laplace`: spatial Fourier
  transform, linearized perturbation convolution, and complex/real dispersion functions.
* `Papers.arxiv_2003_12761.turingCriticalThreshold`, `realTuringDispersion_zero_pos_iff`,
  `realTuringDispersion_zero_eq_zero_iff`, `realTuringDispersion_pos_of_lt_threshold`,
  `existsUnique_pos_real_root_of_gt_threshold`: static Turing stability threshold `w_*`, linear
  stability on `[0, ∞)`, and unique positive real unstable eigenvalue above threshold.
* `Papers.arxiv_2003_12761.mexicanHatKernel`, `centeredSigmoidal`,
  `deriv_centeredSigmoidal_zero`, `integral_generalExpKernel_mul_cos`,
  `somaticCosineTransform_mexicanHatKernel`, `paper_beta28_stable_at_zero`,
  `paper_beta28_unstable_at_half`, `paper_beta28_existsUnique_pos_real_root_at_half`,
  `paper_exists_critical_steepness_Ioo_28_30`, `paper_global_stability_beta25`,
  `paper_exists_global_critical_steepness_Ioo_25_30`: Mexican-hat kernel, centered sigmoid, exact
  cosine transform, and critical steepness bounds on the paper's parameter set.
* `Papers.arxiv_2003_12761.hopfDispersionRe`, `hopfDispersionIm`,
  `differentiableAt_turingDispersion_of_re_pos`, `hopfDispersion_cauchyRiemann_re_im`,
  `hopfDispersion_cauchyRiemann_im_re`, `hopfDispersion_critical_tangency_iff`: complex
  holomorphicity, Cauchy-Riemann identities, and dynamic Turing-Hopf Jacobian condition.

## Source correspondence

From `manuscript.tex` (`arXiv:2003.12761v1`):

* Section 4, lines 1182–1186: `IsHomogeneousSteadyState`, `isHomogeneousSteadyState_zero`,
  `existsUnique_isHomogeneousSteadyState_of_lip`.
* Section 4, Eqs. (4.1)–(4.3) and lines 1199–1211, 1230–1231: `somaticFourierTransform`,
  `somaticCosineTransform`, `somaticFourierTransform_eq_ofReal_cosine`,
  `integral_somatic_conv_exp_I`, `complexDispersionSqrt`, `turingDispersion`,
  `realTuringDispersion`, `turingDispersion_ofReal`, `realTuringDispersion_eq_cableGreen_laplace`.
* Section 4, lines 1232–1242: `turingCriticalThreshold`, `realTuringDispersion_zero_pos_iff`,
  `realTuringDispersion_pos_of_lt_threshold`, `existsUnique_pos_real_root_of_gt_threshold`.
* Section 4, Eq. (4.4), Figure 4.1, and lines 1224–1226, 1244–1255 (with membrane leak denoted
  `c = 1` in Figure 4.1 caption for `γ = 1`): `mexicanHatKernel`, `centeredSigmoidal`,
  `somaticCosineTransform_mexicanHatKernel`, `paper_beta28_stable_at_zero`,
  `paper_beta28_unstable_at_half`, `paper_exists_critical_steepness_Ioo_28_30`,
  `paper_global_stability_beta25`, `paper_exists_global_critical_steepness_Ioo_25_30`.
* Section 4, lines 1256–1267: `hopfDispersionRe`, `hopfDispersionIm`,
  `hopfDispersion_cauchyRiemann_re_im`, `hopfDispersion_cauchyRiemann_im_re`,
  `hopfDispersion_critical_tangency_iff`.

## Formalization notes

* Under Eqs. (4.2)–(4.4) at the Figure 4.1 caption parameters (`γ = 1` [printed `c = 1`],
  `ν = 6`, `ξ₀ = 1`, `a₁ = 1`, `b₁ = 1`, `a₂ = 1/4`, `b₂ = 1/2`), `ŵ(0) = 1 < w_*(28) ≈ 1.053`
  so the `p = 0` mode is stable at `β = 28` and crosses in `(28, 30)`
  (`paper_beta28_stable_at_zero`, `paper_exists_critical_steepness_Ioo_28_30`), whereas at
  `p = 1/2` we have `ŵ(1/2) = 11/10 = 1.1 > w_*(28)` so `β = 28` is already continuum-unstable
  (`paper_beta28_unstable_at_half`, `paper_beta28_existsUnique_pos_real_root_at_half`; global
  critical steepness `β_crit ≈ 26.45 < 28`). Accordingly, global stability is proved at `β = 25`
  (`paper_global_stability_beta25`) with global threshold crossing in `(25, 30)` at `p = 1/2`
  (`paper_exists_global_critical_steepness_Ioo_25_30`).
-/

@[expose] public section

namespace Papers.arxiv_2003_12761

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Homogeneous Steady States -/

section HomogeneousSteadyState

/-- Homogeneous steady-state condition `0 = (-γ + ν ∂_{ξξ}) v₀ + ∫∫ W(x, ξ, y, η) S(v₀) dη dy`
for a spatially and temporally constant voltage profile `V(x, ξ, t) ≡ v₀`. -/
def IsHomogeneousSteadyState (γ ν : ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ) (v₀ : ℝ) : Prop :=
  ∀ x ξ : ℝ, (0 : ℝ) = (-γ + ν * 0) * v₀ + ∫ y : ℝ, ∫ η : ℝ, W x ξ y η * S v₀

/-- Definitional unfolding of `IsHomogeneousSteadyState`. -/
theorem isHomogeneousSteadyState_def (γ ν : ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ) (v₀ : ℝ) :
    IsHomogeneousSteadyState γ ν W S v₀ ↔
      ∀ x ξ : ℝ, (0 : ℝ) = (-γ + ν * 0) * v₀ + ∫ y : ℝ, ∫ η : ℝ, W x ξ y η * S v₀ := Iff.rfl

/-- Simplified equivalence `IsHomogeneousSteadyState γ ν W S v₀ ↔ ∀ x ξ, γ * v₀ = ∫∫ W S(v₀)`. -/
@[simp, grind =]
theorem isHomogeneousSteadyState_iff (γ ν : ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ) (v₀ : ℝ) :
    IsHomogeneousSteadyState γ ν W S v₀ ↔
      ∀ x ξ : ℝ, γ * v₀ = ∫ y : ℝ, ∫ η : ℝ, W x ξ y η * S v₀ := by
  rw [isHomogeneousSteadyState_def]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `S 0 = 0`, the trivial profile `v₀ = 0` is a homogeneous steady state. -/
theorem isHomogeneousSteadyState_zero {S : ℝ → ℝ} (hS0 : S 0 = 0) (γ ν : ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ) : IsHomogeneousSteadyState γ ν W S 0 := by
  rw [isHomogeneousSteadyState_iff]; intro x ξ; simp [hS0]

/-- Uniqueness of `v₀ = 0` when `0 < γ`, `0 ≤ W`, `S 0 = 0`, and `S` is antitone. -/
theorem eq_zero_of_isHomogeneousSteadyState_of_antitone {γ : ℝ} (hγ : 0 < γ) (ν : ℝ)
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} (hW : ∀ x ξ y η : ℝ, 0 ≤ W x ξ y η)
    {S : ℝ → ℝ} (hS0 : S 0 = 0) (hS : Antitone S) {v₀ : ℝ}
    (hss : IsHomogeneousSteadyState γ ν W S v₀) : v₀ = 0 := by
  rw [isHomogeneousSteadyState_iff] at hss
  rcases lt_trichotomy v₀ 0 with hlt | rfl | hgt
  · have hSge : 0 ≤ S v₀ := hS0 ▸ hS hlt.le
    have hint : 0 ≤ ∫ y : ℝ, ∫ η : ℝ, W 0 0 y η * S v₀ :=
      integral_nonneg fun y ↦ integral_nonneg fun η ↦ mul_nonneg (hW 0 0 y η) hSge
    linarith [hss 0 0, mul_neg_of_pos_of_neg hγ hlt]
  · rfl
  · have hSle : S v₀ ≤ 0 := hS0 ▸ hS hgt.le
    have hint : (∫ y : ℝ, ∫ η : ℝ, W 0 0 y η * S v₀) ≤ 0 :=
      integral_nonpos fun y ↦
        integral_nonpos fun η ↦ mul_nonpos_of_nonneg_of_nonpos (hW 0 0 y η) hSle
    linarith [hss 0 0, mul_pos hγ hgt]

/-- Uniqueness of `v₀ = 0` under a contraction bound `‖W‖₁ · L_S < γ` with `|S v| ≤ L_S |v|`. -/
theorem eq_zero_of_isHomogeneousSteadyState_of_lip {γ L_S : ℝ} (hγ : 0 < γ) (ν : ℝ)
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} (hS : ∀ v : ℝ, |S v| ≤ L_S * |v|)
    {v₀ : ℝ} (hss : IsHomogeneousSteadyState γ ν W S v₀)
    (hex : ∃ x ξ : ℝ, (∀ y : ℝ, Integrable (fun η : ℝ ↦ W x ξ y η)) ∧
      Integrable (fun y : ℝ ↦ ∫ η : ℝ, |W x ξ y η|) ∧
      (∫ y : ℝ, ∫ η : ℝ, |W x ξ y η|) * L_S < γ) : v₀ = 0 := by
  obtain ⟨x, ξ, hW_in, hA_out, hcontr⟩ := hex
  rw [isHomogeneousSteadyState_iff] at hss
  have h1 : γ * |v₀| = |∫ y : ℝ, ∫ η : ℝ, W x ξ y η * S v₀| := by
    rw [← abs_of_pos hγ, ← abs_mul, hss x ξ]
  have h2 : |∫ y : ℝ, ∫ η : ℝ, W x ξ y η * S v₀| ≤ ∫ y : ℝ, |∫ η : ℝ, W x ξ y η * S v₀| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun y : ℝ ↦ ∫ η : ℝ, W x ξ y η * S v₀)
  have h3 : (∫ y : ℝ, |∫ η : ℝ, W x ξ y η * S v₀|) ≤
      ∫ y : ℝ, (∫ η : ℝ, |W x ξ y η|) * (L_S * |v₀|) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hA_out.mul_const _) (Eventually.of_forall fun y ↦ ?_)
    calc |∫ η : ℝ, W x ξ y η * S v₀|
        ≤ ∫ η : ℝ, |W x ξ y η * S v₀| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun η : ℝ ↦ W x ξ y η * S v₀)
      _ ≤ ∫ η : ℝ, |W x ξ y η| * (L_S * |v₀|) := by
          refine integral_mono ((hW_in y).mul_const (S v₀)).abs ((hW_in y).abs.mul_const _)
            fun η ↦ ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hS v₀) (abs_nonneg _)
      _ = (∫ η : ℝ, |W x ξ y η|) * (L_S * |v₀|) := integral_mul_const _ _
  have h4 : (∫ y : ℝ, (∫ η : ℝ, |W x ξ y η|) * (L_S * |v₀|)) =
      ((∫ y : ℝ, ∫ η : ℝ, |W x ξ y η|) * L_S) * |v₀| := by rw [integral_mul_const, mul_assoc]
  by_contra hv0
  have hlt := mul_lt_mul_of_pos_right hcontr (abs_pos.mpr hv0)
  linarith

/-- Unique existence of the trivial homogeneous steady state `v₀ = 0` when `S 0 = 0` and
`‖W‖₁ · L_S < γ`. -/
theorem existsUnique_isHomogeneousSteadyState_of_lip {γ L_S : ℝ} (hγ : 0 < γ) (ν : ℝ)
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} (hS0 : S 0 = 0)
    (hS : ∀ v : ℝ, |S v| ≤ L_S * |v|)
    (hex : ∃ x ξ : ℝ, (∀ y : ℝ, Integrable (fun η : ℝ ↦ W x ξ y η)) ∧
      Integrable (fun y : ℝ ↦ ∫ η : ℝ, |W x ξ y η|) ∧
      (∫ y : ℝ, ∫ η : ℝ, |W x ξ y η|) * L_S < γ) :
    ∃! v₀ : ℝ, IsHomogeneousSteadyState γ ν W S v₀ :=
  ⟨0, isHomogeneousSteadyState_zero hS0 γ ν W,
    fun _ hv₀ ↦ eq_zero_of_isHomogeneousSteadyState_of_lip hγ ν hS hv₀ hex⟩

end HomogeneousSteadyState

/-! ### 2. Spatial Fourier Transform and Dispersion Relation -/

section FourierAndDispersion

/-- Spatial Fourier transform `ŵ(p) = ∫_{ℝ} w(|y|) exp (-i p y) dy` of an even somatic kernel. -/
noncomputable def somaticFourierTransform (w : ℝ → ℝ) (p : ℝ) : ℂ :=
  ∫ y : ℝ, (w |y| : ℂ) * Complex.exp (-Complex.I * p * y)

/-- Definitional unfolding of `somaticFourierTransform`. -/
theorem somaticFourierTransform_def (w : ℝ → ℝ) (p : ℝ) :
    somaticFourierTransform w p = ∫ y : ℝ, (w |y| : ℂ) * Complex.exp (-Complex.I * p * y) := rfl

/-- Real cosine transform `∫_{ℝ} w(|y|) cos (p y) dy` of an even somatic kernel. -/
noncomputable def somaticCosineTransform (w : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ y : ℝ, w |y| * Real.cos (p * y)

/-- Definitional unfolding of `somaticCosineTransform`. -/
theorem somaticCosineTransform_def (w : ℝ → ℝ) (p : ℝ) :
    somaticCosineTransform w p = ∫ y : ℝ, w |y| * Real.cos (p * y) := rfl

/-- Symmetry `somaticCosineTransform w (-p) = somaticCosineTransform w p` in the wavenumber `p`. -/
@[simp]
theorem somaticCosineTransform_neg (w : ℝ → ℝ) (p : ℝ) :
    somaticCosineTransform w (-p) = somaticCosineTransform w p := by
  simp [somaticCosineTransform_def]

/-- Integrability of `y ↦ (w |y| : ℂ) * exp (-i p y)` whenever `y ↦ w |y|` is integrable. -/
theorem integrable_somaticFourier_integrand {w : ℝ → ℝ} (hw : Integrable (fun y : ℝ ↦ w |y|))
    (p : ℝ) : Integrable (fun y : ℝ ↦ (w |y| : ℂ) * Complex.exp (-Complex.I * p * y)) := by
  have hcexp : Continuous (fun y : ℝ ↦ Complex.exp (-Complex.I * p * y)) := by fun_prop
  refine hw.abs.mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable).mul
      hcexp.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  have hre : (-Complex.I * (p : ℂ) * (y : ℂ)).re = 0 := by simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre, Real.exp_zero, mul_one]

/-- Since `y ↦ w |y|` is even, `somaticFourierTransform w p` equals
`(somaticCosineTransform w p : ℂ)` and has zero imaginary part. -/
theorem somaticFourierTransform_eq_ofReal_cosine {w : ℝ → ℝ} (hw : Integrable (fun y : ℝ ↦ w |y|))
    (p : ℝ) : somaticFourierTransform w p = (somaticCosineTransform w p : ℂ) := by
  have hint := integrable_somaticFourier_integrand hw p
  apply Complex.ext
  · simp_rw [← RCLike.re_to_complex]
    rw [somaticFourierTransform_def, somaticCosineTransform_def, ← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hexp : Complex.exp (-Complex.I * (p : ℂ) * (y : ℂ)) =
        Complex.exp (-((p * y : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
    dsimp only
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [Real.cos_neg]; ring
  · rw [somaticFourierTransform_def, Complex.ofReal_im]
    simp_rw [← RCLike.im_to_complex]
    rw [← integral_im hint]
    set g : ℝ → ℝ := fun y ↦
      RCLike.im ((w |y| : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (y : ℂ)))
    have hg_odd : ∀ y : ℝ, g (-y) = -g y := fun y ↦ by
      dsimp only [g]
      have hexp1 : -Complex.I * (p : ℂ) * ((-y : ℝ) : ℂ) = ((p * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hexp2 : -Complex.I * (p : ℂ) * (y : ℂ) = -((p * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [abs_neg, hexp1, hexp2, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      simp only [RCLike.im_to_complex, Complex.mul_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hneg : (∫ y : ℝ, g (-y)) = ∫ y : ℝ, g y := integral_neg_eq_self g volume
    have hneg' : (∫ y : ℝ, g (-y)) = -(∫ y : ℝ, g y) := by simp_rw [hg_odd]; exact integral_neg g
    linarith

/-- Imaginary part vanishing `(somaticFourierTransform w p).im = 0` for even kernels. -/
theorem somaticFourierTransform_im_eq_zero {w : ℝ → ℝ} (hw : Integrable (fun y : ℝ ↦ w |y|))
    (p : ℝ) : (somaticFourierTransform w p).im = 0 := by
  rw [somaticFourierTransform_eq_ofReal_cosine hw p, Complex.ofReal_im]

/-- Real part identification `(somaticFourierTransform w p).re = somaticCosineTransform w p`. -/
theorem somaticFourierTransform_re_eq {w : ℝ → ℝ} (hw : Integrable (fun y : ℝ ↦ w |y|))
    (p : ℝ) : (somaticFourierTransform w p).re = somaticCosineTransform w p := by
  rw [somaticFourierTransform_eq_ofReal_cosine hw p, Complex.ofReal_re]

/-- Plane-wave spatial convolution identity
`∫ x', w(|x - x'|) exp(i p x') dx' = exp(i p x) ŵ(p)` from Eq. (4.1). -/
theorem integral_somatic_conv_exp_I (w : ℝ → ℝ) (x p : ℝ) :
    (∫ x' : ℝ, (w |x - x'| : ℂ) * Complex.exp (Complex.I * p * x')) =
      Complex.exp (Complex.I * p * x) * somaticFourierTransform w p := by
  have hsub := integral_sub_left_eq_self
    (fun x' : ℝ ↦ (w |x - x'| : ℂ) * Complex.exp (Complex.I * p * x')) volume x
  rw [← hsub, somaticFourierTransform_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have habs : |x - (x - y)| = |y| := by congr 1; ring
  have hexp : Complex.exp (Complex.I * (p : ℂ) * ((x - y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (p : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (p : ℂ) * (y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [habs, hexp]; ring

/-- Complex dispersion square-root factor `ψ(λ, ν) = √((γ + λ) / ν)`. -/
noncomputable def complexDispersionSqrt (γ ν : ℝ) (lam : ℂ) : ℂ :=
  Complex.sqrt (((γ : ℂ) + lam) / (ν : ℂ))

/-- Definitional unfolding of `complexDispersionSqrt`. -/
theorem complexDispersionSqrt_def (γ ν : ℝ) (lam : ℂ) :
    complexDispersionSqrt γ ν lam = Complex.sqrt (((γ : ℂ) + lam) / (ν : ℂ)) := rfl

/-- Complex Turing dispersion function
`\mathcal{E}(\lambda, p) = 1 - S'(0) \exp(-\psi(\lambda, \nu) |\xi_0|) /`
`(2 \psi(\lambda, \nu) \nu) \widehat{w}(p)`. -/
noncomputable def turingDispersion (γ ν ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ) (lam : ℂ) (p : ℝ) : ℂ :=
  1 - (sDeriv0 : ℂ) *
    (Complex.exp (-complexDispersionSqrt γ ν lam * ((|ξ₀| : ℝ) : ℂ)) /
      (2 * complexDispersionSqrt γ ν lam * (ν : ℂ))) * somaticFourierTransform w p

/-- Definitional unfolding of `turingDispersion`. -/
theorem turingDispersion_def (γ ν ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ) (lam : ℂ) (p : ℝ) :
    turingDispersion γ ν ξ₀ sDeriv0 w lam p =
      1 - (sDeriv0 : ℂ) *
        (Complex.exp (-complexDispersionSqrt γ ν lam * ((|ξ₀| : ℝ) : ℂ)) /
          (2 * complexDispersionSqrt γ ν lam * (ν : ℂ))) * somaticFourierTransform w p := rfl

/-- Real Turing dispersion function on `λ > -γ`. -/
noncomputable def realTuringDispersion (γ ν ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ) (lam p : ℝ) : ℝ :=
  1 - sDeriv0 *
    (Real.exp (-waveDispersionSqrt γ lam ν * |ξ₀|) /
      (2 * waveDispersionSqrt γ lam ν * ν)) * somaticCosineTransform w p

/-- Definitional unfolding of `realTuringDispersion`. -/
theorem realTuringDispersion_def (γ ν ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ) (lam p : ℝ) :
    realTuringDispersion γ ν ξ₀ sDeriv0 w lam p =
      1 - sDeriv0 *
        (Real.exp (-waveDispersionSqrt γ lam ν * |ξ₀|) /
          (2 * waveDispersionSqrt γ lam ν * ν)) * somaticCosineTransform w p := rfl

/-- Agreement `complexDispersionSqrt γ ν (lam : ℂ) = (waveDispersionSqrt γ lam ν : ℂ)` for real
`lam > -γ` and `0 < ν`. -/
theorem complexDispersionSqrt_ofReal {γ ν lam : ℝ} (hgl : 0 < γ + lam) (hν : 0 < ν) :
    complexDispersionSqrt γ ν (lam : ℂ) = (waveDispersionSqrt γ lam ν : ℂ) := by
  rw [complexDispersionSqrt_def, waveDispersionSqrt_def]
  have hcast : ((γ : ℂ) + (lam : ℂ)) / (ν : ℂ) = (((γ + lam) / ν : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  apply Complex.ext
  · rw [Complex.re_sqrt_ofReal, Complex.ofReal_re]
  · rw [Complex.sqrt_eq_real_add_ite, Complex.ofReal_im]
    have hnorm : ‖(((γ + lam) / ν : ℝ) : ℂ)‖ = ((γ + lam) / ν : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hgl.le hν.le)]
    rw [hnorm, Complex.ofReal_re, Complex.ofReal_im]; norm_num

/-- Real-valuedness `\mathcal{E}(\lambda, p) = (\mathcal{E}_{\mathbb{R}}(\lambda, p) : \mathbb{C})`
for real `\lambda > -\gamma` when `y ↦ w |y|` is integrable. -/
theorem turingDispersion_ofReal {γ ν lam : ℝ} (hgl : 0 < γ + lam) (hν : 0 < ν)
    (ξ₀ sDeriv0 : ℝ) {w : ℝ → ℝ} (hw : Integrable (fun y : ℝ ↦ w |y|)) (p : ℝ) :
    turingDispersion γ ν ξ₀ sDeriv0 w (lam : ℂ) p =
      (realTuringDispersion γ ν ξ₀ sDeriv0 w lam p : ℂ) := by
  rw [turingDispersion_def, realTuringDispersion_def, complexDispersionSqrt_ofReal hgl hν,
    somaticFourierTransform_eq_ofReal_cosine hw p]
  push_cast; rfl

/-- Imaginary part vanishing `(turingDispersion γ ν ξ₀ sDeriv0 w (lam : ℂ) p).im = 0` for
real `lam > -γ`. -/
theorem turingDispersion_ofReal_im_eq_zero {γ ν lam : ℝ} (hgl : 0 < γ + lam) (hν : 0 < ν)
    (ξ₀ sDeriv0 : ℝ) {w : ℝ → ℝ} (hw : Integrable (fun y : ℝ ↦ w |y|)) (p : ℝ) :
    (turingDispersion γ ν ξ₀ sDeriv0 w (lam : ℂ) p).im = 0 := by
  rw [turingDispersion_ofReal hgl hν ξ₀ sDeriv0 hw p, Complex.ofReal_im]

/-- Exact representation of `realTuringDispersion` via the cable Green's function Laplace
transform `∫_{0}^{∞} e^{-λ t} Θ(-ξ₀, t) dt` from Eq. (4.1). -/
theorem realTuringDispersion_eq_cableGreen_laplace {γ ν lam : ℝ} (hν : 0 < ν) (hgl : 0 < γ + lam)
    (ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ) (p : ℝ) :
    realTuringDispersion γ ν ξ₀ sDeriv0 w lam p =
      1 - sDeriv0 * (∫ t in Set.Ioi 0, Real.exp (-lam * t) * cableGreen γ ν (-ξ₀) t) *
        somaticCosineTransform w p := by
  rw [realTuringDispersion_def, integral_exp_neg_mul_cableGreen hν hgl (-ξ₀), abs_neg,
    waveDispersionSqrt_def]

end FourierAndDispersion

/-! ### 3. Static Turing Stability Threshold and Bifurcation Uniqueness -/

section StaticTuringThreshold

/-- Static Turing stability threshold `w_* = 2 ψ(0, ν) ν exp(ψ(0, ν) |ξ₀|) / S'(0)`. -/
noncomputable def turingCriticalThreshold (γ ν ξ₀ sDeriv0 : ℝ) : ℝ :=
  2 * waveDispersionSqrt γ 0 ν * ν * Real.exp (waveDispersionSqrt γ 0 ν * |ξ₀|) / sDeriv0

/-- Definitional unfolding of `turingCriticalThreshold`. -/
theorem turingCriticalThreshold_def (γ ν ξ₀ sDeriv0 : ℝ) :
    turingCriticalThreshold γ ν ξ₀ sDeriv0 =
      2 * waveDispersionSqrt γ 0 ν * ν * Real.exp (waveDispersionSqrt γ 0 ν * |ξ₀|) / sDeriv0 := rfl

/-- Positivity `0 < turingCriticalThreshold γ ν ξ₀ sDeriv0` when `0 < γ`, `0 < ν`, `0 < sDeriv0`. -/
theorem turingCriticalThreshold_pos {γ ν sDeriv0 : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hs : 0 < sDeriv0)
    (ξ₀ : ℝ) : 0 < turingCriticalThreshold γ ν ξ₀ sDeriv0 := by
  have hψ : 0 < waveDispersionSqrt γ 0 ν := waveDispersionSqrt_pos (by linarith) hν
  rw [turingCriticalThreshold_def]; positivity

/-- Ratio identity `\mathcal{E}(0, p) = 1 - \widehat{w}(p) / w_*`. -/
theorem realTuringDispersion_zero_eq_one_sub_div {γ ν sDeriv0 : ℝ} (hγ : 0 < γ) (hν : 0 < ν)
    (hs : 0 < sDeriv0) (ξ₀ : ℝ) (w : ℝ → ℝ) (p : ℝ) :
    realTuringDispersion γ ν ξ₀ sDeriv0 w 0 p =
      1 - somaticCosineTransform w p / turingCriticalThreshold γ ν ξ₀ sDeriv0 := by
  have hψ : 0 < waveDispersionSqrt γ 0 ν := waveDispersionSqrt_pos (by linarith) hν
  rw [realTuringDispersion_def, turingCriticalThreshold_def, neg_mul, Real.exp_neg]
  congr 1; field_simp [hψ.ne', hν.ne', hs.ne', (Real.exp_pos _).ne']

/-- Static stability criterion at `λ = 0`: `\mathcal{E}(0, p) > 0 ↔ \widehat{w}(p) < w_*`. -/
theorem realTuringDispersion_zero_pos_iff {γ ν sDeriv0 : ℝ} (hγ : 0 < γ) (hν : 0 < ν)
    (hs : 0 < sDeriv0) (ξ₀ : ℝ) (w : ℝ → ℝ) (p : ℝ) :
    0 < realTuringDispersion γ ν ξ₀ sDeriv0 w 0 p ↔
      somaticCosineTransform w p < turingCriticalThreshold γ ν ξ₀ sDeriv0 := by
  rw [realTuringDispersion_zero_eq_one_sub_div hγ hν hs ξ₀ w p, sub_pos,
    div_lt_one (turingCriticalThreshold_pos hγ hν hs ξ₀)]

/-- Static bifurcation boundary at `λ = 0`: `\mathcal{E}(0, p) = 0 ↔ \widehat{w}(p) = w_*`. -/
theorem realTuringDispersion_zero_eq_zero_iff {γ ν sDeriv0 : ℝ} (hγ : 0 < γ) (hν : 0 < ν)
    (hs : 0 < sDeriv0) (ξ₀ : ℝ) (w : ℝ → ℝ) (p : ℝ) :
    realTuringDispersion γ ν ξ₀ sDeriv0 w 0 p = 0 ↔
      somaticCosineTransform w p = turingCriticalThreshold γ ν ξ₀ sDeriv0 := by
  rw [realTuringDispersion_zero_eq_one_sub_div hγ hν hs ξ₀ w p, sub_eq_zero, eq_comm,
    div_eq_one_iff_eq (turingCriticalThreshold_pos hγ hν hs ξ₀).ne']

/-- Static instability sign at `λ = 0`: `\mathcal{E}(0, p) < 0 ↔ w_* < \widehat{w}(p)`. -/
theorem realTuringDispersion_zero_neg_iff {γ ν sDeriv0 : ℝ} (hγ : 0 < γ) (hν : 0 < ν)
    (hs : 0 < sDeriv0) (ξ₀ : ℝ) (w : ℝ → ℝ) (p : ℝ) :
    realTuringDispersion γ ν ξ₀ sDeriv0 w 0 p < 0 ↔
      turingCriticalThreshold γ ν ξ₀ sDeriv0 < somaticCosineTransform w p := by
  rw [realTuringDispersion_zero_eq_one_sub_div hγ hν hs ξ₀ w p, sub_lt_zero,
    one_lt_div (turingCriticalThreshold_pos hγ hν hs ξ₀)]

/-- Strict monotonicity of `λ ↦ \mathcal{E}(λ, p)` on `[0, ∞)` when `0 < \widehat{w}(p)`. -/
theorem strictMonoOn_realTuringDispersion {γ ν sDeriv0 : ℝ} (hγ : 0 < γ) (hν : 0 < ν)
    (hs : 0 < sDeriv0) (ξ₀ : ℝ) {w : ℝ → ℝ} {p : ℝ} (hw : 0 < somaticCosineTransform w p) :
    StrictMonoOn (fun lam : ℝ ↦ realTuringDispersion γ ν ξ₀ sDeriv0 w lam p) (Set.Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  rw [mem_Ici] at hlam₁ hlam₂; dsimp only
  set ψ₁ := waveDispersionSqrt γ lam₁ ν
  set ψ₂ := waveDispersionSqrt γ lam₂ ν
  have hψ₁ : 0 < ψ₁ := waveDispersionSqrt_pos (by linarith) hν
  have hψ₂ : 0 < ψ₂ := waveDispersionSqrt_pos (by linarith) hν
  have hψ_lt := strictMonoOn_waveDispersionSqrt hγ hν (mem_Ici.mpr hlam₁) (mem_Ici.mpr hlam₂) hlt
  have hexp_le : Real.exp (-ψ₂ * |ξ₀|) ≤ Real.exp (-ψ₁ * |ξ₀|) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hψ_lt.le) (abs_nonneg ξ₀)
  have hinv_lt : (2 * ψ₂ * ν)⁻¹ < (2 * ψ₁ * ν)⁻¹ :=
    inv_strictAnti₀ (mul_pos (mul_pos two_pos hψ₁) hν)
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hψ_lt two_pos) hν)
  have hprod_lt : Real.exp (-ψ₂ * |ξ₀|) / (2 * ψ₂ * ν) <
      Real.exp (-ψ₁ * |ξ₀|) / (2 * ψ₁ * ν) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hexp_le
      (inv_nonneg.mpr (mul_pos (mul_pos two_pos hψ₂) hν).le)).trans_lt
      (mul_lt_mul_of_pos_left hinv_lt (Real.exp_pos _))
  rw [realTuringDispersion_def, realTuringDispersion_def]
  have hscaled := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hprod_lt hs) hw
  linarith

/-- Continuity of `λ ↦ \mathcal{E}(λ, p)` on `[0, ∞)` when `0 < γ` and `0 < ν`. -/
theorem continuousOn_realTuringDispersion {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν)
    (ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ) (p : ℝ) :
    ContinuousOn (fun lam : ℝ ↦ realTuringDispersion γ ν ξ₀ sDeriv0 w lam p) (Set.Ici 0) := by
  have hψ : Continuous (fun lam : ℝ ↦ waveDispersionSqrt γ lam ν) := by
    simp_rw [waveDispersionSqrt_def]; fun_prop
  have hnum : Continuous (fun lam : ℝ ↦ Real.exp (-waveDispersionSqrt γ lam ν * |ξ₀|)) := by
    fun_prop
  have hden : Continuous (fun lam : ℝ ↦ 2 * waveDispersionSqrt γ lam ν * ν) := by fun_prop
  have hquot : ContinuousOn (fun lam : ℝ ↦
      Real.exp (-waveDispersionSqrt γ lam ν * |ξ₀|) / (2 * waveDispersionSqrt γ lam ν * ν))
      (Set.Ici 0) :=
    hnum.continuousOn.div hden.continuousOn fun lam hlam ↦ mul_ne_zero
      (mul_ne_zero two_ne_zero (waveDispersionSqrt_pos (by linarith [mem_Ici.mp hlam]) hν).ne')
      hν.ne'
  exact continuousOn_const.sub ((continuousOn_const.mul hquot).mul continuousOn_const)

/-- High-growth limit `\mathcal{E}(\lambda, p) \to 1` as `\lambda \to +\infty`. -/
theorem tendsto_realTuringDispersion_atTop {ν : ℝ} (hν : 0 < ν) (γ ξ₀ sDeriv0 : ℝ)
    (w : ℝ → ℝ) (p : ℝ) :
    Tendsto (fun lam : ℝ ↦ realTuringDispersion γ ν ξ₀ sDeriv0 w lam p) atTop (𝓝 1) := by
  have harg : Tendsto (fun lam : ℝ ↦ (γ + lam) / ν) atTop atTop :=
    ((tendsto_const_nhds (x := γ / ν)).add_atTop
      (tendsto_id.atTop_div_const hν)).congr fun lam ↦ by dsimp; ring
  have hden : Tendsto (fun lam : ℝ ↦ 2 * waveDispersionSqrt γ lam ν * ν) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp harg).const_mul_atTop (by positivity : 0 < 2 * ν)).congr
      fun lam ↦ by dsimp [Function.comp_def]; rw [← waveDispersionSqrt_def]; ring
  have hquot : Tendsto (fun lam : ℝ ↦
      Real.exp (-waveDispersionSqrt γ lam ν * |ξ₀|) / (2 * waveDispersionSqrt γ lam ν * ν))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden) ?_ ?_
    · filter_upwards [Ioi_mem_atTop (max 0 (-γ))] with lam hlam
      have hψ : 0 < waveDispersionSqrt γ lam ν := waveDispersionSqrt_pos
        (by linarith [(le_max_right (0 : ℝ) (-γ)).trans_lt (mem_Ioi.mp hlam)]) hν
      exact div_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg two_pos.le hψ.le) hν.le)
    · filter_upwards [Ioi_mem_atTop (max 0 (-γ))] with lam hlam
      have hψ : 0 < waveDispersionSqrt γ lam ν := waveDispersionSqrt_pos
        (by linarith [(le_max_right (0 : ℝ) (-γ)).trans_lt (mem_Ioi.mp hlam)]) hν
      have hexp : Real.exp (-waveDispersionSqrt γ lam ν * |ξ₀|) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hψ.le) (abs_nonneg _))
      exact div_le_div_of_nonneg_right hexp (mul_nonneg (mul_nonneg two_pos.le hψ.le) hν.le)
  have hsub : Tendsto (fun lam : ℝ ↦ 1 - sDeriv0 *
      (Real.exp (-waveDispersionSqrt γ lam ν * |ξ₀|) / (2 * waveDispersionSqrt γ lam ν * ν)) *
      somaticCosineTransform w p) atTop (𝓝 (1 - sDeriv0 * 0 * somaticCosineTransform w p)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul hquot).mul tendsto_const_nhds)
  simpa [realTuringDispersion_def] using hsub

/-- Linear stability across all nonnegative real rates `lam ≥ 0` when `\widehat{w}(p) < w_*`. -/
theorem realTuringDispersion_pos_of_lt_threshold {γ ν sDeriv0 : ℝ} (hγ : 0 < γ) (hν : 0 < ν)
    (hs : 0 < sDeriv0) (ξ₀ : ℝ) {w : ℝ → ℝ} {p : ℝ}
    (hlt : somaticCosineTransform w p < turingCriticalThreshold γ ν ξ₀ sDeriv0)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < realTuringDispersion γ ν ξ₀ sDeriv0 w lam p := by
  rcases le_or_gt (somaticCosineTransform w p) 0 with hnonpos | hpos
  · have hψ : 0 < waveDispersionSqrt γ lam ν := waveDispersionSqrt_pos (by linarith) hν
    have hker : 0 < sDeriv0 * (Real.exp (-waveDispersionSqrt γ lam ν * |ξ₀|) /
        (2 * waveDispersionSqrt γ lam ν * ν)) := by positivity
    rw [realTuringDispersion_def]; linarith [mul_nonpos_of_nonneg_of_nonpos hker.le hnonpos]
  · have h0 : 0 < realTuringDispersion γ ν ξ₀ sDeriv0 w 0 p :=
      (realTuringDispersion_zero_pos_iff hγ hν hs ξ₀ w p).mpr hlt
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · exact h0
    · exact h0.trans (strictMonoOn_realTuringDispersion hγ hν hs ξ₀ hpos
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hlam) hlam_pos)

/-- Absence of any nonnegative real unstable eigenvalue `(lam, p)` when `\widehat{w}(p) < w_*` for
all wavenumbers `p : ℝ`. -/
theorem no_nonneg_real_root_of_forall_lt_threshold {γ ν sDeriv0 : ℝ} (hγ : 0 < γ) (hν : 0 < ν)
    (hs : 0 < sDeriv0) (ξ₀ : ℝ) {w : ℝ → ℝ}
    (hlt : ∀ p : ℝ, somaticCosineTransform w p < turingCriticalThreshold γ ν ξ₀ sDeriv0)
    {lam : ℝ} (hlam : 0 ≤ lam) (p : ℝ) :
    realTuringDispersion γ ν ξ₀ sDeriv0 w lam p ≠ 0 :=
  (realTuringDispersion_pos_of_lt_threshold hγ hν hs ξ₀ (hlt p) hlam).ne'

/-- Unique existence of an unstable positive real eigenvalue `lam > 0` solving
`\mathcal{E}(\lambda, p) = 0` above the static Turing threshold `w_* < \widehat{w}(p)`. -/
theorem existsUnique_pos_real_root_of_gt_threshold {γ ν sDeriv0 : ℝ} (hγ : 0 < γ) (hν : 0 < ν)
    (hs : 0 < sDeriv0) (ξ₀ : ℝ) {w : ℝ → ℝ} {p : ℝ}
    (hgt : turingCriticalThreshold γ ν ξ₀ sDeriv0 < somaticCosineTransform w p) :
    ∃! lam : ℝ, 0 < lam ∧ realTuringDispersion γ ν ξ₀ sDeriv0 w lam p = 0 := by
  have hw_pos : 0 < somaticCosineTransform w p :=
    (turingCriticalThreshold_pos hγ hν hs ξ₀).trans hgt
  have h0_neg : realTuringDispersion γ ν ξ₀ sDeriv0 w 0 p < 0 :=
    (realTuringDispersion_zero_neg_iff hγ hν hs ξ₀ w p).mpr hgt
  obtain ⟨L, hL_gt, hL_pos⟩ := (((tendsto_order.1
    (tendsto_realTuringDispersion_atTop hν γ ξ₀ sDeriv0 w p)).1 0 zero_lt_one).and
    (Ioi_mem_atTop 0)).exists
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc hL_pos.le
    ((continuousOn_realTuringDispersion hγ hν ξ₀ sDeriv0 w p).mono
      (Icc_subset_Ici_self : Set.Icc 0 L ⊆ Set.Ici 0)) ⟨h0_neg.le, hL_gt.le⟩
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_mem.1 fun h ↦ by rw [← h] at hlam_eq; linarith
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun lam' ⟨hlam'_pos, hlam'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_realTuringDispersion hγ hν hs ξ₀ hw_pos).injOn
    (mem_Ici.mpr hlam'_pos.le) (mem_Ici.mpr hlam_pos.le) (hlam'_eq.trans hlam_eq.symm)

end StaticTuringThreshold

/-! ### 4. Mexican-Hat Kernel, Centered Sigmoid, and Critical Steepness -/

section MexicanHatAndCriticalSteepness

/-- Mexican-hat somatic connectivity kernel `w(x) = a₁ exp(-b₁ |x|) - a₂ exp(-b₂ |x|)`
from Eq. (4.4). -/
noncomputable def mexicanHatKernel (a₁ b₁ a₂ b₂ x : ℝ) : ℝ :=
  a₁ * Real.exp (-b₁ * |x|) - a₂ * Real.exp (-b₂ * |x|)

/-- Definitional unfolding of `mexicanHatKernel`. -/
theorem mexicanHatKernel_def (a₁ b₁ a₂ b₂ x : ℝ) :
    mexicanHatKernel a₁ b₁ a₂ b₂ x = a₁ * Real.exp (-b₁ * |x|) - a₂ * Real.exp (-b₂ * |x|) := rfl

/-- Pointwise evaluation of `mexicanHatKernel`. -/
@[simp, grind =]
theorem mexicanHatKernel_apply (a₁ b₁ a₂ b₂ x : ℝ) :
    mexicanHatKernel a₁ b₁ a₂ b₂ x = a₁ * Real.exp (-b₁ * |x|) - a₂ * Real.exp (-b₂ * |x|) := rfl

/-- Centered sigmoidal firing rate `S(V) = 1 / (1 + exp(-β V)) - 1 / 2` from Eq. (4.4). -/
noncomputable def centeredSigmoidal (β V : ℝ) : ℝ :=
  1 / (1 + Real.exp (-β * V)) - 1 / 2

/-- Definitional unfolding of `centeredSigmoidal`. -/
theorem centeredSigmoidal_def (β V : ℝ) :
    centeredSigmoidal β V = 1 / (1 + Real.exp (-β * V)) - 1 / 2 := rfl

/-- Pointwise evaluation of `centeredSigmoidal`. -/
@[simp, grind =]
theorem centeredSigmoidal_apply (β V : ℝ) :
    centeredSigmoidal β V = 1 / (1 + Real.exp (-β * V)) - 1 / 2 := rfl

/-- Equilibrium vanishing `centeredSigmoidal β 0 = 0`. -/
theorem centeredSigmoidal_zero (β : ℝ) : centeredSigmoidal β 0 = 0 := by simp; norm_num

/-- Derivative `HasDerivAt (centeredSigmoidal β) (β / 4) 0`. -/
theorem hasDerivAt_centeredSigmoidal_zero (β : ℝ) : HasDerivAt (centeredSigmoidal β) (β / 4) 0 := by
  have heq : centeredSigmoidal β = fun V : ℝ ↦ sigmoidalFiring β 0 V - 1 / 2 := by ext V; simp
  have hs0 : sigmoidalFiring β 0 0 = 1 / 2 := by simp; norm_num
  rw [heq]
  refine ((hasDerivAt_sigmoidalFiring β 0 0).sub_const (1 / 2)).congr_deriv ?_
  rw [hs0]; ring

/-- Slope at the trivial steady state `deriv (centeredSigmoidal β) 0 = β / 4`. -/
@[simp]
theorem deriv_centeredSigmoidal_zero (β : ℝ) : deriv (centeredSigmoidal β) 0 = β / 4 :=
  (hasDerivAt_centeredSigmoidal_zero β).deriv

/-- Integrability of `y ↦ generalExpKernel A b y * Real.cos (p * y)` on `ℝ` for `0 < b`. -/
theorem integrable_generalExpKernel_mul_cos {b : ℝ} (hb : 0 < b) (A p : ℝ) :
    Integrable (fun y : ℝ ↦ generalExpKernel A b y * Real.cos (p * y)) := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ generalExpKernel A b y * Real.cos (p * y))
      volume := by simp_rw [generalExpKernel_def]; fun_prop
  refine ((TauCeti.integrable_exp_neg_mul_abs hb).const_mul |A|).mono' hmeas ?_
  refine Eventually.of_forall fun y ↦ ?_
  rw [Real.norm_eq_abs, generalExpKernel_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |A| * Real.exp (-b * |y|) * |Real.cos (p * y)|
      ≤ |A| * Real.exp (-b * |y|) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ = |A| * Real.exp (-(b * |y|)) := by ring_nf

/-- Exact Fourier cosine integral `∫_{ℝ} A exp(-b |y|) cos(p y) dy = 2 A b / (b² + p²)`
for `0 < b`. -/
theorem integral_generalExpKernel_mul_cos {b : ℝ} (hb : 0 < b) (A p : ℝ) :
    (∫ y : ℝ, generalExpKernel A b y * Real.cos (p * y)) = 2 * A * b / (b ^ 2 + p ^ 2) := by
  have heven : (fun y : ℝ ↦ generalExpKernel A b y * Real.cos (p * y)) =
      fun y : ℝ ↦ (fun t : ℝ ↦ A * Real.exp (-b * t) * Real.cos (p * t)) |y| := by
    ext y
    rcases le_total 0 y with hy | hy
    · rw [generalExpKernel_def, abs_of_nonneg hy]
    · dsimp only; rw [generalExpKernel_def, abs_of_nonpos hy]; congr 1; rw [mul_neg, Real.cos_neg]
  rw [heven, integral_comp_abs (f := fun t : ℝ ↦ A * Real.exp (-b * t) * Real.cos (p * t))]
  set z : ℂ := -(b : ℂ) + (p : ℂ) * Complex.I
  have hz_re : z.re < 0 := by simp [z, hb]
  have hint_c : IntegrableOn (fun t : ℝ ↦ (A : ℂ) * Complex.exp (z * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hz_re 0).const_mul (A : ℂ)
  have hre_eq : (fun t : ℝ ↦ A * Real.exp (-b * t) * Real.cos (p * t)) =
      fun t : ℝ ↦ ((A : ℂ) * Complex.exp (z * t)).re := by
    ext t
    have hsplit : z * (t : ℂ) = ((-b * t : ℝ) : ℂ) + ((p * t : ℝ) : ℂ) * Complex.I := by
      simp only [z]; push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    ring
  rw [hre_eq]
  simp_rw [← RCLike.re_to_complex]
  rw [integral_re hint_c, integral_const_mul, integral_exp_mul_complex_Ioi hz_re 0]
  have hcomplex : RCLike.re ((A : ℂ) * (-Complex.exp (z * (0 : ℝ)) / z)) =
      A * b / (b ^ 2 + p ^ 2) := by
    simp only [RCLike.re_to_complex, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [div_eq_mul_inv]
    have hmul_re : ((A : ℂ) * (-1 * z⁻¹)).re = A * (-1 * z⁻¹.re) := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hmul_re, Complex.inv_re]
    have hz_re_eq : z.re = -b := by simp [z]
    have hnorm : Complex.normSq z = b ^ 2 + p ^ 2 := by simp [z, Complex.normSq_apply]; ring
    rw [hz_re_eq, hnorm]; ring
  rw [hcomplex]; ring

/-- Cosine transform `somaticCosineTransform (generalExpKernel A b) p = 2 A b / (b² + p²)`. -/
theorem somaticCosineTransform_generalExpKernel {b : ℝ} (hb : 0 < b) (A p : ℝ) :
    somaticCosineTransform (generalExpKernel A b) p = 2 * A * b / (b ^ 2 + p ^ 2) := by
  have heq : (fun y : ℝ ↦ generalExpKernel A b |y| * Real.cos (p * y)) =
      fun y : ℝ ↦ generalExpKernel A b y * Real.cos (p * y) := by ext y; simp
  rw [somaticCosineTransform_def, heq, integral_generalExpKernel_mul_cos hb A p]

/-- Integrability of `y ↦ mexicanHatKernel a₁ b₁ a₂ b₂ |y|` on `ℝ` for `0 < b₁`, `0 < b₂`. -/
theorem integrable_mexicanHatKernel {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (a₁ a₂ : ℝ) :
    Integrable (fun y : ℝ ↦ mexicanHatKernel a₁ b₁ a₂ b₂ |y|) := by
  have hfun : (fun y : ℝ ↦ mexicanHatKernel a₁ b₁ a₂ b₂ |y|) =
      fun y : ℝ ↦ a₁ * Real.exp (-(b₁ * |y|)) - a₂ * Real.exp (-(b₂ * |y|)) := by
    ext y; simp [neg_mul]
  rw [hfun]
  exact ((TauCeti.integrable_exp_neg_mul_abs hb₁).const_mul a₁).sub
    ((TauCeti.integrable_exp_neg_mul_abs hb₂).const_mul a₂)

/-- Exact cosine transform of `mexicanHatKernel a₁ b₁ a₂ b₂` for `0 < b₁` and `0 < b₂`. -/
theorem somaticCosineTransform_mexicanHatKernel {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (a₁ a₂ p : ℝ) :
    somaticCosineTransform (mexicanHatKernel a₁ b₁ a₂ b₂) p =
      2 * a₁ * b₁ / (b₁ ^ 2 + p ^ 2) - 2 * a₂ * b₂ / (b₂ ^ 2 + p ^ 2) := by
  have hfun : (fun y : ℝ ↦ mexicanHatKernel a₁ b₁ a₂ b₂ |y| * Real.cos (p * y)) =
      fun y : ℝ ↦ generalExpKernel a₁ b₁ y * Real.cos (p * y) -
        generalExpKernel a₂ b₂ y * Real.cos (p * y) := by ext y; simp; ring
  rw [somaticCosineTransform_def, hfun,
    integral_sub (integrable_generalExpKernel_mul_cos hb₁ a₁ p)
      (integrable_generalExpKernel_mul_cos hb₂ a₂ p),
    integral_generalExpKernel_mul_cos hb₁ a₁ p, integral_generalExpKernel_mul_cos hb₂ a₂ p]

/-- Exact cosine transform `2 / (1 + p²) - 1 / (1 + 4 p²)` for the paper's Mexican-hat kernel
`(a₁, b₁, a₂, b₂) = (1, 1, 1/4, 1/2)`. -/
theorem mexicanHat_paper_cosineTransform (p : ℝ) :
    somaticCosineTransform (mexicanHatKernel 1 1 (1 / 4) (1 / 2)) p =
      2 / (1 + p ^ 2) - 1 / (1 + 4 * p ^ 2) := by
  rw [somaticCosineTransform_mexicanHatKernel one_pos (by norm_num) 1 (1 / 4) p]
  have h1 : (1 : ℝ) ^ 2 + p ^ 2 ≠ 0 := by positivity
  have h2 : (1 / 2 : ℝ) ^ 2 + p ^ 2 ≠ 0 := by positivity
  have h3 : 1 + 4 * p ^ 2 ≠ 0 := by positivity
  field_simp [h1, h2, h3]; ring

/-- Value `ŵ(0) = 1` at zero wavenumber for the paper's Mexican-hat kernel. -/
theorem mexicanHat_paper_cosineTransform_zero :
    somaticCosineTransform (mexicanHatKernel 1 1 (1 / 4) (1 / 2)) 0 = 1 := by
  rw [mexicanHat_paper_cosineTransform]; norm_num

/-- Interior peak witness `ŵ(1/2) = 11/10 > 1` away from `p = 0` for the paper's Mexican-hat
kernel. -/
theorem mexicanHat_paper_cosineTransform_half :
    somaticCosineTransform (mexicanHatKernel 1 1 (1 / 4) (1 / 2)) (1 / 2) = 11 / 10 := by
  rw [mexicanHat_paper_cosineTransform]; norm_num

/-- Uniform upper bound `ŵ(p) ≤ 9 / 8` across all wavenumbers `p : ℝ` for the paper's Mexican-hat
kernel. -/
theorem mexicanHat_paper_cosineTransform_le (p : ℝ) :
    somaticCosineTransform (mexicanHatKernel 1 1 (1 / 4) (1 / 2)) p ≤ 9 / 8 := by
  rw [mexicanHat_paper_cosineTransform]
  have h1 : 0 < 1 + p ^ 2 := by positivity
  have h2 : 0 < 1 + 4 * p ^ 2 := by positivity
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (mul_pos h1 h2) (by norm_num)]
  have hsq : 0 ≤ 36 * (p ^ 2) ^ 2 - 12 * p ^ 2 + 1 := by
    linarith [sq_nonneg (6 * p ^ 2 - 1),
      show (6 * p ^ 2 - 1) ^ 2 = 36 * (p ^ 2) ^ 2 - 12 * p ^ 2 + 1 by ring]
  have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
  have hexp : (1 + p ^ 2) * (1 + 4 * p ^ 2) = 1 + 5 * p ^ 2 + 4 * (p ^ 2) ^ 2 := by ring
  rw [hexp]; linarith

/-- Enclosure `285 / 10 < 8 √6 exp(1 / √6) < 30` (in particular `∈ (28, 30)`) for the paper's
critical steepness scale `(γ, ν, ξ₀) = (1, 6, 1)`. -/
theorem paper_critical_constant_bounds :
    285 / 10 < 8 * Real.sqrt 6 * Real.exp (1 / Real.sqrt 6) ∧
      8 * Real.sqrt 6 * Real.exp (1 / Real.sqrt 6) < 30 := by
  have hsqrt_gt : (2449 : ℝ) / 1000 < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : Real.sqrt 6 < 49 / 20 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_pos : 0 < Real.sqrt 6 := by linarith
  have hinv_gt : (20 : ℝ) / 49 < 1 / Real.sqrt 6 := by
    rw [div_lt_div_iff₀ (by norm_num) hsqrt_pos]; linarith
  have hinv_lt : 1 / Real.sqrt 6 < 41 / 100 := by
    rw [div_lt_div_iff₀ hsqrt_pos (by norm_num)]; linarith
  have hexp_gt : (54 / 49 : ℝ) ^ 4 < Real.exp (1 / Real.sqrt 6) := by
    have h1 : (54 : ℝ) / 49 < Real.exp ((1 / Real.sqrt 6) / 4) := by
      linarith [Real.add_one_le_exp ((1 / Real.sqrt 6) / 4)]
    have hpow := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 4 ≠ 0)
    rwa [← Real.exp_nat_mul, show (4 : ℕ) * ((1 / Real.sqrt 6) / 4) = 1 / Real.sqrt 6 by ring]
      at hpow
  have hexp_lt : Real.exp (1 / Real.sqrt 6) < (800 / 759 : ℝ) ^ 8 := by
    have hsub_pos : (0 : ℝ) < 1 - (1 / Real.sqrt 6) / 8 := by linarith
    have h1 : 1 - (1 / Real.sqrt 6) / 8 ≤ Real.exp (-((1 / Real.sqrt 6) / 8)) := by
      linarith [Real.add_one_le_exp (-((1 / Real.sqrt 6) / 8))]
    have h2 : Real.exp ((1 / Real.sqrt 6) / 8) ≤ (1 - (1 / Real.sqrt 6) / 8)⁻¹ := by
      rw [Real.exp_neg] at h1; simpa using inv_anti₀ hsub_pos h1
    have h3 : (1 - (1 / Real.sqrt 6) / 8)⁻¹ < 800 / 759 := by
      rw [inv_lt_comm₀ hsub_pos (by norm_num)]; linarith
    have hpow := pow_lt_pow_left₀ (h2.trans_lt h3) (Real.exp_pos _).le (by norm_num : 8 ≠ 0)
    rwa [← Real.exp_nat_mul, show (8 : ℕ) * ((1 / Real.sqrt 6) / 8) = 1 / Real.sqrt 6 by ring]
      at hpow
  exact ⟨(by norm_num : (285 : ℝ) / 10 < 8 * (2449 / 1000) * (54 / 49) ^ 4).trans
      (mul_lt_mul'' (mul_lt_mul_of_pos_left hsqrt_gt (by norm_num)) hexp_gt
        (by positivity) (by positivity)),
    (mul_lt_mul'' (mul_lt_mul_of_pos_left hsqrt_lt (by norm_num)) hexp_lt
      (by positivity) (by positivity)).trans (by norm_num)⟩

/-- Exact formula for `turingCriticalThreshold 1 6 1 (β / 4)` in terms of `8 √6 exp(1 / √6)`. -/
theorem turingCriticalThreshold_paper_eq {β : ℝ} (hβ : β ≠ 0) :
    turingCriticalThreshold 1 6 1 (β / 4) =
      (8 * Real.sqrt 6 * Real.exp (1 / Real.sqrt 6)) / β := by
  have hψ : waveDispersionSqrt 1 0 6 = 1 / Real.sqrt 6 := by
    rw [waveDispersionSqrt_def, add_zero, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [turingCriticalThreshold_def, hψ, abs_one, mul_one]
  have hsqrt_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hβ, hsqrt_ne]
  rw [Real.sq_sqrt (by norm_num)]; ring

/-- At `β = 28`, the homogeneous mode `p = 0` lies strictly below the static Turing threshold. -/
theorem paper_beta28_stable_at_zero :
    somaticCosineTransform (mexicanHatKernel 1 1 (1 / 4) (1 / 2)) 0 <
      turingCriticalThreshold 1 6 1 (28 / 4) := by
  rw [mexicanHat_paper_cosineTransform_zero, turingCriticalThreshold_paper_eq (by norm_num),
    lt_div_iff₀ (by norm_num)]
  linarith [paper_critical_constant_bounds.1]

/-- At `β = 28` and the Figure 4.1 caption parameters, the non-zero mode `p = 1 / 2` already
exceeds the static Turing threshold (`ŵ(1/2) = 11/10 > w_*(28)`). -/
theorem paper_beta28_unstable_at_half :
    turingCriticalThreshold 1 6 1 (28 / 4) <
      somaticCosineTransform (mexicanHatKernel 1 1 (1 / 4) (1 / 2)) (1 / 2) := by
  rw [mexicanHat_paper_cosineTransform_half, turingCriticalThreshold_paper_eq (by norm_num),
    div_lt_iff₀ (by norm_num)]
  linarith [paper_critical_constant_bounds.2]

/-- At `β = 28` and `p = 1 / 2`, the continuum dispersion relation of Eqs. (4.2)–(4.4) already
admits a unique strictly positive real unstable growth rate `lam > 0`. -/
theorem paper_beta28_existsUnique_pos_real_root_at_half :
    ∃! lam : ℝ, 0 < lam ∧
      realTuringDispersion 1 6 1 (28 / 4) (mexicanHatKernel 1 1 (1 / 4) (1 / 2)) lam (1 / 2) = 0 :=
  existsUnique_pos_real_root_of_gt_threshold (by norm_num) (by norm_num) (by norm_num) 1
    paper_beta28_unstable_at_half

/-- At `β = 30`, the spatial mode `p = 1 / 2` exceeds the static Turing threshold. -/
theorem paper_beta30_unstable_at_half :
    turingCriticalThreshold 1 6 1 (30 / 4) <
      somaticCosineTransform (mexicanHatKernel 1 1 (1 / 4) (1 / 2)) (1 / 2) := by
  rw [mexicanHat_paper_cosineTransform_half, turingCriticalThreshold_paper_eq (by norm_num),
    div_lt_iff₀ (by norm_num)]
  linarith [paper_critical_constant_bounds.2]

/-- Existence of a critical steepness `β_* ∈ (28, 30)` at the static bifurcation boundary for
`p = 0` (`ŵ(0) = w_*(β_*)`). -/
theorem paper_exists_critical_steepness_Ioo_28_30 :
    ∃ β_star ∈ Set.Ioo (28 : ℝ) 30,
      somaticCosineTransform (mexicanHatKernel 1 1 (1 / 4) (1 / 2)) 0 =
        turingCriticalThreshold 1 6 1 (β_star / 4) := by
  have hC := paper_critical_constant_bounds
  set C := 8 * Real.sqrt 6 * Real.exp (1 / Real.sqrt 6)
  refine ⟨C, ⟨by linarith, hC.2⟩, ?_⟩
  have hC_ne : C ≠ 0 := by linarith
  rw [mexicanHat_paper_cosineTransform_zero, turingCriticalThreshold_paper_eq hC_ne, div_self hC_ne]

/-- Across all wavenumbers `p : ℝ`, `β = 25` is globally statically stable (`ŵ(p) < w_*(25)` for
all `p : ℝ`). -/
theorem paper_global_stability_beta25 (p : ℝ) :
    somaticCosineTransform (mexicanHatKernel 1 1 (1 / 4) (1 / 2)) p <
      turingCriticalThreshold 1 6 1 (25 / 4) := by
  rw [turingCriticalThreshold_paper_eq (by norm_num)]
  refine (mexicanHat_paper_cosineTransform_le p).trans_lt ?_
  rw [lt_div_iff₀ (by norm_num)]; linarith [paper_critical_constant_bounds.1]

/-- Existence of a critical steepness `β_* ∈ (25, 30)` separating global static stability (`β = 25`)
from static Turing instability at `p = 1 / 2` (`β = 30`). -/
theorem paper_exists_global_critical_steepness_Ioo_25_30 :
    ∃ β_star ∈ Set.Ioo (25 : ℝ) 30,
      somaticCosineTransform (mexicanHatKernel 1 1 (1 / 4) (1 / 2)) (1 / 2) =
        turingCriticalThreshold 1 6 1 (β_star / 4) := by
  have hC := paper_critical_constant_bounds
  set C := 8 * Real.sqrt 6 * Real.exp (1 / Real.sqrt 6)
  refine ⟨10 * C / 11, ⟨by linarith, by linarith⟩, ?_⟩
  have hC_ne : C ≠ 0 := by linarith
  rw [mexicanHat_paper_cosineTransform_half,
    turingCriticalThreshold_paper_eq (div_ne_zero (mul_ne_zero (by norm_num) hC_ne) (by norm_num))]
  dsimp only [C]; field_simp [hC_ne]

end MexicanHatAndCriticalSteepness

/-! ### 5. Dynamic Turing (Hopf) Bifurcation Jacobian Condition -/

section DynamicTuringHopf

/-- Real part `P(μ, ω, p) = Re ℰ(μ + i ω, p)` of the complex Turing dispersion function. -/
noncomputable def hopfDispersionRe (γ ν ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ) (μ ω p : ℝ) : ℝ :=
  (turingDispersion γ ν ξ₀ sDeriv0 w ((μ : ℂ) + (ω : ℂ) * Complex.I) p).re

/-- Definitional unfolding of `hopfDispersionRe`. -/
theorem hopfDispersionRe_def (γ ν ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ) (μ ω p : ℝ) :
    hopfDispersionRe γ ν ξ₀ sDeriv0 w μ ω p =
      (turingDispersion γ ν ξ₀ sDeriv0 w ((μ : ℂ) + (ω : ℂ) * Complex.I) p).re := rfl

/-- Imaginary part `H(μ, ω, p) = Im ℰ(μ + i ω, p)` of the complex Turing dispersion function. -/
noncomputable def hopfDispersionIm (γ ν ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ) (μ ω p : ℝ) : ℝ :=
  (turingDispersion γ ν ξ₀ sDeriv0 w ((μ : ℂ) + (ω : ℂ) * Complex.I) p).im

/-- Definitional unfolding of `hopfDispersionIm`. -/
theorem hopfDispersionIm_def (γ ν ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ) (μ ω p : ℝ) :
    hopfDispersionIm γ ν ξ₀ sDeriv0 w μ ω p =
      (turingDispersion γ ν ξ₀ sDeriv0 w ((μ : ℂ) + (ω : ℂ) * Complex.I) p).im := rfl

/-- Vanishing `H(μ, 0, p) = 0` on the real axis `ω = 0` when `0 < γ + μ` and `0 < ν`. -/
theorem hopfDispersionIm_at_zero_freq_eq_zero {γ ν μ : ℝ} (hgl : 0 < γ + μ) (hν : 0 < ν)
    (ξ₀ sDeriv0 : ℝ) {w : ℝ → ℝ} (hw : Integrable (fun y : ℝ ↦ w |y|)) (p : ℝ) :
    hopfDispersionIm γ ν ξ₀ sDeriv0 w μ 0 p = 0 := by
  rw [hopfDispersionIm_def, Complex.ofReal_zero, zero_mul, add_zero]
  exact turingDispersion_ofReal_im_eq_zero hgl hν ξ₀ sDeriv0 hw p

/-- Complex differentiability of `λ ↦ ℰ(λ, p)` at `λ = μ + i ω` whenever `0 < ν` and `0 < γ + μ`. -/
theorem differentiableAt_turingDispersion_of_re_pos {γ ν μ : ℝ} (hgl : 0 < γ + μ) (hν : 0 < ν)
    (ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ) (ω p : ℝ) :
    DifferentiableAt ℂ (fun lam : ℂ ↦ turingDispersion γ ν ξ₀ sDeriv0 w lam p)
      ((μ : ℂ) + (ω : ℂ) * Complex.I) := by
  set z₀ : ℂ := ((γ : ℂ) + ((μ : ℂ) + (ω : ℂ) * Complex.I)) / (ν : ℂ)
  have hz₀_re : 0 < z₀.re := by
    have hre : z₀.re = (γ + μ) / ν := by simp [z₀, Complex.div_ofReal_re]
    rw [hre]; exact div_pos hgl hν
  have hz₀_slit : z₀ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz₀_re)
  have hsqrt_diff : DifferentiableAt ℂ (complexDispersionSqrt γ ν)
      ((μ : ℂ) + (ω : ℂ) * Complex.I) := by
    have hlin : DifferentiableAt ℂ (fun lam : ℂ ↦ ((γ : ℂ) + lam) / (ν : ℂ))
        ((μ : ℂ) + (ω : ℂ) * Complex.I) := by fun_prop
    exact hlin.cpow_const hz₀_slit
  have hsqrt_ne : complexDispersionSqrt γ ν ((μ : ℂ) + (ω : ℂ) * Complex.I) ≠ 0 := by
    rw [complexDispersionSqrt_def, Complex.sqrt]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hz₀_slit))
  have hden_ne : 2 * complexDispersionSqrt γ ν ((μ : ℂ) + (ω : ℂ) * Complex.I) * (ν : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsqrt_ne) (Complex.ofReal_ne_zero.mpr hν.ne')
  unfold turingDispersion; fun_prop (disch := assumption)

private lemma hasDerivAt_hopf_along_mu {f : ℂ → ℂ} {f' : ℂ} {μ ω : ℝ}
    (hf : HasDerivAt f f' ((μ : ℂ) + (ω : ℂ) * Complex.I)) :
    HasDerivAt (fun μ' : ℝ ↦ (f ((μ' : ℂ) + (ω : ℂ) * Complex.I)).re) f'.re μ ∧
      HasDerivAt (fun μ' : ℝ ↦ (f ((μ' : ℂ) + (ω : ℂ) * Complex.I)).im) f'.im μ := by
  have hline : HasDerivAt (fun z : ℂ ↦ z + (ω : ℂ) * Complex.I) 1 (μ : ℂ) :=
    (hasDerivAt_id (μ : ℂ)).add_const ((ω : ℂ) * Complex.I)
  have hcomp : HasDerivAt (f ∘ fun z : ℂ ↦ z + (ω : ℂ) * Complex.I) f' (μ : ℂ) := by
    simpa using hf.comp (μ : ℂ) hline
  refine ⟨hcomp.real_of_complex, ?_⟩
  have hnegI : HasDerivAt (fun z : ℂ ↦ -Complex.I * (f ∘ fun w : ℂ ↦ w + (ω : ℂ) * Complex.I) z)
      (-Complex.I * f') (μ : ℂ) := hcomp.const_mul (-Complex.I)
  simpa [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im] using hnegI.real_of_complex

private lemma hasDerivAt_hopf_along_omega {f : ℂ → ℂ} {f' : ℂ} {μ ω : ℝ}
    (hf : HasDerivAt f f' ((μ : ℂ) + (ω : ℂ) * Complex.I)) :
    HasDerivAt (fun ω' : ℝ ↦ (f ((μ : ℂ) + (ω' : ℂ) * Complex.I)).re) (-f'.im) ω ∧
      HasDerivAt (fun ω' : ℝ ↦ (f ((μ : ℂ) + (ω' : ℂ) * Complex.I)).im) f'.re ω := by
  have hline : HasDerivAt (fun z : ℂ ↦ (μ : ℂ) + z * Complex.I) Complex.I (ω : ℂ) := by
    simpa using ((hasDerivAt_id (ω : ℂ)).mul_const Complex.I).const_add (μ : ℂ)
  have hcomp : HasDerivAt (f ∘ fun z : ℂ ↦ (μ : ℂ) + z * Complex.I) (f' * Complex.I) (ω : ℂ) :=
    hf.comp (ω : ℂ) hline
  refine ⟨?_, ?_⟩
  · simpa [Complex.mul_re, Complex.I_re, Complex.I_im] using hcomp.real_of_complex
  · have hnegI : HasDerivAt
        (fun z : ℂ ↦ -Complex.I * (f ∘ fun w : ℂ ↦ (μ : ℂ) + w * Complex.I) z)
        (-Complex.I * (f' * Complex.I)) (ω : ℂ) := hcomp.const_mul (-Complex.I)
    simpa [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im] using hnegI.real_of_complex

/-- First Cauchy-Riemann / Wirtinger identity `∂_μ P = ∂_ω H` for `ℰ(μ + i ω, p)`. -/
theorem hopfDispersion_cauchyRiemann_re_im {γ ν ξ₀ sDeriv0 : ℝ} {w : ℝ → ℝ} {μ ω p : ℝ}
    (hd : DifferentiableAt ℂ (fun lam : ℂ ↦ turingDispersion γ ν ξ₀ sDeriv0 w lam p)
      ((μ : ℂ) + (ω : ℂ) * Complex.I)) :
    deriv (fun μ' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ' ω p) μ =
      deriv (fun ω' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ ω' p) ω := by
  have h1 := (hasDerivAt_hopf_along_mu hd.hasDerivAt).1
  have h2 := (hasDerivAt_hopf_along_omega hd.hasDerivAt).2
  simp_rw [hopfDispersionRe_def, hopfDispersionIm_def]; rw [h1.deriv, h2.deriv]

/-- Second Cauchy-Riemann / Wirtinger identity `∂_μ H = -∂_ω P` for `ℰ(μ + i ω, p)`. -/
theorem hopfDispersion_cauchyRiemann_im_re {γ ν ξ₀ sDeriv0 : ℝ} {w : ℝ → ℝ} {μ ω p : ℝ}
    (hd : DifferentiableAt ℂ (fun lam : ℂ ↦ turingDispersion γ ν ξ₀ sDeriv0 w lam p)
      ((μ : ℂ) + (ω : ℂ) * Complex.I)) :
    deriv (fun μ' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ' ω p) μ =
      -deriv (fun ω' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ ω' p) ω := by
  have h1 := (hasDerivAt_hopf_along_mu hd.hasDerivAt).2
  have h2 := (hasDerivAt_hopf_along_omega hd.hasDerivAt).1
  simp_rw [hopfDispersionIm_def, hopfDispersionRe_def]; rw [h1.deriv, h2.deriv, neg_neg]

/-- Nonnegativity of the `(μ, ω)`-Jacobian determinant
`P_μ H_ω - H_μ P_ω = H_ω² + P_ω²` via the Cauchy-Riemann equations. -/
theorem hopfDispersion_mu_omega_jacobian_eq_sum_sq {γ ν ξ₀ sDeriv0 : ℝ} {w : ℝ → ℝ} {μ ω p : ℝ}
    (hd : DifferentiableAt ℂ (fun lam : ℂ ↦ turingDispersion γ ν ξ₀ sDeriv0 w lam p)
      ((μ : ℂ) + (ω : ℂ) * Complex.I)) :
    deriv (fun μ' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ' ω p) μ *
        deriv (fun ω' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ ω' p) ω -
      deriv (fun μ' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ' ω p) μ *
        deriv (fun ω' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ ω' p) ω =
      (deriv (fun ω' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ ω' p) ω) ^ 2 +
        (deriv (fun ω' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ ω' p) ω) ^ 2 := by
  rw [hopfDispersion_cauchyRiemann_re_im hd, hopfDispersion_cauchyRiemann_im_re hd]; ring

/-- Skew-symmetry between the `(ω, p)`-Jacobian determinant `P_ω H_p - H_ω P_p` and the
critical Hopf tangency determinant `P_p H_ω - H_p P_ω`. -/
theorem hopfDispersion_omega_p_jacobian_eq_neg_tangency (γ ν ξ₀ sDeriv0 : ℝ) (w : ℝ → ℝ)
    (μ ω p : ℝ) :
    deriv (fun ω' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ ω' p) ω *
        deriv (fun p' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ ω p') p -
      deriv (fun ω' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ ω' p) ω *
        deriv (fun p' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ ω p') p =
      -(deriv (fun p' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ ω p') p *
          deriv (fun ω' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ ω' p) ω -
        deriv (fun p' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ ω p') p *
          deriv (fun ω' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ ω' p) ω) := by ring

/-- Dynamic Turing (Hopf) critical crossing condition (lines 1260–1266): along a root branch
`λ(p) = μ(p) + i ω(p)` crossing the imaginary axis at `μ(p) = 0`, `ω(p) = ω_c` with
`P(0, ω_c, p) = 0 = H(0, ω_c, p)` and nondegenerate dispersion derivative
`P_μ H_ω - H_μ P_ω ≠ 0`, the imaginary-axis tangency `μ'(p) = 0` holds if and only if
`P_p H_ω - H_p P_ω = 0`. -/
theorem hopfDispersion_critical_tangency_iff {γ ν ξ₀ sDeriv0 : ℝ} {w : ℝ → ℝ}
    {ω_c p μ' ω' : ℝ}
    (hP0 : hopfDispersionRe γ ν ξ₀ sDeriv0 w 0 ω_c p = 0)
    (hH0 : hopfDispersionIm γ ν ξ₀ sDeriv0 w 0 ω_c p = 0)
    (hlinP : deriv (fun μ : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ ω_c p) 0 * μ' +
        deriv (fun ω : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w 0 ω p) ω_c * ω' +
        deriv (fun p' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w 0 ω_c p') p = 0)
    (hlinH : deriv (fun μ : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ ω_c p) 0 * μ' +
        deriv (fun ω : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w 0 ω p) ω_c * ω' +
        deriv (fun p' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w 0 ω_c p') p = 0)
    (hjac : deriv (fun μ : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ ω_c p) 0 *
        deriv (fun ω : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w 0 ω p) ω_c -
      deriv (fun μ : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ ω_c p) 0 *
        deriv (fun ω : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w 0 ω p) ω_c ≠ 0) :
    hopfDispersionRe γ ν ξ₀ sDeriv0 w 0 ω_c p = 0 ∧
      hopfDispersionIm γ ν ξ₀ sDeriv0 w 0 ω_c p = 0 ∧
      (μ' = 0 ↔
        deriv (fun p' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w 0 ω_c p') p *
            deriv (fun ω : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w 0 ω p) ω_c -
          deriv (fun p' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w 0 ω_c p') p *
            deriv (fun ω : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w 0 ω p) ω_c = 0) := by
  refine ⟨hP0, hH0, ?_⟩
  set P_μ := deriv (fun μ : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w μ ω_c p) 0
  set P_ω := deriv (fun ω : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w 0 ω p) ω_c
  set P_p := deriv (fun p' : ℝ ↦ hopfDispersionRe γ ν ξ₀ sDeriv0 w 0 ω_c p') p
  set H_μ := deriv (fun μ : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w μ ω_c p) 0
  set H_ω := deriv (fun ω : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w 0 ω p) ω_c
  set H_p := deriv (fun p' : ℝ ↦ hopfDispersionIm γ ν ξ₀ sDeriv0 w 0 ω_c p') p
  have hcramer : (P_μ * H_ω - H_μ * P_ω) * μ' + (P_p * H_ω - H_p * P_ω) = 0 := by
    linear_combination H_ω * hlinP - P_ω * hlinH
  exact ⟨fun hμ0 ↦ by rw [hμ0, mul_zero, zero_add] at hcramer; exact hcramer,
    fun hdet0 ↦ by
      rw [hdet0, add_zero] at hcramer; exact (mul_eq_zero.mp hcramer).resolve_left hjac⟩

end DynamicTuringHopf

end Papers.arxiv_2003_12761
