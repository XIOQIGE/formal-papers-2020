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

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2001_06936.TwistedConvolution

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Analytic Family of Homogeneous Tempered Distributions $I_z$ and $U_z$

This module formalizes the Gelfand–Shilov entire analytic family of homogeneous tempered
distributions $I_z(s) = 2^{-z/2} \Gamma(z/2)^{-1} |s|^{z - 1} \in \mathcal{S}'(\mathbb{R},
\mathbb{C})$ and $U_z = \delta_{\mathbb{R}^{2n}} \otimes I_z \in
\mathcal{S}'(\mathbb{R}^{2n} \times \mathbb{R}, \mathbb{C})$, the specialization $I_0 = \delta_0$,
the angular Fourier identity $\widehat{I_z} = \sqrt{2\pi}\, I_{1 - z}$, and vertical-strip
exponential growth bounds under standard Lean axioms, from Section 3 of Pablo Rocha,
*"$L^p$-improving properties of certain singular measures on the Heisenberg group"*
(`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.rawFourierSchwartz`,
  `Papers.arxiv_2001_06936.rawFourierInvSchwartz`: angular-frequency Fourier transform and its
  inverse on $\mathcal{S}(\mathbb{R}, \mathbb{C})$.
- `Papers.arxiv_2001_06936.homFactor`,
  `Papers.arxiv_2001_06936.norm_inv_gamma_le_exp_strip`: normalizing factor
  $2^{-z/2} \Gamma(z/2)^{-1}$ and vertical-strip bound on $\Gamma(w)^{-1}$.
- `Papers.arxiv_2001_06936.homDist`, `Papers.arxiv_2001_06936.homDist_apply_of_re_pos`,
  `Papers.arxiv_2001_06936.differentiable_homDist_apply`,
  `Papers.arxiv_2001_06936.homDist_zero`, `Papers.arxiv_2001_06936.homDist_strip_growth`,
  `Papers.arxiv_2001_06936.homDist_eq_inv_fourier`,
  `Papers.arxiv_2001_06936.homDist_rawFourierSchwartz`: the entire family $I_z$ on $\mathbb{R}$.
- `Papers.arxiv_2001_06936.sliceZeroSchwartz`, `Papers.arxiv_2001_06936.centralDist`:
  the tensor-product distribution $U_z = \delta_{\mathbb{R}^{2n}} \otimes I_z$.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`): Section 3, Eq. (`\label{iz}`,
  `L251–L264`, `L294–L296`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Real FourierTransform SchwartzMap

namespace Papers.arxiv_2001_06936

section SchwartzAngularFourier

private noncomputable def scaleInvTwoPiCLE : ℝ ≃L[ℝ] ℝ :=
  (Units.mk0 (2 * Real.pi) (mul_ne_zero two_ne_zero Real.pi_ne_zero))⁻¹ • .refl ℝ ℝ

@[simp] private theorem scaleInvTwoPiCLE_apply (ξ : ℝ) :
    scaleInvTwoPiCLE ξ = (2 * Real.pi)⁻¹ * ξ := by simp [scaleInvTwoPiCLE]

@[simp] private theorem scaleInvTwoPiCLE_symm_apply (w : ℝ) :
    scaleInvTwoPiCLE.symm w = (2 * Real.pi) * w := by simp [scaleInvTwoPiCLE]

/-- Angular-frequency Fourier transform on $\mathcal{S}(\mathbb{R}, \mathbb{C})$:
$(\mathcal{F}_{\mathrm{raw}} \phi)(\xi) = \int_{\mathbb{R}} \phi(x) e^{-i x \xi}\, dx$. -/
noncomputable def rawFourierSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPiCLE ∘L
    SchwartzMap.fourierTransformCLM ℂ

@[simp] theorem rawFourierSchwartz_apply (ϕ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    rawFourierSchwartz ϕ ξ = rawFourier ϕ ξ := by
  simp only [rawFourierSchwartz, ContinuousLinearMap.comp_apply, scaleInvTwoPiCLE_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, rawFourier_def,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
    Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
  congr 2; push_cast; field_simp [Real.pi_ne_zero]

/-- Inverse angular-frequency Fourier transform on $\mathcal{S}(\mathbb{R}, \mathbb{C})$:
$(\mathcal{F}_{\mathrm{raw}}^{-1} \phi)(s) = (2\pi)^{-1} \int_{\mathbb{R}} \phi(\xi)
e^{i \xi s}\, d\xi$. -/
noncomputable def rawFourierInvSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) ∘L
      rawFourierSchwartz)

theorem rawFourierInvSchwartz_def : rawFourierInvSchwartz = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) ∘L
      rawFourierSchwartz) := by rfl

theorem rawFourierInvSchwartz_eq_smul_neg_rawFourierSchwartz (ϕ : 𝓢(ℝ, ℂ)) :
    rawFourierInvSchwartz ϕ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ))
        (rawFourierSchwartz ϕ) := by rfl

theorem rawFourierInvSchwartz_apply (ϕ : 𝓢(ℝ, ℂ)) (s : ℝ) : rawFourierInvSchwartz ϕ s =
    (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ϕ ξ * Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ)) := by
  change (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * rawFourierSchwartz ϕ (-s) = _
  rw [rawFourierSchwartz_apply, rawFourier_def]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring

private lemma comp_scaleInvTwoPiCLE_symm (ϕ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPiCLE.symm
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPiCLE ϕ) = ϕ := by
  ext x; simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    scaleInvTwoPiCLE_apply, scaleInvTwoPiCLE_symm_apply]; congr 1; field_simp [Real.pi_ne_zero]

private theorem rawFourierInvSchwartz_eq_fourierInv_comp (ϕ : 𝓢(ℝ, ℂ)) :
    rawFourierInvSchwartz ϕ =
      𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPiCLE.symm ϕ) := by
  ext s; rw [rawFourierInvSchwartz_apply, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  have hsub := MeasureTheory.Measure.integral_comp_inv_mul_left
    (fun ξ : ℝ ↦ ϕ ξ * Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) ((2 * Real.pi)⁻¹)
  simp only [inv_inv, abs_of_pos (inv_pos.mpr (mul_pos zero_lt_two Real.pi_pos))] at hsub
  rw [← Complex.real_smul, ← hsub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only; simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    scaleInvTwoPiCLE_symm_apply, smul_eq_mul]; rw [mul_comm]; congr 2; push_cast; ring

@[simp] theorem rawFourierSchwartz_rawFourierInvSchwartz (ϕ : 𝓢(ℝ, ℂ)) :
    rawFourierSchwartz (rawFourierInvSchwartz ϕ) = ϕ := by
  rw [rawFourierInvSchwartz_eq_fourierInv_comp, rawFourierSchwartz,
    ContinuousLinearMap.comp_apply, SchwartzMap.fourierTransformCLM_apply,
    FourierInvPair.fourier_fourierInv_eq]
  ext x; simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    scaleInvTwoPiCLE_apply, scaleInvTwoPiCLE_symm_apply]; congr 1; field_simp [Real.pi_ne_zero]

@[simp] theorem rawFourierInvSchwartz_rawFourierSchwartz (ϕ : 𝓢(ℝ, ℂ)) :
    rawFourierInvSchwartz (rawFourierSchwartz ϕ) = ϕ := by
  rw [rawFourierInvSchwartz_eq_fourierInv_comp, rawFourierSchwartz,
    ContinuousLinearMap.comp_apply, SchwartzMap.fourierTransformCLM_apply,
    comp_scaleInvTwoPiCLE_symm, FourierPair.fourierInv_fourier_eq]

end SchwartzAngularFourier

section GammaStripBound

/-- The Gelfand–Shilov normalizing factor $\mathrm{homFactor}(z) = 2^{-z/2} \Gamma(z/2)^{-1}$. -/
noncomputable def homFactor (z : ℂ) : ℂ := (2 : ℂ) ^ (-z / 2) * (Complex.Gamma (z / 2))⁻¹

theorem homFactor_def (z : ℂ) :
    homFactor z = (2 : ℂ) ^ (-z / 2) * (Complex.Gamma (z / 2))⁻¹ := by rfl

theorem differentiable_homFactor : Differentiable ℂ homFactor := by
  have hpow : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (-z / 2)) := by
    rw [show (fun z : ℂ ↦ (2 : ℂ) ^ (-z / 2)) =
        fun z ↦ Complex.exp (Complex.log 2 * (-z / 2)) from
      funext fun z ↦ Complex.cpow_def_of_ne_zero two_ne_zero _]
    exact Complex.differentiable_exp.comp
      ((differentiable_const _).mul (differentiable_id.neg.div_const 2))
  exact hpow.mul (Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2))

@[simp] theorem homFactor_zero : homFactor 0 = 0 := by simp [homFactor_def, Complex.Gamma_zero]

theorem norm_homFactor_one_add_im (b : ℝ) : ‖homFactor (1 + Complex.I * b)‖ =
    Real.sqrt 2⁻¹ * ‖(Complex.Gamma ((1 + Complex.I * b) / 2))⁻¹‖ := by
  rw [homFactor_def, norm_mul, ← show ((2 : ℝ) : ℂ) = 2 by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
    show (-(1 + Complex.I * (b : ℂ)) / ((2 : ℝ) : ℂ)).re = -(1 / 2 : ℝ) by
      simp [neg_div, add_div],
    Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, Real.sqrt_inv]

private theorem norm_sin_pi_le_exp {z : ℂ} :
    ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, RCLike.norm_ofNat]
  have h1 : ‖Complex.exp (-(Real.pi * z) * Complex.I)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    rw [Complex.norm_exp, show (-(Real.pi * z) * Complex.I).re = Real.pi * z.im by simp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le)
  have h2 : ‖Complex.exp (Real.pi * z * Complex.I)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    rw [Complex.norm_exp, show (Real.pi * z * Complex.I).re = Real.pi * (-z.im) by simp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le)
  linarith [(norm_sub_le (Complex.exp (-(Real.pi * z) * Complex.I))
    (Complex.exp (Real.pi * z * Complex.I))).trans (add_le_add h1 h2)]

private theorem norm_Gamma_sub_nat_le {w : ℂ} (hw : 1 ≤ |w.im|) :
    ∀ k : ℕ, ‖Complex.Gamma (w - k)‖ ≤ ‖Complex.Gamma w‖
  | 0 => by simp
  | k + 1 => by
      have hstep : ‖Complex.Gamma (w - (k + 1 : ℕ))‖ ≤ ‖Complex.Gamma (w - k)‖ := by
        rw [show w - (k : ℂ) = w - (k + 1 : ℕ) + 1 by push_cast; ring]
        exact Complex.norm_Gamma_le_norm_Gamma_add_one
          (hw.trans (by simpa using Complex.abs_im_le_norm (w - (k + 1 : ℕ))))
      exact hstep.trans (norm_Gamma_sub_nat_le hw k)

/-- Exponential bound on $|\Gamma(w)|^{-1}$ in any vertical strip $a \le \mathrm{Re}(w) \le b$. -/
theorem norm_inv_gamma_le_exp_strip (a b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b →
      ‖(Complex.Gamma w)⁻¹‖ ≤ B * Real.exp (Real.pi * |w.im|) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (b - 1 / 2)
  obtain ⟨C₁, hmax₁⟩ :=
    (isCompact_Icc.reProdIm (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (f := fun z : ℂ ↦ (Complex.Gamma z)⁻¹)
      Complex.differentiable_one_div_Gamma.continuous.continuousOn
  let R : ℝ := max (1 / 2) (1 + (K : ℝ) - a)
  obtain ⟨C₂, hmax₂⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (fun x hx ↦ (Real.differentiableAt_Gamma fun m ↦ by
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt)
  let M₁ := max 0 C₁; let M₂ := max 0 C₂
  refine ⟨max M₁ (M₂ / Real.pi), le_trans (le_max_left 0 _) (le_max_left _ _), fun w hwa hwb ↦ ?_⟩
  rcases le_total |w.im| 1 with him | him
  · exact ((hmax₁ w ⟨⟨(min_le_left a b).trans hwa, hwb.trans (le_max_right a b)⟩,
      abs_le.mp him⟩).trans (le_max_right 0 _)).trans (le_max_left _ _) |>.trans
      (le_mul_of_one_le_right (le_trans (le_max_left 0 _) (le_max_left _ _))
        (Real.one_le_exp (by positivity)))
  · have hz_im : |(w - K).im| = |w.im| := by simp
    have hgam_nz : Complex.Gamma (w - K) ≠ 0 := fun h0 ↦ by
      rw [Complex.Gamma_eq_zero_iff] at h0; rcases h0 with ⟨m, hm⟩
      linarith [abs_nonneg w.im, show |w.im| = 0 by rw [← hz_im, hm]; simp]
    have hstep1 : ‖(Complex.Gamma w)⁻¹‖ ≤ ‖(Complex.Gamma (w - K))⁻¹‖ := by
      rw [norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.mpr hgam_nz) (norm_Gamma_sub_nat_le him K)
    let ζ : ℂ := 1 - (w - K)
    have hζ_re : ζ.re = 1 + (K : ℝ) - w.re := by simp [ζ]; ring
    have hζ_pos : 0 < ζ.re := by linarith
    have hgam_ζ : ‖Complex.Gamma ζ‖ ≤ M₂ := (Complex.norm_Gamma_le_Gamma_re hζ_pos).trans
      ((Real.le_norm_self _).trans ((hmax₂ ζ.re ⟨by linarith,
        (by linarith : ζ.re ≤ 1 + (K : ℝ) - a).trans (le_max_right _ _)⟩).trans
        (le_max_right 0 _)))
    have hrefl := Complex.Gamma_mul_Gamma_one_sub (w - K)
    have hsin_nz : Complex.sin (Real.pi * (w - K)) ≠ 0 := fun hs0 ↦
      mul_ne_zero hgam_nz (Complex.Gamma_ne_zero_of_re_pos hζ_pos) (by simpa [hs0] using hrefl)
    have hinv_eq : (Complex.Gamma (w - K))⁻¹ =
        Complex.Gamma ζ * Complex.sin (Real.pi * (w - K)) / Real.pi :=
      inv_eq_of_mul_eq_one_right <| by
        rw [← mul_div_assoc, ← mul_assoc, show Complex.Gamma (w - K) * Complex.Gamma ζ =
          Real.pi / Complex.sin (Real.pi * (w - K)) from hrefl, div_mul_cancel₀ _ hsin_nz,
          div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    have hstep2 : ‖(Complex.Gamma (w - K))⁻¹‖ ≤ (M₂ / Real.pi) * Real.exp (Real.pi * |w.im|) := by
      rw [hinv_eq, norm_div, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le,
        show (M₂ / Real.pi) * Real.exp (Real.pi * |w.im|) =
          M₂ * Real.exp (Real.pi * |w.im|) / Real.pi by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul hgam_ζ
        (by simpa [hz_im] using norm_sin_pi_le_exp (z := w - K))
        (norm_nonneg _) (le_max_left 0 _)) Real.pi_pos.le
    exact (hstep1.trans hstep2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end GammaStripBound

section RightHalfPlane

/-- Vertical-strip exponential bound on `homFactor z = 2 ^ (-z / 2) * Γ(z / 2)⁻¹`. -/
theorem norm_homFactor_le_exp_strip (a b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖homFactor z‖ ≤ B * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨B₀, hB₀, hgam⟩ := norm_inv_gamma_le_exp_strip (a / 2) (b / 2)
  refine ⟨(2 : ℝ) ^ (-a / 2) * B₀, by positivity, fun z hza hzb ↦ ?_⟩
  have h2 : ‖(2 : ℂ) ^ (-z / 2)‖ ≤ (2 : ℝ) ^ (-a / 2) := by
    rw [← show ((2 : ℝ) : ℂ) = 2 by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
      show (-z / ((2 : ℝ) : ℂ)).re = -z.re / 2 by simp [neg_div]]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have him : |(z / 2).im| ≤ |z.im| := by
    rw [show (z / 2).im = z.im / 2 by simp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg z.im]
  have hgam_z := (hgam (z / 2) (by simp; linarith) (by simp; linarith)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left him Real.pi_pos.le)) hB₀)
  rw [homFactor_def, norm_mul, mul_assoc]
  exact mul_le_mul h2 hgam_z (norm_nonneg _) (by positivity)

private lemma ae_ne_zero : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [MeasureTheory.ae_iff]; simp

private noncomputable def domKernel (a b : ℝ) (K : ℕ) (s : ℝ) : ℝ :=
  if |s| < 1 then |s| ^ (a - 1) else |s| ^ (b - 1 - K)

private lemma domKernel_nonneg (a b : ℝ) (K : ℕ) (s : ℝ) : 0 ≤ domKernel a b K s := by
  unfold domKernel; split_ifs <;> exact Real.rpow_nonneg (abs_nonneg s) _

private lemma integrable_domKernel {a b : ℝ} {K : ℕ} (ha : 0 < a) (hb : b < K) :
    Integrable (domKernel a b K) := by
  have h_Ioo : IntegrableOn (domKernel a b K) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by linarith : -1 < a - 1)).congr_fun (fun s hs ↦ by
        have hlt : |s| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
        rw [domKernel, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), abs_of_pos hs.1])
      measurableSet_Ioo
  have h_Ioi : IntegrableOn (domKernel a b K) (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : b - 1 - (K : ℝ) < -1)
      zero_lt_one).congr_fun (fun s hs ↦ by
        have hlt : ¬ |s| < 1 := not_lt.mpr (le_trans hs.le (le_abs_self s))
        rw [domKernel, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
          abs_of_pos (zero_lt_one.trans hs)]) measurableSet_Ioi
  have h_pos : IntegrableOn (domKernel a b K) (Ioi 0) :=
    (Ioo_union_Ici_eq_Ioi (by norm_num : (0 : ℝ) < 1)) ▸ h_Ioo.union h_Ioi
  have h_neg : IntegrableOn (domKernel a b K) (Iio 0) :=
    (((show (Homeomorph.neg ℝ : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext x; simp) ▸
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).2 h_pos)).congr_fun
      (fun x _ ↦ by simp [domKernel]) measurableSet_Iio
  have h_compl : (({0} : Set ℝ)ᶜ) = Iio 0 ∪ Ioi 0 := by
    ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [← integrableOn_univ, ← Set.union_compl_self ({0} : Set ℝ), h_compl]
  exact (IntegrableOn.of_measure_zero (by simp)).union (h_neg.union h_pos)

private lemma norm_homKer_mul_le {a b : ℝ} {K : ℕ} (z : ℂ) (ha : a ≤ z.re) (hb : z.re ≤ b)
    (ϕ : 𝓢(ℝ, ℂ)) {s : ℝ} (hs : s ≠ 0) :
    ‖((|s| : ℝ) : ℂ) ^ (z - 1) * ϕ s‖ ≤
      domKernel a b K s * (SchwartzMap.seminorm ℂ 0 0 ϕ + SchwartzMap.seminorm ℂ K 0 ϕ) := by
  have habs : 0 < |s| := abs_pos.mpr hs
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos habs, Complex.sub_re, Complex.one_re]
  by_cases h1 : |s| < 1
  · rw [domKernel, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge habs h1.le (by linarith))
      ((SchwartzMap.norm_le_seminorm ℂ ϕ s).trans (le_add_of_nonneg_right (apply_nonneg _ _)))
      (norm_nonneg _) (Real.rpow_nonneg habs.le _)
  · have h1' : 1 ≤ |s| := not_lt.mp h1
    rw [domKernel, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    have hKs : |s| ^ K * ‖ϕ s‖ ≤ SchwartzMap.seminorm ℂ 0 0 ϕ + SchwartzMap.seminorm ℂ K 0 ϕ :=
      (by simpa using SchwartzMap.norm_pow_mul_le_seminorm ℂ ϕ K s :
        |s| ^ K * ‖ϕ s‖ ≤ SchwartzMap.seminorm ℂ K 0 ϕ).trans
        (le_add_of_nonneg_left (apply_nonneg _ _))
    calc |s| ^ (z.re - 1) * ‖ϕ s‖ ≤ |s| ^ (b - 1) * ‖ϕ s‖ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1' (by linarith))
            (norm_nonneg _)
      _ = |s| ^ (b - 1 - K) * (|s| ^ K * ‖ϕ s‖) := by
          rw [← Real.rpow_natCast |s| K, ← mul_assoc, ← Real.rpow_add habs]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hKs (Real.rpow_nonneg habs.le _)

private lemma aestronglyMeasurable_homKer_mul (z : ℂ) (ϕ : 𝓢(ℝ, ℂ)) :
    AEStronglyMeasurable (fun s : ℝ ↦ ((|s| : ℝ) : ℂ) ^ (z - 1) * ϕ s) volume :=
  (((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const
    (z - 1)).mul ϕ.continuous.measurable).aestronglyMeasurable

private lemma integrable_homKer_mul {z : ℂ} (hz : 0 < z.re) (ϕ : 𝓢(ℝ, ℂ)) :
    Integrable (fun s : ℝ ↦ ((|s| : ℝ) : ℂ) ^ (z - 1) * ϕ s) := by
  obtain ⟨K, hK⟩ := exists_nat_gt z.re
  refine ((integrable_domKernel hz hK).mul_const
    (SchwartzMap.seminorm ℂ 0 0 ϕ + SchwartzMap.seminorm ℂ K 0 ϕ)).mono'
    (aestronglyMeasurable_homKer_mul z ϕ) ?_
  filter_upwards [ae_ne_zero] with s hs; exact norm_homKer_mul_le z le_rfl le_rfl ϕ hs

private lemma norm_integral_homKer_mul_le {a b : ℝ} {K : ℕ} (ha : 0 < a) (hb : b < K)
    {z : ℂ} (hza : a ≤ z.re) (hzb : z.re ≤ b) (ϕ : 𝓢(ℝ, ℂ)) :
    ‖∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ (z - 1) * ϕ s‖ ≤ (∫ s : ℝ, domKernel a b K s) *
      (SchwartzMap.seminorm ℂ 0 0 ϕ + SchwartzMap.seminorm ℂ K 0 ϕ) := by
  calc ‖∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ (z - 1) * ϕ s‖
      ≤ ∫ s : ℝ, ‖((|s| : ℝ) : ℂ) ^ (z - 1) * ϕ s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, domKernel a b K s * (SchwartzMap.seminorm ℂ 0 0 ϕ +
          SchwartzMap.seminorm ℂ K 0 ϕ) :=
        integral_mono_ae (integrable_homKer_mul (lt_of_lt_of_le ha hza) ϕ).norm
          ((integrable_domKernel ha hb).mul_const _)
          (by filter_upwards [ae_ne_zero] with s hs; exact norm_homKer_mul_le z hza hzb ϕ hs)
    _ = _ := integral_mul_const _ _

private noncomputable def homPlus (z : ℂ) : 𝓢'(ℝ, ℂ) :=
  if hz : 0 < z.re then
    let K := Nat.find (exists_nat_gt z.re)
    have hK : z.re < K := Nat.find_spec (exists_nat_gt z.re)
    let C := ‖homFactor z‖ * (2 * ∫ s : ℝ, domKernel z.re z.re K s)
    let L : 𝓢(ℝ, ℂ) →L[ℂ] ℂ := SchwartzMap.mkCLMtoNormedSpace
      (fun ϕ ↦ homFactor z * ∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ (z - 1) * ϕ s)
      (fun f g ↦ by
        simp only [add_apply, mul_add]
        rw [integral_add (integrable_homKer_mul hz f) (integrable_homKer_mul hz g), mul_add])
      (fun a f ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm _ a]; rw [integral_const_mul]; ring)
      ⟨{(0, 0), (K, 0)}, C, mul_nonneg (norm_nonneg _)
        (mul_nonneg zero_le_two (integral_nonneg (domKernel_nonneg _ _ _))), fun f ↦ by
          let S := ({(0, 0), (K, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ)
          have hsup0 : SchwartzMap.seminorm ℂ 0 0 f ≤ S f :=
            (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) (Finset.mem_insert_self _ _) :
              schwartzSeminormFamily ℂ ℝ ℂ (0, 0) ≤ S) f
          have hsupK : SchwartzMap.seminorm ℂ K 0 f ≤ S f :=
            (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) :
              schwartzSeminormFamily ℂ ℝ ℂ (K, 0) ≤ S) f
          rw [norm_mul, show C * S f = ‖homFactor z‖ *
            ((∫ s : ℝ, domKernel z.re z.re K s) * (2 * S f)) by dsimp [C]; ring]
          exact mul_le_mul_of_nonneg_left
            ((norm_integral_homKer_mul_le hz hK le_rfl le_rfl f).trans
              (mul_le_mul_of_nonneg_left (by linarith)
                (integral_nonneg (domKernel_nonneg _ _ _))))
            (norm_nonneg _)⟩
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ L
  else 0

private lemma homPlus_apply_of_re_pos {z : ℂ} (hz : 0 < z.re) (ϕ : 𝓢(ℝ, ℂ)) :
    homPlus z ϕ = homFactor z * ∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ (z - 1) * ϕ s := by
  dsimp only [homPlus]; split_ifs; rfl

private lemma homPlus_negSchwartz {z : ℂ} (hz : 0 < z.re) (ϕ : 𝓢(ℝ, ℂ)) :
    homPlus z (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := ℝ)) ϕ) = homPlus z ϕ := by
  rw [homPlus_apply_of_re_pos hz, homPlus_apply_of_re_pos hz]
  congr 1; simpa [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, abs_neg] using
    integral_neg_eq_self (fun s : ℝ ↦ ((|s| : ℝ) : ℂ) ^ (z - 1) * ϕ s) volume

private lemma differentiableOn_homPlus (ϕ : 𝓢(ℝ, ℂ)) :
    DifferentiableOn ℂ (fun z ↦ homPlus z ϕ) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀; have hre0 : 0 < z₀.re := hz₀
  let s : Set ℂ := ball z₀ (z₀.re / 2)
  have hs_nhds : s ∈ 𝓝 z₀ := ball_mem_nhds z₀ (half_pos hre0)
  have hs_re : ∀ z ∈ s, z₀.re / 2 < z.re ∧ z.re < 3 * z₀.re / 2 := fun z hz ↦ by
    have hlt := abs_lt.mp <| by
      simpa [Complex.sub_re] using
        (Complex.abs_re_le_norm (z - z₀)).trans_lt (mem_ball_iff_norm.mp hz)
    constructor <;> linarith
  let a : ℝ := z₀.re / 4; let b : ℝ := 3 * z₀.re / 2 + 1
  obtain ⟨K, hK⟩ := exists_nat_gt b
  let q : ℝ := SchwartzMap.seminorm ℂ 0 0 ϕ + SchwartzMap.seminorm ℂ K 0 ϕ
  let M : ℝ := max (4 / z₀.re) 1 * q
  let F : ℂ → ℝ → ℂ := fun z t ↦ ((|t| : ℝ) : ℂ) ^ (z - 1) * ϕ t
  let F' : ℂ → ℝ → ℂ := fun z t ↦ Complex.log (|t| : ℝ) * ((|t| : ℝ) : ℂ) ^ (z - 1) * ϕ t
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    ((Complex.measurable_log.comp (Complex.continuous_ofReal.comp continuous_abs).measurable).mul
      ((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const (z₀ - 1))).mul
      ϕ.continuous.measurable |>.aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, ∀ z ∈ s, ‖F' z t‖ ≤ M * domKernel a b K t := by
    filter_upwards [ae_ne_zero] with t ht0 z hz
    obtain ⟨hz_lo, hz_hi⟩ := hs_re z hz; have ht_pos : 0 < |t| := abs_pos.mpr ht0
    have hlog : ‖Complex.log (|t| : ℝ)‖ = abs (Real.log |t|) := by
      rw [← Complex.ofReal_log ht_pos.le, Complex.norm_real, Real.norm_eq_abs]
    rw [show ‖F' z t‖ = abs (Real.log |t|) * (|t| ^ (z.re - 1) * ‖ϕ t‖) by
      simp only [F', norm_mul, hlog, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
        Complex.sub_re, Complex.one_re, mul_assoc]]
    by_cases h1 : |t| < 1
    · have hlog_le : abs (Real.log |t|) ≤ (4 / z₀.re) * |t| ^ (-(z₀.re / 4)) := by
        rw [abs_of_nonpos (Real.log_nonpos ht_pos.le h1.le), ← Real.log_inv]
        have hinv := Real.log_le_rpow_div (inv_nonneg.mpr ht_pos.le)
          (by positivity : 0 < z₀.re / 4)
        rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le] at hinv
        linarith [show |t| ^ (-(z₀.re / 4)) / (z₀.re / 4) =
          (4 / z₀.re) * |t| ^ (-(z₀.re / 4)) by ring]
      have hmul : |t| ^ (-(z₀.re / 4)) * |t| ^ (z₀.re / 2 - 1) = domKernel a b K t := by
        rw [← Real.rpow_add ht_pos, domKernel, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        dsimp [a]; ring_nf
      have hϕ : ‖ϕ t‖ ≤ q :=
        (SchwartzMap.norm_le_seminorm ℂ ϕ t).trans (le_add_of_nonneg_right (apply_nonneg _ _))
      have hsub : abs (Real.log |t|) * (|t| ^ (z.re - 1) * ‖ϕ t‖) ≤
          ((4 / z₀.re) * |t| ^ (-(z₀.re / 4))) * (|t| ^ (z₀.re / 2 - 1) * ‖ϕ t‖) :=
        mul_le_mul hlog_le (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge ht_pos h1.le (by linarith)) (norm_nonneg _))
          (by positivity) (by positivity)
      rw [mul_assoc, ← mul_assoc (|t| ^ (-(z₀.re / 4))), hmul] at hsub
      exact hsub.trans (by
        rw [show M * domKernel a b K t = max (4 / z₀.re) 1 * (domKernel a b K t * q) by
          dsimp [M]; ring]
        exact mul_le_mul (le_max_left _ _)
          (mul_le_mul_of_nonneg_left hϕ (domKernel_nonneg _ _ _ _))
          (mul_nonneg (domKernel_nonneg _ _ _ _) (norm_nonneg _)) (by positivity))
    · have h1' : 1 ≤ |t| := not_lt.mp h1
      have hlog_le : abs (Real.log |t|) ≤ |t| := by
        rw [abs_of_nonneg (Real.log_nonneg h1')]; linarith [Real.log_le_sub_one_of_pos ht_pos]
      have hKs : |t| ^ K * ‖ϕ t‖ ≤ q := (show |t| ^ K * ‖ϕ t‖ ≤ SchwartzMap.seminorm ℂ K 0 ϕ by
        simpa using SchwartzMap.norm_pow_mul_le_seminorm ℂ ϕ K t).trans
        (le_add_of_nonneg_left (apply_nonneg _ _))
      have hdom : domKernel a b K t = |t| ^ (b - 1 - K) := by
        rw [domKernel, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      have hrew : |t| * (|t| ^ (3 * z₀.re / 2 - 1) * ‖ϕ t‖) =
          domKernel a b K t * (|t| ^ K * ‖ϕ t‖) := by
        rw [show |t| * (|t| ^ (3 * z₀.re / 2 - 1) * ‖ϕ t‖) =
          (|t| ^ (1 : ℝ) * |t| ^ (3 * z₀.re / 2 - 1)) * ‖ϕ t‖ by rw [Real.rpow_one, mul_assoc],
          ← Real.rpow_add ht_pos, hdom, ← Real.rpow_natCast |t| K, ← mul_assoc,
          ← Real.rpow_add ht_pos]; dsimp [b]; ring_nf
      have hsub := (mul_le_mul hlog_le (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le h1' (by linarith : z.re - 1 ≤ 3 * z₀.re / 2 - 1))
        (norm_nonneg _))
        (by positivity) (by positivity)).trans_eq hrew
      exact hsub.trans (by
        rw [show M * domKernel a b K t = max (4 / z₀.re) 1 * (domKernel a b K t * q) by
          dsimp [M]; ring, ← one_mul (domKernel a b K t * (|t| ^ K * ‖ϕ t‖))]
        exact mul_le_mul (le_max_right _ _)
          (mul_le_mul_of_nonneg_left hKs (domKernel_nonneg _ _ _ _))
          (mul_nonneg (domKernel_nonneg _ _ _ _) (by positivity)) (by positivity))
  have h_diff : ∀ᵐ t ∂volume, ∀ z ∈ s, HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    filter_upwards [ae_ne_zero] with t ht0 z _
    have h0 : ((|t| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr ht0)
    convert (((hasDerivAt_id' z).sub_const (1 : ℂ)).const_cpow (Or.inl h0)).mul_const (ϕ t)
      using 1; dsimp [F']; ring
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Filter.Eventually.of_forall fun z ↦ aestronglyMeasurable_homKer_mul z ϕ)
    (integrable_homKer_mul hre0 ϕ) hF'_meas h_bound
    ((integrable_domKernel (by dsimp [a]; positivity) hK).const_mul M) h_diff).2
  refine ((differentiable_homFactor z₀).hasDerivAt.mul
    hint_deriv).differentiableAt.differentiableWithinAt.congr_of_eventuallyEq
    (by filter_upwards [nhdsWithin_le_nhds hs_nhds] with z hz
        exact homPlus_apply_of_re_pos (by linarith [(hs_re z hz).1]) ϕ)
    (homPlus_apply_of_re_pos hre0 ϕ)

end RightHalfPlane

section SchwingerIdentity

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have h1 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) 0 hr).mpr
    (by simpa [mul_zero] using Real.GammaIntegral_convergent ha)
  refine IntegrableOn.congr_fun (h1.const_mul (r ^ (a - 1))⁻¹) (fun t ht ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hr.le (mem_Ioi.mp ht).le]; field_simp [(Real.rpow_pos_of_pos hr (a - 1)).ne']

private lemma schwinger_integral_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ t in Ioi (0 : ℝ), ((t ^ (x / 2 - 1) : ℝ) : ℂ) *
        ∫ ξ : ℝ, ((Real.exp (-(t * ξ ^ 2 / 2)) : ℝ) : ℂ) * ψ ξ =
      (((2 : ℝ) ^ (x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) *
        ∫ ξ : ℝ, ((|ξ| : ℝ) : ℂ) ^ (((1 - x : ℝ) : ℂ) - 1) * ψ ξ := by
  let F : ℝ → ℝ → ℂ := fun t ξ ↦ ((t ^ (x / 2 - 1) * Real.exp (-(t * ξ ^ 2 / 2)) : ℝ) : ℂ) * ψ ξ
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    ((Complex.continuous_ofReal.measurable.comp ((measurable_fst.pow_const _).mul
      (Continuous.measurable (by fun_prop)))).mul
      (ψ.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
  have hF_fib : ∀ ξ : ℝ, ξ ≠ 0 → IntegrableOn (fun t ↦ F t ξ) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), F t ξ) = (((2 : ℝ) ^ (x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) *
        (((|ξ| : ℝ) : ℂ) ^ (((1 - x : ℝ) : ℂ) - 1) * ψ ξ) ∧
      (∫ t in Ioi (0 : ℝ), ‖F t ξ‖) =
        ((2 : ℝ) ^ (x / 2) * Real.Gamma (x / 2)) * (|ξ| ^ ((1 - x) - 1) * ‖ψ ξ‖) := fun ξ hξ ↦ by
    have hr : 0 < ξ ^ 2 / 2 := by positivity
    have habs : 0 < |ξ| := abs_pos.mpr hξ
    have hpow_ξ : (1 / (ξ ^ 2 / 2)) ^ (x / 2) = (2 : ℝ) ^ (x / 2) * |ξ| ^ (-x) := by
      rw [one_div_div, Real.div_rpow zero_le_two (sq_nonneg ξ), ← sq_abs ξ,
        ← Real.rpow_natCast |ξ| 2, ← Real.rpow_mul habs.le,
        show ((2 : ℕ) : ℝ) * (x / 2) = x by push_cast; ring, div_eq_mul_inv,
        ← Real.rpow_neg habs.le]
    have hval_r : ∫ t in Ioi (0 : ℝ), t ^ (x / 2 - 1) * Real.exp (-(t * ξ ^ 2 / 2)) =
        (2 : ℝ) ^ (x / 2) * Real.Gamma (x / 2) * |ξ| ^ (-x) := by
      rw [show (∫ t in Ioi (0 : ℝ), t ^ (x / 2 - 1) * Real.exp (-(t * ξ ^ 2 / 2))) =
          ∫ t in Ioi (0 : ℝ), t ^ (x / 2 - 1) * Real.exp (-((ξ ^ 2 / 2) * t)) from
            setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hx0) hr, hpow_ξ]; ring
    refine ⟨IntegrableOn.congr_fun
      ((integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos hx0) hr).ofReal.mul_const (ψ ξ))
      (fun t _ ↦ by dsimp [F]; ring_nf) measurableSet_Ioi, ?_, ?_⟩
    · change (∫ t in Ioi (0 : ℝ),
        ((t ^ (x / 2 - 1) * Real.exp (-(t * ξ ^ 2 / 2)) : ℝ) : ℂ) * ψ ξ) = _
      rw [integral_mul_const, show (∫ t in Ioi (0 : ℝ),
          ((t ^ (x / 2 - 1) * Real.exp (-(t * ξ ^ 2 / 2)) : ℝ) : ℂ)) =
          ((∫ t in Ioi (0 : ℝ), t ^ (x / 2 - 1) * Real.exp (-(t * ξ ^ 2 / 2)) : ℝ) : ℂ) from
            integral_ofReal, hval_r,
        show ((1 - x : ℝ) : ℂ) - 1 = ((-x : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow habs.le]; push_cast; ring
    · rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          rw [norm_mul, Complex.norm_of_nonneg
            (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le)],
        integral_mul_const, hval_r, show (1 - x) - 1 = -x by ring]; ring
  have hint_prod : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (MeasureTheory.integrable_prod_iff' hF_meas).mpr ⟨by
        filter_upwards [ae_ne_zero] with ξ hξ; exact (hF_fib ξ hξ).1,
      ((integrable_homKer_mul (by simp; linarith : 0 < ((1 - x : ℝ) : ℂ).re) ψ).norm.const_mul
        ((2 : ℝ) ^ (x / 2) * Real.Gamma (x / 2))).congr (by
        filter_upwards [ae_ne_zero] with ξ hξ; dsimp only [Function.uncurry]
        rw [(hF_fib ξ hξ).2.2, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hξ)]
        simp)⟩
  have hlhs : ∫ t in Ioi (0 : ℝ), ∫ ξ : ℝ, F t ξ =
      ∫ t in Ioi (0 : ℝ), ((t ^ (x / 2 - 1) : ℝ) : ℂ) *
        ∫ ξ : ℝ, ((Real.exp (-(t * ξ ^ 2 / 2)) : ℝ) : ℂ) * ψ ξ :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp [F]; push_cast; ring)
  have hrhs : ∫ ξ : ℝ, ∫ t in Ioi (0 : ℝ), F t ξ =
      (((2 : ℝ) ^ (x / 2) * Real.Gamma (x / 2) : ℝ) : ℂ) *
        ∫ ξ : ℝ, ((|ξ| : ℝ) : ℂ) ^ (((1 - x : ℝ) : ℂ) - 1) * ψ ξ := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero] with ξ hξ; exact (hF_fib ξ hξ).2.1
  rw [← hlhs, ← hrhs, MeasureTheory.integral_integral_swap hint_prod]

private lemma gaussian_fourier_slice {t : ℝ} (ht : 0 < t) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ ξ : ℝ, ((Real.exp (-(t * ξ ^ 2 / 2)) : ℝ) : ℂ) * ψ ξ =
      ((Real.sqrt (2 * Real.pi * t) : ℝ) : ℂ)⁻¹ *
        ∫ s : ℝ, ((Real.exp (-s ^ 2 / (2 * t)) : ℝ) : ℂ) * rawFourierSchwartz ψ s := by
  let G : ℝ → ℝ → ℂ := fun s ξ ↦
    ((Real.exp (-s ^ 2 / (2 * t)) : ℝ) : ℂ) * Complex.exp (-Complex.I * s * ξ) * ψ ξ
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < (2 * t)⁻¹)).mul_prod
      (ψ.integrable (μ := volume)).norm).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun ⟨s, ξ⟩ ↦ by
        dsimp only; rw [Function.uncurry_apply_pair, norm_mul, norm_mul, Complex.norm_exp,
          show (-Complex.I * (s : ℂ) * (ξ : ℂ)).re = 0 by simp, Real.exp_zero, mul_one,
          Complex.norm_of_nonneg (Real.exp_pos _).le,
          show -s ^ 2 / (2 * t) = -(2 * t)⁻¹ * s ^ 2 by ring])
  have hs_side : ∫ s : ℝ, ∫ ξ : ℝ, G s ξ =
      ∫ s : ℝ, ((Real.exp (-s ^ 2 / (2 * t)) : ℝ) : ℂ) * rawFourierSchwartz ψ s :=
    integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; rw [rawFourierSchwartz_apply, rawFourier_def, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [G]; rw [RCLike.inner_apply, conj_trivial]; push_cast; ring_nf)
  have hξ_side : ∫ ξ : ℝ, ∫ s : ℝ, G s ξ = (Real.sqrt (2 * Real.pi * t) : ℂ) *
      ∫ ξ : ℝ, ((Real.exp (-(t * ξ ^ 2 / 2)) : ℝ) : ℂ) * ψ ξ := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hg := fourierIntegral_gaussian (b := (((2 * t)⁻¹ : ℝ) : ℂ))
      (by simp only [Complex.ofReal_re]; positivity) (-(ξ : ℂ))
    have hpi_eq : ((Real.pi : ℂ) / (((2 * t)⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        (Real.sqrt (2 * Real.pi * t) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]; congr 2; field_simp
    have hexp_eq : Complex.exp (-(-(ξ : ℂ)) ^ 2 / (4 * (((2 * t)⁻¹ : ℝ) : ℂ))) =
        ((Real.exp (-(t * ξ ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [show -(-(ξ : ℂ)) ^ 2 / (4 * (((2 * t)⁻¹ : ℝ) : ℂ)) =
        ((-(t * ξ ^ 2 / 2) : ℝ) : ℂ) by push_cast; field_simp; ring, Complex.ofReal_exp]
    have hint_eq : ∫ s : ℝ, G s ξ = (∫ s : ℝ, Complex.exp (Complex.I * (-(ξ : ℂ)) * s) *
        Complex.exp (-(((2 * t)⁻¹ : ℝ) : ℂ) * s ^ 2)) * ψ ξ := by
      rw [← integral_mul_const]; refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [G]; rw [Complex.ofReal_exp]; congr 1
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
    rw [hint_eq, hg, hpi_eq, hexp_eq]; ring
  rw [← hs_side, MeasureTheory.integral_integral_swap hG_int, hξ_side, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))),
    one_mul]

private lemma homPlus_rawFourierSchwartz_real {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (ψ : 𝓢(ℝ, ℂ)) :
    homPlus (x : ℂ) (rawFourierSchwartz ψ) =
      (Real.sqrt (2 * Real.pi) : ℂ) * homPlus ((1 - x : ℝ) : ℂ) ψ := by
  have h1 := schwinger_integral_eq hx0 hx1 ψ
  have h2 := schwinger_integral_eq (by linarith : 0 < 1 - x) (by linarith : 1 - x < 1)
    (rawFourierSchwartz ψ)
  have hch : ∫ t in Ioi (0 : ℝ), ((t ^ (x / 2 - 1) : ℝ) : ℂ) *
      ∫ ξ : ℝ, ((Real.exp (-(t * ξ ^ 2 / 2)) : ℝ) : ℂ) * ψ ξ =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ r in Ioi (0 : ℝ), ((r ^ ((1 - x) / 2 - 1) : ℝ) : ℂ) *
          ∫ s : ℝ, ((Real.exp (-(r * s ^ 2 / 2)) : ℝ) : ℂ) * rawFourierSchwartz ψ s := by
    have hsub1 : ∫ t in Ioi (0 : ℝ), ((t ^ (x / 2 - 1) : ℝ) : ℂ) *
        ∫ ξ : ℝ, ((Real.exp (-(t * ξ ^ 2 / 2)) : ℝ) : ℂ) * ψ ξ =
        ∫ t in Ioi (0 : ℝ), ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          (((t ^ (x / 2 - 1) * (Real.sqrt t)⁻¹ : ℝ) : ℂ) *
            ∫ s : ℝ, ((Real.exp (-s ^ 2 / (2 * t)) : ℝ) : ℂ) * rawFourierSchwartz ψ s) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [gaussian_fourier_slice (mem_Ioi.mp ht) ψ,
          Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) t, Complex.ofReal_mul, mul_inv]
        push_cast; ring
    rw [hsub1, integral_const_mul]; congr 1
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun r (hr : 0 < r) ↦ (hasDerivAt_inv hr.ne').hasDerivWithinAt)
      (fun _ _ _ _ h ↦ inv_inj.mp h)
      (fun t : ℝ ↦ ((t ^ (x / 2 - 1) * (Real.sqrt t)⁻¹ : ℝ) : ℂ) *
        ∫ s : ℝ, ((Real.exp (-s ^ 2 / (2 * t)) : ℝ) : ℂ) * rawFourierSchwartz ψ s)
    rw [show (fun r : ℝ ↦ r⁻¹) '' Ioi (0 : ℝ) = Ioi 0 by
      ext t
      exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ inv_pos.mpr hr, fun ht ↦ ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩⟩]
      at hcov
    rw [hcov]; refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hrp : 0 < r := mem_Ioi.mp hr
    rw [Complex.real_smul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hrp)),
      ← mul_assoc, ← Complex.ofReal_mul,
      show (r ^ 2)⁻¹ * ((r⁻¹) ^ (x / 2 - 1) * (Real.sqrt r⁻¹)⁻¹) = r ^ ((1 - x) / 2 - 1) by
        rw [Real.sqrt_inv, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast r 2,
          ← Real.rpow_neg hrp.le, Real.inv_rpow hrp.le, ← Real.rpow_neg hrp.le,
          ← Real.rpow_add hrp, ← Real.rpow_add hrp]; congr 1; push_cast; ring,
      show (∫ s : ℝ, ((Real.exp (-s ^ 2 / (2 * r⁻¹)) : ℝ) : ℂ) * rawFourierSchwartz ψ s) =
          ∫ s : ℝ, ((Real.exp (-(r * s ^ 2 / 2)) : ℝ) : ℂ) * rawFourierSchwartz ψ s from
        integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
          dsimp only; rw [show -s ^ 2 / (2 * r⁻¹) = -(r * s ^ 2 / 2) by field_simp])]
  rw [hch, h2] at h1
  rw [homPlus_apply_of_re_pos (by simpa using hx0),
    homPlus_apply_of_re_pos (by simpa using sub_pos.mpr hx1), homFactor_def, homFactor_def]
  have hfac_real : ∀ u : ℝ, (2 : ℂ) ^ (-(u : ℂ) / 2) * (Complex.Gamma ((u : ℂ) / 2))⁻¹ =
      (((2 : ℝ) ^ (u / 2) : ℝ) : ℂ)⁻¹ * (Real.Gamma (u / 2) : ℂ)⁻¹ := fun u ↦ by
    rw [← show ((2 : ℝ) : ℂ) = 2 by norm_num, neg_div, Complex.cpow_neg,
      ← Complex.ofReal_div, ← Complex.ofReal_cpow zero_le_two, Complex.Gamma_ofReal]
  rw [hfac_real x, hfac_real (1 - x),
    show (∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ ((x : ℂ) - 1) * rawFourierSchwartz ψ s) =
      ∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ (((1 - (1 - x) : ℝ) : ℂ) - 1) * rawFourierSchwartz ψ s by
        congr 1; ext s; congr 2; push_cast; ring]
  have h1' := congrArg (· * (Real.sqrt (2 * Real.pi) : ℂ)) h1
  rw [Complex.ofReal_mul, Complex.ofReal_mul] at h1'
  field_simp [Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two (x / 2)).ne',
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two ((1 - x) / 2)).ne',
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (half_pos hx0)).ne',
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hx1))).ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))] at h1' ⊢
  exact h1'

private lemma homPlus_eq_inv_fourier_strip {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1)
    (ϕ : 𝓢(ℝ, ℂ)) : homPlus z ϕ =
      (Real.sqrt (2 * Real.pi) : ℂ) * homPlus (1 - z) (rawFourierInvSchwartz ϕ) := by
  let ψ := rawFourierInvSchwartz ϕ
  let S : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 1}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hS_conv : Convex ℝ S := (convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reCLM.toLinearMap
  let f : ℂ → ℂ := fun w ↦ homPlus w (rawFourierSchwartz ψ)
  let g : ℂ → ℂ := fun w ↦ (Real.sqrt (2 * Real.pi) : ℂ) * homPlus (1 - w) ψ
  have hf : AnalyticOnNhd ℂ f S :=
    ((differentiableOn_homPlus _).mono (fun _ (hw : _ ∈ S) ↦ hw.1)).analyticOnNhd hS_open
  have hg : AnalyticOnNhd ℂ g S :=
    ((differentiableOn_const _).mul ((differentiableOn_homPlus ψ).comp
      ((differentiable_const 1).sub differentiable_id).differentiableOn fun w (hw : w ∈ S) ↦ by
        change 0 < (1 - w).re; simp only [Complex.sub_re, Complex.one_re]; linarith [hw.2])
      ).analyticOnNhd hS_open
  let zn : ℕ → ℂ := fun n ↦ 1 / 2 + ((1 / ((n : ℝ) + 4) : ℝ) : ℂ)
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have htend : Tendsto zn atTop (𝓝[≠] (1 / 2 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [zn] using
        tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp h0),
      Filter.Eventually.of_forall fun n ↦ by
        simp only [zn, mem_compl_iff, mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
        exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 4)).ne'⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 / 2 : ℂ), f w = g w := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend hU)
    have h1 : (1 / 2 : ℝ) + 1 / ((N : ℝ) + 4) < 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) N, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (by linarith [Nat.cast_nonneg (α := ℝ) N] : (4 : ℝ) ≤ (N : ℝ) + 4)]
    have hzn : zn N = (((1 / 2 : ℝ) + 1 / ((N : ℝ) + 4) : ℝ) : ℂ) := by simp [zn]
    exact ⟨zn N, hN N le_rfl,
      by simpa [f, g, hzn] using homPlus_rawFourierSchwartz_real (by positivity) h1 ψ⟩
  simpa [f, g, ψ, rawFourierSchwartz_rawFourierInvSchwartz] using
    hf.eqOn_of_preconnected_of_frequently_eq hg hS_conv.isPreconnected
      (by simp [S]; norm_num) hfreq ⟨hz0, hz1⟩

end SchwingerIdentity

section GlobalDistribution

private noncomputable def homMinus (z : ℂ) : 𝓢'(ℝ, ℂ) :=
  (Real.sqrt (2 * Real.pi) : ℂ) •
    PointwiseConvergenceCLM.precomp ℂ rawFourierInvSchwartz (homPlus (1 - z))

private lemma homMinus_apply (z : ℂ) (ϕ : 𝓢(ℝ, ℂ)) :
    homMinus z ϕ =
      (Real.sqrt (2 * Real.pi) : ℂ) * homPlus (1 - z) (rawFourierInvSchwartz ϕ) := rfl

private lemma differentiableOn_homMinus (ϕ : 𝓢(ℝ, ℂ)) :
    DifferentiableOn ℂ (fun z ↦ homMinus z ϕ) {z : ℂ | z.re < 1} :=
  (differentiableOn_const _).mul ((differentiableOn_homPlus _).comp
    ((differentiable_const 1).sub differentiable_id).differentiableOn
    fun z hz ↦ by simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.one_re] at hz ⊢; linarith)

/-- The Gelfand–Shilov entire family of homogeneous tempered distributions
$I_z = 2^{-z/2} \Gamma(z/2)^{-1} |s|^{z-1} \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$. -/
noncomputable def homDist (z : ℂ) : 𝓢'(ℝ, ℂ) :=
  if 1 / 2 ≤ z.re then homPlus z else homMinus z

private lemma homDist_eq_homPlus {z : ℂ} (hz : 0 < z.re) : homDist z = homPlus z := by
  unfold homDist; split_ifs; · rfl
  · ext ϕ; exact (homPlus_eq_inv_fourier_strip hz (by linarith) ϕ).symm

private lemma homDist_eq_homMinus {z : ℂ} (hz : z.re < 1) : homDist z = homMinus z := by
  unfold homDist; split_ifs; · ext ϕ; exact homPlus_eq_inv_fourier_strip (by linarith) hz ϕ
  · rfl

/-- Explicit integral formula for `homDist z` on the right half-plane $\mathrm{Re}(z) > 0$. -/
theorem homDist_apply_of_re_pos {z : ℂ} (hz : 0 < z.re) (ϕ : 𝓢(ℝ, ℂ)) :
    homDist z ϕ = homFactor z * ∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ (z - 1) * ϕ s := by
  rw [homDist_eq_homPlus hz, homPlus_apply_of_re_pos hz]

/-- Functional Fourier-inversion equation for `homDist` on all of $\mathbb{C}$:
$I_z(\phi) = \sqrt{2\pi}\, I_{1 - z}(\mathcal{F}_{\mathrm{raw}}^{-1} \phi)$. -/
theorem homDist_eq_inv_fourier (z : ℂ) (ϕ : 𝓢(ℝ, ℂ)) :
    homDist z ϕ = (Real.sqrt (2 * Real.pi) : ℂ) * homDist (1 - z) (rawFourierInvSchwartz ϕ) := by
  rcases lt_or_ge z.re 1 with hz | hz
  · rw [homDist_eq_homMinus hz, homMinus_apply,
      homDist_eq_homPlus (by simp; linarith : 0 < (1 - z).re)]
  · have hz_pos : 0 < z.re := by linarith
    rw [homDist_eq_homMinus (by simp; linarith : (1 - z).re < 1), homMinus_apply, sub_sub_cancel,
      homDist_eq_homPlus hz_pos, show rawFourierInvSchwartz (rawFourierInvSchwartz ϕ) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (LinearIsometryEquiv.neg ℝ (E := ℝ)) ϕ by
        rw [rawFourierInvSchwartz_eq_smul_neg_rawFourierSchwartz,
          rawFourierSchwartz_rawFourierInvSchwartz],
      map_smul, homPlus_negSchwartz hz_pos, smul_eq_mul, ← mul_assoc, ← mul_assoc,
      show (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) *
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), ← Complex.ofReal_mul,
            mul_inv_cancel₀ (by positivity), Complex.ofReal_one], one_mul]

/-- Angular Fourier transform identity $\widehat{I_z} = \sqrt{2\pi}\, I_{1 - z}$:
$I_z(\mathcal{F}_{\mathrm{raw}} \phi) = \sqrt{2\pi}\, I_{1 - z}(\phi)$. -/
theorem homDist_rawFourierSchwartz (z : ℂ) (ϕ : 𝓢(ℝ, ℂ)) :
    homDist z (rawFourierSchwartz ϕ) = (Real.sqrt (2 * Real.pi) : ℂ) * homDist (1 - z) ϕ := by
  rw [homDist_eq_inv_fourier, rawFourierInvSchwartz_rawFourierSchwartz]

/-- Entire analyticity of $z \mapsto I_z(\phi)$ on $\mathbb{C}$ for every
$\phi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem differentiable_homDist_apply (ϕ : 𝓢(ℝ, ℂ)) :
    Differentiable ℂ (fun z ↦ homDist z ϕ) := fun z₀ ↦ by
  rcases lt_or_ge 0 z₀.re with hz₀ | hz₀
  · refine ((differentiableOn_homPlus ϕ z₀ hz₀).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀] with z hz
    exact congrArg (· ϕ) (homDist_eq_homPlus hz)
  · have hz₀' : z₀.re < 1 := by linarith
    refine ((differentiableOn_homMinus ϕ z₀ hz₀').differentiableAt
      ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz₀')).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz₀'] with z hz
    exact congrArg (· ϕ) (homDist_eq_homMinus hz)

/-- Specialization $I_0 = \delta_0$: `homDist 0 ϕ = ϕ 0`. -/
@[simp] theorem homDist_zero (ϕ : 𝓢(ℝ, ℂ)) : homDist 0 ϕ = ϕ 0 := by
  rw [homDist_eq_inv_fourier, sub_zero, homDist_apply_of_re_pos (by simp : 0 < (1 : ℂ).re),
    homFactor_def]
  have hfac : (Real.sqrt (2 * Real.pi) : ℂ) * ((2 : ℂ) ^ (-(1 : ℂ) / 2) *
      (Complex.Gamma ((1 : ℂ) / 2))⁻¹) = 1 := by
    rw [Complex.Gamma_one_half_eq, neg_div, Complex.cpow_neg,
      show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num, ← show ((2 : ℝ) : ℂ) = 2 by norm_num,
      ← Complex.ofReal_cpow zero_le_two, ← Complex.ofReal_cpow Real.pi_pos.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← mul_inv, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (by positivity)]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))
  have h0 := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f 0) (rawFourierSchwartz_rawFourierInvSchwartz ϕ)
  rw [rawFourierSchwartz_apply, rawFourier_def] at h0
  rw [show (∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ ((1 : ℂ) - 1) * rawFourierInvSchwartz ϕ s) = ϕ 0 by
    simpa [sub_self, Complex.cpow_zero] using h0, ← mul_assoc, hfac, one_mul]

/-- Distributional equality $I_0 = \delta_0$ in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$. -/
theorem homDist_zero_eq_delta : homDist 0 = TemperedDistribution.delta (0 : ℝ) := by ext ϕ; simp

/-- Vertical-strip exponential growth bound for `homDist z ϕ` in terms of `Real.exp (π * |z.im|)`
and finitely many Schwartz seminorms of $\phi$. -/
theorem homDist_strip_growth (a b : ℝ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ∀ ϕ : 𝓢(ℝ, ℂ),
        ‖homDist z ϕ‖ ≤ C * Real.exp (Real.pi * |z.im|) *
          s.sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) ϕ := by
  let B : ℝ := max (max b (1 - a)) 1
  obtain ⟨K, hK⟩ := exists_nat_gt B
  obtain ⟨Bf, hBf, hfac⟩ := norm_homFactor_le_exp_strip (1 / 2) B
  let I : ℝ := ∫ s : ℝ, domKernel (1 / 2) B K s
  have hI : 0 ≤ I := integral_nonneg (domKernel_nonneg _ _ _)
  let q_plus : Seminorm ℂ 𝓢(ℝ, ℂ) := SchwartzMap.seminorm ℂ 0 0 + SchwartzMap.seminorm ℂ K 0
  obtain ⟨s₁, C₁, _, hC₁⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ)
    (q_plus.comp rawFourierInvSchwartz.toLinearMap)
    ((((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (0, 0)).add
      ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (K, 0))).comp
      rawFourierInvSchwartz.continuous)
  let s : Finset (ℕ × ℕ) := insert (0, 0) (insert (K, 0) s₁)
  let C : ℝ := max (2 * (Bf * I)) (Real.sqrt (2 * Real.pi) * (Bf * I * (C₁ : ℝ)))
  let f₀ : ℕ × ℕ → Seminorm ℂ 𝓢(ℝ, ℂ) := fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2
  refine ⟨s, C, le_trans (by positivity) (le_max_left _ _), fun z hza hzb ϕ ↦ ?_⟩
  have hbound_plus : ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ B → ∀ ψ : 𝓢(ℝ, ℂ),
      ‖homPlus w ψ‖ ≤ (Bf * I) * Real.exp (Real.pi * |w.im|) * q_plus ψ := fun w hw1 hw2 ψ ↦ by
    rw [homPlus_apply_of_re_pos (by linarith), norm_mul,
      show (Bf * I) * Real.exp (Real.pi * |w.im|) * q_plus ψ =
        (Bf * Real.exp (Real.pi * |w.im|)) * (I * q_plus ψ) by ring]
    exact mul_le_mul (hfac w hw1 hw2)
      (norm_integral_homKer_mul_le (by norm_num : (0 : ℝ) < 1 / 2) hK hw1 hw2 ψ)
      (norm_nonneg _) (by positivity)
  by_cases hz : 1 / 2 ≤ z.re
  · rw [homDist_eq_homPlus (by linarith)]
    have h0 : f₀ (0, 0) ϕ ≤ s.sup f₀ ϕ :=
      (Finset.le_sup (f := f₀) (Finset.mem_insert_self _ _) : f₀ (0, 0) ≤ s.sup f₀) ϕ
    have hK_le : f₀ (K, 0) ϕ ≤ s.sup f₀ ϕ :=
      (Finset.le_sup (f := f₀) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) :
        f₀ (K, 0) ≤ s.sup f₀) ϕ
    have hq_le : q_plus ϕ ≤ 2 * s.sup f₀ ϕ := by
      change SchwartzMap.seminorm ℂ 0 0 ϕ + SchwartzMap.seminorm ℂ K 0 ϕ ≤ _; linarith
    exact ((hbound_plus z hz
        (hzb.trans ((le_max_left b (1 - a)).trans (le_max_left _ _))) ϕ).trans
      (mul_le_mul_of_nonneg_left hq_le (by positivity))).trans
      (by rw [show Bf * I * Real.exp (Real.pi * |z.im|) * (2 * s.sup f₀ ϕ) =
            (2 * (Bf * I)) * Real.exp (Real.pi * |z.im|) * s.sup f₀ ϕ by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (apply_nonneg _ _))
  · rw [homDist_eq_homMinus (by linarith), homMinus_apply, norm_mul,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hs₁ : s₁.sup (schwartzSeminormFamily ℂ ℝ ℂ) ϕ ≤ s.sup f₀ ϕ :=
      (Finset.sup_le fun p hp ↦ by
        rw [SchwartzMap.schwartzSeminormFamily_apply]
        exact Finset.le_sup (f := f₀) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)) :
          s₁.sup (schwartzSeminormFamily ℂ ℝ ℂ) ≤ s.sup f₀) ϕ
    have hstep := (mul_le_mul_of_nonneg_left (hbound_plus (1 - z) (by simp; linarith)
      ((show (1 - z).re ≤ 1 - a by simp; linarith).trans
        ((le_max_right b (1 - a)).trans (le_max_left _ _))) _)
      (Real.sqrt_nonneg (2 * Real.pi))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((hC₁ ϕ).trans (mul_le_mul_of_nonneg_left hs₁ C₁.coe_nonneg)) (by positivity))
        (Real.sqrt_nonneg (2 * Real.pi)))
    rw [show |(1 - z).im| = |z.im| by simp,
      show Real.sqrt (2 * Real.pi) * (Bf * I * Real.exp (Real.pi * |z.im|) *
        ((C₁ : ℝ) * s.sup f₀ ϕ)) = (Real.sqrt (2 * Real.pi) * (Bf * I * (C₁ : ℝ))) *
          Real.exp (Real.pi * |z.im|) * s.sup f₀ ϕ by ring] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (apply_nonneg _ _))

/-- Restriction of a Schwartz function on $\mathbb{R}^{2n} \times \mathbb{R}$ to the central
vertical fiber $\{0\} \times \mathbb{R}$. -/
noncomputable def sliceZeroSchwartz (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin (2 * n)) × ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.sliceRightCLM ℂ (0 : EuclideanSpace ℝ (Fin (2 * n)))

@[simp] theorem sliceZeroSchwartz_apply (n : ℕ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin (2 * n)) × ℝ, ℂ)) (t : ℝ) :
    sliceZeroSchwartz n ψ t = ψ (0, t) := by simp [sliceZeroSchwartz]

/-- The tensor-product tempered distribution $U_z = \delta_{\mathbb{R}^{2n}} \otimes I_z$
on $\mathbb{R}^{2n} \times \mathbb{R}$. -/
noncomputable def centralDist (n : ℕ) (z : ℂ) :
    𝓢'(EuclideanSpace ℝ (Fin (2 * n)) × ℝ, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (sliceZeroSchwartz n) (homDist z)

@[simp] theorem centralDist_apply (n : ℕ) (z : ℂ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin (2 * n)) × ℝ, ℂ)) :
    centralDist n z ψ = homDist z (sliceZeroSchwartz n ψ) := by
  rw [centralDist, PointwiseConvergenceCLM.precomp_apply]
  exact ContinuousLinearMap.comp_apply _ _ _

/-- Explicit integral evaluation of `centralDist n z` for $\mathrm{Re}(z) > 0$. -/
theorem centralDist_apply_of_re_pos (n : ℕ) {z : ℂ} (hz : 0 < z.re)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin (2 * n)) × ℝ, ℂ)) :
    centralDist n z ψ = homFactor z * ∫ s : ℝ, ((|s| : ℝ) : ℂ) ^ (z - 1) * ψ (0, s) := by
  simp [homDist_apply_of_re_pos hz]

/-- Entire analyticity of $z \mapsto U_z(\psi)$ for every
$\psi \in \mathcal{S}(\mathbb{R}^{2n} \times \mathbb{R}, \mathbb{C})$. -/
theorem differentiable_centralDist_apply (n : ℕ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin (2 * n)) × ℝ, ℂ)) :
    Differentiable ℂ (fun z ↦ centralDist n z ψ) :=
  differentiable_homDist_apply (sliceZeroSchwartz n ψ)

/-- Evaluation $U_0(\psi) = \psi(0, 0)$ at $z = 0$. -/
theorem centralDist_zero (n : ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin (2 * n)) × ℝ, ℂ)) :
    centralDist n 0 ψ = ψ (0, 0) := by simp

/-- Distributional identity $U_0 = \delta_{(0, 0)}$. -/
theorem centralDist_zero_eq_delta (n : ℕ) :
    centralDist n 0 = TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin (2 * n)) × ℝ) := by
  ext ψ; simp; rfl

end GlobalDistribution

end Papers.arxiv_2001_06936
