module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisiana X. Cundin, "General Solution For
   Generalised Newell-Whitehead-Segel Equations", arXiv:2008.01726 (v1),
   https://arxiv.org/abs/2008.01726v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2008_01726.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.Order.Field

/-!
# Appendix Convolution Theorems and Resolvent Fourier Pairs

Formalizes the convolution differentiation rules, iterated convolution Fourier theorem, Green's
heat kernel PDE and Fourier transform, Yukawa resolvent Fourier pair, and complementary-error
heat-resolvent kernel for Luisiana X. Cundin, *General Solution For Generalised
Newell-Whitehead-Segel Equations* (`arXiv:2008.01726v1`), under standard Lean axioms.

## Main declarations

- `heatKernel_solves_heat_eq`, `heatKernelFourier_ode`, `fourier_heatKernel`: Heat equation,
  frequency ODE, and spatial Fourier transform of `heatKernel`.
- `deriv_convolution_param`, `deriv_convolution_left`, `deriv_convolution_right`,
  `deriv_deriv_convolution_left`: Parametric and spatial convolution differentiation rules.
- `fourier_convolution`, `fourier_iteratedConv`: Binary and iterated convolution theorem.
- `yukawaKernel`, `fourier_yukawaKernel`, `erfcResolventKernel`,
  `erfcResolventKernel_solves_heat_eq`, `erfcResolventKernel_tendsto_yukawa`,
  `fourier_erfcResolventKernel`: Yukawa and `erfc` heat-resolvent kernels.

## Source correspondence

Corresponds to `2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`
(`arXiv:2008.01726v1`), Section 1 (lines 229–232) and Appendix  (lines
1027–1095: , , , and the Formulae table).
-/

namespace Papers.arxiv_2008_01726

open MeasureTheory Filter Set Real
open scoped NNReal Topology FourierTransform Convolution

public section

/-! ### Part 1: Heat kernel PDE and spatial Fourier transform -/

/-- Integrability of the one-dimensional heat kernel with respect to Lebesgue measure. -/
theorem integrable_heatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Integrable (fun x ↦ heatKernel D x t) := by
  rw [funext (heatKernel_eq_gaussianPDFReal hD ht)]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 ⟨2 * D * t, by positivity⟩

/-- Temporal derivative of the one-dimensional heat kernel for `0 < D` and `0 < t`. -/
theorem hasDerivAt_heatKernel_t {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ ↦ heatKernel D x τ)
      ((x ^ 2 - 2 * D * t) / (4 * D * t ^ 2) * heatKernel D x t) t := by
  have h4πDt : 0 < 4 * π * D * t := by positivity
  have ha : HasDerivAt (fun τ ↦ 4 * π * D * τ) (4 * π * D) t := by
    simpa using (hasDerivAt_id' t).const_mul (4 * π * D)
  have h1 : HasDerivAt (fun τ ↦ (√(4 * π * D * τ))⁻¹)
      (-(4 * π * D / (2 * √(4 * π * D * t))) / (√(4 * π * D * t)) ^ 2) t :=
    (ha.sqrt h4πDt.ne').fun_inv (by positivity)
  have hb : HasDerivAt (fun τ ↦ -x ^ 2 / (4 * D * τ)) (x ^ 2 / (4 * D * t ^ 2)) t := by
    convert (hasDerivAt_inv ht.ne').const_mul (-x ^ 2 / (4 * D)) using 1
    · ext τ; ring
    · field_simp
  convert h1.mul hb.exp using 1
  · ext τ; rfl
  · rw [heatKernel_apply, Real.sq_sqrt h4πDt.le]
    have hπ := Real.pi_ne_zero; have hD' := hD.ne'; have ht' := ht.ne'; field_simp; ring

/-- First spatial derivative of the one-dimensional heat kernel for `0 < D` and `0 < t`. -/
theorem hasDerivAt_heatKernel_x {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun ξ ↦ heatKernel D ξ t) (-x / (2 * D * t) * heatKernel D x t) x := by
  have hp : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hq : HasDerivAt (fun ξ ↦ -ξ ^ 2 / (4 * D * t)) (-2 * x / (4 * D * t)) x := by
    convert hp.neg.div_const (4 * D * t) using 1; ring
  convert hq.exp.const_mul (√(4 * π * D * t))⁻¹ using 1
  · ext ξ; rfl
  · rw [heatKernel_apply]; have hD' := hD.ne'; have ht' := ht.ne'; field_simp; ring

/-- Second spatial derivative of the one-dimensional heat kernel for `0 < D` and `0 < t`. -/
theorem hasDerivAt_heatKernel_xx {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (deriv (fun ξ ↦ heatKernel D ξ t))
      ((x ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2) * heatKernel D x t) x := by
  rw [show deriv (fun ξ ↦ heatKernel D ξ t) = fun ξ ↦ -ξ / (2 * D * t) * heatKernel D ξ t from
    funext fun ξ ↦ (hasDerivAt_heatKernel_x hD ht ξ).deriv]
  have hlin : HasDerivAt (fun ξ ↦ -ξ / (2 * D * t)) (-1 / (2 * D * t)) x := by
    simpa [neg_div] using (hasDerivAt_id' x).neg.div_const (2 * D * t)
  convert hlin.mul (hasDerivAt_heatKernel_x hD ht x) using 1
  have hD' := hD.ne'; have ht' := ht.ne'; field_simp; ring

/-- Green's heat kernel satisfies the homogeneous one-dimensional heat equation
`∂_t G(x, t) - D ∂_x^2 G(x, t) = 0` for `0 < D` and `0 < t`. -/
theorem heatKernel_solves_heat_eq {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    deriv (fun τ ↦ heatKernel D x τ) t -
      D * deriv (deriv (fun ξ ↦ heatKernel D ξ t)) x = 0 := by
  rw [(hasDerivAt_heatKernel_t hD ht x).deriv, (hasDerivAt_heatKernel_xx hD ht x).deriv]
  have hD' := hD.ne'; have ht' := ht.ne'; field_simp; ring

/-- Temporal derivative of `heatKernelFourier`. -/
theorem hasDerivAt_heatKernelFourier_t (D s t : ℝ) :
    HasDerivAt (fun τ ↦ heatKernelFourier D s τ)
      (-D * (2 * π * s) ^ 2 * heatKernelFourier D s t) t := by
  rw [funext (heatKernelFourier_apply D s)]
  have hlin : HasDerivAt (fun τ ↦ -D * (2 * π * s) ^ 2 * τ) (-D * (2 * π * s) ^ 2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-D * (2 * π * s) ^ 2)
  convert hlin.exp using 1; dsimp only; rw [mul_comm]

/-- Frequency-space ordinary differential equation satisfied by `heatKernelFourier`. -/
theorem heatKernelFourier_ode (D s t : ℝ) :
    deriv (fun τ ↦ heatKernelFourier D s τ) t +
      D * (2 * π * s) ^ 2 * heatKernelFourier D s t = 0 := by
  rw [(hasDerivAt_heatKernelFourier_t D s t).deriv]; ring

/-- Spatial Fourier transform of the one-dimensional heat kernel in Bracewell's convention. -/
theorem fourier_heatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (s : ℝ) :
    𝓕 (fun x ↦ (heatKernel D x t : ℂ)) s = (heatKernelFourier D s t : ℂ) := by
  let b₀ : ℝ := (4 * π * D * t)⁻¹
  have hb₀_pos : 0 < b₀ := by positivity
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hD' := Complex.ofReal_ne_zero.mpr hD.ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  have h_fun : (fun x : ℝ ↦ (heatKernel D x t : ℂ)) =
      (((√(4 * π * D * t))⁻¹ : ℝ) : ℂ) •
        fun x : ℝ ↦ Complex.exp (-(π : ℂ) * (b₀ : ℂ) * (x : ℂ) ^ 2) := by
    ext x; rw [Pi.smul_apply, smul_eq_mul, heatKernel_apply, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2; simp only [b₀]; push_cast; field_simp
  have h_smul : 𝓕 ((((√(4 * π * D * t))⁻¹ : ℝ) : ℂ) •
      fun x : ℝ ↦ Complex.exp (-(π : ℂ) * (b₀ : ℂ) * (x : ℂ) ^ 2)) s =
      (((√(4 * π * D * t))⁻¹ : ℝ) : ℂ) *
        (𝓕 fun x : ℝ ↦ Complex.exp (-(π : ℂ) * (b₀ : ℂ) * (x : ℂ) ^ 2)) s := by
    change VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) _ s = _
    rw [VectorFourier.fourierIntegral_const_smul, Pi.smul_apply, smul_eq_mul]; rfl
  rw [h_fun, h_smul, fourier_gaussian_pi (by simpa using hb₀_pos)]
  have h_cpow : (b₀ : ℂ) ^ (1 / 2 : ℂ) = (((√(4 * π * D * t))⁻¹ : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hb₀_pos.le (1 / 2 : ℝ), ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  rw [h_cpow, heatKernelFourier_apply, Complex.ofReal_exp, ← mul_assoc,
    mul_one_div_cancel (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul]
  congr 1; simp only [b₀]; push_cast; field_simp; ring

/-! ### Part 2: Differentiation of a convolution with respect to an independent parameter -/

private theorem convolution_mul_comm (f₁ f₂ : ℝ → ℂ) :
    MeasureTheory.convolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume =
      MeasureTheory.convolution f₂ f₁ (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume :=
  MeasureTheory.convolution_symm (ContinuousLinearMap.mul ℝ ℂ) (by ext a b; exact mul_comm b a)

/-- Differentiation of a spatial convolution with respect to an independent temporal parameter
distributes over the two factors via the product rule. -/
theorem deriv_convolution_param {G f : ℝ → ℝ → ℂ} {s : Set ℝ} {bound : ℝ → ℝ} {x t : ℝ}
    (hs : s ∈ 𝓝 t) (hG_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun ξ ↦ G ξ τ) volume)
    (hf_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun ξ ↦ f ξ τ) volume)
    (hGf_int : Integrable (fun ξ ↦ G ξ t * f (x - ξ) t) volume)
    (hG'_meas : AEStronglyMeasurable (fun ξ ↦ deriv (fun τ ↦ G ξ τ) t) volume)
    (hf'_meas : AEStronglyMeasurable (fun ξ ↦ deriv (fun τ ↦ f ξ τ) t) volume)
    (hG_diff : ∀ ξ, ∀ τ ∈ s, DifferentiableAt ℝ (fun τ ↦ G ξ τ) τ)
    (hf_diff : ∀ ξ, ∀ τ ∈ s, DifferentiableAt ℝ (fun τ ↦ f ξ τ) τ)
    (h_bound : ∀ᵐ ξ ∂volume, ∀ τ ∈ s,
      ‖deriv (fun τ ↦ G ξ τ) τ * f (x - ξ) τ‖ +
        ‖G ξ τ * deriv (fun τ ↦ f (x - ξ) τ) τ‖ ≤ bound ξ)
    (hbound_int : Integrable bound volume) :
    deriv (fun τ ↦ (MeasureTheory.convolution (fun ξ ↦ G ξ τ) (fun ξ ↦ f ξ τ)
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x) t =
      (MeasureTheory.convolution (fun ξ ↦ deriv (fun τ ↦ G ξ τ) t) (fun ξ ↦ f ξ t)
          (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x +
        (MeasureTheory.convolution (fun ξ ↦ G ξ t) (fun ξ ↦ deriv (fun τ ↦ f ξ τ) t)
          (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x := by
  refine HasDerivAt.deriv ?_
  have ht_mem : t ∈ s := mem_of_mem_nhds hs
  have hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun ξ ↦ G ξ τ * f (x - ξ) τ) volume := by
    filter_upwards [hG_meas, hf_meas] with τ hGτ hfτ
    exact hGτ.convolution_integrand_snd (ContinuousLinearMap.mul ℝ ℂ) hfτ x
  have hA_meas :=
    hG'_meas.convolution_integrand_snd (ContinuousLinearMap.mul ℝ ℂ) hf_meas.self_of_nhds x
  have hB_meas :=
    hG_meas.self_of_nhds.convolution_integrand_snd (ContinuousLinearMap.mul ℝ ℂ) hf'_meas x
  have hA_int : Integrable (fun ξ ↦ deriv (fun τ ↦ G ξ τ) t * f (x - ξ) t) volume :=
    hbound_int.mono' hA_meas (by
      filter_upwards [h_bound] with ξ hξ
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hξ t ht_mem))
  have hB_int : Integrable (fun ξ ↦ G ξ t * deriv (fun τ ↦ f (x - ξ) τ) t) volume :=
    hbound_int.mono' hB_meas (by
      filter_upwards [h_bound] with ξ hξ
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hξ t ht_mem))
  have h_dom : ∀ᵐ ξ ∂volume, ∀ τ ∈ s,
      ‖deriv (fun τ ↦ G ξ τ) τ * f (x - ξ) τ +
        G ξ τ * deriv (fun τ ↦ f (x - ξ) τ) τ‖ ≤ bound ξ := by
    filter_upwards [h_bound] with ξ hξ τ hτ; exact (norm_add_le _ _).trans (hξ τ hτ)
  have h_pt : ∀ᵐ ξ ∂volume, ∀ τ ∈ s, HasDerivAt (fun τ ↦ G ξ τ * f (x - ξ) τ)
      (deriv (fun τ ↦ G ξ τ) τ * f (x - ξ) τ + G ξ τ * deriv (fun τ ↦ f (x - ξ) τ) τ) τ :=
    Filter.Eventually.of_forall fun ξ τ hτ ↦
      (hG_diff ξ τ hτ).hasDerivAt.mul (hf_diff (x - ξ) τ hτ).hasDerivAt
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hGf_int
    (hA_meas.add hB_meas) h_dom hbound_int h_pt
  rwa [MeasureTheory.integral_add hA_int hB_int] at hderiv

/-! ### Part 3: Differentiation of a convolution with respect to the spatial variable -/

/-- Spatial derivative of a convolution placed onto the left factor. -/
theorem deriv_convolution_left {G f : ℝ → ℂ} (hG : ContDiff ℝ 1 G)
    (hG₀ : ∃ C, ∀ y, ‖G y‖ ≤ C) (hG₁ : ∃ C, ∀ y, ‖deriv G y‖ ≤ C)
    (hf : Integrable f volume) (x : ℝ) :
    deriv (MeasureTheory.convolution G f (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x =
      (MeasureTheory.convolution (deriv G) f
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x := by
  refine HasDerivAt.deriv ?_
  obtain ⟨C₀, hC₀⟩ := hG₀; obtain ⟨C₁, hC₁⟩ := hG₁
  have hG_cont := hG.continuous; have hG'_cont := hG.continuous_deriv le_rfl
  have hG_diff := hG.differentiable one_ne_zero
  have hconv_eq : MeasureTheory.convolution G f (ContinuousLinearMap.mul ℝ ℂ)
      MeasureTheory.volume = fun y ↦ ∫ ξ, G (y - ξ) * f ξ :=
    funext fun _ ↦ MeasureTheory.convolution_eq_swap (ContinuousLinearMap.mul ℝ ℂ)
  rw [hconv_eq, MeasureTheory.convolution_eq_swap (ContinuousLinearMap.mul ℝ ℂ)]
  change HasDerivAt (fun y ↦ ∫ ξ, G (y - ξ) * f ξ) (∫ ξ, deriv G (x - ξ) * f ξ) x
  have h_meas_at : ∀ y, AEStronglyMeasurable (fun ξ ↦ G (y - ξ) * f ξ) volume := fun y ↦
    ((hG_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hF_int : Integrable (fun ξ ↦ G (x - ξ) * f ξ) volume :=
    (hf.norm.const_mul C₀).mono' (h_meas_at x) (Filter.Eventually.of_forall fun ξ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC₀ (x - ξ)) (norm_nonneg _))
  have hF'_meas : AEStronglyMeasurable (fun ξ ↦ deriv G (x - ξ) * f ξ) volume :=
    ((hG'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have h_bound : ∀ᵐ ξ ∂volume, ∀ y ∈ (Set.univ : Set ℝ),
      ‖deriv G (y - ξ) * f ξ‖ ≤ C₁ * ‖f ξ‖ :=
    Filter.Eventually.of_forall fun ξ y _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC₁ (y - ξ)) (norm_nonneg _)
  have h_diff : ∀ᵐ ξ ∂volume, ∀ y ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun y ↦ G (y - ξ) * f ξ) (deriv G (y - ξ) * f ξ) y :=
    Filter.Eventually.of_forall fun ξ y _ ↦ by
      have hsub : HasDerivAt (fun z ↦ z - ξ) 1 y := by simpa using (hasDerivAt_id' y).sub_const ξ
      have hcomp : HasDerivAt (fun z ↦ G (z - ξ)) (deriv G (y - ξ)) y := by
        simpa [Function.comp_def] using (hG_diff (y - ξ)).hasDerivAt.scomp y hsub
      exact hcomp.mul_const (f ξ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Filter.Eventually.of_forall h_meas_at) hF_int hF'_meas h_bound
    (hf.norm.const_mul C₁) h_diff).2

/-- Spatial derivative of a convolution placed onto the right factor. -/
theorem deriv_convolution_right {G f : ℝ → ℂ} (hG : Integrable G volume)
    (hf : ContDiff ℝ 1 f) (hf₀ : ∃ C, ∀ y, ‖f y‖ ≤ C) (hf₁ : ∃ C, ∀ y, ‖deriv f y‖ ≤ C) (x : ℝ) :
    deriv (MeasureTheory.convolution G f (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x =
      (MeasureTheory.convolution G (deriv f)
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x := by
  rw [convolution_mul_comm G f, convolution_mul_comm G (deriv f)]
  exact deriv_convolution_left hf hf₀ hf₁ hG x

/-- Second-order spatial derivative of a convolution placed onto the left factor. -/
theorem deriv_deriv_convolution_left {G f : ℝ → ℂ} (hG : ContDiff ℝ 2 G)
    (hG₀ : ∃ C, ∀ y, ‖G y‖ ≤ C) (hG₁ : ∃ C, ∀ y, ‖deriv G y‖ ≤ C)
    (hG₂ : ∃ C, ∀ y, ‖deriv (deriv G) y‖ ≤ C) (hf : Integrable f volume) (x : ℝ) :
    deriv (deriv (MeasureTheory.convolution G f
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume)) x =
      (MeasureTheory.convolution (deriv (deriv G)) f
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x := by
  rw [funext (deriv_convolution_left (hG.of_le (by norm_num)) hG₀ hG₁ hf)]
  exact deriv_convolution_left (((contDiff_succ_iff_deriv (n := 1)).mp hG).2.2) hG₁ hG₂ hf x

/-! ### Part 4: Convolution theorem for the spatial Fourier transform -/

/-- Spatial Fourier transform of the convolution of two integrable functions via Fubini's theorem
and translation invariance of Lebesgue measure. -/
theorem fourier_convolution {f₁ f₂ : ℝ → ℂ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (s : ℝ) :
    𝓕 (MeasureTheory.convolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) s =
      𝓕 f₁ s * 𝓕 f₂ s := by
  let ψ : ℝ → ℂ := fun x ↦ Complex.exp (↑(-2 * π * x * s) * Complex.I)
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have h_prod : Integrable (fun p : ℝ × ℝ ↦ ψ p.1 * (f₁ p.2 * f₂ (p.1 - p.2)))
      (volume.prod volume) := by
    have hconv := hf₁.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hf₂
    refine hconv.mono ((hψ_cont.comp continuous_fst).aestronglyMeasurable.mul
      hconv.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; rfl
  calc
    𝓕 (MeasureTheory.convolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) s
      = ∫ x : ℝ, ψ x * ∫ y : ℝ, f₁ y * f₂ (x - y) := by
        rw [Real.fourier_real_eq_integral_exp_smul]; rfl
    _ = ∫ x : ℝ, ∫ y : ℝ, ψ x * (f₁ y * f₂ (x - y)) := by
        congr 1 with x; rw [← MeasureTheory.integral_const_mul]
    _ = ∫ y : ℝ, ∫ x : ℝ, ψ x * (f₁ y * f₂ (x - y)) := MeasureTheory.integral_integral_swap h_prod
    _ = ∫ y : ℝ, ∫ u : ℝ, ψ (u + y) * (f₁ y * f₂ u) := by
        congr 1 with y
        simpa only [sub_add_cancel] using MeasureTheory.integral_sub_right_eq_self
          (fun u : ℝ ↦ ψ (u + y) * (f₁ y * f₂ u)) y (μ := volume)
    _ = ∫ y : ℝ, (ψ y * f₁ y) * ∫ u : ℝ, ψ u * f₂ u := by
        congr 1 with y
        have h_char : ∀ u : ℝ, ψ (u + y) * (f₁ y * f₂ u) = (ψ y * f₁ y) * (ψ u * f₂ u) := fun u ↦ by
          have hψ_add : ψ (u + y) = ψ u * ψ y := by
            simp only [ψ, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [hψ_add]; ring
        simp_rw [h_char]; exact MeasureTheory.integral_const_mul _ _
    _ = 𝓕 f₁ s * 𝓕 f₂ s := by
        rw [MeasureTheory.integral_mul_const]; dsimp only [ψ]
        simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]

/-- Integrability of the `(n + 1)`-fold spatial convolution of an integrable function. -/
theorem integrable_iteratedConv {f : ℝ → ℂ} (hf : Integrable f) :
    ∀ n : ℕ, Integrable (iteratedConv n f)
  | 0 => hf
  | n + 1 => (integrable_iteratedConv hf n).integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hf

/-- Spatial Fourier transform of the `(n + 1)`-fold iterated convolution `iteratedConv n f`. -/
theorem fourier_iteratedConv {f : ℝ → ℂ} (hf : Integrable f) (n : ℕ) (s : ℝ) :
    𝓕 (iteratedConv n f) s = (𝓕 f s) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedConv_succ, fourier_convolution (integrable_iteratedConv hf n) hf, ih, ← pow_succ]

/-! ### Part 5: Yukawa and complementary-error resolvent kernels -/

private theorem div_sqrt_mul_eq_sqrt_div {D b : ℝ} (hD : 0 < D) (hb : 0 < b) :
    b / √(D * b) = √(b / D) := by
  have h1 : √(b / D) * √(D * b) = b := by
    rw [← Real.sqrt_mul (by positivity),
      show b / D * (D * b) = b ^ 2 by field_simp [hD.ne'], Real.sqrt_sq hb.le]
  exact (eq_div_of_mul_eq (by positivity) h1).symm

/-- One-dimensional Yukawa resolvent kernel `exp(-√(b / D) |x|) / (2 √(D b))`. -/
noncomputable def yukawaKernel (D b x : ℝ) : ℝ :=
  Real.exp (-√(b / D) * |x|) / (2 * √(D * b))

/-- Unapplied defining equation for `yukawaKernel`. -/
theorem yukawaKernel_def (D b : ℝ) :
    yukawaKernel D b = fun x ↦ Real.exp (-√(b / D) * |x|) / (2 * √(D * b)) := by rfl

@[simp]
theorem yukawaKernel_apply (D b x : ℝ) :
    yukawaKernel D b x = Real.exp (-√(b / D) * |x|) / (2 * √(D * b)) := by rfl

/-- Integrability of `yukawaKernel D b` for `0 < D` and `0 < b`. -/
theorem integrable_yukawaKernel {D b : ℝ} (hD : 0 < D) (hb : 0 < b) :
    Integrable (yukawaKernel D b) := by
  let α : ℝ := √(b / D)
  have hα : 0 < α := by positivity
  have h_abs : Integrable (fun x : ℝ ↦ Real.exp (-α * |x|)) := by
    rw [← integrableOn_univ, ← Set.Ioi_union_Iic (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun ?_ measurableSet_Ioi
      intro x hx; dsimp only; rw [abs_of_pos (mem_Ioi.mp hx)]
    · refine (integrableOn_exp_mul_Iic hα 0).congr_fun ?_ measurableSet_Iic
      intro x hx; dsimp only; rw [abs_of_nonpos (mem_Iic.mp hx), mul_neg, neg_mul, neg_neg]
  rw [show yukawaKernel D b = fun x ↦ Real.exp (-α * |x|) * (2 * √(D * b))⁻¹ by
    ext x; rw [yukawaKernel_apply, div_eq_mul_inv]]
  exact h_abs.mul_const ((2 * √(D * b))⁻¹)

/-- Spatial Fourier transform of the Yukawa resolvent kernel for `0 < D` and `0 < b`. -/
theorem fourier_yukawaKernel {D b : ℝ} (hD : 0 < D) (hb : 0 < b) (s : ℝ) :
    𝓕 (fun x ↦ (yukawaKernel D b x : ℂ)) s = ((b + D * (2 * π * s) ^ 2 : ℝ) : ℂ)⁻¹ := by
  let α : ℝ := √(b / D)
  have hα : 0 < α := by positivity
  let a₁ : ℂ := -(α : ℂ) - (2 * π * s : ℝ) * Complex.I
  let a₂ : ℂ := (α : ℂ) - (2 * π * s : ℝ) * Complex.I
  have ha₁_re : a₁.re < 0 := by simp [a₁, hα]
  have ha₂_re : 0 < a₂.re := by simp [a₂, hα]
  have ha₁_ne : a₁ ≠ 0 := ne_of_apply_ne Complex.re ha₁_re.ne
  have ha₂_ne : a₂ ≠ 0 := ne_of_apply_ne Complex.re ha₂_re.ne'
  have h_int : Integrable (fun x : ℝ ↦
      Complex.exp (↑(-2 * π * x * s) * Complex.I) • (yukawaKernel D b x : ℂ)) := by
    have h1 := Complex.ofRealCLM.integrable_comp (integrable_yukawaKernel hD hb)
    have hpsi : Continuous (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * s) * Complex.I)) := by fun_prop
    refine h1.mono (hpsi.aestronglyMeasurable.smul h1.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; rfl
  have hsplit := (MeasureTheory.integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi h_int).symm
  rw [Real.fourier_real_eq_integral_exp_smul, hsplit, Set.compl_Ioi]
  have h_ioi : (∫ x : ℝ in Ioi 0,
      Complex.exp (↑(-2 * π * x * s) * Complex.I) • (yukawaKernel D b x : ℂ)) =
      (-1 / a₁) / (2 * √(D * b) : ℂ) := by
    have hcongr : EqOn
        (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * s) * Complex.I) • (yukawaKernel D b x : ℂ))
        (fun x : ℝ ↦ Complex.exp (a₁ * x) * ((2 * √(D * b) : ℂ))⁻¹) (Ioi 0) := fun x hx ↦ by
      dsimp only; rw [smul_eq_mul, yukawaKernel_apply, abs_of_pos (mem_Ioi.mp hx),
        Complex.ofReal_div, Complex.ofReal_exp]
      push_cast; rw [div_eq_mul_inv, ← mul_assoc, ← Complex.exp_add]
      congr 2; simp only [a₁, α]; push_cast; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_mul_const, integral_exp_mul_complex_Ioi ha₁_re 0]
    simp [div_eq_mul_inv]
  have h_iic : (∫ x : ℝ in Iic 0,
      Complex.exp (↑(-2 * π * x * s) * Complex.I) • (yukawaKernel D b x : ℂ)) =
      (1 / a₂) / (2 * √(D * b) : ℂ) := by
    have hcongr : EqOn
        (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * s) * Complex.I) • (yukawaKernel D b x : ℂ))
        (fun x : ℝ ↦ Complex.exp (a₂ * x) * ((2 * √(D * b) : ℂ))⁻¹) (Iic 0) := fun x hx ↦ by
      dsimp only; rw [smul_eq_mul, yukawaKernel_apply, abs_of_nonpos (mem_Iic.mp hx),
        Complex.ofReal_div, Complex.ofReal_exp]
      push_cast; rw [div_eq_mul_inv, ← mul_assoc, ← Complex.exp_add]
      congr 2; simp only [a₂, α]; push_cast; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic hcongr,
      MeasureTheory.integral_mul_const, integral_exp_mul_complex_Iic ha₂_re 0]
    simp [div_eq_mul_inv]
  have hα_sq : (α : ℂ) ^ 2 = (b : ℂ) / (D : ℂ) := by exact_mod_cast Real.sq_sqrt (by positivity)
  have hDb_sqrt : √(D * b) = D * α := by
    rw [show D * b = D ^ 2 * (b / D) by field_simp [hD.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_sq hD.le]
  have hdenom_ne : ((b + D * (2 * π * s) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hD_ne := Complex.ofReal_ne_zero.mpr hD.ne'
  have hα_ne := Complex.ofReal_ne_zero.mpr hα.ne'
  have h_sum : -1 / a₁ + 1 / a₂ = (2 * α : ℂ) / ((α : ℂ) ^ 2 + ((2 * π * s : ℝ) : ℂ) ^ 2) := by
    have hprod : -a₁ * a₂ = (α : ℂ) ^ 2 + ((2 * π * s : ℝ) : ℂ) ^ 2 := by
      simp only [a₁, a₂]; ring_nf; simp only [Complex.I_sq]; ring
    have hprod_ne : (α : ℂ) ^ 2 + ((2 * π * s : ℝ) : ℂ) ^ 2 ≠ 0 := by
      rw [← hprod]; exact mul_ne_zero (neg_ne_zero.mpr ha₁_ne) ha₂_ne
    field_simp [ha₁_ne, ha₂_ne, hprod_ne]; rw [← hprod]; simp only [a₁, a₂]; ring
  rw [h_ioi, h_iic, ← add_div, h_sum, hDb_sqrt, hα_sq]
  push_cast; field_simp [hD_ne, hα_ne, hdenom_ne]

/-- Complementary-error heat-resolvent kernel matching the inverse Fourier pair of
`exp(-D (2π s)^2 t) / (b + D (2π s)^2)`. -/
noncomputable def erfcResolventKernel (D b x t : ℝ) : ℝ :=
  Real.exp (b * t) * Real.exp (-(b * x / √(D * b))) / (4 * √(D * b)) *
      TauCeti.Real.erfc ((2 * t * √(D * b) - x) / (2 * √(D * t))) +
    Real.exp (b * t) * Real.exp (b * x / √(D * b)) / (4 * √(D * b)) *
      TauCeti.Real.erfc ((2 * t * √(D * b) + x) / (2 * √(D * t)))

/-- Unapplied defining equation for `erfcResolventKernel`. -/
theorem erfcResolventKernel_def (D b : ℝ) :
    erfcResolventKernel D b = fun x t ↦
      Real.exp (b * t) * Real.exp (-(b * x / √(D * b))) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((2 * t * √(D * b) - x) / (2 * √(D * t))) +
        Real.exp (b * t) * Real.exp (b * x / √(D * b)) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((2 * t * √(D * b) + x) / (2 * √(D * t))) := by rfl

@[simp]
theorem erfcResolventKernel_apply (D b x t : ℝ) :
    erfcResolventKernel D b x t =
      Real.exp (b * t) * Real.exp (-(b * x / √(D * b))) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((2 * t * √(D * b) - x) / (2 * √(D * t))) +
        Real.exp (b * t) * Real.exp (b * x / √(D * b)) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((2 * t * √(D * b) + x) / (2 * √(D * t))) := by rfl

private noncomputable def erfcBranch (D b x t : ℝ) : ℝ :=
  Real.exp (b * t - b * x / √(D * b)) *
    TauCeti.Real.erfc ((2 * t * √(D * b) - x) / (2 * √(D * t)))

private theorem erfcResolventKernel_eq_branches (D b x t : ℝ) :
    erfcResolventKernel D b x t =
      (erfcBranch D b x t + erfcBranch D b (-x) t) / (4 * √(D * b)) := by
  rw [erfcResolventKernel_apply, erfcBranch, erfcBranch]
  simp only [sub_eq_add_neg, ← Real.exp_add, mul_neg, neg_div, neg_neg]; ring

private theorem hasDerivAt_erfcBranch_x {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (b x : ℝ) :
    HasDerivAt (fun ξ ↦ erfcBranch D b ξ t)
      ((-b / √(D * b) * TauCeti.Real.erfc ((2 * t * √(D * b) - x) / (2 * √(D * t))) +
          Real.exp (-(((2 * t * √(D * b) - x) / (2 * √(D * t))) ^ 2)) / (√π * √(D * t))) *
        Real.exp (b * t - b * x / √(D * b))) x := by
  set s := √(D * b); set r := √(D * t); set w := (2 * t * s - x) / (2 * r)
  have hr_ne : r ≠ 0 := (by positivity); have hπ_ne : √π ≠ 0 := (by positivity)
  have hb1 : HasDerivAt (fun ξ ↦ b * ξ / s) (b / s) x := by
    simpa [mul_div_assoc] using ((hasDerivAt_id' x).const_mul b).div_const s
  have h1 : HasDerivAt (fun ξ ↦ Real.exp (b * t - b * ξ / s))
      (Real.exp (b * t - b * x / s) * (-b / s)) x :=
    (by simpa [neg_div] using hb1.const_sub (b * t) :
      HasDerivAt (fun ξ ↦ b * t - b * ξ / s) (-b / s) x).exp
  have hw : HasDerivAt (fun ξ ↦ (2 * t * s - ξ) / (2 * r)) (-(1 / (2 * r))) x := by
    simpa [neg_div] using ((hasDerivAt_id' x).const_sub (2 * t * s)).div_const (2 * r)
  convert h1.mul ((TauCeti.Real.hasDerivAt_erfc w).comp x hw) using 1
  · ext ξ; rfl
  · change (-b / s * TauCeti.Real.erfc w + Real.exp (-w ^ 2) / (√π * r)) *
        Real.exp (b * t - b * x / s) =
      Real.exp (b * t - b * x / s) * (-b / s) * TauCeti.Real.erfc w +
        Real.exp (b * t - b * x / s) * (-(2 / √π * Real.exp (-w ^ 2)) * -(1 / (2 * r)))
    field_simp [hr_ne, hπ_ne]

private theorem hasDerivAt_erfcBranch_xx {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t)
    (x : ℝ) :
    HasDerivAt (deriv (fun ξ ↦ erfcBranch D b ξ t))
      ((b / D * TauCeti.Real.erfc ((2 * t * √(D * b) - x) / (2 * √(D * t))) -
          (2 * t * √(D * b) + x) / (2 * D * t * √π * √(D * t)) *
            Real.exp (-(((2 * t * √(D * b) - x) / (2 * √(D * t))) ^ 2))) *
        Real.exp (b * t - b * x / √(D * b))) x := by
  rw [show deriv (fun ξ ↦ erfcBranch D b ξ t) = fun ξ ↦
      ((-b / √(D * b) * TauCeti.Real.erfc ((2 * t * √(D * b) - ξ) / (2 * √(D * t))) +
          Real.exp (-(((2 * t * √(D * b) - ξ) / (2 * √(D * t))) ^ 2)) / (√π * √(D * t))) *
        Real.exp (b * t - b * ξ / √(D * b))) from
    funext fun ξ ↦ (hasDerivAt_erfcBranch_x hD ht b ξ).deriv]
  set s := √(D * b); set r := √(D * t); set w := (2 * t * s - x) / (2 * r)
  have hs_sq : s ^ 2 = D * b := Real.sq_sqrt (by positivity)
  have hr_sq : r ^ 2 = D * t := Real.sq_sqrt (by positivity)
  have hs_ne : s ≠ 0 := (by positivity); have hr_ne : r ≠ 0 := (by positivity)
  have hπ_ne : √π ≠ 0 := (by positivity); have hD_ne := hD.ne'
  have hw : HasDerivAt (fun ξ ↦ (2 * t * s - ξ) / (2 * r)) (-(1 / (2 * r))) x := by
    simpa [neg_div] using ((hasDerivAt_id' x).const_sub (2 * t * s)).div_const (2 * r)
  have herfc := ((TauCeti.Real.hasDerivAt_erfc w).comp x hw).const_mul (-b / s)
  have hp : HasDerivAt (fun ξ ↦ ((2 * t * s - ξ) / (2 * r)) ^ 2) (2 * w * -(1 / (2 * r))) x := by
    convert hw.pow 2 using 1; simp [w]
  have hb1 : HasDerivAt (fun ξ ↦ b * ξ / s) (b / s) x := by
    simpa [mul_div_assoc] using ((hasDerivAt_id' x).const_mul b).div_const s
  have hexp : HasDerivAt (fun ξ ↦ Real.exp (b * t - b * ξ / s))
      (Real.exp (b * t - b * x / s) * (-b / s)) x :=
    (by simpa [neg_div] using hb1.const_sub (b * t) :
      HasDerivAt (fun ξ ↦ b * t - b * ξ / s) (-b / s) x).exp
  convert (herfc.add (hp.neg.exp.div_const (√π * r))).mul hexp using 1
  · ext ξ; rfl
  · change (b / D * TauCeti.Real.erfc w -
        (2 * t * s + x) / (2 * D * t * √π * r) * Real.exp (-w ^ 2)) *
          Real.exp (b * t - b * x / s) =
      ((-b / s * (-(2 / √π * Real.exp (-w ^ 2)) * -(1 / (2 * r))) +
          Real.exp (-w ^ 2) * -(2 * w * -(1 / (2 * r))) / (√π * r)) *
        Real.exp (b * t - b * x / s) +
        (-b / s * TauCeti.Real.erfc w + Real.exp (-w ^ 2) / (√π * r)) *
          (Real.exp (b * t - b * x / s) * (-b / s)))
    generalize TauCeti.Real.erfc w = E, Real.exp (-w ^ 2) = G, Real.exp (b * t - b * x / s) = X
    simp only [w]
    rw [show b = s ^ 2 / D by rw [hs_sq]; field_simp [hD_ne],
      show t = r ^ 2 / D by rw [hr_sq]; field_simp [hD_ne]]
    field_simp [hs_ne, hr_ne, hπ_ne, hD_ne]; ring

private theorem hasDerivAt_erfcBranch_t {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (b x : ℝ) :
    HasDerivAt (fun τ ↦ erfcBranch D b x τ)
      ((b * TauCeti.Real.erfc ((2 * t * √(D * b) - x) / (2 * √(D * t))) -
          (2 * t * √(D * b) + x) / (2 * t * √π * √(D * t)) *
            Real.exp (-(((2 * t * √(D * b) - x) / (2 * √(D * t))) ^ 2))) *
        Real.exp (b * t - b * x / √(D * b))) t := by
  set s := √(D * b); set r := √(D * t); set w := (2 * t * s - x) / (2 * r)
  have hr_sq : r ^ 2 = D * t := Real.sq_sqrt (by positivity)
  have hr_ne : r ≠ 0 := (by positivity); have hπ_ne : √π ≠ 0 := (by positivity)
  have hD_ne := hD.ne'; have ht_ne := ht.ne'
  have ha : HasDerivAt (fun τ ↦ b * τ - b * x / s) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).sub_const (b * x / s)
  have hw : HasDerivAt (fun τ ↦ (2 * τ * s - x) / (2 * √(D * τ)))
      ((2 * t * s + x) / (4 * t * r)) t := by
    have hnum : HasDerivAt (fun τ ↦ 2 * τ * s - x) (2 * s) t := by
      convert ((hasDerivAt_id' t).const_mul (2 * s)).sub_const x using 1
      · ext τ; ring
      · ring
    have hd : HasDerivAt (fun τ ↦ D * τ) D t := by simpa using (hasDerivAt_id' t).const_mul D
    convert hnum.div ((hd.sqrt (by positivity)).const_mul 2) (by positivity) using 1
    change (2 * t * s + x) / (4 * t * r) =
      (2 * s * (2 * r) - (2 * t * s - x) * (2 * (D / (2 * r)))) / (2 * r) ^ 2
    rw [show t = r ^ 2 / D by rw [hr_sq]; field_simp [hD_ne]]; field_simp [hr_ne, hD_ne]; ring
  convert ha.exp.mul ((TauCeti.Real.hasDerivAt_erfc w).comp t hw) using 1
  · ext τ; rfl
  · change (b * TauCeti.Real.erfc w - (2 * t * s + x) / (2 * t * √π * r) * Real.exp (-w ^ 2)) *
        Real.exp (b * t - b * x / s) =
      Real.exp (b * t - b * x / s) * b * TauCeti.Real.erfc w +
        Real.exp (b * t - b * x / s) *
          (-(2 / √π * Real.exp (-w ^ 2)) * ((2 * t * s + x) / (4 * t * r)))
    field_simp [hr_ne, hπ_ne, ht_ne]; ring

private theorem erfcBranch_solves_heat_eq {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t)
    (x : ℝ) :
    deriv (fun τ ↦ erfcBranch D b x τ) t -
      D * deriv (deriv (fun ξ ↦ erfcBranch D b ξ t)) x = 0 := by
  rw [(hasDerivAt_erfcBranch_t hD ht b x).deriv, (hasDerivAt_erfcBranch_xx hD hb ht x).deriv]
  have hD_ne := hD.ne'; have ht_ne := ht.ne'
  field_simp [hD_ne, ht_ne, show √π ≠ 0 by positivity, show √(D * t) ≠ 0 by positivity]; ring

/-- The complementary-error heat-resolvent kernel satisfies the homogeneous heat equation
`∂_t Φ - D ∂_x^2 Φ = 0` for `0 < D`, `0 < b`, and `0 < t`. -/
theorem erfcResolventKernel_solves_heat_eq {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t)
    (x : ℝ) :
    deriv (fun τ ↦ erfcResolventKernel D b x τ) t -
      D * deriv (deriv (fun ξ ↦ erfcResolventKernel D b ξ t)) x = 0 := by
  have h_neg_x : ∀ ξ, HasDerivAt (fun u ↦ erfcBranch D b (-u) t)
      (-(deriv (fun u ↦ erfcBranch D b u t) (-ξ))) ξ := fun ξ ↦ by
    convert ((hasDerivAt_erfcBranch_x hD ht b (-ξ)).differentiableAt.hasDerivAt).comp ξ
      (hasDerivAt_id' ξ).neg using 1
    · ext u; rfl
    · ring
  have h_neg_xx : HasDerivAt (deriv (fun ξ ↦ erfcBranch D b (-ξ) t))
      (deriv (deriv (fun ξ ↦ erfcBranch D b ξ t)) (-x)) x := by
    rw [funext fun ξ ↦ (h_neg_x ξ).deriv]
    convert (((hasDerivAt_erfcBranch_xx hD hb ht (-x)).differentiableAt.hasDerivAt).comp x
      (hasDerivAt_id' x).neg).neg using 1
    · ext ξ; rfl
    · ring
  have hdt : HasDerivAt (fun τ ↦ erfcResolventKernel D b x τ)
      ((deriv (fun τ ↦ erfcBranch D b x τ) t +
        deriv (fun τ ↦ erfcBranch D b (-x) τ) t) / (4 * √(D * b))) t := by
    rw [funext fun τ ↦ erfcResolventKernel_eq_branches D b x τ]
    exact (((hasDerivAt_erfcBranch_t hD ht b x).differentiableAt.hasDerivAt).add
      ((hasDerivAt_erfcBranch_t hD ht b (-x)).differentiableAt.hasDerivAt)).div_const (4 * √(D * b))
  have hdxx : HasDerivAt (deriv (fun ξ ↦ erfcResolventKernel D b ξ t))
      ((deriv (deriv (fun ξ ↦ erfcBranch D b ξ t)) x +
        deriv (deriv (fun ξ ↦ erfcBranch D b ξ t)) (-x)) / (4 * √(D * b))) x := by
    rw [show deriv (fun ξ ↦ erfcResolventKernel D b ξ t) =
        fun ξ ↦ (deriv (fun u ↦ erfcBranch D b u t) ξ +
          deriv (fun u ↦ erfcBranch D b (-u) t) ξ) / (4 * √(D * b)) from funext fun ξ ↦ by
      rw [funext fun u ↦ erfcResolventKernel_eq_branches D b u t]
      exact ((((hasDerivAt_erfcBranch_x hD ht b ξ).differentiableAt.hasDerivAt).add
        ((h_neg_x ξ).differentiableAt.hasDerivAt)).div_const (4 * √(D * b))).deriv]
    exact (((hasDerivAt_erfcBranch_xx hD hb ht x).differentiableAt.hasDerivAt).add
      h_neg_xx).div_const (4 * √(D * b))
  rw [hdt.deriv, hdxx.deriv]
  field_simp [show 4 * √(D * b) ≠ 0 by positivity]
  linarith [erfcBranch_solves_heat_eq hD hb ht x, erfcBranch_solves_heat_eq hD hb ht (-x)]

private theorem setIntegral_Ioi_exp_mul_heatKernel {D b t : ℝ}
    (hD : 0 < D) (hb : 0 < b) (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ in Ioi 0, Real.exp (-√(b / D) * y) * heatKernel D (x - y) t) =
      erfcBranch D b x t / 2 := by
  let F : ℝ → ℝ := fun y ↦ -(Real.exp (b * t - b * x / √(D * b)) / 2) *
    TauCeti.Real.erfc ((y + 2 * t * √(D * b) - x) / (2 * √(D * t)))
  have hderiv : ∀ y ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-√(b / D) * y) * heatKernel D (x - y) t) y := by
    intro y _
    set s := √(D * b); set r := √(D * t)
    have hs_sq : s ^ 2 = D * b := Real.sq_sqrt (by positivity)
    have hr_sq : r ^ 2 = D * t := Real.sq_sqrt (by positivity)
    have h4πDt : √(4 * π * D * t) = 2 * √π * r := by
      rw [show 4 * π * D * t = 2 ^ 2 * π * (D * t) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hw : HasDerivAt (fun z ↦ (z + 2 * t * s - x) / (2 * r)) (1 / (2 * r)) y := by
      convert ((hasDerivAt_id' y).add_const (2 * t * s - x)).div_const (2 * r) using 1; ext z; ring
    convert (((TauCeti.Real.hasDerivAt_erfc ((y + 2 * t * s - x) / (2 * r))).comp y hw).const_mul
      (-(Real.exp (b * t - b * x / s) / 2))) using 1
    · ext z; rfl
    · rw [heatKernel_apply, h4πDt, ← div_sqrt_mul_eq_sqrt_div hD hb]
      have hs_ne : s ≠ 0 := (by positivity); have hr_ne : r ≠ 0 := (by positivity)
      have hπ_ne : √π ≠ 0 := (by positivity); have hD_ne := hD.ne'
      have hexp_eq : b * t - b * x / s + -(((y + 2 * t * s - x) / (2 * r)) ^ 2) =
          -(b / s) * y + (-(x - y) ^ 2 / (4 * D * t)) := by
        rw [show b = s ^ 2 / D by rw [hs_sq]; field_simp [hD_ne],
          show t = r ^ 2 / D by rw [hr_sq]; field_simp [hD_ne]]
        field_simp [hs_ne, hr_ne, hD_ne]; ring
      have hmul_exp :
          Real.exp (-(b / s) * y) * Real.exp (-(x - y) ^ 2 / (4 * D * t)) =
            Real.exp (b * t - b * x / s) * Real.exp (-(((y + 2 * t * s - x) / (2 * r)) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, hexp_eq]
      rw [show Real.exp (-(b / s) * y) *
            ((2 * √π * r)⁻¹ * Real.exp (-(x - y) ^ 2 / (4 * D * t))) =
          (Real.exp (-(b / s) * y) * Real.exp (-(x - y) ^ 2 / (4 * D * t))) * (2 * √π * r)⁻¹ by
        ring, hmul_exp]
      field_simp [hr_ne, hπ_ne]
  have hf_int : IntegrableOn
      (fun y ↦ Real.exp (-√(b / D) * y) * heatKernel D (x - y) t) (Ioi 0) := by
    have hg := (integrable_heatKernel hD ht).comp_sub_left x
    have hc : Continuous (fun y ↦ Real.exp (-√(b / D) * y) * heatKernel D (x - y) t) := by
      simp only [heatKernel_apply]; fun_prop
    refine hg.integrableOn.mono' hc.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hexp_le : Real.exp (-√(b / D) * y) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (mem_Ioi.mp hy).le)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (heatKernel_pos hD ht (x - y)).le]
    exact mul_le_of_le_one_left (heatKernel_pos hD ht (x - y)).le hexp_le
  have htend : Tendsto F atTop (𝓝 0) := by
    have hpos : 0 < (2 * √(D * t))⁻¹ := by positivity
    have harg : Tendsto (fun y : ℝ ↦ (y + 2 * t * √(D * b) - x) / (2 * √(D * t))) atTop atTop := by
      simpa [div_eq_mul_inv, add_sub_assoc] using
        (tendsto_atTop_add_const_right atTop (2 * t * √(D * b) - x) tendsto_id).atTop_mul_const hpos
    simpa [F, mul_zero] using (TauCeti.Real.tendsto_erfc_atTop.comp harg).const_mul
      (-(Real.exp (b * t - b * x / √(D * b)) / 2))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int htend]
  simp [F, erfcBranch, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The complementary-error heat-resolvent kernel equals the spatial convolution of the Yukawa
kernel and the heat kernel for `0 < D`, `0 < b`, and `0 < t`. -/
theorem erfcResolventKernel_eq_convolution {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t)
    (x : ℝ) :
    erfcResolventKernel D b x t =
      MeasureTheory.convolution (yukawaKernel D b) (fun ξ ↦ heatKernel D ξ t)
        (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume x := by
  have h_int : Integrable (fun y : ℝ ↦ yukawaKernel D b y * heatKernel D (x - y) t) := by
    have hY := integrable_yukawaKernel hD hb
    have hG_bdd : ∀ z : ℝ, ‖heatKernel D z t‖ ≤ (√(4 * π * D * t))⁻¹ := fun z ↦ by
      rw [Real.norm_of_nonneg (heatKernel_pos hD ht z).le, heatKernel_apply]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [Real.exp_le_one_iff, neg_div]; exact neg_nonpos.mpr (by positivity)
    have hG_cont : Continuous (fun y : ℝ ↦ heatKernel D (x - y) t) := by
      simp only [heatKernel_apply]; fun_prop
    refine (hY.norm.mul_const (√(4 * π * D * t))⁻¹).mono'
      (hY.aestronglyMeasurable.mul hG_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hG_bdd (x - y)) (norm_nonneg _)
  have hsplit := (MeasureTheory.integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi h_int).symm
  rw [MeasureTheory.convolution_lsmul]; simp_rw [smul_eq_mul]; rw [hsplit, Set.compl_Ioi]
  have h_ioi : (∫ y : ℝ in Ioi 0, yukawaKernel D b y * heatKernel D (x - y) t) =
      erfcBranch D b x t / (4 * √(D * b)) := by
    have hcongr : EqOn (fun y : ℝ ↦ yukawaKernel D b y * heatKernel D (x - y) t)
        (fun y : ℝ ↦ (Real.exp (-√(b / D) * y) * heatKernel D (x - y) t) / (2 * √(D * b)))
        (Ioi 0) := fun y hy ↦ by
      dsimp only; rw [yukawaKernel_apply, abs_of_pos (mem_Ioi.mp hy), div_mul_eq_mul_div]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_div, setIntegral_Ioi_exp_mul_heatKernel hD hb ht x]; ring
  have h_iic : (∫ y : ℝ in Iic 0, yukawaKernel D b y * heatKernel D (x - y) t) =
      erfcBranch D b (-x) t / (4 * √(D * b)) := by
    have h_neg := integral_comp_neg_Ioi 0 (fun y ↦ yukawaKernel D b y * heatKernel D (x - y) t)
    rw [neg_zero] at h_neg; rw [← h_neg]
    have hcongr : EqOn (fun y : ℝ ↦ yukawaKernel D b (-y) * heatKernel D (x - -y) t)
        (fun y : ℝ ↦ (Real.exp (-√(b / D) * y) * heatKernel D (-x - y) t) / (2 * √(D * b)))
        (Ioi 0) := fun y hy ↦ by
      dsimp only; rw [yukawaKernel_apply, abs_neg, abs_of_pos (mem_Ioi.mp hy), heatKernel_apply,
        heatKernel_apply, show -(x - -y) ^ 2 = -(-x - y) ^ 2 by ring, div_mul_eq_mul_div]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_div, setIntegral_Ioi_exp_mul_heatKernel hD hb ht (-x)]; ring
  rw [h_ioi, h_iic, erfcResolventKernel_eq_branches, add_div]

/-- Spatial Fourier transform of the complementary-error heat-resolvent kernel for `0 < D`,
`0 < b`, and `0 < t`. -/
theorem fourier_erfcResolventKernel {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t) (s : ℝ) :
    𝓕 (fun x ↦ (erfcResolventKernel D b x t : ℂ)) s =
      (heatKernelFourier D s t : ℂ) / ((b + D * (2 * π * s) ^ 2 : ℝ) : ℂ) := by
  have hY_int : Integrable (fun ξ ↦ (yukawaKernel D b ξ : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (integrable_yukawaKernel hD hb)
  have hG_int : Integrable (fun ξ ↦ (heatKernel D ξ t : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (integrable_heatKernel hD ht)
  have h_conv : (fun x ↦ (erfcResolventKernel D b x t : ℂ)) =
      MeasureTheory.convolution (fun ξ ↦ (yukawaKernel D b ξ : ℂ))
        (fun ξ ↦ (heatKernel D ξ t : ℂ)) (ContinuousLinearMap.mul ℝ ℂ)
        MeasureTheory.volume := funext fun x ↦ by
    rw [erfcResolventKernel_eq_convolution hD hb ht x, MeasureTheory.convolution_lsmul,
      MeasureTheory.convolution_def]
    simp_rw [smul_eq_mul, ContinuousLinearMap.mul_apply', ← Complex.ofReal_mul]
    exact integral_ofReal.symm
  rw [h_conv, fourier_convolution hY_int hG_int, fourier_yukawaKernel hD hb s,
    fourier_heatKernel hD ht s, div_eq_inv_mul]

/-- As `t → 0⁺`, `erfcResolventKernel D b x t` converges pointwise to `yukawaKernel D b x`. -/
theorem erfcResolventKernel_tendsto_yukawa {D b : ℝ} (hD : 0 < D) (hb : 0 < b) (x : ℝ) :
    Tendsto (fun t ↦ erfcResolventKernel D b x t) (𝓝[>] 0) (𝓝 (yukawaKernel D b x)) := by
  have cont_gt0 : ∀ {g : ℝ → ℝ}, Continuous g → Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := fun hg ↦
    (hg.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have h_exp : Tendsto (fun t : ℝ ↦ Real.exp (b * t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using cont_gt0 (g := fun t ↦ Real.exp (b * t)) (by fun_prop)
  have h_pos_case : ∀ {z : ℝ}, 0 < z →
      Tendsto (fun t ↦ erfcResolventKernel D b z t) (𝓝[>] 0) (𝓝 (yukawaKernel D b z)) := by
    intro z hz
    have h_sqrt_t : Tendsto (fun t : ℝ ↦ 2 * √(D * t)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using cont_gt0 (g := fun t ↦ 2 * √(D * t)) (by fun_prop), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := mem_Ioi.mp ht; rw [mem_Ioi]; positivity
    have h_inv : Tendsto (fun t : ℝ ↦ (2 * √(D * t))⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp h_sqrt_t
    have h_num1 : Tendsto (fun t : ℝ ↦ z - 2 * t * √(D * b)) (𝓝[>] 0) (𝓝 z) := by
      simpa using cont_gt0 (g := fun t ↦ z - 2 * t * √(D * b)) (by fun_prop)
    have h_num2 : Tendsto (fun t : ℝ ↦ 2 * t * √(D * b) + z) (𝓝[>] 0) (𝓝 z) := by
      simpa using cont_gt0 (g := fun t ↦ 2 * t * √(D * b) + z) (by fun_prop)
    have h_arg1 :
        Tendsto (fun t : ℝ ↦ (2 * t * √(D * b) - z) / (2 * √(D * t))) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp (h_num1.pos_mul_atTop hz h_inv)).congr fun t ↦ by
        dsimp only [Function.comp_apply]; ring
    have h_arg2 :
        Tendsto (fun t : ℝ ↦ (2 * t * √(D * b) + z) / (2 * √(D * t))) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using h_num2.pos_mul_atTop hz h_inv
    have h_t1 := ((h_exp.mul_const (Real.exp (-(b * z / √(D * b))))).div_const
      (4 * √(D * b))).mul (TauCeti.Real.tendsto_erfc_atBot.comp h_arg1)
    have h_t2 := ((h_exp.mul_const (Real.exp (b * z / √(D * b)))).div_const
      (4 * √(D * b))).mul (TauCeti.Real.tendsto_erfc_atTop.comp h_arg2)
    have h_lim : (1 * Real.exp (-(b * z / √(D * b))) / (4 * √(D * b)) * 2 +
        1 * Real.exp (b * z / √(D * b)) / (4 * √(D * b)) * 0) = yukawaKernel D b z := by
      rw [yukawaKernel_apply, abs_of_pos hz, show -(b * z / √(D * b)) = -√(b / D) * z by
        rw [← div_sqrt_mul_eq_sqrt_div hD hb]; ring]; ring
    rw [← h_lim]; exact h_t1.add h_t2
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · exact h_pos_case hx
  · have h_arg0 : Tendsto (fun t : ℝ ↦ (2 * t * √(D * b)) / (2 * √(D * t))) (𝓝[>] 0) (𝓝 0) := by
      have h_eq : EqOn (fun t : ℝ ↦ (2 * t * √(D * b)) / (2 * √(D * t)))
          (fun t : ℝ ↦ √(b * t)) (Ioi 0) := fun t ht ↦ by
        dsimp only; have ht_pos : 0 < t := mem_Ioi.mp ht
        rw [show 2 * t * √(D * b) = √((2 * t) ^ 2 * (D * b)) by
            rw [Real.sqrt_mul (sq_nonneg (2 * t)) (D * b), Real.sqrt_sq (by positivity)],
          show 2 * √(D * t) = √(2 ^ 2 * (D * t)) by
            rw [Real.sqrt_mul (sq_nonneg 2) (D * t), Real.sqrt_sq (by positivity)],
          ← Real.sqrt_div (by positivity)]
        congr 1; field_simp [hD.ne', ht_pos.ne']
      have ht0 : Tendsto (fun t : ℝ ↦ √(b * t)) (𝓝[>] 0) (𝓝 0) := by
        simpa using cont_gt0 (g := fun t ↦ √(b * t)) (by fun_prop)
      exact ht0.congr' (eventuallyEq_nhdsWithin_iff.mpr
        (Filter.Eventually.of_forall fun t ht ↦ (h_eq ht).symm))
    have h_erfc0 : Tendsto
        (fun t : ℝ ↦ TauCeti.Real.erfc ((2 * t * √(D * b)) / (2 * √(D * t)))) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Function.comp_def, TauCeti.Real.erfc_zero] using
        (TauCeti.Real.continuous_erfc.continuousAt (x := 0)).tendsto.comp h_arg0
    have h_both := ((h_exp.div_const (4 * √(D * b))).mul h_erfc0).add
      ((h_exp.div_const (4 * √(D * b))).mul h_erfc0)
    rw [show yukawaKernel D b 0 = 1 / (4 * √(D * b)) * 1 + 1 / (4 * √(D * b)) * 1 by
      rw [yukawaKernel_apply]; simp; ring]
    exact h_both.congr fun t ↦ by simp [erfcResolventKernel_apply]
  · rw [show yukawaKernel D b x = yukawaKernel D b (-x) by simp [yukawaKernel_apply]]
    refine (h_pos_case (neg_pos.mpr hx)).congr fun t ↦ ?_
    rw [erfcResolventKernel_eq_branches, erfcResolventKernel_eq_branches, neg_neg, add_comm]

end

end Papers.arxiv_2008_01726
