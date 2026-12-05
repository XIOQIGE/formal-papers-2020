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

public import Papers.arxiv_2008_01726.Defs
public import Papers.arxiv_2008_01726.AppendixConvolution

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Spatial-to-Fourier Reduction for Convolutional Newell–Whitehead–Segel Equations

Formalizes the first half of Section 2 (equations `\ref{diffeqconv}` and `\ref{diffeqconvf}` and
their proof, lines 298–338) of Luisiana X. Cundin, *General Solution For Generalised
Newell-Whitehead-Segel Equations* (`arXiv:2008.01726v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2008_01726.convolutional_ansatz_cancels_heat_terms`: Under the spatial
  convolution ansatz $u(x, t) = (G(\cdot, t) * f(\cdot, t))(x)$, the linear heat operator cancels
  the kernel derivatives, leaving $(G(\cdot, t) * \partial_t f(\cdot, t))(x)$.
- `Papers.arxiv_2008_01726.convolutionalNWS_reduces_to_bernoulli_fourier`: Spatial Fourier
  transformation reduces the $p$-fold convolutional NWS PDE to the Fourier Bernoulli ODE
  $g F' + b F g - \epsilon F^p g^p = 0$ and `fourierConvolutionalNWS`.

## Source correspondence

Corresponds to `2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`
(`arXiv:2008.01726v1`), Section 2 (lines 298–338: , ).
-/

namespace Papers.arxiv_2008_01726

open MeasureTheory Filter Set Real
open scoped NNReal Topology FourierTransform Convolution

public section

private theorem convolution_comm_mul (f₁ f₂ : ℝ → ℂ) :
    MeasureTheory.convolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume =
      MeasureTheory.convolution f₂ f₁ (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume :=
  MeasureTheory.convolution_symm (ContinuousLinearMap.mul ℝ ℂ) (by ext a b; exact mul_comm b a)

private theorem deriv_deriv_ofReal {g g' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y)
    {g'' x : ℝ} (hg' : HasDerivAt g' g'' x) :
    deriv (deriv (fun ξ ↦ (g ξ : ℂ))) x = (g'' : ℂ) := by
  have hd1 : deriv (fun ξ ↦ (g ξ : ℂ)) = fun y ↦ (g' y : ℂ) :=
    funext fun y ↦ ((hg y).ofReal_comp).deriv
  rw [hd1]; exact (hg'.ofReal_comp).deriv

private theorem deriv_deriv_heatKernel_ofReal {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    deriv (deriv (fun ξ ↦ (heatKernel D ξ t : ℂ))) x =
      (((x ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2) * heatKernel D x t : ℝ) : ℂ) :=
  deriv_deriv_ofReal (fun y ↦ (hasDerivAt_heatKernel_x hD ht y).differentiableAt.hasDerivAt)
    (hasDerivAt_heatKernel_xx hD ht x)

private theorem sq_mul_exp_neg_div_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x ^ 2 * Real.exp (-x ^ 2 / a) ≤ a := by
  have h1 : x ^ 2 / a ≤ Real.exp (x ^ 2 / a) := by linarith [Real.add_one_le_exp (x ^ 2 / a)]
  have h2 : x ^ 2 / a * Real.exp (-x ^ 2 / a) ≤ 1 := by
    calc
      x ^ 2 / a * Real.exp (-x ^ 2 / a) ≤ Real.exp (x ^ 2 / a) * Real.exp (-x ^ 2 / a) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, show x ^ 2 / a + -x ^ 2 / a = 0 by ring, Real.exp_zero]
  exact (div_le_one ha).mp (by simpa [div_mul_eq_mul_div] using h2)

private theorem quad_diff_exp_bound {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) (x : ℝ) :
    |x ^ 2 - 2 * D * τ| * Real.exp (-x ^ 2 / (4 * D * τ)) ≤ 6 * D * τ := by
  have hexp1 : Real.exp (-x ^ 2 / (4 * D * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hsq := sq_mul_exp_neg_div_le (by positivity : 0 < 4 * D * τ) x
  have htri : |x ^ 2 - 2 * D * τ| ≤ x ^ 2 + 2 * D * τ :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg x), abs_of_pos (by positivity)])
  calc
    |x ^ 2 - 2 * D * τ| * Real.exp (-x ^ 2 / (4 * D * τ))
      ≤ (x ^ 2 + 2 * D * τ) * Real.exp (-x ^ 2 / (4 * D * τ)) :=
        mul_le_mul_of_nonneg_right htri (Real.exp_nonneg _)
    _ ≤ 6 * D * τ := by linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 2 * D * τ) hexp1]

private theorem heatKernel_complex_spatial_bounds {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    let G : ℝ → ℂ := fun ξ ↦ (heatKernel D ξ t : ℂ)
    ContDiff ℝ 2 G ∧ (∃ C, ∀ y, ‖G y‖ ≤ C) ∧
      (∃ C, ∀ y, ‖deriv G y‖ ≤ C) ∧ (∃ C, ∀ y, ‖deriv (deriv G) y‖ ≤ C) := by
  intro G
  have h4Dt : 0 < 4 * D * t := by positivity
  have hG_real : ContDiff ℝ 2 (fun ξ ↦ heatKernel D ξ t) := by
    simp_rw [heatKernel_apply]; fun_prop
  have hG_cd : ContDiff ℝ 2 G := Complex.ofRealCLM.contDiff.comp hG_real
  let K₀ : ℝ := (√(4 * π * D * t))⁻¹
  have hK₀ : 0 < K₀ := by positivity
  refine ⟨hG_cd, ⟨K₀, fun y ↦ ?_⟩,
    ⟨K₀ * ((1 + 4 * D * t) / 2) / (2 * D * t), fun y ↦ ?_⟩,
    ⟨K₀ * (6 * D * t) / (4 * D ^ 2 * t ^ 2), fun y ↦ ?_⟩⟩
  · dsimp only [G]
    rw [Complex.norm_real, Real.norm_of_nonneg (heatKernel_pos hD ht y).le, heatKernel_apply]
    refine mul_le_of_le_one_right hK₀.le (Real.exp_le_one_iff.mpr ?_)
    rw [neg_div]; exact neg_nonpos.mpr (by positivity)
  · rw [((hasDerivAt_heatKernel_x hD ht y).ofReal_comp).deriv, Complex.norm_real, Real.norm_eq_abs,
      heatKernel_apply, show -y / (2 * D * t) * (K₀ * Real.exp (-y ^ 2 / (4 * D * t))) =
        -(K₀ * (y * Real.exp (-y ^ 2 / (4 * D * t))) / (2 * D * t)) by ring,
      abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos hK₀,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 2 * D * t)]
    have habs : 2 * |y| ≤ 1 + y ^ 2 := by linarith [sq_nonneg (|y| - 1), sq_abs y]
    have hexp : Real.exp (-y ^ 2 / (4 * D * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    have hy_bd : |y| * Real.exp (-y ^ 2 / (4 * D * t)) ≤ (1 + 4 * D * t) / 2 := by
      have hm := mul_le_mul_of_nonneg_right habs (Real.exp_nonneg (-y ^ 2 / (4 * D * t)))
      linarith [sq_mul_exp_neg_div_le h4Dt y]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy_bd hK₀.le) (by positivity)
  · rw [deriv_deriv_heatKernel_ofReal hD ht y, Complex.norm_real, Real.norm_eq_abs,
      heatKernel_apply, show (y ^ 2 - 2 * D * t) / (4 * D ^ 2 * t ^ 2) *
          (K₀ * Real.exp (-y ^ 2 / (4 * D * t))) =
        K₀ * ((y ^ 2 - 2 * D * t) * Real.exp (-y ^ 2 / (4 * D * t))) / (4 * D ^ 2 * t ^ 2) by ring,
      abs_div, abs_mul, abs_mul, abs_of_pos hK₀, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < 4 * D ^ 2 * t ^ 2)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (quad_diff_exp_bound hD ht y) hK₀.le) (by positivity)

private theorem heatKernel_complex_time_bounds {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ ξ : ℝ, ∀ τ ∈ Set.Icc (t / 2) (3 * t / 2),
        ‖(heatKernel D ξ τ : ℂ)‖ ≤ C₀ ∧
          ‖deriv (fun θ ↦ (heatKernel D ξ θ : ℂ)) τ‖ ≤ C₁ := by
  let C₀ : ℝ := (√(2 * π * D * t))⁻¹
  let C₁ : ℝ := C₀ * (9 * D * t) / (D * t ^ 2)
  refine ⟨C₀, C₁, by positivity, by positivity, fun ξ τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := by linarith [hτ.1]
  have hπD : 0 < π * D := mul_pos Real.pi_pos hD
  have hsqrt_le : (√(4 * π * D * τ))⁻¹ ≤ C₀ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by nlinarith [hτ.1]))
  have h0 : ‖(heatKernel D ξ τ : ℂ)‖ ≤ C₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (heatKernel_pos hD hτ_pos ξ).le, heatKernel_apply]
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans hsqrt_le
    rw [neg_div]; exact neg_nonpos.mpr (by positivity)
  refine ⟨h0, ?_⟩
  rw [((hasDerivAt_heatKernel_t hD hτ_pos ξ).ofReal_comp).deriv, Complex.norm_real,
    Real.norm_eq_abs, heatKernel_apply, show (ξ ^ 2 - 2 * D * τ) / (4 * D * τ ^ 2) *
        ((√(4 * π * D * τ))⁻¹ * Real.exp (-ξ ^ 2 / (4 * D * τ))) =
      (√(4 * π * D * τ))⁻¹ * ((ξ ^ 2 - 2 * D * τ) * Real.exp (-ξ ^ 2 / (4 * D * τ))) /
        (4 * D * τ ^ 2) by ring,
    abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (√(4 * π * D * τ))⁻¹),
    abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 4 * D * τ ^ 2)]
  have hnum : |ξ ^ 2 - 2 * D * τ| * Real.exp (-ξ ^ 2 / (4 * D * τ)) ≤ 9 * D * t :=
    (quad_diff_exp_bound hD hτ_pos ξ).trans (by nlinarith [hτ.2])
  have ht2 : t ^ 2 ≤ 4 * τ ^ 2 := by nlinarith [hτ.1]
  have hden : D * t ^ 2 ≤ 4 * D * τ ^ 2 := by
    rw [show 4 * D * τ ^ 2 = D * (4 * τ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left ht2 hD.le
  exact (div_le_div_of_nonneg_right
    (mul_le_mul hsqrt_le hnum (by positivity) (by positivity)) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

/-- Substituting the spatial convolution ansatz $u(x, t) = (G(\cdot, t) * f(\cdot, t))(x)$ into the
linear heat operator cancels $\partial_t G - D \partial_x^2 G = 0$, leaving
$(G(\cdot, t) * \partial_t f(\cdot, t))(x)$ (Section 2, proof of eq. `\ref{diffeqconvf}`,
line 326). -/
theorem convolutional_ansatz_cancels_heat_terms
    {D t : ℝ} {f : ℝ → ℝ → ℂ} {V : Set ℝ} {B₀ B₁ : ℝ → ℝ}
    (hD : 0 < D) (ht : 0 < t) (hV : V ∈ 𝓝 t)
    (hf_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun ξ ↦ f ξ τ) volume)
    (hf'_meas : AEStronglyMeasurable (fun ξ ↦ deriv (fun τ ↦ f ξ τ) t) volume)
    (hf_diff : ∀ ξ, ∀ τ ∈ V, DifferentiableAt ℝ (fun τ ↦ f ξ τ) τ)
    (hB₀ : Integrable B₀ volume) (hB₁ : Integrable B₁ volume)
    (hf_bound : ∀ᵐ ξ ∂volume, ∀ τ ∈ V, ‖f ξ τ‖ ≤ B₀ ξ)
    (hf'_bound : ∀ᵐ ξ ∂volume, ∀ τ ∈ V, ‖deriv (fun τ ↦ f ξ τ) τ‖ ≤ B₁ ξ) (x : ℝ) :
    let u : ℝ → ℝ → ℂ := fun ξ τ ↦
      MeasureTheory.convolution (fun η ↦ (heatKernel D η τ : ℂ)) (fun η ↦ f η τ)
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume ξ
    deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x =
      (MeasureTheory.convolution (fun ξ ↦ (heatKernel D ξ t : ℂ))
        (fun ξ ↦ deriv (fun τ ↦ f ξ τ) t)
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x := by
  intro u
  have htV : t ∈ V := mem_of_mem_nhds hV
  have hf_int : Integrable (fun ξ ↦ f ξ t) volume :=
    hB₀.mono' hf_meas.self_of_nhds (by filter_upwards [hf_bound] with ξ hξ; exact hξ t htV)
  obtain ⟨C₀, C₁, _, _, hG_tb⟩ := heatKernel_complex_time_bounds hD ht
  let W : Set ℝ := V ∩ Set.Icc (t / 2) (3 * t / 2)
  have hW : W ∈ 𝓝 t := Filter.inter_mem hV (Icc_mem_nhds (by linarith) (by linarith))
  have hG_meas : ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (fun ξ ↦ (heatKernel D ξ τ : ℂ)) volume := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact (Complex.ofRealCLM.integrable_comp (integrable_heatKernel hD hτ)).aestronglyMeasurable
  have hG'_cont : Continuous (fun ξ ↦ deriv (fun τ ↦ (heatKernel D ξ τ : ℂ)) t) := by
    rw [funext fun ξ ↦ ((hasDerivAt_heatKernel_t hD ht ξ).ofReal_comp).deriv]
    simp only [heatKernel_apply]; fun_prop
  have hG_diff : ∀ ξ, ∀ τ ∈ W, DifferentiableAt ℝ (fun θ ↦ (heatKernel D ξ θ : ℂ)) τ :=
    fun ξ τ hτ ↦
      ((hasDerivAt_heatKernel_t hD (by linarith [hτ.2.1]) ξ).ofReal_comp).differentiableAt
  have hfG_int : Integrable (fun ξ ↦ f ξ t * (heatKernel D (x - ξ) t : ℂ)) volume := by
    have hG_c : Continuous (fun ξ ↦ (heatKernel D (x - ξ) t : ℂ)) := by
      simp only [heatKernel_apply]; fun_prop
    refine (hf_int.norm.const_mul C₀).mono'
      (hf_int.aestronglyMeasurable.mul hG_c.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, mul_comm C₀]
    exact mul_le_mul_of_nonneg_left ((hG_tb (x - ξ) t ⟨by linarith, by linarith⟩).1) (norm_nonneg _)
  have h_dom : ∀ᵐ ξ ∂volume, ∀ τ ∈ W,
      ‖deriv (fun θ ↦ f ξ θ) τ * (heatKernel D (x - ξ) τ : ℂ)‖ +
        ‖f ξ τ * deriv (fun θ ↦ (heatKernel D (x - ξ) θ : ℂ)) τ‖ ≤ C₀ * B₁ ξ + C₁ * B₀ ξ := by
    filter_upwards [hf_bound, hf'_bound] with ξ hξ₀ hξ₁ τ hτ
    rw [norm_mul, norm_mul, mul_comm C₀, mul_comm C₁]
    exact add_le_add
      (mul_le_mul (hξ₁ τ hτ.1) (hG_tb (x - ξ) τ hτ.2).1 (norm_nonneg _)
        ((norm_nonneg _).trans (hξ₁ τ hτ.1)))
      (mul_le_mul (hξ₀ τ hτ.1) (hG_tb (x - ξ) τ hτ.2).2 (norm_nonneg _)
        ((norm_nonneg _).trans (hξ₀ τ hτ.1)))
  have hu_swap : (fun τ ↦ u x τ) = fun τ ↦
      (MeasureTheory.convolution (fun η ↦ f η τ) (fun η ↦ (heatKernel D η τ : ℂ))
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x :=
    funext fun τ ↦ congr_fun (convolution_comm_mul _ _) x
  have hdt := deriv_convolution_param hW hf_meas hG_meas hfG_int hf'_meas
    hG'_cont.aestronglyMeasurable (fun ξ τ hτ ↦ hf_diff ξ τ hτ.1) hG_diff h_dom
    ((hB₁.const_mul C₀).add (hB₀.const_mul C₁))
  rw [hu_swap, hdt,
    congr_fun (convolution_comm_mul (fun ξ ↦ deriv (fun τ ↦ f ξ τ) t) _) x,
    congr_fun (convolution_comm_mul (fun ξ ↦ f ξ t) _) x]
  obtain ⟨hG_cd, hG₀, hG₁, hG₂⟩ := heatKernel_complex_spatial_bounds hD ht
  dsimp only [u]
  rw [deriv_deriv_convolution_left hG_cd hG₀ hG₁ hG₂ hf_int x]
  have hheat_pt : (fun ξ ↦ deriv (fun τ ↦ (heatKernel D ξ τ : ℂ)) t) =
      fun ξ ↦ (D : ℂ) * deriv (deriv (fun η ↦ (heatKernel D η t : ℂ))) ξ := by
    ext ξ
    rw [((hasDerivAt_heatKernel_t hD ht ξ).ofReal_comp).deriv,
      deriv_deriv_heatKernel_ofReal hD ht ξ, ← Complex.ofReal_mul]
    have hh := heatKernel_solves_heat_eq hD ht ξ
    rw [(hasDerivAt_heatKernel_t hD ht ξ).deriv, (hasDerivAt_heatKernel_xx hD ht ξ).deriv] at hh
    exact congr_arg Complex.ofReal (sub_eq_zero.mp hh)
  have hconv_scale : (MeasureTheory.convolution
      (fun ξ ↦ (D : ℂ) * deriv (deriv (fun η ↦ (heatKernel D η t : ℂ))) ξ)
      (fun ξ ↦ f ξ t) (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x =
      (D : ℂ) * (MeasureTheory.convolution (deriv (deriv (fun η ↦ (heatKernel D η t : ℂ))))
        (fun ξ ↦ f ξ t) (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x := by
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def,
      ← MeasureTheory.integral_const_mul]
    congr 1 with ξ; simp only [ContinuousLinearMap.mul_apply']; ring
  rw [hheat_pt, hconv_scale]; ring

private theorem fourier_const_mul (c : ℂ) (f : ℝ → ℂ) (s : ℝ) :
    𝓕 (fun x ↦ c * f x) s = c * 𝓕 f s := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, ← mul_assoc,
    mul_comm _ c, mul_assoc]
  exact MeasureTheory.integral_const_mul c _

private theorem fourier_add_apply {f₁ f₂ : ℝ → ℂ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (s : ℝ) : 𝓕 (fun x ↦ f₁ x + f₂ x) s = 𝓕 f₁ s + 𝓕 f₂ s := by
  let ψ : ℝ → ℂ := fun x ↦ Complex.exp (↑(-2 * π * x * s) * Complex.I)
  have hi : ∀ {g : ℝ → ℂ}, Integrable g → Integrable (fun x ↦ ψ x * g x) := fun hg ↦
    hg.mono ((by dsimp only [ψ]; fun_prop : Continuous ψ).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, mul_add]
  exact MeasureTheory.integral_add (hi hf₁) (hi hf₂)

private theorem fourier_sub_apply {f₁ f₂ : ℝ → ℂ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (s : ℝ) : 𝓕 (fun x ↦ f₁ x - f₂ x) s = 𝓕 f₁ s - 𝓕 f₂ s := by
  rw [show (fun x ↦ f₁ x - f₂ x) = fun x ↦ f₁ x + (-1 : ℂ) * f₂ x by ext x; ring,
    fourier_add_apply hf₁ (hf₂.const_mul (-1)), fourier_const_mul]; ring

private theorem hasDerivAt_oscillatory_integral {g g' : ℝ → ℝ → ℂ} {V : Set ℝ} {B₁ : ℝ → ℝ}
    {t : ℝ} (c : ℝ) (hV : V ∈ 𝓝 t)
    (hg_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun z ↦ g z τ) volume)
    (hg_int : Integrable (fun z ↦ g z t) volume)
    (hg'_meas : AEStronglyMeasurable (fun z ↦ g' z t) volume)
    (hB₁ : Integrable B₁ volume) (h_dom : ∀ᵐ z ∂volume, ∀ τ ∈ V, ‖g' z τ‖ ≤ B₁ z)
    (h_pt : ∀ᵐ z ∂volume, ∀ τ ∈ V, HasDerivAt (fun θ ↦ g z θ) (g' z τ) τ) :
    HasDerivAt (fun τ ↦ ∫ z : ℝ, Complex.exp (↑(c * z) * Complex.I) * g z τ)
      (∫ z : ℝ, Complex.exp (↑(c * z) * Complex.I) * g' z t) t := by
  let ψ : ℝ → ℂ := fun z ↦ Complex.exp (↑(c * z) * Complex.I)
  have hψ_c : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hψ_n : ∀ z, ‖ψ z‖ = 1 := fun z ↦ Complex.norm_exp_ofReal_mul_I _
  have hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun z ↦ ψ z * g z τ) volume := by
    filter_upwards [hg_meas] with τ hτ; exact hψ_c.aestronglyMeasurable.mul hτ
  have hF_int : Integrable (fun z ↦ ψ z * g z t) volume :=
    hg_int.mono (hψ_c.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by rw [norm_mul, hψ_n, one_mul])
  have h_dom' : ∀ᵐ z ∂volume, ∀ τ ∈ V, ‖ψ z * g' z τ‖ ≤ B₁ z := by
    filter_upwards [h_dom] with z hz τ hτ; rw [norm_mul, hψ_n, one_mul]; exact hz τ hτ
  have h_pt' : ∀ᵐ z ∂volume, ∀ τ ∈ V,
      HasDerivAt (fun θ ↦ ψ z * g z θ) (ψ z * g' z τ) τ := by
    filter_upwards [h_pt] with z hz τ hτ; exact (hz τ hτ).const_mul (ψ z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV hF_meas hF_int
    (hψ_c.aestronglyMeasurable.mul hg'_meas) h_dom' hB₁ h_pt').2

/-- Spatial Fourier transformation reduces the $p$-fold convolutional Newell–Whitehead–Segel PDE
(`\ref{diffeqconv}`) under the ansatz $u = G * f$ to the Fourier Bernoulli ODE (`\ref{diffeqconvf}`)
$g F' + b F g - \epsilon F^p g^p = 0$ and `fourierConvolutionalNWS` for $\hat{u} = g F$. -/
theorem convolutionalNWS_reduces_to_bernoulli_fourier
    {D b ε t : ℝ} {p : ℕ} {f : ℝ → ℝ → ℂ} {V : Set ℝ} {B₀ B₁ : ℝ → ℝ}
    (hD : 0 < D) (ht : 0 < t) (hp : 1 ≤ p) (hV : V ∈ 𝓝 t)
    (hf_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun ξ ↦ f ξ τ) volume)
    (hf'_meas : AEStronglyMeasurable (fun ξ ↦ deriv (fun τ ↦ f ξ τ) t) volume)
    (hf_diff : ∀ ξ, ∀ τ ∈ V, DifferentiableAt ℝ (fun τ ↦ f ξ τ) τ)
    (hB₀ : Integrable B₀ volume) (hB₁ : Integrable B₁ volume)
    (hf_bound : ∀ᵐ ξ ∂volume, ∀ τ ∈ V, ‖f ξ τ‖ ≤ B₀ ξ)
    (hf'_bound : ∀ᵐ ξ ∂volume, ∀ τ ∈ V, ‖deriv (fun τ ↦ f ξ τ) τ‖ ≤ B₁ ξ)
    (h_pde : ∀ x : ℝ, convolutionalNWS D b ε p
      (fun ξ τ ↦ MeasureTheory.convolution (fun η ↦ (heatKernel D η τ : ℂ)) (fun η ↦ f η τ)
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume ξ) x t) (s : ℝ) :
    let F : ℝ → ℝ → ℂ := fun σ τ ↦ 𝓕 (fun x ↦ f x τ) σ
    let g : ℝ → ℝ → ℝ := heatKernelFourier D
    let uHat : ℝ → ℝ → ℂ := fun σ τ ↦ (g σ τ : ℂ) * F σ τ
    (g s t : ℂ) * deriv (fun τ ↦ F s τ) t + (b : ℂ) * F s t * (g s t : ℂ) -
        (ε : ℂ) * (F s t) ^ p * (g s t : ℂ) ^ p = 0 ∧
      fourierConvolutionalNWS D b ε p uHat s t := by
  intro F g uHat
  let G : ℝ → ℂ := fun ξ ↦ (heatKernel D ξ t : ℂ)
  let u_t : ℝ → ℂ := MeasureTheory.convolution G (fun ξ ↦ f ξ t)
    (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume
  have htV : t ∈ V := mem_of_mem_nhds hV
  have hG_int : Integrable G volume :=
    Complex.ofRealCLM.integrable_comp (integrable_heatKernel hD ht)
  have hf_int : Integrable (fun ξ ↦ f ξ t) volume :=
    hB₀.mono' hf_meas.self_of_nhds (by filter_upwards [hf_bound] with ξ hξ; exact hξ t htV)
  have hf'_int : Integrable (fun ξ ↦ deriv (fun τ ↦ f ξ τ) t) volume :=
    hB₁.mono' hf'_meas (by filter_upwards [hf'_bound] with ξ hξ; exact hξ t htV)
  have hu_int : Integrable u_t volume :=
    hG_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hf_int
  have hGf'_int : Integrable (MeasureTheory.convolution G (fun ξ ↦ deriv (fun τ ↦ f ξ τ) t)
      (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) volume :=
    hG_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hf'_int
  have hit_int : Integrable (iteratedConv (p - 1) u_t) volume :=
    integrable_iteratedConv hu_int (p - 1)
  have h_res_zero : (fun x : ℝ ↦
      ((MeasureTheory.convolution G (fun ξ ↦ deriv (fun τ ↦ f ξ τ) t)
          (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x + (b : ℂ) * u_t x) -
        (ε : ℂ) * iteratedConv (p - 1) u_t x) = 0 := by
    ext x
    rw [← convolutional_ansatz_cancels_heat_terms hD ht hV hf_meas hf'_meas hf_diff
      hB₀ hB₁ hf_bound hf'_bound x]
    exact (convolutionalNWS_iff D b ε p _ x t).mp (h_pde x)
  have hF_zero : 𝓕 (fun x : ℝ ↦
      ((MeasureTheory.convolution G (fun ξ ↦ deriv (fun τ ↦ f ξ τ) t)
          (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x + (b : ℂ) * u_t x) -
        (ε : ℂ) * iteratedConv (p - 1) u_t x) s = 0 := by
    rw [h_res_zero, Real.fourier_real_eq_integral_exp_smul]; simp
  have hdF : HasDerivAt (fun τ ↦ F s τ) (𝓕 (fun x ↦ deriv (fun τ ↦ f x τ) t) s) t := by
    have hd := hasDerivAt_oscillatory_integral (-2 * π * s) hV hf_meas hf_int hf'_meas hB₁
      hf'_bound (Eventually.of_forall fun z τ hτ ↦ (hf_diff z τ hτ).hasDerivAt)
    have heq : ∀ h : ℝ → ℂ, 𝓕 h s = ∫ z : ℝ, Complex.exp (↑(-2 * π * s * z) * Complex.I) * h z :=
      fun h ↦ by
        rw [Real.fourier_real_eq_integral_exp_smul]
        congr 1 with z; rw [smul_eq_mul]; congr 2; push_cast; ring
    simpa only [F, heq] using hd
  have hf1_int : Integrable (fun x ↦
      (MeasureTheory.convolution G (fun ξ ↦ deriv (fun τ ↦ f ξ τ) t)
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) x + (b : ℂ) * u_t x) volume :=
    hGf'_int.add (hu_int.const_mul (b : ℂ))
  rw [fourier_sub_apply hf1_int (hit_int.const_mul (ε : ℂ)),
    fourier_add_apply hGf'_int (hu_int.const_mul (b : ℂ)),
    fourier_const_mul, fourier_const_mul, fourier_convolution hG_int hf'_int,
    fourier_iteratedConv hu_int (p - 1) s, Nat.sub_add_cancel hp,
    show 𝓕 u_t s = (g s t : ℂ) * F s t by
      dsimp only [u_t, G, F, g]; rw [fourier_convolution hG_int hf_int, fourier_heatKernel hD ht s],
    fourier_heatKernel hD ht s, ← hdF.deriv, mul_pow] at hF_zero
  have hbern : (g s t : ℂ) * deriv (fun τ ↦ F s τ) t + (b : ℂ) * F s t * (g s t : ℂ) -
      (ε : ℂ) * (F s t) ^ p * (g s t : ℂ) ^ p = 0 := by linear_combination hF_zero
  refine ⟨hbern, ?_⟩
  rw [fourierConvolutionalNWS_iff]
  have hduHat : deriv (fun τ ↦ uHat s τ) t =
      ((-D * (2 * π * s) ^ 2 * g s t : ℝ) : ℂ) * F s t + (g s t : ℂ) * deriv (fun τ ↦ F s τ) t :=
    ((((hasDerivAt_heatKernelFourier_t D s t).ofReal_comp).mul hdF).congr_deriv
      (by rw [hdF.deriv])).deriv
  rw [hduHat]; dsimp only [uHat]; push_cast; linear_combination hbern

end

end Papers.arxiv_2008_01726
