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
public import Papers.arxiv_2008_01726.ConvolutionalReduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Convolutional Newell–Whitehead–Segel Equations

Formalizes the second half of Section 2 (eq. `\ref{convansw}` through Example
, lines 345–417) of Luisiana X. Cundin, *General Solution For
Generalised Newell-Whitehead-Segel Equations* (`arXiv:2008.01726v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2008_01726.hasDerivAt_convolutionalKernelH` and
  `Papers.arxiv_2008_01726.deriv_convolutionalKernelH`: Exact temporal derivative of the
  integrating-factor kernel $h(s, t)$.
- `Papers.arxiv_2008_01726.convolutional_bernoulli_solution_fourier_complex` and
  `Papers.arxiv_2008_01726.convolutional_bernoulli_solution_fourier`: Complex and positive-real
  Bernoulli ODE solutions in Fourier space.
- `Papers.arxiv_2008_01726.general_solution_convolutional_nws` and
  `Papers.arxiv_2008_01726.general_solution_convolutional_nws_gaussian_example`: General
  convolutional solution theorem via Fourier inversion and concrete
  non-vacuous Gaussian instantiation.

## Source correspondence

Corresponds to `2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`
(`arXiv:2008.01726v1`), Section 2 (lines 345–417: , ,
).
-/

namespace Papers.arxiv_2008_01726

open MeasureTheory Filter Set Real
open scoped NNReal Topology FourierTransform Convolution

public section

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

/-! ### Bernoulli ODE solution and General Solution Theorem -/

/-- Exact temporal derivative of `convolutionalKernelH D b ε p C s`.
Note: in the intermediate proof display on line 374 of the source preprint, a harmless stray factor
$e^{b(p-1)t}$ appears next to $h$, whereas line 375 and eq. `\ref{convansw}` / Theorem
`\ref{theoremconvsoln}` use the exact derivative proved here. -/
theorem hasDerivAt_convolutionalKernelH (D b ε : ℝ) (p : ℕ) (C : ℝ → ℂ) (s t : ℝ) :
    HasDerivAt (fun τ ↦ convolutionalKernelH D b ε p C s τ)
      ((b * ((p : ℝ) - 1) : ℂ) * convolutionalKernelH D b ε p C s t -
        (((p : ℝ) - 1) * ε : ℂ) * (heatKernelFourier D s t : ℂ) ^ (p - 1)) t := by
  let φ : ℝ → ℂ := fun τ ↦
    (heatKernelFourier D s τ : ℂ) ^ (p - 1) * (Real.exp (-b * ((p : ℝ) - 1) * τ) : ℂ)
  have hφ_cont : Continuous φ := by dsimp only [φ]; simp_rw [heatKernelFourier_apply]; fun_prop
  have hint : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, φ u) (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 t)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hφ_cont.continuousAt
  have hinner : HasDerivAt (fun τ ↦ C s - (((p : ℝ) - 1) * ε : ℂ) * ∫ u in (0 : ℝ)..τ, φ u)
      (-((((p : ℝ) - 1) * ε : ℂ) * φ t)) t := by
    simpa using (hint.const_mul (((p : ℝ) - 1) * ε : ℂ)).const_sub (C s)
  have hexp : HasDerivAt (fun τ ↦ (Real.exp (b * ((p : ℝ) - 1) * τ) : ℂ))
      (((b * ((p : ℝ) - 1) * Real.exp (b * ((p : ℝ) - 1) * t) : ℝ) : ℂ)) t :=
    (by simpa [mul_comm] using ((hasDerivAt_id t).const_mul (b * ((p : ℝ) - 1))).exp :
      HasDerivAt (fun τ ↦ Real.exp (b * ((p : ℝ) - 1) * τ)) _ t).ofReal_comp
  refine ((hexp.mul hinner).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ convolutionalKernelH_apply D b ε p C s τ)).congr_deriv ?_
  rw [convolutionalKernelH_apply]
  have hφ_cancel : (Real.exp (b * ((p : ℝ) - 1) * t) : ℂ) * φ t =
      (heatKernelFourier D s t : ℂ) ^ (p - 1) := by
    dsimp only [φ]
    rw [show (Real.exp (b * ((p : ℝ) - 1) * t) : ℂ) *
          ((heatKernelFourier D s t : ℂ) ^ (p - 1) * (Real.exp (-b * ((p : ℝ) - 1) * t) : ℂ)) =
        (heatKernelFourier D s t : ℂ) ^ (p - 1) *
          ((Real.exp (b * ((p : ℝ) - 1) * t) : ℂ) * (Real.exp (-b * ((p : ℝ) - 1) * t) : ℂ)) by
        ring,
      ← Complex.ofReal_mul, ← Real.exp_add,
      show b * ((p : ℝ) - 1) * t + -b * ((p : ℝ) - 1) * t = 0 by ring,
      Real.exp_zero, Complex.ofReal_one, mul_one]
  have hint_eq : (∫ u in (0 : ℝ)..t, φ u) =
      ((∫ τ in (0 : ℝ)..t,
        (heatKernelFourier D s τ) ^ (p - 1) * Real.exp (-b * ((p : ℝ) - 1) * τ)) : ℂ) := rfl
  rw [hint_eq, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination -(((p : ℝ) - 1) * ε : ℂ) * hφ_cancel

/-- `deriv` form of `hasDerivAt_convolutionalKernelH`. -/
theorem deriv_convolutionalKernelH (D b ε : ℝ) (p : ℕ) (C : ℝ → ℂ) (s t : ℝ) :
    deriv (fun τ ↦ convolutionalKernelH D b ε p C s τ) t =
      (b * ((p : ℝ) - 1) : ℂ) * convolutionalKernelH D b ε p C s t -
        (((p : ℝ) - 1) * ε : ℂ) * (heatKernelFourier D s t : ℂ) ^ (p - 1) :=
  (hasDerivAt_convolutionalKernelH D b ε p C s t).deriv

/-- Complex-valued Bernoulli ODE lemma: any smooth branch $F(s, \tau)$ satisfying
$F(s, \tau)^{p-1} h(s, \tau) = 1$ near $t$ solves the complex Fourier Bernoulli ODE and
`fourierConvolutionalNWS`. -/
theorem convolutional_bernoulli_solution_fourier_complex
    {D b ε : ℝ} {p : ℕ} (hp : 2 ≤ p) {C : ℝ → ℂ} {F : ℝ → ℝ → ℂ} {s t : ℝ}
    (hbranch : ∀ᶠ τ in 𝓝 t, (F s τ) ^ (p - 1) * convolutionalKernelH D b ε p C s τ = 1)
    (hF_diff : DifferentiableAt ℝ (fun τ ↦ F s τ) t) :
    let g : ℝ → ℝ → ℝ := heatKernelFourier D
    let uHat : ℝ → ℝ → ℂ := fun σ τ ↦ (g σ τ : ℂ) * F σ τ
    HasDerivAt (fun τ ↦ F s τ)
        (-(b : ℂ) * F s t + (ε : ℂ) * (F s t) ^ p * (g s t : ℂ) ^ (p - 1)) t ∧
      (g s t : ℂ) * deriv (fun τ ↦ F s τ) t + (b : ℂ) * F s t * (g s t : ℂ) -
          (ε : ℂ) * (F s t) ^ p * (g s t : ℂ) ^ p = 0 ∧
      fourierConvolutionalNWS D b ε p uHat s t := by
  intro g uHat
  have hp1 : 1 ≤ p := le_trans (by decide) hp
  have hp_sub1 : p - 1 - 1 + 1 = p - 1 := Nat.sub_add_cancel (Nat.le_sub_of_add_le hp)
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp1
  have hpm1_ne : (((p : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith)
  have hpm1_cast : ((p - 1 : ℕ) : ℂ) = (((p : ℝ) - 1 : ℝ) : ℂ) := by
    rw [Nat.cast_sub hp1]; push_cast; rfl
  have h_at_t : (F s t) ^ (p - 1) * convolutionalKernelH D b ε p C s t = 1 :=
    hbranch.self_of_nhds
  have hd_prod : HasDerivAt (fun τ ↦ (F s τ) ^ (p - 1) * convolutionalKernelH D b ε p C s τ) 0 t :=
    (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq hbranch
  have hzero := ((hF_diff.hasDerivAt.pow (p - 1)).mul
    (hasDerivAt_convolutionalKernelH D b ε p C s t)).unique hd_prod
  dsimp only [Pi.pow_apply] at hzero
  rw [hpm1_cast] at hzero
  have hpow_m2 : (F s t) ^ (p - 1 - 1) * F s t = (F s t) ^ (p - 1) := by
    rw [← pow_succ, hp_sub1]
  have hpow_p : (F s t) ^ (p - 1) * F s t = (F s t) ^ p := by rw [← pow_succ, hp_sub]
  have hg_p : (g s t : ℂ) ^ (p - 1) * (g s t : ℂ) = (g s t : ℂ) ^ p := by rw [← pow_succ, hp_sub]
  have hmul : (((p : ℝ) - 1 : ℝ) : ℂ) *
      (deriv (fun τ ↦ F s τ) t + (b : ℂ) * F s t -
        (ε : ℂ) * (F s t) ^ p * (g s t : ℂ) ^ (p - 1)) = 0 := by
    have hstep : F s t * (((((p : ℝ) - 1 : ℝ) : ℂ) * (F s t) ^ (p - 1 - 1) *
          deriv (fun τ ↦ F s τ) t) * convolutionalKernelH D b ε p C s t +
        (F s t) ^ (p - 1) * ((b * ((p : ℝ) - 1) : ℂ) * convolutionalKernelH D b ε p C s t -
          (((p : ℝ) - 1) * ε : ℂ) * (g s t : ℂ) ^ (p - 1))) = 0 := by
      dsimp only [g]; rw [hzero, mul_zero]
    calc
      (((p : ℝ) - 1 : ℝ) : ℂ) *
          (deriv (fun τ ↦ F s τ) t + (b : ℂ) * F s t -
            (ε : ℂ) * (F s t) ^ p * (g s t : ℂ) ^ (p - 1))
        = (((p : ℝ) - 1 : ℝ) : ℂ) * deriv (fun τ ↦ F s τ) t *
            (((F s t) ^ (p - 1 - 1) * F s t) * convolutionalKernelH D b ε p C s t) +
          (((p : ℝ) - 1 : ℝ) : ℂ) * (b : ℂ) * F s t *
            ((F s t) ^ (p - 1) * convolutionalKernelH D b ε p C s t) -
          (((p : ℝ) - 1 : ℝ) : ℂ) * (ε : ℂ) * ((F s t) ^ (p - 1) * F s t) *
            (g s t : ℂ) ^ (p - 1) := by rw [hpow_m2, h_at_t, hpow_p]; ring
      _ = 0 := by push_cast at hstep ⊢; linear_combination hstep
  have hderiv_eq : deriv (fun τ ↦ F s τ) t =
      -(b : ℂ) * F s t + (ε : ℂ) * (F s t) ^ p * (g s t : ℂ) ^ (p - 1) := by
    linear_combination (mul_eq_zero.mp hmul).resolve_left hpm1_ne
  have hbern : (g s t : ℂ) * deriv (fun τ ↦ F s τ) t + (b : ℂ) * F s t * (g s t : ℂ) -
      (ε : ℂ) * (F s t) ^ p * (g s t : ℂ) ^ p = 0 := by rw [hderiv_eq, ← hg_p]; ring
  refine ⟨hderiv_eq ▸ hF_diff.hasDerivAt, hbern, ?_⟩
  rw [fourierConvolutionalNWS_iff,
    show deriv (fun τ ↦ uHat s τ) t =
        ((-D * (2 * π * s) ^ 2 * g s t : ℝ) : ℂ) * F s t +
          (g s t : ℂ) * deriv (fun τ ↦ F s τ) t from
      ((((hasDerivAt_heatKernelFourier_t D s t).ofReal_comp).mul hF_diff.hasDerivAt).congr_deriv
        rfl).deriv]
  dsimp only [uHat]; push_cast; linear_combination hbern

/-- Positive-real Bernoulli ODE solution in Fourier space: for $p \ge 2$,
real $C : \mathbb{R} \to \mathbb{R}$, and $h_{\mathrm{real}}(s, t) > 0$,
$F(s, t) = h_{\mathrm{real}}(s, t)^{-1/(p-1)}$ solves the Bernoulli ODE and
$\hat{u}(s, t) = g(s, t) F(s, t)$ satisfies `fourierConvolutionalNWS`. -/
theorem convolutional_bernoulli_solution_fourier
    {D b ε : ℝ} {p : ℕ} (hp : 2 ≤ p) {C : ℝ → ℝ} {h_real : ℝ → ℝ → ℝ}
    (hh_eq : ∀ s τ, (h_real s τ : ℂ) = convolutionalKernelH D b ε p (fun σ ↦ (C σ : ℂ)) s τ)
    {s t : ℝ} (hh_pos : 0 < h_real s t) :
    let F : ℝ → ℝ → ℝ := fun σ τ ↦ (h_real σ τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))
    let g : ℝ → ℝ → ℝ := heatKernelFourier D
    let uHat : ℝ → ℝ → ℝ := fun σ τ ↦ g σ τ * F σ τ
    HasDerivAt (fun τ ↦ F s τ) (-b * F s t + ε * (F s t) ^ p * (g s t) ^ (p - 1)) t ∧
      g s t * deriv (fun τ ↦ F s τ) t + b * F s t * g s t -
          ε * (F s t) ^ p * (g s t) ^ p = 0 ∧
      fourierConvolutionalNWS D b ε p (fun σ τ ↦ (uHat σ τ : ℂ)) s t := by
  intro F g uHat
  have hp1 : 1 ≤ p := le_trans (by decide) hp
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp1
  have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hd_h : HasDerivAt (fun τ ↦ h_real s τ)
      (b * ((p : ℝ) - 1) * h_real s t - ((p : ℝ) - 1) * ε * (g s t) ^ (p - 1)) t := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_convolutionalKernelH D b ε p (fun σ ↦ (C σ : ℂ)) s t)
    refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · dsimp only [Function.comp_apply]; rw [← hh_eq s τ]; exact Complex.ofReal_re _
    · dsimp only [Complex.reCLM_apply, g]
      rw [show (b * ((p : ℝ) - 1) : ℂ) * convolutionalKernelH D b ε p (fun σ ↦ (C σ : ℂ)) s t -
            (((p : ℝ) - 1) * ε : ℂ) * (heatKernelFourier D s t : ℂ) ^ (p - 1) =
          ((b * ((p : ℝ) - 1) * h_real s t -
            ((p : ℝ) - 1) * ε * (heatKernelFourier D s t) ^ (p - 1) : ℝ) : ℂ) by
        rw [← hh_eq s t]; simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul,
          ← Complex.ofReal_sub, ← Complex.ofReal_one]]
      exact Complex.ofReal_re _
  let m : ℝ := -(1 : ℝ) / ((p : ℝ) - 1)
  have hd_F : HasDerivAt (fun τ ↦ F s τ)
      (-b * F s t + ε * (F s t) ^ p * (g s t) ^ (p - 1)) t := by
    refine (hd_h.rpow_const (p := m) (Or.inl hh_pos.ne')).congr_deriv ?_
    have hpow1 : (h_real s t) ^ (m - 1) * h_real s t = F s t := by
      dsimp only [F]; rw [← Real.rpow_add_one hh_pos.ne', sub_add_cancel]
    have hpowp : (h_real s t) ^ (m - 1) = (F s t) ^ p := by
      dsimp only [F, m]; rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]
      congr 1; field_simp; ring
    have hm : m * ((p : ℝ) - 1) = -1 := by dsimp only [m]; field_simp
    change (b * ((p : ℝ) - 1) * h_real s t - ((p : ℝ) - 1) * ε * (g s t) ^ (p - 1)) * m *
        (h_real s t) ^ (m - 1) = _
    rw [show (b * ((p : ℝ) - 1) * h_real s t - ((p : ℝ) - 1) * ε * (g s t) ^ (p - 1)) * m *
          (h_real s t) ^ (m - 1) =
        (m * ((p : ℝ) - 1)) * b * ((h_real s t) ^ (m - 1) * h_real s t) -
          (m * ((p : ℝ) - 1)) * ε * (h_real s t) ^ (m - 1) * (g s t) ^ (p - 1) by ring,
      hm, hpow1, hpowp]; ring
  have hg_p : (g s t) ^ (p - 1) * g s t = (g s t) ^ p := by rw [← pow_succ, hp_sub]
  have hbern : g s t * deriv (fun τ ↦ F s τ) t + b * F s t * g s t -
      ε * (F s t) ^ p * (g s t) ^ p = 0 := by rw [hd_F.deriv, ← hg_p]; ring
  refine ⟨hd_F, hbern, ?_⟩
  have hu_deriv : deriv (fun τ ↦ (uHat s τ : ℂ)) t =
      ((-D * (2 * π * s) ^ 2 * g s t : ℝ) : ℂ) * (F s t : ℂ) +
        (g s t : ℂ) * ((deriv (fun τ ↦ F s τ) t : ℝ) : ℂ) := by
    have hmul := (((hasDerivAt_heatKernelFourier_t D s t).mul hd_F).ofReal_comp)
    rw [← hd_F.deriv] at hmul
    have hp : HasDerivAt (fun τ ↦ (uHat s τ : ℂ))
        ((-D * (2 * π * s) ^ 2 * heatKernelFourier D s t * F s t +
          heatKernelFourier D s t * deriv (fun τ ↦ F s τ) t : ℝ) : ℂ) t :=
      hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hp.deriv]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]; rfl
  rw [fourierConvolutionalNWS_iff, hu_deriv]
  dsimp only [uHat]
  have hbern_c : ((g s t * deriv (fun τ ↦ F s τ) t + b * F s t * g s t -
      ε * (F s t) ^ p * (g s t) ^ p : ℝ) : ℂ) = 0 := by rw [hbern, Complex.ofReal_zero]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg] at hbern_c ⊢
  linear_combination hbern_c

private theorem continuous_fourierInv_of_integrable {g : ℝ → ℂ} (hg : Integrable g volume) :
    Continuous (𝓕⁻ g) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) hg.comp_neg

private theorem eq_zero_of_continuous_of_fourier_eq_zero {R : ℝ → ℂ}
    (hR_cont : Continuous R) (hR_int : Integrable R volume) (hFR : ∀ s, 𝓕 R s = 0) :
    ∀ x, R x = 0 := fun x ↦ by
  have hFR_fn : 𝓕 R = 0 := funext hFR
  have hinv := congr_fun (hR_cont.fourierInv_fourier_eq hR_int
    (by rw [hFR_fn]; exact integrable_zero _ _ _)) x
  rw [hFR_fn, Real.fourierInv_eq] at hinv
  simpa using hinv.symm

private theorem continuous_iteratedConv_of_bdd_continuous {u : ℝ → ℂ}
    (hu_cont : Continuous u) (hu_bdd : BddAbove (Set.range fun x ↦ ‖u x‖))
    (hu_int : Integrable u volume) :
    ∀ n : ℕ, Continuous (iteratedConv n u)
  | 0 => hu_cont
  | n + 1 => by
      rw [iteratedConv_succ]
      exact BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℂ)
        hu_bdd (integrable_iteratedConv hu_int n) hu_cont

private theorem continuous_convolutionalKernelH_s (D b ε : ℝ) (p : ℕ) {C : ℝ → ℝ}
    (hC : Continuous C) (τ : ℝ) :
    Continuous (fun s ↦ convolutionalKernelH D b ε p (fun σ ↦ (C σ : ℂ)) s τ) := by
  have hint_cont : Continuous (fun s : ℝ ↦
      ∫ u in (0 : ℝ)..τ,
        (heatKernelFourier D s u : ℂ) ^ (p - 1) * (Real.exp (-b * ((p : ℝ) - 1) * u) : ℂ)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s u ↦
        (heatKernelFourier D s u : ℂ) ^ (p - 1) * (Real.exp (-b * ((p : ℝ) - 1) * u) : ℂ))
      ?_ 0 τ
    simp_rw [heatKernelFourier_apply]; fun_prop
  rw [funext fun s ↦ convolutionalKernelH_apply D b ε p (fun σ ↦ (C σ : ℂ)) s τ]
  exact continuous_const.mul
    ((Complex.continuous_ofReal.comp hC).sub (continuous_const.mul hint_cont))

/-- General Solution Theorem (Example ): for $D > 0$, $t > 0$, $p \ge 2$,
and positive real kernel $h_{\mathrm{real}}(s, \tau) > 0$ on an open neighborhood $U$ of $t$,
setting $F(s, \tau) = h_{\mathrm{real}}(s, \tau)^{-1/(p-1)}$ and
$f(x, \tau) = \mathscr{F}^{-1}\{F(\cdot, \tau)\}(x)$ yields a classical solution
$u(x, \tau) = (G(\cdot, \tau) * f(\cdot, \tau))(x)$ to `convolutionalNWS D b ε p u x t` under
spatial and frequency $L^1$ domination. -/
theorem general_solution_convolutional_nws
    {D b ε t : ℝ} {p : ℕ} {C : ℝ → ℝ} {h_real : ℝ → ℝ → ℝ} {U : Set ℝ}
    {B_freq B_space : ℝ → ℝ}
    (hD : 0 < D) (ht : 0 < t) (hp : 2 ≤ p)
    (hU : IsOpen U) (htU : t ∈ U) (hC_cont : Continuous C)
    (hh_eq : ∀ s τ, (h_real s τ : ℂ) = convolutionalKernelH D b ε p (fun σ ↦ (C σ : ℂ)) s τ)
    (hh_pos : ∀ s, ∀ τ ∈ U, 0 < h_real s τ)
    (hBF : Integrable B_freq volume)
    (hF_bound : ∀ s, ∀ τ ∈ U,
      |(h_real s τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))| ≤ B_freq s)
    (hF'_bound : ∀ s, ∀ τ ∈ U,
      |deriv (fun θ ↦ (h_real s θ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))) τ| ≤ B_freq s)
    (hBf : Integrable B_space volume)
    (hf_bound : ∀ ξ, ∀ τ ∈ U,
      ‖𝓕⁻ (fun s ↦ (((h_real s τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) : ℝ) : ℂ)) ξ‖ ≤ B_space ξ)
    (hf'_bound : ∀ ξ, ∀ τ ∈ U,
      ‖deriv (fun θ ↦
        𝓕⁻ (fun s ↦ (((h_real s θ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) : ℝ) : ℂ)) ξ) τ‖ ≤ B_space ξ)
    (x : ℝ) :
    let F : ℝ → ℝ → ℝ := fun s τ ↦ (h_real s τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))
    let f : ℝ → ℝ → ℂ := fun ξ τ ↦ 𝓕⁻ (fun s ↦ (F s τ : ℂ)) ξ
    let u : ℝ → ℝ → ℂ := fun ξ τ ↦
      MeasureTheory.convolution (fun η ↦ (heatKernel D η τ : ℂ)) (fun η ↦ f η τ)
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume ξ
    convolutionalNWS D b ε p u x t := by
  intro F f u
  have hp1 : 1 ≤ p := le_trans (by decide) hp
  have hU_nhds : U ∈ 𝓝 t := hU.mem_nhds htU
  have hh_cont_s : ∀ τ, Continuous (fun s ↦ h_real s τ) := fun τ ↦
    (Complex.continuous_re.comp (continuous_convolutionalKernelH_s D b ε p hC_cont τ)).congr
      fun s ↦ by dsimp only [Function.comp_apply]; rw [← hh_eq s τ]; exact Complex.ofReal_re _
  have hF_cont_real : ∀ τ ∈ U, Continuous (fun s ↦ F s τ) := fun τ hτ ↦
    continuous_iff_continuousAt.mpr fun s ↦
      ContinuousAt.comp (g := fun y : ℝ ↦ y ^ (-(1 : ℝ) / ((p : ℝ) - 1)))
        (Real.continuousAt_rpow_const (h_real s τ) _ (Or.inl (hh_pos s τ hτ).ne'))
        ((hh_cont_s τ).continuousAt (x := s))
  have hF_cont_s : ∀ τ ∈ U, Continuous (fun s ↦ (F s τ : ℂ)) :=
    fun τ hτ ↦ Complex.continuous_ofReal.comp (hF_cont_real τ hτ)
  have hF_int : ∀ τ ∈ U, Integrable (fun s ↦ (F s τ : ℂ)) volume := fun τ hτ ↦
    hBF.mono' (hF_cont_s τ hτ).aestronglyMeasurable (Eventually.of_forall fun s ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hF_bound s τ hτ)
  have hF_deriv_pt : ∀ s, ∀ τ ∈ U, HasDerivAt (fun θ ↦ F s θ)
      (-b * F s τ + ε * (F s τ) ^ p * (heatKernelFourier D s τ) ^ (p - 1)) τ :=
    fun s τ hτ ↦ (convolutional_bernoulli_solution_fourier hp hh_eq (hh_pos s τ hτ)).1
  let F'_c : ℝ → ℝ → ℂ := fun s τ ↦ ((deriv (fun θ ↦ F s θ) τ : ℝ) : ℂ)
  have hF'_cont_s : ∀ τ ∈ U, Continuous (fun s ↦ F'_c s τ) := fun τ hτ ↦ by
    have hFc := hF_cont_real τ hτ
    have hrew : (fun s ↦ F'_c s τ) = fun s ↦
        ((-b * F s τ + ε * (F s τ) ^ p * (heatKernelFourier D s τ) ^ (p - 1) : ℝ) : ℂ) :=
      funext fun s ↦ congr_arg Complex.ofReal (hF_deriv_pt s τ hτ).deriv
    rw [hrew]; simp_rw [heatKernelFourier_apply]; fun_prop
  have hF'_int_t : Integrable (fun s ↦ F'_c s t) volume :=
    hBF.mono' (hF'_cont_s t htU).aestronglyMeasurable (Eventually.of_forall fun s ↦ by
      dsimp only [F'_c]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hF'_bound s t htU)
  have hf_diff_U : ∀ ξ, ∀ τ ∈ U, HasDerivAt (fun θ ↦ f ξ θ) (𝓕⁻ (fun s ↦ F'_c s τ) ξ) τ := by
    intro ξ τ hτ
    have hU_τ : U ∈ 𝓝 τ := hU.mem_nhds hτ
    have h_meas : ∀ᶠ θ in 𝓝 τ, AEStronglyMeasurable (fun s ↦ (F s θ : ℂ)) volume := by
      filter_upwards [hU_τ] with θ hθ; exact (hF_cont_s θ hθ).aestronglyMeasurable
    have h_dom : ∀ᵐ s ∂volume, ∀ θ ∈ U, ‖F'_c s θ‖ ≤ B_freq s :=
      Eventually.of_forall fun s θ hθ ↦ by
        dsimp only [F'_c]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hF'_bound s θ hθ
    have h_pt : ∀ᵐ s ∂volume, ∀ θ ∈ U, HasDerivAt (fun η ↦ (F s η : ℂ)) (F'_c s θ) θ :=
      Eventually.of_forall fun s θ hθ ↦
        ((hF_deriv_pt s θ hθ).ofReal_comp).congr_deriv
          (congr_arg Complex.ofReal (hF_deriv_pt s θ hθ).deriv).symm
    have hd := hasDerivAt_oscillatory_integral (2 * π * ξ) hU_τ h_meas (hF_int τ hτ)
      (hF'_cont_s τ hτ).aestronglyMeasurable hBF h_dom h_pt
    have hinv_eq : ∀ g : ℝ → ℂ,
        𝓕⁻ g ξ = ∫ s : ℝ, Complex.exp (↑(2 * π * ξ * s) * Complex.I) * g s := fun g ↦ by
      rw [Real.fourierInv_eq']
      congr 1 with s
      rw [real_inner_comm, RCLike.inner_apply, conj_trivial, smul_eq_mul]; congr 2; push_cast; ring
    simpa only [f, hinv_eq] using hd
  have hf_cont : ∀ τ ∈ U, Continuous (fun ξ ↦ f ξ τ) :=
    fun τ hτ ↦ continuous_fourierInv_of_integrable (hF_int τ hτ)
  have hf'_eq_t : (fun ξ ↦ deriv (fun θ ↦ f ξ θ) t) = 𝓕⁻ (fun s ↦ F'_c s t) :=
    funext fun ξ ↦ (hf_diff_U ξ t htU).deriv
  have hf'_cont_t : Continuous (fun ξ ↦ deriv (fun θ ↦ f ξ θ) t) := by
    rw [hf'_eq_t]; exact continuous_fourierInv_of_integrable hF'_int_t
  have hf_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun ξ ↦ f ξ τ) volume := by
    filter_upwards [hU_nhds] with τ hτ; exact (hf_cont τ hτ).aestronglyMeasurable
  rw [convolutionalNWS_iff, convolutional_ansatz_cancels_heat_terms hD ht hU_nhds hf_meas
    hf'_cont_t.aestronglyMeasurable (fun ξ τ hτ ↦ (hf_diff_U ξ τ hτ).differentiableAt)
    hBf hBf (Eventually.of_forall hf_bound) (Eventually.of_forall hf'_bound) x]
  let G : ℝ → ℂ := fun η ↦ (heatKernel D η t : ℂ)
  let R : ℝ → ℂ := fun ξ ↦
    ((MeasureTheory.convolution G (fun η ↦ deriv (fun τ ↦ f η τ) t)
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) ξ + (b : ℂ) * u ξ t) -
      (ε : ℂ) * iteratedConv (p - 1) (fun η ↦ u η t) ξ
  change R x = 0
  have hf_int_t : Integrable (fun η ↦ f η t) volume :=
    hBf.mono' (hf_cont t htU).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ hf_bound ξ t htU)
  have hf'_int_t : Integrable (fun η ↦ deriv (fun τ ↦ f η τ) t) volume :=
    hBf.mono' hf'_cont_t.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ hf'_bound ξ t htU)
  have hG_int : Integrable G volume :=
    Complex.ofRealCLM.integrable_comp (integrable_heatKernel hD ht)
  have hG_cont : Continuous G := by dsimp only [G]; simp_rw [heatKernel_apply]; fun_prop
  obtain ⟨_, ⟨M₀, hM₀⟩, _, _⟩ := heatKernel_complex_spatial_bounds hD ht
  have hG_bdd : BddAbove (Set.range fun y ↦ ‖G y‖) := ⟨M₀, by rintro _ ⟨y, rfl⟩; exact hM₀ y⟩
  have hu_int : Integrable (fun η ↦ u η t) volume :=
    hG_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hf_int_t
  have hu_cont : Continuous (fun η ↦ u η t) :=
    BddAbove.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℂ)
      hG_bdd hG_cont hf_int_t
  have hu_bdd : BddAbove (Set.range fun y ↦ ‖u y t‖) := by
    refine ⟨M₀ * ∫ η, ‖f η t‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only [u]; rw [MeasureTheory.convolution_eq_swap (ContinuousLinearMap.mul ℝ ℂ)]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hf_int_t.norm.const_mul M₀) (Eventually.of_forall fun ξ ↦ ?_)).trans_eq
        (MeasureTheory.integral_const_mul _ _))
    dsimp only
    rw [ContinuousLinearMap.mul_apply', norm_mul]
    exact mul_le_mul_of_nonneg_right (hM₀ (y - ξ)) (norm_nonneg _)
  have hR_cont : Continuous R :=
    ((BddAbove.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℂ)
      hG_bdd hG_cont hf'_int_t).add (continuous_const.mul hu_cont)).sub
      (continuous_const.mul
        (continuous_iteratedConv_of_bdd_continuous hu_cont hu_bdd hu_int (p - 1)))
  have hGf'_int : Integrable (MeasureTheory.convolution G (fun η ↦ deriv (fun τ ↦ f η τ) t)
      (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) volume :=
    hG_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hf'_int_t
  have hit_int : Integrable (iteratedConv (p - 1) (fun η ↦ u η t)) volume :=
    integrable_iteratedConv hu_int (p - 1)
  have hf1_int : Integrable (fun ξ ↦
      (MeasureTheory.convolution G (fun η ↦ deriv (fun τ ↦ f η τ) t)
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume) ξ + (b : ℂ) * u ξ t) volume :=
    hGf'_int.add (hu_int.const_mul (b : ℂ))
  have hR_int : Integrable R volume := hf1_int.sub (hit_int.const_mul (ε : ℂ))
  have hinv_F : ∀ s, 𝓕 (fun η ↦ f η t) s = (F s t : ℂ) := fun s ↦ by
    have hF_f_int : Integrable (𝓕 (fun σ ↦ (F σ t : ℂ))) volume := by
      have hneg : 𝓕 (fun σ ↦ (F σ t : ℂ)) = fun η ↦ f (-η) t :=
        funext fun η ↦ by
          dsimp only [f]; rw [Real.fourierInv_eq_fourier_neg, neg_neg]
      rw [hneg]; exact hf_int_t.comp_neg
    exact congr_fun ((hF_cont_s t htU).fourier_fourierInv_eq (hF_int t htU) hF_f_int) s
  have hinv_F' : ∀ s, 𝓕 (fun η ↦ deriv (fun τ ↦ f η τ) t) s = F'_c s t := fun s ↦ by
    rw [hf'_eq_t]
    have hF'_f_int : Integrable (𝓕 (fun σ ↦ F'_c σ t)) volume := by
      have hneg : 𝓕 (fun σ ↦ F'_c σ t) = fun η ↦ deriv (fun τ ↦ f (-η) τ) t :=
        funext fun η ↦ by
          rw [congr_fun hf'_eq_t (-η), Real.fourierInv_eq_fourier_neg, neg_neg]
      rw [hneg]; exact hf'_int_t.comp_neg
    exact congr_fun ((hF'_cont_s t htU).fourier_fourierInv_eq hF'_int_t hF'_f_int) s
  refine eq_zero_of_continuous_of_fourier_eq_zero hR_cont hR_int (fun s ↦ ?_) x
  dsimp only [R]
  rw [fourier_sub_apply hf1_int (hit_int.const_mul (ε : ℂ)),
    fourier_add_apply hGf'_int (hu_int.const_mul (b : ℂ)),
    fourier_const_mul, fourier_const_mul, fourier_convolution hG_int hf'_int_t,
    fourier_iteratedConv hu_int (p - 1) s, Nat.sub_add_cancel hp1,
    show 𝓕 (fun η ↦ u η t) s = (heatKernelFourier D s t : ℂ) * (F s t : ℂ) by
      dsimp only [u]
      rw [fourier_convolution hG_int hf_int_t, fourier_heatKernel hD ht s, hinv_F s],
    fourier_heatKernel hD ht s, hinv_F' s, mul_pow]
  dsimp only [F'_c]
  have hbern := (convolutional_bernoulli_solution_fourier hp hh_eq (hh_pos s t htU)).2.1
  have hbern_c : ((heatKernelFourier D s t * deriv (fun τ ↦ F s τ) t +
      b * F s t * heatKernelFourier D s t -
      ε * (F s t) ^ p * (heatKernelFourier D s t) ^ p : ℝ) : ℂ) = 0 := by
    rw [hbern, Complex.ofReal_zero]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    at hbern_c
  linear_combination hbern_c

private theorem fourierInv_exp_neg_pi_sq (x : ℝ) :
    𝓕⁻ (fun s : ℝ ↦ (Real.exp (-π * s ^ 2) : ℂ)) x = (Real.exp (-π * x ^ 2) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg]
  have hfun : (fun s : ℝ ↦ (Real.exp (-π * s ^ 2) : ℂ)) =
      fun s : ℝ ↦ Complex.exp (-(π : ℂ) * (1 : ℂ) * (s : ℂ) ^ 2) := by
    ext s; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hfun, congr_fun (fourier_gaussian_pi (b := 1) (by simp)) (-x)]
  simp [Complex.ofReal_exp]

/-- Concrete non-vacuous instantiation of `general_solution_convolutional_nws` on a Gaussian
frequency profile $C(s) = e^{(p-1)\pi s^2}$ at $\epsilon = 0$ for any $D > 0$, $b \in \mathbb{R}$,
$t > 0$, and $p \ge 2$, verifying joint satisfiability of all hypotheses. -/
theorem general_solution_convolutional_nws_gaussian_example
    {D b t : ℝ} {p : ℕ} (hD : 0 < D) (ht : 0 < t) (hp : 2 ≤ p) (x : ℝ) :
    let C : ℝ → ℝ := fun s ↦ Real.exp (((p : ℝ) - 1) * π * s ^ 2)
    let h_real : ℝ → ℝ → ℝ := fun s τ ↦ Real.exp (b * ((p : ℝ) - 1) * τ) * C s
    let F : ℝ → ℝ → ℝ := fun s τ ↦ (h_real s τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))
    let f : ℝ → ℝ → ℂ := fun ξ τ ↦ 𝓕⁻ (fun s ↦ (F s τ : ℂ)) ξ
    let u : ℝ → ℝ → ℂ := fun ξ τ ↦
      MeasureTheory.convolution (fun η ↦ (heatKernel D η τ : ℂ)) (fun η ↦ f η τ)
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume ξ
    convolutionalNWS D b 0 p u x t := by
  intro C h_real F f u
  have hpm1_pos : 0 < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hh_eq : ∀ s τ, (h_real s τ : ℂ) =
      convolutionalKernelH D b 0 p (fun σ ↦ (C σ : ℂ)) s τ := fun s τ ↦ by
    dsimp only [h_real]; rw [convolutionalKernelH_apply]; simp
  have hF_simp : ∀ s τ, F s τ = Real.exp (-b * τ) * Real.exp (-π * s ^ 2) := fun s τ ↦ by
    dsimp only [F, h_real, C]
    rw [← Real.exp_add, ← Real.exp_mul, ← Real.exp_add]
    congr 1; field_simp [hpm1_pos.ne']; ring
  have hf_simp : ∀ ξ τ, f ξ τ = ((Real.exp (-b * τ) * Real.exp (-π * ξ ^ 2) : ℝ) : ℂ) :=
    fun ξ τ ↦ by
      dsimp only [f]; simp_rw [hF_simp, Complex.ofReal_mul]
      have hpull : 𝓕⁻ (fun s : ℝ ↦ (Real.exp (-b * τ) : ℂ) * (Real.exp (-π * s ^ 2) : ℂ)) ξ =
          (Real.exp (-b * τ) : ℂ) * 𝓕⁻ (fun s : ℝ ↦ (Real.exp (-π * s ^ 2) : ℂ)) ξ := by
        rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
        exact fourier_const_mul _ _ (-ξ)
      rw [hpull, fourierInv_exp_neg_pi_sq ξ, ← Complex.ofReal_mul]
  let U : Set ℝ := Set.Ioo (t / 2) (3 * t / 2)
  let M : ℝ := (1 + |b|) * max (Real.exp (-b * (t / 2))) (Real.exp (-b * (3 * t / 2)))
  let B : ℝ → ℝ := fun z ↦ M * Real.exp (-π * z ^ 2)
  have hB_int : Integrable B volume := (integrable_exp_neg_mul_sq Real.pi_pos).const_mul M
  have hexp_le : ∀ τ ∈ U, Real.exp (-b * τ) ≤
      max (Real.exp (-b * (t / 2))) (Real.exp (-b * (3 * t / 2))) := fun τ hτ ↦ by
    rcases le_total 0 b with hb0 | hb0
    · exact le_max_of_le_left (Real.exp_le_exp.mpr (by nlinarith [hτ.1]))
    · exact le_max_of_le_right (Real.exp_le_exp.mpr (by nlinarith [hτ.2]))
  have hbd_val : ∀ z, ∀ τ ∈ U, |Real.exp (-b * τ) * Real.exp (-π * z ^ 2)| ≤ B z := fun z τ hτ ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    simpa only [one_mul] using mul_le_mul (le_add_of_nonneg_right (abs_nonneg b)) (hexp_le τ hτ)
      (Real.exp_nonneg _) (by positivity : 0 ≤ 1 + |b|)
  have hbd_der : ∀ z, ∀ τ ∈ U, |-b * Real.exp (-b * τ) * Real.exp (-π * z ^ 2)| ≤ B z :=
    fun z τ hτ ↦ by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (hexp_le τ hτ) (Real.exp_nonneg _) (by positivity))
        (Real.exp_nonneg _)
  refine general_solution_convolutional_nws (U := U) (B_freq := B) (B_space := B)
    hD ht hp isOpen_Ioo ⟨by linarith, by linarith⟩ (by dsimp only [C]; fun_prop)
    hh_eq (fun s τ _ ↦ by dsimp only [h_real, C]; positivity) hB_int
    (fun s τ hτ ↦ by change |F s τ| ≤ B s; rw [hF_simp]; exact hbd_val s τ hτ)
    (fun s τ hτ ↦ ?_) hB_int
    (fun ξ τ hτ ↦ by
      change ‖f ξ τ‖ ≤ B ξ; rw [hf_simp, Complex.norm_real, Real.norm_eq_abs]; exact hbd_val ξ τ hτ)
    (fun ξ τ hτ ↦ ?_) x
  · change |deriv (fun θ ↦ F s θ) τ| ≤ B s
    have hd : HasDerivAt (fun θ ↦ F s θ) (-b * Real.exp (-b * τ) * Real.exp (-π * s ^ 2)) τ := by
      rw [funext (hF_simp s)]
      exact (by simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-b)).exp :
        HasDerivAt (fun θ ↦ Real.exp (-b * θ)) _ τ).mul_const _
    rw [hd.deriv]; exact hbd_der s τ hτ
  · change ‖deriv (fun θ ↦ f ξ θ) τ‖ ≤ B ξ
    have hd : HasDerivAt (fun θ ↦ f ξ θ)
        (((-b * Real.exp (-b * τ) * Real.exp (-π * ξ ^ 2) : ℝ) : ℂ)) τ := by
      rw [funext (hf_simp ξ)]
      exact ((by simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-b)).exp :
        HasDerivAt (fun θ ↦ Real.exp (-b * θ)) _ τ).mul_const _).ofReal_comp
    rw [hd.deriv, Complex.norm_real, Real.norm_eq_abs]; exact hbd_der ξ τ hτ

end

end Papers.arxiv_2008_01726
