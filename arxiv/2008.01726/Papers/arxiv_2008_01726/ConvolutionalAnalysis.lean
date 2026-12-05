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
public import Papers.arxiv_2008_01726.ConvolutionalNWS

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2.1 Analysis: Specific Kernel, Dirac Limit, Singularity Time, and Asymptotics

Formalizes the Dirac-delta heat-kernel limit (Section 1, p. 4) and Section 2.1 ("Analysis",
lines 422–470: eq. `\ref{specificsoln}`, zero-time impulse property, linear limit, positivity
regimes, blow-up singularity time `\ref{root}`, and $t \to \infty$ / $p \to \infty$ asymptotics)
of Luisiana X. Cundin, *General Solution For Generalised Newell-Whitehead-Segel Equations*
(`arXiv:2008.01726v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2008_01726.integral_heatKernel_eq_one`,
  `Papers.arxiv_2008_01726.heatKernel_tendsto_zero_of_ne_zero`, and
  `Papers.arxiv_2008_01726.convolution_heatKernel_tendsto`: Normalization and Dirac-delta limit
  of `heatKernel` as $t \to 0^+$.
- `Papers.arxiv_2008_01726.convolutionalKernelH_eq_specificH`,
  `Papers.arxiv_2008_01726.convolutionalSpecificH_zero_time`,
  `Papers.arxiv_2008_01726.convolutional_solution_linear_limit`,
  `Papers.arxiv_2008_01726.convolutionalSpecificH_pos_of_eps_nonpos`,
  `Papers.arxiv_2008_01726.convolutionalSpecificH_pos_of_nonneg_le`, and
  `Papers.arxiv_2008_01726.convolutional_specific_solves_fourierNWS`: Specific kernel evaluation,
  positivity regimes, and explicit Fourier NWS solutions.
- `Papers.arxiv_2008_01726.singularityTime_neg_of_eps_neg`,
  `Papers.arxiv_2008_01726.singularityTime_is_root`,
  `Papers.arxiv_2008_01726.tendsto_singularityTime_atTop`,
  `Papers.arxiv_2008_01726.tendsto_convolutionalSpecificH_atTop`,
  `Papers.arxiv_2008_01726.tendsto_convolutional_specific_fourier_atTop`, and
  `Papers.arxiv_2008_01726.tendsto_convolutionalKernel_p_atTop`: Critical time analysis and
  large-time / large-$p$ asymptotics.

## Source correspondence

Corresponds to `2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`
(`arXiv:2008.01726v1`), Section 1 (p. 4) and Section 2.1 (lines 422–470: ,
).
-/

namespace Papers.arxiv_2008_01726

open MeasureTheory Filter Set Real
open scoped NNReal Topology FourierTransform Convolution

public section

/-! ### Part 1: Normalization and Dirac-Delta Limit of the Heat Kernel -/

/-- Total spatial integral of `heatKernel D · t` equals `1` for `0 < D` and `0 < t`. -/
theorem integral_heatKernel_eq_one {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x : ℝ, heatKernel D x t = 1 := by
  rw [funext (heatKernel_eq_tauCeti_heatKernel hD ht), TauCeti.integral_heatKernel (mul_pos hD ht)]

/-- For any nonzero spatial point `x ≠ 0`, `heatKernel D x t → 0` as `t → 0⁺`. -/
theorem heatKernel_tendsto_zero_of_ne_zero {D x : ℝ} (hD : 0 < D) (hx : x ≠ 0) :
    Tendsto (fun t ↦ heatKernel D x t) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := x ^ 2 / (4 * D)
  have hc : 0 < c := by positivity
  have hu_atTop : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hsq_zero : Tendsto (fun u : ℝ ↦ √u * Real.exp (-c * u)) atTop (𝓝 0) := by
    have hupper : ∀ᶠ u in atTop,
        0 ≤ √u * Real.exp (-c * u) ∧ √u * Real.exp (-c * u) ≤ (4 / c ^ 2) * u⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      refine ⟨by positivity, ?_⟩
      have hexp1 : c * u / 2 ≤ Real.exp (c * u / 2) := by
        linarith [Real.add_one_le_exp (c * u / 2)]
      have hexp2 : (c * u) ^ 2 / 4 ≤ Real.exp (c * u) := by
        have hsq := mul_self_le_mul_self (by positivity) hexp1
        rw [← Real.exp_add, show c * u / 2 + c * u / 2 = c * u by ring] at hsq
        linarith
      have hre : Real.exp (-c * u) ≤ 4 / (c * u) ^ 2 := by
        rw [show -c * u = -(c * u) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
        have hpos_exp : 0 < Real.exp (c * u) := Real.exp_pos _
        calc
          (Real.exp (c * u))⁻¹ * (c * u) ^ 2
            ≤ (Real.exp (c * u))⁻¹ * (4 * Real.exp (c * u)) := by gcongr; linarith
          _ = 4 := by field_simp [hpos_exp.ne']
      have hsqrt_le : √u ≤ u := by
        calc
          √u ≤ √(u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = u := Real.sqrt_sq hu_pos.le
      calc
        √u * Real.exp (-c * u) ≤ u * (4 / (c * u) ^ 2) :=
          mul_le_mul hsqrt_le hre (Real.exp_nonneg _) hu_pos.le
        _ = (4 / c ^ 2) * u⁻¹ := by field_simp [hc.ne', hu_pos.ne']
    have hlim : Tendsto (fun u : ℝ ↦ (4 / c ^ 2) * u⁻¹) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (4 / c ^ 2)
      rwa [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hupper.mono fun _ h ↦ h.1) (hupper.mono fun _ h ↦ h.2)
  have hcomp : Tendsto (fun t : ℝ ↦ (√(4 * π * D))⁻¹ * (√(t⁻¹) * Real.exp (-c * t⁻¹)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (hsq_zero.comp hu_atTop)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hsq : √(4 * π * D * t) = √(4 * π * D) * √t := by
    rw [Real.sqrt_mul (by positivity)]
  have hexp : -x ^ 2 / (4 * D * t) = -c * t⁻¹ := by dsimp only [c]; ring
  rw [heatKernel_apply, hsq, mul_inv, Real.sqrt_inv, hexp]
  ring

/-- Heat-kernel convolution recovers bounded continuous data pointwise as `t → 0⁺`
(`G(·, t) → δ` as `t → 0⁺`, Section 1 p. 4 & Section 2.1 p. 8). -/
theorem convolution_heatKernel_tendsto {D : ℝ} (hD : 0 < D) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (M : ℝ) (hM : ∀ y, |φ y| ≤ M) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ y : ℝ, heatKernel D y t * φ (x - y)) (𝓝[>] 0) (𝓝 (φ x)) := by
  have heq : EqOn (fun t : ℝ ↦ ∫ y : ℝ, heatKernel D y t * φ (x - y))
      (fun t : ℝ ↦ (√π)⁻¹ * ∫ z : ℝ, Real.exp (-z ^ 2) * φ (x - √(4 * D * t) * z))
      (Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hc : 0 < √(4 * D * t) := by positivity
    have hsub := MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ ↦ heatKernel D y t * φ (x - y)) (√(4 * D * t))
    rw [abs_of_pos (inv_pos.mpr hc), smul_eq_mul] at hsub
    have hmul : ∫ y : ℝ, heatKernel D y t * φ (x - y) = √(4 * D * t) *
        ∫ z : ℝ, heatKernel D (√(4 * D * t) * z) t * φ (x - √(4 * D * t) * z) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    dsimp only
    rw [hmul, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1 with z
    have hsq : √(4 * π * D * t) = √π * √(4 * D * t) := by
      rw [show 4 * π * D * t = π * (4 * D * t) by ring, Real.sqrt_mul Real.pi_pos.le]
    have hexp : -(√(4 * D * t) * z) ^ 2 / (4 * D * t) = -z ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hD.ne', ht_pos.ne']
    rw [heatKernel_apply, hsq, hexp, mul_inv]
    field_simp [hc.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hint_bd : Integrable (fun z : ℝ ↦ M * Real.exp (-z ^ 2)) volume := by
    simpa [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul M
  have hdom : Tendsto (fun t : ℝ ↦ ∫ z : ℝ, Real.exp (-z ^ 2) * φ (x - √(4 * D * t) * z))
      (𝓝[>] 0) (𝓝 (∫ z : ℝ, Real.exp (-z ^ 2) * φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ M * Real.exp (-z ^ 2))
      ?_ ?_ hint_bd ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact ((Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
        (hφ.comp (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t _
      refine Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_nonneg _)
    · refine Eventually.of_forall fun z ↦ ?_
      have harg : Tendsto (fun t : ℝ ↦ x - √(4 * D * t) * z) (𝓝[>] 0) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ ↦ x - √(4 * D * t) * z) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul ((hφ.continuousAt (x := x)).tendsto.comp harg)
  have hscale := hdom.const_mul (√π)⁻¹
  rw [MeasureTheory.integral_mul_const, show ∫ a : ℝ, Real.exp (-a ^ 2) = √π by
    simpa using integral_gaussian (1 : ℝ),
    show (√π)⁻¹ * (√π * φ x) = φ x by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']] at hscale
  exact hscale.congr'
    (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ (heq ht).symm))

/-! ### Part 2: Section 2.1 Specific Kernel, Positivity Regimes, Singularity Time, and Limits -/

/-- Exact closed-form evaluation of `convolutionalKernelH` for $C(s) = 1$ (Section 2.1,
eq. `\ref{specificsoln}`). -/
theorem convolutionalKernelH_eq_specificH
    {D b ε s : ℝ} {p : ℕ} (hp : 2 ≤ p) (hbD : b + D * (2 * π * s) ^ 2 ≠ 0) (t : ℝ) :
    convolutionalKernelH D b ε p (fun _ ↦ 1) s t =
      ((Real.exp (b * ((p : ℝ) - 1) * t) * convolutionalSpecificH D b ε p s t : ℝ) : ℂ) := by
  have hp1 : 1 ≤ p := le_trans (by decide) hp
  have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hpm1_nat : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
  let α : ℝ := b + D * (2 * π * s) ^ 2
  let c : ℝ := -((p : ℝ) - 1) * α
  have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hpm1_ne) hbD
  have hint_eq : (∫ τ in (0 : ℝ)..t,
      (heatKernelFourier D s τ) ^ (p - 1) * Real.exp (-b * ((p : ℝ) - 1) * τ)) =
      (Real.exp (c * t) - 1) / c := by
    have hfun : (fun τ : ℝ ↦
        (heatKernelFourier D s τ) ^ (p - 1) * Real.exp (-b * ((p : ℝ) - 1) * τ)) =
        fun τ : ℝ ↦ Real.exp (c * τ) := by
      ext τ; rw [heatKernelFourier_apply, ← Real.exp_nat_mul, hpm1_nat, ← Real.exp_add]
      congr 1; dsimp only [c, α]; ring
    rw [hfun]
    have hprim : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ Real.exp (c * u) / c) (Real.exp (c * τ)) τ := fun τ _ ↦
      ((by simpa [mul_comm] using ((hasDerivAt_id τ).const_mul c).exp :
        HasDerivAt (fun u ↦ Real.exp (c * u)) _ τ).div_const c).congr_deriv
        (by field_simp [hc_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
    simp [sub_div]
  rw [convolutionalKernelH_apply]
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  rw [hint_eq]
  have hreal : Real.exp (b * ((p : ℝ) - 1) * t) *
        (1 - ((p : ℝ) - 1) * ε * ((Real.exp (c * t) - 1) / c)) =
      Real.exp (b * ((p : ℝ) - 1) * t) * convolutionalSpecificH D b ε p s t := by
    rw [convolutionalSpecificH_apply]
    congr 1
    rw [show c * t = -((p : ℝ) - 1) * (D * (2 * π * s) ^ 2 * t + b * t) by
      dsimp only [c, α]; ring]
    dsimp only [c]; field_simp [hpm1_ne, hbD]; ring
  rw [← hreal]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]

/-- At $t = 0$, the normalized specific kernel `convolutionalSpecificH` equals $1$ whenever
$b + D (2\pi s)^2 \neq 0$ (Section 2.1, p. 8). -/
theorem convolutionalSpecificH_zero_time
    {D b ε s : ℝ} (p : ℕ) (hbD : b + D * (2 * π * s) ^ 2 ≠ 0) :
    convolutionalSpecificH D b ε p s 0 = 1 := by
  refine mul_right_cancel₀ hbD ?_
  rw [convolutionalSpecificH_apply, one_mul]
  simp only [mul_zero, add_zero, Real.exp_zero, mul_one, sub_mul, add_mul, div_mul_cancel₀ _ hbD]
  ring

private theorem deriv_deriv_ofReal_apply {g g' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y)
    {g'' x : ℝ} (hg' : HasDerivAt g' g'' x) :
    deriv (deriv (fun ξ ↦ (g ξ : ℂ))) x = (g'' : ℂ) := by
  have hd1 : deriv (fun ξ ↦ (g ξ : ℂ)) = fun y ↦ (g' y : ℂ) :=
    funext fun y ↦ ((hg y).ofReal_comp).deriv
  rw [hd1]; exact (hg'.ofReal_comp).deriv

/-- Linear-convective limit ($\epsilon = 0$, $C = 1$, Section 2.1, line 438): the kernel reduces to
$e^{b(p-1)t}$, the inverse Fourier transform of $\hat{u}(s, t) = g(s, t) h(s, t)^{-1/(p-1)}$ equals
$G(x, t) e^{-b t}$, and $u(x, t) = G(x, t) e^{-b t}$ satisfies `convolutionalNWS D b 0 p u x t`. -/
theorem convolutional_solution_linear_limit
    {D b t : ℝ} {p : ℕ} (hD : 0 < D) (ht : 0 < t) (hp : 2 ≤ p) (x : ℝ) :
    let h_real : ℝ → ℝ := fun τ ↦ Real.exp (b * ((p : ℝ) - 1) * τ)
    let uHat : ℝ → ℝ → ℝ := fun s τ ↦
      heatKernelFourier D s τ * (h_real τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))
    let u : ℝ → ℝ → ℂ := fun ξ τ ↦ ((heatKernel D ξ τ * Real.exp (-b * τ) : ℝ) : ℂ)
    (∀ s : ℝ, convolutionalKernelH D b 0 p (fun _ ↦ 1) s t = (h_real t : ℂ)) ∧
      𝓕⁻ (fun s ↦ (uHat s t : ℂ)) x = u x t ∧
      convolutionalNWS D b 0 p u x t := by
  intro h_real uHat u
  have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hrpow : ∀ τ : ℝ, (h_real τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) = Real.exp (-b * τ) := fun τ ↦ by
    dsimp only [h_real]; rw [← Real.exp_mul]; congr 1; field_simp [hpm1_ne]
  refine ⟨fun s ↦ by rw [convolutionalKernelH_apply]; simp [h_real], ?_, ?_⟩
  · have huHat_eq : (fun s : ℝ ↦ (uHat s t : ℂ)) =
        fun s : ℝ ↦ (Real.exp (-b * t) : ℂ) * (heatKernelFourier D s t : ℂ) := by
      ext s; dsimp only [uHat]; rw [hrpow t, Complex.ofReal_mul, mul_comm]
    have hpull : 𝓕⁻ (fun s : ℝ ↦ (Real.exp (-b * t) : ℂ) * (heatKernelFourier D s t : ℂ)) x =
        (Real.exp (-b * t) : ℂ) * 𝓕⁻ (fun s : ℝ ↦ (heatKernelFourier D s t : ℂ)) x := by
      rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
      simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, ← mul_assoc,
        mul_comm _ (Real.exp (-b * t) : ℂ), mul_assoc]
      exact MeasureTheory.integral_const_mul _ _
    have hG_cont : Continuous (fun ξ : ℝ ↦ (heatKernel D ξ t : ℂ)) := by
      simp only [heatKernel_apply]; fun_prop
    have hG_int : Integrable (fun ξ : ℝ ↦ (heatKernel D ξ t : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp (integrable_heatKernel hD ht)
    have hg_int : Integrable (fun s : ℝ ↦ (heatKernelFourier D s t : ℂ)) volume := by
      have hfun : (fun s : ℝ ↦ heatKernelFourier D s t) =
          fun s : ℝ ↦ Real.exp (-(D * (2 * π) ^ 2 * t) * s ^ 2) := by
        ext s; rw [heatKernelFourier_apply]; congr 1; ring
      exact Complex.ofRealCLM.integrable_comp
        (hfun ▸ integrable_exp_neg_mul_sq (by positivity : 0 < D * (2 * π) ^ 2 * t))
    have hFG : 𝓕 (fun ξ : ℝ ↦ (heatKernel D ξ t : ℂ)) =
        fun s : ℝ ↦ (heatKernelFourier D s t : ℂ) := funext (fourier_heatKernel hD ht)
    have hinv := congr_fun (hG_cont.fourierInv_fourier_eq hG_int (hFG ▸ hg_int)) x
    rw [hFG] at hinv; rw [huHat_eq, hpull, hinv]; dsimp only [u]; rw [Complex.ofReal_mul, mul_comm]
  · rw [convolutionalNWS_iff]
    have hd_exp : HasDerivAt (fun τ ↦ Real.exp (-b * τ)) (-b * Real.exp (-b * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-b)).exp
    have hdt : deriv (fun τ ↦ u x τ) t =
        ((((x ^ 2 - 2 * D * t) / (4 * D * t ^ 2) * heatKernel D x t) * Real.exp (-b * t) +
          heatKernel D x t * (-b * Real.exp (-b * t)) : ℝ) : ℂ) :=
      (((hasDerivAt_heatKernel_t hD ht x).mul hd_exp).ofReal_comp).deriv
    have hdxx : deriv (deriv (fun ξ ↦ u ξ t)) x =
        ((deriv (deriv (fun ξ ↦ heatKernel D ξ t)) x * Real.exp (-b * t) : ℝ) : ℂ) := by
      have h1 : ∀ y, HasDerivAt (fun ξ ↦ heatKernel D ξ t * Real.exp (-b * t))
          (deriv (fun ξ ↦ heatKernel D ξ t) y * Real.exp (-b * t)) y :=
        fun y ↦ ((hasDerivAt_heatKernel_x hD ht y).differentiableAt.hasDerivAt).mul_const _
      have h2 : HasDerivAt (fun y ↦ deriv (fun ξ ↦ heatKernel D ξ t) y * Real.exp (-b * t))
          (deriv (deriv (fun ξ ↦ heatKernel D ξ t)) x * Real.exp (-b * t)) x := by
        rw [(hasDerivAt_heatKernel_xx hD ht x).deriv]
        exact (hasDerivAt_heatKernel_xx hD ht x).mul_const _
      exact deriv_deriv_ofReal_apply h1 h2
    rw [hdt, hdxx]; dsimp only [u]
    have hheat := heatKernel_solves_heat_eq hD ht x
    rw [(hasDerivAt_heatKernel_t hD ht x).deriv] at hheat
    have hlin : (((x ^ 2 - 2 * D * t) / (4 * D * t ^ 2) * heatKernel D x t) * Real.exp (-b * t) +
        heatKernel D x t * (-b * Real.exp (-b * t))) -
        D * (deriv (deriv (fun ξ ↦ heatKernel D ξ t)) x * Real.exp (-b * t)) +
        b * (heatKernel D x t * Real.exp (-b * t)) = 0 := by
      linear_combination Real.exp (-b * t) * hheat
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    exact_mod_cast hlin

/-- Dissipative positivity (Section 2.1, lines 452–454): for $\epsilon \le 0$, $D > 0$, $b > 0$,
$p \ge 2$, and $t \ge 0$, `convolutionalSpecificH D b ε p s t` is strictly positive, so no blow-up
roots exist on $[0, \infty)$. -/
theorem convolutionalSpecificH_pos_of_eps_nonpos
    {D b ε s t : ℝ} {p : ℕ}
    (hε : ε ≤ 0) (hD : 0 < D) (hb : 0 < b) (hp : 2 ≤ p) (ht : 0 ≤ t) :
    0 < convolutionalSpecificH D b ε p s t := by
  let α : ℝ := b + D * (2 * π * s) ^ 2
  have hα : 0 < α := by positivity
  have hpm1 : 0 ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hexp_le : Real.exp (-((p : ℝ) - 1) * (D * (2 * π * s) ^ 2 * t + b * t)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    linarith [mul_nonneg hpm1 (by positivity : 0 ≤ D * (2 * π * s) ^ 2 * t + b * t)]
  rw [show convolutionalSpecificH D b ε p s t =
      1 + (-ε) * (1 - Real.exp (-((p : ℝ) - 1) * (D * (2 * π * s) ^ 2 * t + b * t))) / α by
    rw [convolutionalSpecificH_apply]; dsimp only [α]; field_simp [hα.ne']; ring]
  linarith [div_nonneg (mul_nonneg (neg_nonneg.mpr hε) (sub_nonneg.mpr hexp_le)) hα.le]

/-- Subcritical positivity (Section 2.1, line 459): for $D > 0$, $b > 0$, $0 \le \epsilon \le b$,
`convolutionalSpecificH D b ε p s t` is strictly positive for all $p : \mathbb{N}$ and
$t \in \mathbb{R}$. -/
theorem convolutionalSpecificH_pos_of_nonneg_le
    {D b ε s t : ℝ} {p : ℕ}
    (hD : 0 < D) (hb : 0 < b) (hε₀ : 0 ≤ ε) (hεb : ε ≤ b) :
    0 < convolutionalSpecificH D b ε p s t := by
  let α : ℝ := b + D * (2 * π * s) ^ 2
  have hα : 0 < α := by positivity
  have hεα : ε ≤ α := by dsimp only [α]; linarith [show 0 ≤ D * (2 * π * s) ^ 2 by positivity]
  rw [convolutionalSpecificH_apply]
  change 0 < 1 - ε / α + ε * Real.exp (-((p : ℝ) - 1) * (D * (2 * π * s) ^ 2 * t + b * t)) / α
  rcases eq_or_lt_of_le hε₀ with rfl | hε_pos
  · simp
  · have h_term2 : 0 < ε * Real.exp (-((p : ℝ) - 1) * (D * (2 * π * s) ^ 2 * t + b * t)) / α :=
      div_pos (mul_pos hε_pos (Real.exp_pos _)) hα
    have h_term1 : 0 ≤ 1 - ε / α := sub_nonneg.mpr ((div_le_one hα).mpr hεα)
    linarith

/-- Explicit Fourier-space convolutional NWS solution for $C(s) = 1$, $D > 0$, $b > 0$,
$\epsilon \le b$, $p \ge 2$, and $t \ge 0$. -/
theorem convolutional_specific_solves_fourierNWS
    {D b ε : ℝ} (hD : 0 < D) (hb : 0 < b) (hε : ε ≤ b) {p : ℕ} (hp : 2 ≤ p)
    (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let h_real : ℝ → ℝ → ℝ :=
      fun σ τ ↦ Real.exp (b * ((p : ℝ) - 1) * τ) * convolutionalSpecificH D b ε p σ τ
    let uHat : ℝ → ℝ → ℂ := fun σ τ ↦
      ((heatKernelFourier D σ τ * (h_real σ τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) : ℝ) : ℂ)
    fourierConvolutionalNWS D b ε p uHat s t := by
  intro h_real uHat
  have hh_eq : ∀ σ τ, (h_real σ τ : ℂ) =
      convolutionalKernelH D b ε p (fun _ ↦ 1) σ τ := fun σ τ ↦ by
    dsimp only [h_real]
    exact (convolutionalKernelH_eq_specificH hp (by positivity) τ).symm
  have hspec_pos : 0 < convolutionalSpecificH D b ε p s t := by
    rcases le_total ε 0 with hε_nonpos | hε_nonneg
    · exact convolutionalSpecificH_pos_of_eps_nonpos hε_nonpos hD hb hp ht
    · exact convolutionalSpecificH_pos_of_nonneg_le hD hb hε_nonneg hε
  have hh_pos : 0 < h_real s t := mul_pos (Real.exp_pos _) hspec_pos
  exact (convolutional_bernoulli_solution_fourier hp hh_eq hh_pos).2.2

/-- Negative coupling ($\epsilon < 0$) yields a strictly negative `singularityTime` when $b > 0$
and $p \ge 2$ (Section 2.1, line 452). -/
theorem singularityTime_neg_of_eps_neg
    {b ε : ℝ} {p : ℕ} (hb : 0 < b) (hε : ε < 0) (hp : 2 ≤ p) :
    singularityTime b ε p < 0 := by
  have hpm1_pos : 0 < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hden_pos : 0 < b * (p : ℝ) - b := by nlinarith
  have hbmε_pos : 0 < b - ε := by linarith
  have hpos : 0 < (-ε) / (b - ε) := div_pos (neg_pos.mpr hε) hbmε_pos
  have habs : |ε / (ε - b)| = (-ε) / (b - ε) := by
    rw [show ε / (ε - b) = (-ε) / (b - ε) by rw [← neg_div_neg_eq, neg_sub], abs_of_pos hpos]
  have hlt1 : (-ε) / (b - ε) < 1 := (div_lt_one hbmε_pos).mpr (by linarith)
  rw [singularityTime_apply, habs]
  exact div_neg_of_neg_of_pos (Real.log_neg hpos hlt1) hden_pos

/-- Critical zero-frequency singularity time $t_0$ (Section 2.1, eq. `\ref{root}`, lines 449–454):
for $0 < b < \epsilon$ and $p \ge 2$, $t_0 > 0$ is the unique root of
`convolutionalSpecificH D b ε p 0`, with positive values on $[0, t_0)$ and negative values on
$(t_0, \infty)$. -/
theorem singularityTime_is_root
    (D : ℝ) {b ε : ℝ} {p : ℕ} (hb : 0 < b) (hbε : b < ε) (hp : 2 ≤ p) :
    0 < singularityTime b ε p ∧
      convolutionalSpecificH D b ε p 0 (singularityTime b ε p) = 0 ∧
      (∀ t, 0 ≤ t → t < singularityTime b ε p → 0 < convolutionalSpecificH D b ε p 0 t) ∧
      (∀ t, singularityTime b ε p < t → convolutionalSpecificH D b ε p 0 t < 0) := by
  have hε_pos : 0 < ε := hb.trans hbε
  have hεb_pos : 0 < ε - b := sub_pos.mpr hbε
  have hpm1_pos : 0 < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hden_pos : 0 < b * (p : ℝ) - b := by nlinarith
  have hquot_gt_one : 1 < ε / (ε - b) := (one_lt_div hεb_pos).mpr (by linarith)
  have hquot_pos : 0 < ε / (ε - b) := by positivity
  have ht0_pos : 0 < singularityTime b ε p := by
    rw [singularityTime_apply, abs_of_pos hquot_pos]
    exact div_pos (Real.log_pos hquot_gt_one) hden_pos
  have h0_eval : ∀ t : ℝ, convolutionalSpecificH D b ε p 0 t =
      1 - ε / b + ε * Real.exp (-(b * (p : ℝ) - b) * t) / b := fun t ↦ by
    have h0 : (2 * π * (0 : ℝ)) ^ 2 = 0 := by ring
    rw [convolutionalSpecificH_apply, h0]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    rw [show -((p : ℝ) - 1) * (b * t) = -(b * (p : ℝ) - b) * t by ring]
  have hroot : convolutionalSpecificH D b ε p 0 (singularityTime b ε p) = 0 := by
    have harg_eq : -(b * (p : ℝ) - b) * (Real.log (ε / (ε - b)) / (b * (p : ℝ) - b)) =
        -Real.log (ε / (ε - b)) := by
      field_simp [hden_pos.ne']
    rw [h0_eval, singularityTime_apply, abs_of_pos hquot_pos, harg_eq,
      Real.exp_neg, Real.exp_log hquot_pos, inv_div]
    field_simp [hb.ne', hε_pos.ne']; ring
  have hanti : StrictAnti (convolutionalSpecificH D b ε p 0) := fun t₁ t₂ ht₁₂ ↦ by
    rw [h0_eval t₁, h0_eval t₂]
    have hexp_lt : Real.exp (-(b * (p : ℝ) - b) * t₂) < Real.exp (-(b * (p : ℝ) - b) * t₁) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hexp_lt hε_pos) hb]
  exact ⟨ht0_pos, hroot, fun t _ ht ↦ by linarith [hanti ht, hroot],
    fun t ht ↦ by linarith [hanti ht, hroot]⟩

/-- As $\epsilon \to b^+$, the blow-up singularity time `singularityTime b ε p` diverges to
$+\infty$ (Section 2.1, line 459). -/
theorem tendsto_singularityTime_atTop
    {b : ℝ} {p : ℕ} (hb : 0 < b) (hp : 2 ≤ p) :
    Tendsto (fun ε : ℝ ↦ singularityTime b ε p) (𝓝[>] b) atTop := by
  have hpm1_pos : 0 < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hden_pos : 0 < b * (p : ℝ) - b := by nlinarith
  have hsub_nhds : Tendsto (fun ε : ℝ ↦ ε - b) (𝓝[>] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ ↦ ε - b) := by fun_prop
      simpa using (hc.continuousAt (x := b)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε; exact sub_pos.mpr (mem_Ioi.mp hε)
  have hquot : Tendsto (fun ε : ℝ ↦ ε / (ε - b)) (𝓝[>] b) atTop := by
    have hnum : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] b) (𝓝 b) := continuous_id.continuousWithinAt
    simpa [div_eq_mul_inv] using hnum.pos_mul_atTop hb (tendsto_inv_nhdsGT_zero.comp hsub_nhds)
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log |ε / (ε - b)|) (𝓝[>] b) atTop := by
    refine (Real.tendsto_log_atTop.comp hquot).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεb : 0 < ε - b := sub_pos.mpr (mem_Ioi.mp hε)
    have hε_pos : 0 < ε := hb.trans (mem_Ioi.mp hε)
    dsimp only [Function.comp_apply]
    rw [abs_of_pos (div_pos hε_pos hεb)]
  simpa [singularityTime_apply] using hlog.atTop_div_const hden_pos

/-- Large-time steady-state limit of `convolutionalSpecificH` (Section 2.1, line 443): as
$t \to \infty$, `convolutionalSpecificH D b ε p s t` converges to
$1 - \epsilon / (b + D (2\pi s)^2)$ whenever $D > 0$, $b > 0$, and $p \ge 2$. -/
theorem tendsto_convolutionalSpecificH_atTop
    {D b ε s : ℝ} {p : ℕ} (hD : 0 < D) (hb : 0 < b) (hp : 2 ≤ p) :
    Tendsto (fun t ↦ convolutionalSpecificH D b ε p s t) atTop
      (𝓝 (1 - ε / (b + D * (2 * π * s) ^ 2))) := by
  let α : ℝ := b + D * (2 * π * s) ^ 2
  have hpm1_pos : 0 < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hc_pos : 0 < ((p : ℝ) - 1) * (D * (2 * π * s) ^ 2 + b) := by positivity
  have hexp_zero : Tendsto (fun t ↦ Real.exp (-((p : ℝ) - 1) * (D * (2 * π * s) ^ 2 * t + b * t)))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -(((p : ℝ) - 1) * (D * (2 * π * s) ^ 2 + b)) * t)
        atTop atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc_pos)).congr fun t ↦ by
        dsimp only [Function.comp_apply, id_eq]; ring
    refine (Real.tendsto_exp_atBot.comp harg).congr fun t ↦ ?_
    dsimp only [Function.comp_apply]; congr 1; ring
  have hlim : Tendsto (fun t ↦ 1 - ε / α +
      ε * Real.exp (-((p : ℝ) - 1) * (D * (2 * π * s) ^ 2 * t + b * t)) / α)
      atTop (𝓝 (1 - ε / α + ε * 0 / α)) :=
    tendsto_const_nhds.add ((hexp_zero.const_mul ε).div_const α)
  simpa [convolutionalSpecificH_apply, α] using hlim

/-- Large-time Fourier decay of the specific convolutional solution for $D > 0$, $b > 0$,
$\epsilon < b$, and $p \ge 2$ (Section 2.1, line 443). -/
theorem tendsto_convolutional_specific_fourier_atTop
    {D b ε s : ℝ} {p : ℕ} (hD : 0 < D) (hb : 0 < b) (hε : ε < b) (hp : 2 ≤ p) :
    Tendsto (fun t ↦ heatKernelFourier D s t * Real.exp (-b * t) *
        (convolutionalSpecificH D b ε p s t) ^ (-(1 : ℝ) / ((p : ℝ) - 1)))
      atTop (𝓝 0) := by
  let α : ℝ := b + D * (2 * π * s) ^ 2
  have hα_pos : 0 < α := by positivity
  have hL_pos : 0 < 1 - ε / α := sub_pos.mpr ((div_lt_one hα_pos).mpr (by
    dsimp only [α]; linarith [show 0 ≤ D * (2 * π * s) ^ 2 by positivity]))
  have hpow : Tendsto (fun t ↦ (convolutionalSpecificH D b ε p s t) ^ (-(1 : ℝ) / ((p : ℝ) - 1)))
      atTop (𝓝 ((1 - ε / α) ^ (-(1 : ℝ) / ((p : ℝ) - 1)))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hL_pos.ne')).tendsto.comp
      (tendsto_convolutionalSpecificH_atTop hD hb hp)
  have hexp_b : Tendsto (fun t ↦ Real.exp (-b * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hb)).congr fun t ↦ by
        dsimp only [Function.comp_apply, id_eq]; ring)
  have hg_le : ∀ t : ℝ, 0 ≤ t → heatKernelFourier D s t ≤ 1 := fun t ht ↦ by
    rw [heatKernelFourier_apply, Real.exp_le_one_iff]
    linarith [show 0 ≤ D * (2 * π * s) ^ 2 * t by positivity]
  have hpre : Tendsto (fun t ↦ heatKernelFourier D s t * Real.exp (-b * t)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_b ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      exact mul_nonneg (heatKernelFourier_pos D s t).le (Real.exp_nonneg _)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (hg_le t ht)
  simpa using hpre.mul hpow

/-- Infinite-order nonlinearity limit (Section 2.1, line 463): as $p \to \infty$,
`(convolutionalSpecificH D b ε p s t) ^ (-1 / (p - 1))` converges to $1$ whenever
$1 - \epsilon / (b + D (2\pi s)^2) > 0$ and $D, b, t > 0$. -/
theorem tendsto_convolutionalKernel_p_atTop
    {D b ε s t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t)
    (hL : 0 < 1 - ε / (b + D * (2 * π * s) ^ 2)) :
    Tendsto (fun p : ℕ ↦ (convolutionalSpecificH D b ε p s t) ^ (-(1 : ℝ) / ((p : ℝ) - 1)))
      atTop (𝓝 1) := by
  let L : ℝ := 1 - ε / (b + D * (2 * π * s) ^ 2)
  let r : ℝ := D * (2 * π * s) ^ 2 * t + b * t
  have hr : 0 < r := by positivity
  have hpm1 : Tendsto (fun p : ℕ ↦ (p : ℝ) - 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hexp_zero : Tendsto (fun p : ℕ ↦ Real.exp (-((p : ℝ) - 1) * r)) atTop (𝓝 0) := by
    have h_atBot : Tendsto (fun p : ℕ ↦ -((p : ℝ) - 1) * r) atTop atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp (hpm1.atTop_mul_const hr)).congr fun p ↦ by
        dsimp only [Function.comp_apply]; ring
    exact Real.tendsto_exp_atBot.comp h_atBot
  have hbase : Tendsto (fun p : ℕ ↦ convolutionalSpecificH D b ε p s t) atTop (𝓝 L) := by
    have h0 : Tendsto (fun p : ℕ ↦
        L + ε * Real.exp (-((p : ℝ) - 1) * r) / (b + D * (2 * π * s) ^ 2))
        atTop (𝓝 (L + ε * 0 / (b + D * (2 * π * s) ^ 2))) :=
      tendsto_const_nhds.add ((hexp_zero.const_mul ε).div_const _)
    simpa [convolutionalSpecificH_apply, L, r] using h0
  have hexp_pow : Tendsto (fun p : ℕ ↦ -(1 : ℝ) / ((p : ℝ) - 1)) atTop (𝓝 0) := by
    simpa [neg_div, one_div] using (tendsto_inv_atTop_zero.comp hpm1).neg
  conv_rhs => rw [← Real.rpow_zero L]
  exact (Real.continuousAt_rpow_of_ne (L, (0 : ℝ)) hL.ne').tendsto.comp
    (hbase.prodMk_nhds hexp_pow)

end

end Papers.arxiv_2008_01726
