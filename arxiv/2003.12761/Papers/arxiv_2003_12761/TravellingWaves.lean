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

public import Papers.arxiv_2003_12761.Model
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Travelling Waves, Firing-Rate Limits, and Cable Green's Function

This module formalizes the travelling-front analysis of the somato-dendritic neural field model
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering the sigmoidal
firing rate and its Heaviside limit, exponential and Gaussian kernels, the cable Green's function
Laplace transform, the general exponential front threshold equation, positive wave-speed
uniqueness, and the decay-rate $1/2$ scaling note.

## Main declarations

* `Papers.arxiv_2003_12761.sigmoidalFiring`, `sigmoidalFiring_pos`, `sigmoidalFiring_lt_one`,
  `abs_sigmoidalFiring_le_one`, `hasDerivAt_sigmoidalFiring`, `abs_deriv_sigmoidalFiring_le`,
  `tendsto_sigmoidalFiring_heaviside`: sigmoidal firing rate, derivative bound, Heaviside limit.
* `Papers.arxiv_2003_12761.expSomaticKernel`, `generalExpKernel`, `gaussianDelta`,
  `integral_gaussianDelta`, `isBoundedNeuralFieldData_tw`: kernels and boundedness proof.
* `Papers.arxiv_2003_12761.cableGreen`, `integral_exp_neg_sq_add_div_sq`,
  `integral_exp_neg_mul_cableGreen`: cable Green's function and real Laplace transform.
* `Papers.arxiv_2003_12761.waveDispersionSqrt`, `generalExpFrontThreshold`,
  `heaviside_front_threshold_general_exp`, `heaviside_front_threshold_exp_one_iff`,
  `heaviside_front_threshold_expSomaticKernel`, `tw_analyticalSpeed_decay_half_counterexample`,
  `strictAntiOn_generalExpFrontThreshold`, `existsUnique_heaviside_front_speed`,
  `fig1_params_existsUnique_front_speed`: front speed equation, counterexample, and root uniqueness.

## Source correspondence

From `manuscript.tex` (`arXiv:2003.12761v1`):
* Section 3, Eqs. (3.1)–(3.2): `sigmoidalFiring`, `expSomaticKernel`,
  `gaussianDelta`, `integral_gaussianDelta`.
* Section 3, Eq. (3.3), Figure 3.1, and Section 4, Eq. (4.1): `cableGreen`,
  `integral_exp_neg_mul_cableGreen`, `waveDispersionSqrt`, `heaviside_front_threshold_general_exp`,
  `heaviside_front_threshold_exp_one_iff`, `existsUnique_heaviside_front_speed`,
  `fig1_params_existsUnique_front_speed`.

## Formalization notes

* In Section 3 of `arXiv:2003.12761v1`, Eq. (3.2) uses
  $w(x) = (\kappa/2) \exp(-|x|/2)$ ($A = \kappa/2$, $b = 1/2$), while Eq. (3.3)
  writes $\psi(v_*, \nu) = \sqrt{(\gamma + v_*)/\nu}$ (corresponding to $b = 1$,
  $w(x) = \kappa \exp(-|x|)$) instead of $\psi(v_*/2, \nu) = \sqrt{(\gamma + v_*/2)/\nu}$.
  We prove `heaviside_front_threshold_exp_one_iff` ($b = 1$),
  `heaviside_front_threshold_expSomaticKernel` ($b = 1/2$), and
  `tw_analyticalSpeed_decay_half_counterexample` at `(2, 1, 1, 1, 0)`.
-/

@[expose] public section

namespace Papers.arxiv_2003_12761

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Sigmoidal Firing Rate and Somatic/Dendritic Kernels -/

section SigmoidalAndKernels

/-- Logistic sigmoidal firing-rate function `S(V) = 1 / (1 + exp (-β * (V - θ)))`. -/
noncomputable def sigmoidalFiring (β θ V : ℝ) : ℝ := 1 / (1 + Real.exp (-β * (V - θ)))

/-- Definitional unfolding of `sigmoidalFiring`. -/
theorem sigmoidalFiring_def (β θ V : ℝ) :
    sigmoidalFiring β θ V = 1 / (1 + Real.exp (-β * (V - θ))) := rfl

/-- Pointwise evaluation of `sigmoidalFiring`. -/
@[simp, grind =] theorem sigmoidalFiring_apply (β θ V : ℝ) :
    sigmoidalFiring β θ V = 1 / (1 + Real.exp (-β * (V - θ))) := rfl

/-- Positivity `0 < sigmoidalFiring β θ V`. -/
theorem sigmoidalFiring_pos (β θ V : ℝ) : 0 < sigmoidalFiring β θ V := by
  rw [sigmoidalFiring_def]; positivity

/-- Upper bound `sigmoidalFiring β θ V < 1`. -/
theorem sigmoidalFiring_lt_one (β θ V : ℝ) : sigmoidalFiring β θ V < 1 := by
  rw [sigmoidalFiring_def, div_lt_one (by positivity)]; linarith [Real.exp_pos (-β * (V - θ))]

/-- Uniform bound `|sigmoidalFiring β θ V| ≤ 1`. -/
theorem abs_sigmoidalFiring_le_one (β θ V : ℝ) : |sigmoidalFiring β θ V| ≤ 1 := by
  rw [abs_of_pos (sigmoidalFiring_pos β θ V)]; exact (sigmoidalFiring_lt_one β θ V).le

/-- Logistic derivative identity `d/dV S(V) = β * S(V) * (1 - S(V))`. -/
theorem hasDerivAt_sigmoidalFiring (β θ V : ℝ) :
    HasDerivAt (sigmoidalFiring β θ)
      (β * sigmoidalFiring β θ V * (1 - sigmoidalFiring β θ V)) V := by
  have hexp : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-β * (x - θ)))
      (Real.exp (-β * (V - θ)) * (-β)) V :=
    ((((hasDerivAt_id' V).sub_const θ).const_mul (-β)).congr_deriv (by ring)).exp.const_add 1
  have hne : 1 + Real.exp (-β * (V - θ)) ≠ 0 := by positivity
  have heq : (fun x : ℝ ↦ (1 + Real.exp (-β * (x - θ)))⁻¹) = sigmoidalFiring β θ := by
    ext x; rw [sigmoidalFiring_def, one_div]
  rw [← heq]; refine (hexp.inv hne).congr_deriv ?_; field_simp [hne]; ring

/-- Derivative formula `deriv (sigmoidalFiring β θ) V = β * S(V) * (1 - S(V))`. -/
theorem deriv_sigmoidalFiring (β θ V : ℝ) :
    deriv (sigmoidalFiring β θ) V = β * sigmoidalFiring β θ V * (1 - sigmoidalFiring β θ V) :=
  (hasDerivAt_sigmoidalFiring β θ V).deriv

/-- Sharp uniform derivative bound `|S'(V)| ≤ β / 4` when `0 < β`. -/
theorem abs_deriv_sigmoidalFiring_le {β : ℝ} (hβ : 0 < β) (θ V : ℝ) :
    |deriv (sigmoidalFiring β θ) V| ≤ β / 4 := by
  set s := sigmoidalFiring β θ V
  have hnn : 0 ≤ β * s * (1 - s) := mul_nonneg (mul_nonneg hβ.le
    (sigmoidalFiring_pos β θ V).le) (sub_nonneg.mpr (sigmoidalFiring_lt_one β θ V).le)
  rw [deriv_sigmoidalFiring, abs_of_nonneg hnn]
  have hquad : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  nlinarith

/-- Steep-slope limit `sigmoidalFiring β θ V → 1` as `β → +∞` when `θ < V`. -/
theorem tendsto_sigmoidalFiring_atTop_of_gt {θ V : ℝ} (hV : θ < V) :
    Tendsto (fun β : ℝ ↦ sigmoidalFiring β θ V) atTop (𝓝 1) := by
  have hlin : Tendsto (fun β : ℝ ↦ -β * (V - θ)) atTop atBot :=
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hV))).congr
      fun β ↦ by dsimp; ring
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp hlin)
  have hdiv : Tendsto (fun β : ℝ ↦ (1 : ℝ) / (1 + Real.exp (-β * (V - θ))))
      atTop (𝓝 (1 / (1 + 0))) := tendsto_const_nhds.div hden (by norm_num)
  simpa [sigmoidalFiring_def] using hdiv

/-- Steep-slope limit `sigmoidalFiring β θ V → 0` as `β → +∞` when `V < θ`. -/
theorem tendsto_sigmoidalFiring_atTop_of_lt {θ V : ℝ} (hV : V < θ) :
    Tendsto (fun β : ℝ ↦ sigmoidalFiring β θ V) atTop (𝓝 0) := by
  have hlin : Tendsto (fun β : ℝ ↦ -β * (V - θ)) atTop atTop :=
    (tendsto_id.const_mul_atTop (sub_pos.mpr hV)).congr fun β ↦ by dsimp; ring
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).add_atTop (Real.tendsto_exp_atTop.comp hlin)
  simpa [sigmoidalFiring_def, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden

/-- Combined steep-slope Heaviside limit for `V ≠ θ`. -/
theorem tendsto_sigmoidalFiring_heaviside {θ V : ℝ} (hne : V ≠ θ) :
    Tendsto (fun β : ℝ ↦ sigmoidalFiring β θ V) atTop (𝓝 (if θ < V then 1 else 0)) := by
  rcases hne.lt_or_gt with hlt | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le)]; exact tendsto_sigmoidalFiring_atTop_of_lt hlt
  · rw [ite_eq_left hgt]; exact tendsto_sigmoidalFiring_atTop_of_gt hgt

/-- Exponential somatic connectivity kernel `w(x) = (κ / 2) * exp (-|x| / 2)`. -/
noncomputable def expSomaticKernel (κ x : ℝ) : ℝ := (κ / 2) * Real.exp (-|x| / 2)

/-- Definitional unfolding of `expSomaticKernel`. -/
theorem expSomaticKernel_def (κ x : ℝ) :
    expSomaticKernel κ x = (κ / 2) * Real.exp (-|x| / 2) := rfl

/-- Pointwise evaluation of `expSomaticKernel`. -/
@[simp, grind =] theorem expSomaticKernel_apply (κ x : ℝ) :
    expSomaticKernel κ x = (κ / 2) * Real.exp (-|x| / 2) := rfl

/-- General exponential somatic connectivity kernel `w(x) = A * exp (-b * |x|)`. -/
noncomputable def generalExpKernel (A b x : ℝ) : ℝ := A * Real.exp (-b * |x|)

/-- Definitional unfolding of `generalExpKernel`. -/
theorem generalExpKernel_def (A b x : ℝ) :
    generalExpKernel A b x = A * Real.exp (-b * |x|) := rfl

/-- Pointwise evaluation of `generalExpKernel`. -/
@[simp, grind =] theorem generalExpKernel_apply (A b x : ℝ) :
    generalExpKernel A b x = A * Real.exp (-b * |x|) := rfl

/-- Identification `expSomaticKernel κ x = generalExpKernel (κ / 2) (1 / 2) x`. -/
theorem expSomaticKernel_eq_generalExpKernel (κ x : ℝ) :
    expSomaticKernel κ x = generalExpKernel (κ / 2) (1 / 2) x := by
  rw [expSomaticKernel_def, generalExpKernel_def]; ring_nf

/-- Uniform bound `|generalExpKernel A b x| ≤ A` when `0 ≤ A` and `0 ≤ b`. -/
theorem abs_generalExpKernel_le {A b : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (x : ℝ) :
    |generalExpKernel A b x| ≤ A := by
  rw [generalExpKernel_def, abs_mul, abs_of_nonneg hA, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-b * |x|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (abs_nonneg x))
  nlinarith

/-- Uniform bound `|expSomaticKernel κ x| ≤ κ / 2` when `0 ≤ κ`. -/
theorem abs_expSomaticKernel_le {κ : ℝ} (hκ : 0 ≤ κ) (x : ℝ) : |expSomaticKernel κ x| ≤ κ / 2 :=
  (expSomaticKernel_eq_generalExpKernel κ x) ▸ abs_generalExpKernel_le (by linarith) (by norm_num) x

/-- Gaussian dendritic delta approximation `δ_ε(ξ) = (1 / (ε √π)) * exp (-(ξ ^ 2 / ε ^ 2))`. -/
noncomputable def gaussianDelta (ε ξ : ℝ) : ℝ :=
  (1 / (ε * Real.sqrt Real.pi)) * Real.exp (-(ξ ^ 2 / ε ^ 2))

/-- Definitional unfolding of `gaussianDelta`. -/
theorem gaussianDelta_def (ε ξ : ℝ) :
    gaussianDelta ε ξ = (1 / (ε * Real.sqrt Real.pi)) * Real.exp (-(ξ ^ 2 / ε ^ 2)) := rfl

/-- Pointwise evaluation of `gaussianDelta`. -/
@[simp, grind =] theorem gaussianDelta_apply (ε ξ : ℝ) :
    gaussianDelta ε ξ = (1 / (ε * Real.sqrt Real.pi)) * Real.exp (-(ξ ^ 2 / ε ^ 2)) := rfl

/-- Positivity `0 < gaussianDelta ε ξ` when `0 < ε`. -/
theorem gaussianDelta_pos {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) : 0 < gaussianDelta ε ξ := by
  rw [gaussianDelta_def]; positivity

/-- Uniform bound `|gaussianDelta ε ξ| ≤ 1 / (ε * Real.sqrt Real.pi)` when `0 < ε`. -/
theorem abs_gaussianDelta_le {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    |gaussianDelta ε ξ| ≤ 1 / (ε * Real.sqrt Real.pi) := by
  rw [abs_of_pos (gaussianDelta_pos hε ξ), gaussianDelta_def]
  exact mul_le_of_le_one_right (by positivity)
    (by rw [Real.exp_le_one_iff, neg_nonpos]; positivity)

/-- Integrability of `gaussianDelta ε` on `ℝ` when `0 < ε`. -/
theorem integrable_gaussianDelta {ε : ℝ} (hε : 0 < ε) : Integrable (gaussianDelta ε) := by
  have hfun : gaussianDelta ε =
      fun ξ : ℝ ↦ (1 / (ε * Real.sqrt Real.pi)) * Real.exp (-((ε ^ 2)⁻¹) * ξ ^ 2) := by
    ext ξ; rw [gaussianDelta_def]; ring_nf
  rw [hfun]; exact (integrable_exp_neg_mul_sq (inv_pos.mpr (sq_pos_of_pos hε))).const_mul _

/-- Unit-mass normalization `∫ ξ : ℝ, gaussianDelta ε ξ = 1` for `0 < ε`. -/
theorem integral_gaussianDelta {ε : ℝ} (hε : 0 < ε) : (∫ ξ : ℝ, gaussianDelta ε ξ) = 1 := by
  have hfun : gaussianDelta ε =
      fun ξ : ℝ ↦ (1 / (ε * Real.sqrt Real.pi)) * Real.exp (-((ε ^ 2)⁻¹) * ξ ^ 2) := by
    ext ξ; rw [gaussianDelta_def]; ring_nf
  rw [hfun, integral_const_mul, integral_gaussian ((ε ^ 2)⁻¹), div_inv_eq_mul,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hε.le]
  field_simp [hε.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Uniform boundedness (`IsBoundedNeuralFieldData`) for the travelling-wave kernel and
sigmoidal firing rate. -/
theorem isBoundedNeuralFieldData_tw (L_x L_ξ κ ε ξ₀ β θ : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    IsBoundedNeuralFieldData L_x L_ξ (axoDendriticKernel (expSomaticKernel κ) (gaussianDelta ε) ξ₀)
      (sigmoidalFiring β θ) (fun _ _ _ ↦ 0) :=
  ⟨(κ / 2) * (1 / (ε * Real.sqrt Real.pi)) ^ 2, 1, 1, by positivity, zero_lt_one, zero_lt_one,
    fun x _ ξ _ y _ η _ ↦ by
      rw [axoDendriticKernel_apply, abs_mul, abs_mul]
      have h12 := mul_le_mul (abs_expSomaticKernel_le hκ.le |x - y|)
        (abs_gaussianDelta_le hε (ξ - ξ₀)) (abs_nonneg _) (by positivity)
      exact (mul_le_mul h12 (abs_gaussianDelta_le hε η) (abs_nonneg _) (by positivity)).trans_eq
        (by ring),
    fun v ↦ abs_sigmoidalFiring_le_one β θ v,
    fun _ _ _ _ _ ↦ by norm_num⟩

end SigmoidalAndKernels

/-! ### 2. Cable Green's Function and Exact Real Laplace Transform -/

section CableGreenAndLaplace

/-- Dendritic cable Green's function `Θ(ξ, t)`. -/
noncomputable def cableGreen (γ ν ξ t : ℝ) : ℝ :=
  if 0 < t then
    Real.exp (-γ * t) * (Real.exp (-(ξ ^ 2 / (4 * ν * t))) / Real.sqrt (4 * Real.pi * ν * t))
  else 0

/-- Definitional unfolding of `cableGreen`. -/
theorem cableGreen_def (γ ν ξ t : ℝ) :
    cableGreen γ ν ξ t = if 0 < t then
      Real.exp (-γ * t) * (Real.exp (-(ξ ^ 2 / (4 * ν * t))) / Real.sqrt (4 * Real.pi * ν * t))
    else 0 := rfl

/-- Evaluation of `cableGreen` on `0 < t`. -/
theorem cableGreen_of_pos {γ ν ξ t : ℝ} (ht : 0 < t) :
    cableGreen γ ν ξ t = Real.exp (-γ * t) *
      (Real.exp (-(ξ ^ 2 / (4 * ν * t))) / Real.sqrt (4 * Real.pi * ν * t)) := by
  rw [cableGreen_def, ite_eq_left ht]

/-- Causal vanishing of `cableGreen` for `t ≤ 0`. -/
theorem cableGreen_eq_zero_of_nonpos {γ ν ξ t : ℝ} (ht : t ≤ 0) : cableGreen γ ν ξ t = 0 := by
  rw [cableGreen_def, ite_eq_right (not_lt.mpr ht)]

/-- Spatial evenness `cableGreen γ ν (-ξ) t = cableGreen γ ν ξ t`. -/
@[simp] theorem cableGreen_neg_xi (γ ν ξ t : ℝ) : cableGreen γ ν (-ξ) t = cableGreen γ ν ξ t := by
  simp [cableGreen_def]

/-- Nonnegativity `0 ≤ cableGreen γ ν ξ t`. -/
theorem cableGreen_nonneg (γ ν ξ t : ℝ) : 0 ≤ cableGreen γ ν ξ t := by
  rw [cableGreen_def]; split_ifs <;> positivity

/-- Strict positivity `0 < cableGreen γ ν ξ t` when `0 < ν` and `0 < t`. -/
theorem cableGreen_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (γ ξ : ℝ) :
    0 < cableGreen γ ν ξ t := by
  rw [cableGreen_of_pos ht]; have hpi : 0 < Real.pi := Real.pi_pos; positivity

/-- Integrability of `u ↦ exp (-(a ^ 2 * u ^ 2 + b ^ 2 / u ^ 2))` on `(0, ∞)` for `0 < a`. -/
theorem integrableOn_exp_neg_sq_add_div_sq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(a ^ 2 * u ^ 2 + b ^ 2 / u ^ 2))) (Set.Ioi 0) := by
  refine (integrable_exp_neg_mul_sq (sq_pos_of_pos ha)).integrableOn.mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  linarith [show (0 : ℝ) ≤ b ^ 2 / u ^ 2 by positivity]

private lemma exp_neg_sq_add_div_sq_refl_image {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun v : ℝ ↦ b / (a * v)) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext y; rw [mem_image]
  exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ mem_Ioi.mpr (by have := mem_Ioi.mp hv; positivity),
    fun hy ↦ ⟨b / (a * y), mem_Ioi.mpr (by have := mem_Ioi.mp hy; positivity),
      by field_simp [ha.ne', hb.ne', (mem_Ioi.mp hy).ne']⟩⟩

private lemma exp_neg_sq_add_div_sq_shear_image {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun u : ℝ ↦ a * u - b / u) '' Set.Ioi 0 = Set.univ := by
  ext y; simp only [mem_image, mem_Ioi, mem_univ, iff_true]
  set r : ℝ := Real.sqrt (y ^ 2 + 4 * a * b)
  have hr_sq : r ^ 2 = y ^ 2 + 4 * a * b := Real.sq_sqrt (by positivity)
  have hr_gt : |y| < r :=
    Real.sqrt_sq_eq_abs y ▸ Real.sqrt_lt_sqrt (sq_nonneg y) (by nlinarith)
  have hnum_pos : 0 < y + r := by linarith [neg_le_abs y]
  refine ⟨(y + r) / (2 * a), div_pos hnum_pos (by positivity), ?_⟩
  field_simp [ha.ne', hnum_pos.ne']; nlinarith [hr_sq]

/-- Elementary Gaussian-reciprocal integral identity on `(0, ∞)` for `0 < a` and `0 ≤ b`:
`∫ u in Set.Ioi 0, exp (-(a ^ 2 * u ^ 2 + b ^ 2 / u ^ 2)) = (√π / (2 * a)) * exp (-2 * a * b)`. -/
theorem integral_exp_neg_sq_add_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ u in Set.Ioi 0, Real.exp (-(a ^ 2 * u ^ 2 + b ^ 2 / u ^ 2)) =
      (Real.sqrt Real.pi / (2 * a)) * Real.exp (-2 * a * b) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hfun : EqOn (fun u : ℝ ↦ Real.exp (-(a ^ 2 * u ^ 2 + 0 ^ 2 / u ^ 2)))
        (fun u : ℝ ↦ Real.exp (-a ^ 2 * u ^ 2)) (Set.Ioi 0) := fun u _ ↦ by simp [neg_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_gaussian_Ioi (a ^ 2),
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq ha.le]
    simp only [mul_zero, Real.exp_zero, mul_one]; ring
  · set f : ℝ → ℝ := fun u ↦ Real.exp (-(a ^ 2 * u ^ 2 + b ^ 2 / u ^ 2))
    set I : ℝ := ∫ u in Set.Ioi 0, f u
    have hf_int : IntegrableOn f (Set.Ioi 0) := integrableOn_exp_neg_sq_add_div_sq ha b
    set φ : ℝ → ℝ := fun v ↦ b / (a * v)
    have hφ_deriv : ∀ v ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt φ (-b / (a * v ^ 2)) (Set.Ioi 0) v := fun v hv ↦
      ((((hasDerivAt_inv (mem_Ioi.mp hv).ne').const_mul (b / a)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp only [φ, div_eq_mul_inv, mul_inv]; ring)).congr_deriv
        (by simp only [div_eq_mul_inv, neg_mul]; ring)).hasDerivWithinAt
    have hφ_inj : InjOn φ (Set.Ioi 0) := fun u hu v hv huv ↦ by
      rw [mem_Ioi] at hu hv; simp only [φ] at huv
      field_simp [ha.ne', hb_pos.ne', hu.ne', hv.ne'] at huv; exact huv.symm
    have hφ_img := exp_neg_sq_add_div_sq_refl_image ha hb_pos
    have hφ_eq : ∀ v ∈ Set.Ioi (0 : ℝ), |-b / (a * v ^ 2)| • f (φ v) = (b / (a * v ^ 2)) * f v := by
      intro v hv; rw [mem_Ioi] at hv
      have habs : |-b / (a * v ^ 2)| = b / (a * v ^ 2) := by
        rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb_pos.le)
          (by positivity))]; ring
      have hfinv : f (φ v) = f v := by
        simp only [f, φ]; congr 1; field_simp [ha.ne', hb_pos.ne', hv.ne']; ring
      rw [smul_eq_mul, habs, hfinv]
    have hI_refl : I = ∫ v in Set.Ioi 0, (b / (a * v ^ 2)) * f v := by
      have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj f
      rw [hφ_img] at hcov
      exact (show I = ∫ u in Set.Ioi 0, f u from rfl).trans
        (hcov.trans (setIntegral_congr_fun measurableSet_Ioi hφ_eq))
    have hrefl_int : IntegrableOn (fun v : ℝ ↦ (b / (a * v ^ 2)) * f v) (Set.Ioi 0) := by
      have hf_img : IntegrableOn f (φ '' Set.Ioi 0) := by rwa [hφ_img]
      exact ((integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi hφ_deriv hφ_inj f).mp hf_img).congr_fun hφ_eq measurableSet_Ioi
    set w : ℝ → ℝ := fun u ↦ a * u - b / u
    have hw_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt w (a + b / u ^ 2) (Set.Ioi 0) u := fun u hu ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ a * x) a u := by simpa using (hasDerivAt_id' u).const_mul a
      have hd := (hd1.sub ((hasDerivAt_inv (mem_Ioi.mp hu).ne').const_mul b)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by
          change a * x - b * x⁻¹ = a * x - b / x; rw [div_eq_mul_inv])
      exact (hd.congr_deriv (by simp only [div_eq_mul_inv]; ring)).hasDerivWithinAt
    have hw_inj : InjOn w (Set.Ioi 0) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      rw [mem_Ioi] at hu₁ hu₂; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [mul_lt_mul_of_pos_left hlt ha, div_lt_div_of_pos_left hb_pos hu₁ hlt,
          show w u₁ = w u₂ from heq]
      · linarith [mul_lt_mul_of_pos_left hlt ha, div_lt_div_of_pos_left hb_pos hu₂ hlt,
          show w u₁ = w u₂ from heq]
    have hw_gauss :
        (∫ u in Set.Ioi 0, (a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) =
          Real.sqrt Real.pi := by
      have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hw_deriv hw_inj
        (fun y : ℝ ↦ Real.exp (-y ^ 2))
      rw [exp_neg_sq_add_div_sq_shear_image ha hb_pos, setIntegral_univ] at hcov
      have hG : (∫ y : ℝ, Real.exp (-y ^ 2)) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      rw [hcov] at hG; rw [← hG]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        rw [mem_Ioi] at hu; rw [smul_eq_mul, abs_of_pos (by positivity)]
    have h2 : a * I = ∫ u in Set.Ioi 0, (b / u ^ 2) * f u := by
      conv_lhs => rw [hI_refl, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by field_simp [ha.ne']
    have h2_int : IntegrableOn (fun u : ℝ ↦ (b / u ^ 2) * f u) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hrefl_int.const_mul a) (fun u _ ↦ by field_simp [ha.ne'])
        measurableSet_Ioi
    have h1 : a * I = ∫ u in Set.Ioi 0, a * f u := (integral_const_mul a f).symm
    have hsum : 2 * a * I = Real.exp (-2 * a * b) * Real.sqrt Real.pi := calc
      2 * a * I = (∫ u in Set.Ioi 0, a * f u) + ∫ u in Set.Ioi 0, (b / u ^ 2) * f u := by
            rw [two_mul a, add_mul]; exact congrArg₂ (· + ·) h1 h2
      _ = ∫ u in Set.Ioi 0, (a * f u + (b / u ^ 2) * f u) :=
          (integral_add (hf_int.const_mul a) h2_int).symm
      _ = ∫ u in Set.Ioi 0, Real.exp (-2 * a * b) *
            ((a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) :=
          setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
            have hexp : f u = Real.exp (-2 * a * b) * Real.exp (-(a * u - b / u) ^ 2) := by
              simp only [f, ← Real.exp_add]; congr 1; field_simp [(mem_Ioi.mp hu).ne']; ring
            rw [hexp]; ring
      _ = Real.exp (-2 * a * b) * Real.sqrt Real.pi := by rw [integral_const_mul, hw_gauss]
    calc I = (2 * a * I) / (2 * a) := by field_simp [ha.ne']
      _ = (Real.sqrt Real.pi / (2 * a)) * Real.exp (-2 * a * b) := by rw [hsum]; ring

private lemma sq_image_Ioi_zero : (fun u : ℝ ↦ u ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext t; rw [mem_image]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ mem_Ioi.mpr (sq_pos_of_pos (mem_Ioi.mp hu)),
    fun ht ↦ ⟨Real.sqrt t, Real.sqrt_pos.mpr (mem_Ioi.mp ht), Real.sq_sqrt (mem_Ioi.mp ht).le⟩⟩

private lemma sq_injOn_Ioi_zero : InjOn (fun u : ℝ ↦ u ^ 2) (Set.Ioi 0) :=
  fun u hu v hv huv ↦ by rw [mem_Ioi] at hu hv; nlinarith

private lemma sq_hasDerivWithinAt_Ioi_zero :
    ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * u) (Set.Ioi 0) u :=
  fun u _ ↦ by simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt

private lemma cableGreen_laplace_subst_eq {γ ν lam ξ u : ℝ} (hν : 0 < ν) (hgl : 0 < γ + lam)
    (hu : u ∈ Set.Ioi 0) :
    |2 * u| * (Real.exp (-lam * u ^ 2) * cableGreen γ ν ξ (u ^ 2)) =
      (Real.sqrt (Real.pi * ν))⁻¹ * Real.exp (-((Real.sqrt (γ + lam)) ^ 2 * u ^ 2 +
        (|ξ| / (2 * Real.sqrt ν)) ^ 2 / u ^ 2)) := by
  rw [mem_Ioi] at hu
  rw [abs_of_pos (by positivity), cableGreen_of_pos (sq_pos_of_pos hu)]
  have hsqrt_den : Real.sqrt (4 * Real.pi * ν * u ^ 2) = 2 * u * Real.sqrt (Real.pi * ν) := by
    rw [show 4 * Real.pi * ν * u ^ 2 = (2 * u) ^ 2 * (Real.pi * ν) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hexp_comb : Real.exp (-lam * u ^ 2) * Real.exp (-γ * u ^ 2) *
      Real.exp (-(ξ ^ 2 / (4 * ν * u ^ 2))) = Real.exp (-((Real.sqrt (γ + lam)) ^ 2 * u ^ 2 +
        (|ξ| / (2 * Real.sqrt ν)) ^ 2 / u ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [Real.sq_sqrt hgl.le, div_pow, sq_abs, mul_pow, Real.sq_sqrt hν.le]
    field_simp [hν.ne', hu.ne']; ring
  rw [hsqrt_den, ← hexp_comb]
  field_simp [hu.ne', (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hν)).ne']

/-- Integrability of `t ↦ exp (-lam * t) * cableGreen γ ν ξ t` on `(0, ∞)` when `0 < ν` and
`0 < γ + lam`. -/
theorem integrableOn_exp_neg_mul_cableGreen {γ ν lam : ℝ} (hν : 0 < ν) (hgl : 0 < γ + lam)
    (ξ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * cableGreen γ ν ξ t) (Set.Ioi 0) := by
  have hint_u := (integrableOn_exp_neg_sq_add_div_sq (Real.sqrt_pos.mpr hgl)
    (|ξ| / (2 * Real.sqrt ν))).const_mul (Real.sqrt (Real.pi * ν))⁻¹
  have hint_cov : IntegrableOn
      (fun u : ℝ ↦ |2 * u| • (Real.exp (-lam * u ^ 2) * cableGreen γ ν ξ (u ^ 2)))
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun hint_u
      (fun u hu ↦ by rw [smul_eq_mul, cableGreen_laplace_subst_eq hν hgl hu]) measurableSet_Ioi
  rw [← sq_image_Ioi_zero]
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    sq_hasDerivWithinAt_Ioi_zero sq_injOn_Ioi_zero _).mpr hint_cov

/-- Exact real Laplace transform of the dendritic cable Green's function for `0 < ν` and
`0 < γ + lam`. -/
theorem integral_exp_neg_mul_cableGreen {γ ν lam : ℝ} (hν : 0 < ν) (hgl : 0 < γ + lam)
    (ξ : ℝ) :
    ∫ t in Set.Ioi 0, Real.exp (-lam * t) * cableGreen γ ν ξ t =
      Real.exp (-Real.sqrt ((γ + lam) / ν) * |ξ|) /
        (2 * Real.sqrt ((γ + lam) / ν) * ν) := by
  set a : ℝ := Real.sqrt (γ + lam)
  set b : ℝ := |ξ| / (2 * Real.sqrt ν)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    sq_hasDerivWithinAt_Ioi_zero sq_injOn_Ioi_zero
    (fun t : ℝ ↦ Real.exp (-lam * t) * cableGreen γ ν ξ t)
  rw [sq_image_Ioi_zero] at hcov
  have heq :
      (∫ u in Set.Ioi 0, |2 * u| • (Real.exp (-lam * u ^ 2) * cableGreen γ ν ξ (u ^ 2))) =
        (Real.sqrt (Real.pi * ν))⁻¹ *
          ∫ u in Set.Ioi 0, Real.exp (-(a ^ 2 * u ^ 2 + b ^ 2 / u ^ 2)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [smul_eq_mul, cableGreen_laplace_subst_eq hν hgl hu]
  rw [hcov, heq, integral_exp_neg_sq_add_div_sq (Real.sqrt_pos.mpr hgl) (by positivity)]
  have hsqrt_div : Real.sqrt ((γ + lam) / ν) = a / Real.sqrt ν := Real.sqrt_div hgl.le ν
  have hexp_arg : -2 * a * b = -Real.sqrt ((γ + lam) / ν) * |ξ| := by
    rw [hsqrt_div]; simp only [b]; field_simp [(Real.sqrt_pos.mpr hν).ne']
  have hpre : (Real.sqrt (Real.pi * ν))⁻¹ * (Real.sqrt Real.pi / (2 * a)) =
      (2 * Real.sqrt ((γ + lam) / ν) * ν)⁻¹ := by
    rw [Real.sqrt_mul Real.pi_pos.le, hsqrt_div]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hgl).ne',
      (Real.sqrt_pos.mpr hν).ne', hν.ne']
    rw [Real.sq_sqrt hν.le]
  rw [hexp_arg, ← mul_assoc, hpre]; ring

/-- Exact `t ∈ (0, ∞)` integral of `cableGreen γ ν ξ` for `0 < γ` and `0 < ν`. -/
theorem integral_cableGreen {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (ξ : ℝ) :
    ∫ t in Set.Ioi 0, cableGreen γ ν ξ t =
      Real.exp (-Real.sqrt (γ / ν) * |ξ|) / (2 * Real.sqrt (γ / ν) * ν) := by
  simpa using integral_exp_neg_mul_cableGreen (lam := 0) hν (by simpa using hγ) ξ

end CableGreenAndLaplace

/-! ### 3. Travelling Front Speed Equation, Decay-Rate Erratum, and Root Uniqueness -/

section TravellingFrontSpeed

/-- Dispersion square-root factor `ψ(v, ν) = √((γ + v) / ν)`. -/
noncomputable def waveDispersionSqrt (γ v ν : ℝ) : ℝ := Real.sqrt ((γ + v) / ν)

/-- Definitional unfolding of `waveDispersionSqrt`. -/
theorem waveDispersionSqrt_def (γ v ν : ℝ) :
    waveDispersionSqrt γ v ν = Real.sqrt ((γ + v) / ν) := rfl

/-- Pointwise evaluation of `waveDispersionSqrt`. -/
@[simp, grind =] theorem waveDispersionSqrt_apply (γ v ν : ℝ) :
    waveDispersionSqrt γ v ν = Real.sqrt ((γ + v) / ν) := rfl

/-- Positivity `0 < waveDispersionSqrt γ v ν` when `0 < γ + v` and `0 < ν`. -/
theorem waveDispersionSqrt_pos {γ v ν : ℝ} (hgv : 0 < γ + v) (hν : 0 < ν) :
    0 < waveDispersionSqrt γ v ν := by
  rw [waveDispersionSqrt_def]; exact Real.sqrt_pos.mpr (div_pos hgv hν)

/-- Strict monotonicity of `v ↦ waveDispersionSqrt γ v ν` on `[0, ∞)` when `0 < γ`, `0 < ν`. -/
theorem strictMonoOn_waveDispersionSqrt {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν) :
    StrictMonoOn (fun v : ℝ ↦ waveDispersionSqrt γ v ν) (Set.Ici 0) := by
  intro v₁ hv₁ v₂ hv₂ hlt; rw [mem_Ici] at hv₁ hv₂; dsimp only
  rw [waveDispersionSqrt_def, waveDispersionSqrt_def]
  exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) hν.le)
    (div_lt_div_of_pos_right (by linarith) hν)

/-- Right-hand threshold amplitude
`(A / b) * exp (-√((γ + b * v) / ν) * |ξ₀|) / (2 * √((γ + b * v) / ν) * ν)`. -/
noncomputable def generalExpFrontThreshold (A b γ ν ξ₀ v : ℝ) : ℝ :=
  (A / b) * Real.exp (-waveDispersionSqrt γ (b * v) ν * |ξ₀|) /
    (2 * waveDispersionSqrt γ (b * v) ν * ν)

/-- Definitional unfolding of `generalExpFrontThreshold`. -/
theorem generalExpFrontThreshold_def (A b γ ν ξ₀ v : ℝ) :
    generalExpFrontThreshold A b γ ν ξ₀ v =
      (A / b) * Real.exp (-waveDispersionSqrt γ (b * v) ν * |ξ₀|) /
        (2 * waveDispersionSqrt γ (b * v) ν * ν) := rfl

/-- Pointwise evaluation of `generalExpFrontThreshold`. -/
@[simp, grind =] theorem generalExpFrontThreshold_apply (A b γ ν ξ₀ v : ℝ) :
    generalExpFrontThreshold A b γ ν ξ₀ v =
      (A / b) * Real.exp (-waveDispersionSqrt γ (b * v) ν * |ξ₀|) /
        (2 * waveDispersionSqrt γ (b * v) ν * ν) := rfl

/-- Tail integral `∫ u in Set.Ioi c, generalExpKernel A b u = (A / b) * exp (-b * c)` for
`0 < A`, `0 < b`, and `0 ≤ c`. -/
theorem heaviside_front_tail_general_exp {A b c : ℝ} (hA : 0 < A) (hb : 0 < b) (hc : 0 ≤ c) :
    ∫ u in Set.Ioi c, generalExpKernel A b u = (A / b) * Real.exp (-b * c) := by
  have hfun : EqOn (generalExpKernel A b) (fun u : ℝ ↦ A * Real.exp (-b * u)) (Set.Ioi c) :=
    fun u hu ↦ by rw [generalExpKernel_def, abs_of_pos (lt_of_le_of_lt hc (mem_Ioi.mp hu))]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  have hderiv : ∀ u ∈ Set.Ici c,
      HasDerivAt (fun u : ℝ ↦ -(A / b) * Real.exp (-b * u)) (A * Real.exp (-b * u)) u :=
    fun u _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ -b * x) (-b) u := by
        simpa using (hasDerivAt_id' u).const_mul (-b)
      exact (hd.exp.const_mul (-(A / b))).congr_deriv (by field_simp [hb.ne'])
  have hlim : Tendsto (fun u : ℝ ↦ -(A / b) * Real.exp (-b * u)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ ↦ -b * u) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb)).congr fun u ↦ by dsimp
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-(A / b))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun u _ ↦ mul_nonneg hA.le (Real.exp_pos _).le) hlim]
  ring

/-- Moving-frame convolution identity relating `∫_{y < vStar (t - s)} w(vStar t - y) dy` to
the tail integral `∫_{u > vStar s} w(u) du`. -/
theorem heaviside_somatic_convolution_eq_tail (A b vStar t s : ℝ) :
    (∫ y in Set.Iio (vStar * (t - s)), generalExpKernel A b (vStar * t - y)) =
      ∫ u in Set.Ioi (vStar * s), generalExpKernel A b u := by
  have h_img : (fun y : ℝ ↦ vStar * t - y) '' Set.Iio (vStar * (t - s)) =
      Set.Ioi (vStar * s) := by
    ext u; rw [mem_image]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ mem_Ioi.mpr (by linarith [mem_Iio.mp hy]),
      fun hu ↦ ⟨vStar * t - u, mem_Iio.mpr (by linarith [mem_Ioi.mp hu]), by ring⟩⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul (measurableSet_Iio (a := vStar * (t - s)))
    (fun y _ ↦ ((hasDerivAt_id' y).const_sub (vStar * t)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ by dsimp at h; linarith) (generalExpKernel A b)
  rw [h_img] at hcov; simpa using hcov.symm

/-- Exact travelling-front threshold integral for `w(x) = A * exp (-b * |x|)` when `0 < A`,
`0 < b`, `0 ≤ vStar`, `0 < γ`, and `0 < ν`. -/
theorem heaviside_front_threshold_general_exp {A b vStar γ ν : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hv : 0 ≤ vStar) (hγ : 0 < γ) (hν : 0 < ν) (ξ₀ : ℝ) :
    ∫ s in Set.Ioi 0, cableGreen γ ν (-ξ₀) s *
        (∫ u in Set.Ioi (vStar * s), generalExpKernel A b u) =
      (A / b) * Real.exp (-Real.sqrt ((γ + b * vStar) / ν) * |ξ₀|) /
        (2 * Real.sqrt ((γ + b * vStar) / ν) * ν) := by
  have hinner : EqOn
      (fun s : ℝ ↦ cableGreen γ ν (-ξ₀) s * (∫ u in Set.Ioi (vStar * s), generalExpKernel A b u))
      (fun s : ℝ ↦ (A / b) * (Real.exp (-(b * vStar) * s) * cableGreen γ ν (-ξ₀) s))
      (Set.Ioi 0) := fun s hs ↦ by
    dsimp only; rw [heaviside_front_tail_general_exp hA hb (mul_nonneg hv (mem_Ioi.mp hs).le)]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    integral_exp_neg_mul_cableGreen hν (by nlinarith) (-ξ₀), abs_neg]
  ring

/-- Specialization to `w(x) = κ * exp (-|x|)` (`A = κ, b = 1`, `0 ≤ ξ₀`): threshold speed `iff`. -/
theorem heaviside_front_threshold_exp_one_iff {κ vStar γ ν ξ₀ θ : ℝ} (hκ : 0 < κ) (hv : 0 ≤ vStar)
    (hγ : 0 < γ) (hν : 0 < ν) (hξ : 0 ≤ ξ₀) :
    (∫ s in Set.Ioi 0, cableGreen γ ν (-ξ₀) s *
        (∫ u in Set.Ioi (vStar * s), generalExpKernel κ 1 u)) = θ ↔
      κ * Real.exp (-waveDispersionSqrt γ vStar ν * ξ₀) /
          (2 * waveDispersionSqrt γ vStar ν * ν) - θ = 0 := by
  rw [heaviside_front_threshold_general_exp hκ one_pos hv hγ hν ξ₀, div_one, one_mul,
    abs_of_nonneg hξ, ← waveDispersionSqrt_def, sub_eq_zero]

/-- Exact threshold integral for `expSomaticKernel κ` (`A = κ / 2, b = 1 / 2`). -/
theorem heaviside_front_threshold_expSomaticKernel {κ vStar γ ν : ℝ} (hκ : 0 < κ)
    (hv : 0 ≤ vStar) (hγ : 0 < γ) (hν : 0 < ν) (ξ₀ : ℝ) :
    ∫ s in Set.Ioi 0, cableGreen γ ν (-ξ₀) s *
        (∫ u in Set.Ioi (vStar * s), expSomaticKernel κ u) =
      κ * Real.exp (-waveDispersionSqrt γ (vStar / 2) ν * |ξ₀|) /
        (2 * waveDispersionSqrt γ (vStar / 2) ν * ν) := by
  have hfun : expSomaticKernel κ = generalExpKernel (κ / 2) (1 / 2) :=
    funext (expSomaticKernel_eq_generalExpKernel κ)
  rw [hfun, heaviside_front_threshold_general_exp (by positivity) (by norm_num) hv hγ hν ξ₀]
  rw [show (κ / 2) / (1 / 2 : ℝ) = κ by ring,
    show (γ + (1 / 2 : ℝ) * vStar) / ν = (γ + vStar / 2) / ν by ring, ← waveDispersionSqrt_def]

/-- Explicit counterexample at `(v_*, γ, ν, κ, ξ₀) = (2, 1, 1, 1, 0)` separating the exact
`expSomaticKernel 1` threshold integral `1 / (2 * √2)` from `1 / (2 * √3)`. -/
theorem tw_analyticalSpeed_decay_half_counterexample :
    (∫ s in Set.Ioi (0 : ℝ), cableGreen 1 1 (-0) s *
        (∫ u in Set.Ioi (2 * s), expSomaticKernel 1 u)) = 1 / (2 * Real.sqrt 2) ∧
      (1 : ℝ) * Real.exp (-waveDispersionSqrt 1 2 1 * 0) /
          (2 * waveDispersionSqrt 1 2 1 * 1) = 1 / (2 * Real.sqrt 3) ∧
      (1 : ℝ) / (2 * Real.sqrt 3) ≠ 1 / (2 * Real.sqrt 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [heaviside_front_threshold_expSomaticKernel one_pos (by norm_num) one_pos one_pos 0]
    norm_num [waveDispersionSqrt_def]
  · norm_num [waveDispersionSqrt_def]
  · intro h
    have hsq : Real.sqrt 2 = Real.sqrt 3 := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 2).ne',
        (Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 3).ne'] at h; exact h
    have h23 : (2 : ℝ) = 3 := calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ = (Real.sqrt 3) ^ 2 := by rw [hsq]
      _ = 3 := Real.sq_sqrt (by norm_num)
    norm_num at h23

/-- Strict antitone monotonicity of `v ↦ generalExpFrontThreshold A b γ ν ξ₀ v` on `[0, ∞)`. -/
theorem strictAntiOn_generalExpFrontThreshold {A b γ ν : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hγ : 0 < γ) (hν : 0 < ν) (ξ₀ : ℝ) :
    StrictAntiOn (generalExpFrontThreshold A b γ ν ξ₀) (Set.Ici 0) := by
  intro v₁ hv₁ v₂ hv₂ hlt; rw [mem_Ici] at hv₁ hv₂
  set ψ₁ := waveDispersionSqrt γ (b * v₁) ν
  set ψ₂ := waveDispersionSqrt γ (b * v₂) ν
  have hψ₁ : 0 < ψ₁ := waveDispersionSqrt_pos (by nlinarith) hν
  have hψ₂ : 0 < ψ₂ := waveDispersionSqrt_pos (by nlinarith) hν
  have hψ_lt := strictMonoOn_waveDispersionSqrt hγ hν (mem_Ici.mpr (mul_nonneg hb.le hv₁))
    (mem_Ici.mpr (mul_nonneg hb.le hv₂)) (mul_lt_mul_of_pos_left hlt hb)
  have hexp_le : Real.exp (-ψ₂ * |ξ₀|) ≤ Real.exp (-ψ₁ * |ξ₀|) := by
    rw [Real.exp_le_exp]; nlinarith [abs_nonneg ξ₀]
  have hinv_lt : (2 * ψ₂ * ν)⁻¹ < (2 * ψ₁ * ν)⁻¹ :=
    inv_strictAnti₀ (mul_pos (mul_pos two_pos hψ₁) hν) (by nlinarith)
  have hprod_lt := (mul_le_mul_of_nonneg_right hexp_le
    (inv_nonneg.mpr (mul_pos (mul_pos two_pos hψ₂) hν).le)).trans_lt
    (mul_lt_mul_of_pos_left hinv_lt (Real.exp_pos _))
  have hdiv : ∀ x y z : ℝ, x * y / z = x * (y * z⁻¹) := fun _ _ _ ↦ by ring
  rw [generalExpFrontThreshold_def, generalExpFrontThreshold_def, hdiv, hdiv]
  exact mul_lt_mul_of_pos_left hprod_lt (div_pos hA hb)

/-- Continuity of `v ↦ generalExpFrontThreshold A b γ ν ξ₀ v` on `[0, ∞)`. -/
theorem continuousOn_generalExpFrontThreshold {b γ ν : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hν : 0 < ν) (A ξ₀ : ℝ) :
    ContinuousOn (generalExpFrontThreshold A b γ ν ξ₀) (Set.Ici 0) := by
  have harg : Continuous (fun v : ℝ ↦ (γ + b * v) / ν) := by fun_prop
  have hψ : Continuous (fun v : ℝ ↦ waveDispersionSqrt γ (b * v) ν) := harg.sqrt
  have hnum : Continuous (fun v : ℝ ↦
      (A / b) * Real.exp (-waveDispersionSqrt γ (b * v) ν * |ξ₀|)) := by fun_prop
  have hden : Continuous (fun v : ℝ ↦ 2 * waveDispersionSqrt γ (b * v) ν * ν) := by fun_prop
  refine hnum.continuousOn.div hden.continuousOn fun v hv ↦ ?_
  exact mul_ne_zero (mul_ne_zero two_ne_zero
    (waveDispersionSqrt_pos (by nlinarith [mem_Ici.mp hv]) hν).ne') hν.ne'

/-- Vanishing at infinity `generalExpFrontThreshold A b γ ν ξ₀ v → 0` as `v → +∞`. -/
theorem tendsto_generalExpFrontThreshold_atTop {A b γ ν : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hν : 0 < ν) (ξ₀ : ℝ) :
    Tendsto (generalExpFrontThreshold A b γ ν ξ₀) atTop (𝓝 0) := by
  have harg : Tendsto (fun v : ℝ ↦ (γ + b * v) / ν) atTop atTop :=
    ((tendsto_const_nhds (x := γ / ν)).add_atTop
      (tendsto_id.const_mul_atTop (div_pos hb hν))).congr fun v ↦ by dsimp; ring
  have hden : Tendsto (fun v : ℝ ↦ 2 * waveDispersionSqrt γ (b * v) ν * ν) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp harg).const_mul_atTop (by positivity : 0 < 2 * ν)).congr
      fun v ↦ by dsimp [Function.comp_def]; rw [← waveDispersionSqrt_def]; ring
  have hgv : ∀ v ∈ Set.Ioi (max 0 (-γ / b)), 0 < γ + b * v := fun v hv ↦ by
    linarith [(div_lt_iff₀' hb).mp ((le_max_right _ _).trans_lt (mem_Ioi.mp hv))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := A / b)).div_atTop hden) ?_ ?_
  · filter_upwards [Ioi_mem_atTop (max 0 (-γ / b))] with v hv
    have hψv := waveDispersionSqrt_pos (hgv v hv) hν
    rw [generalExpFrontThreshold_def]; positivity
  · filter_upwards [Ioi_mem_atTop (max 0 (-γ / b))] with v hv
    have hψv := waveDispersionSqrt_pos (hgv v hv) hν
    have hexp : Real.exp (-waveDispersionSqrt γ (b * v) ν * |ξ₀|) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hψv.le) (abs_nonneg _))
    rw [generalExpFrontThreshold_def]
    simpa [mul_one] using (by gcongr : (A / b) * Real.exp (-waveDispersionSqrt γ (b * v) ν * |ξ₀|) /
      (2 * waveDispersionSqrt γ (b * v) ν * ν) ≤ (A / b) * 1 /
        (2 * waveDispersionSqrt γ (b * v) ν * ν))

/-- Unique existence of a positive wave speed `vStar > 0` solving the Heaviside travelling-front
threshold equation for `generalExpKernel A b` when `0 < θ` lies below the zero-speed bound. -/
theorem existsUnique_heaviside_front_speed {A b γ ν ξ₀ θ : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hγ : 0 < γ) (hν : 0 < ν) (hθ_pos : 0 < θ)
    (hθ_lt : θ < (A / b) * Real.exp (-Real.sqrt (γ / ν) * |ξ₀|) /
      (2 * Real.sqrt (γ / ν) * ν)) :
    ∃! vStar : ℝ, 0 < vStar ∧
      (∫ s in Set.Ioi 0, cableGreen γ ν (-ξ₀) s *
        (∫ u in Set.Ioi (vStar * s), generalExpKernel A b u)) = θ := by
  have h0 : generalExpFrontThreshold A b γ ν ξ₀ 0 =
      (A / b) * Real.exp (-Real.sqrt (γ / ν) * |ξ₀|) / (2 * Real.sqrt (γ / ν) * ν) := by simp
  obtain ⟨V, hV_lt, hV_pos⟩ := (((tendsto_order.1
    (tendsto_generalExpFrontThreshold_atTop hA hb hν ξ₀ (γ := γ))).2 θ hθ_pos).and
    (Ioi_mem_atTop 0)).exists
  obtain ⟨vStar, hv_mem, hv_eq⟩ := intermediate_value_Icc' hV_pos.le
    ((continuousOn_generalExpFrontThreshold hb hγ hν A ξ₀).mono
      (Icc_subset_Ici_self : Set.Icc 0 V ⊆ Set.Ici 0)) ⟨hV_lt.le, h0 ▸ hθ_lt.le⟩
  have hv_pos : 0 < vStar := lt_of_le_of_ne hv_mem.1 (fun h ↦ by linarith [h ▸ hv_eq, h0 ▸ hθ_lt])
  have heq : ∀ v : ℝ, 0 < v →
      ((∫ s in Set.Ioi 0, cableGreen γ ν (-ξ₀) s * (∫ u in Set.Ioi (v * s), generalExpKernel A b u))
        = θ ↔ generalExpFrontThreshold A b γ ν ξ₀ v = θ) := fun v hv ↦ by
    rw [heaviside_front_threshold_general_exp hA hb hv.le hγ hν ξ₀,
      generalExpFrontThreshold_def, waveDispersionSqrt_def]
  refine ⟨vStar, ⟨hv_pos, (heq vStar hv_pos).mpr hv_eq⟩, fun w ⟨hw_pos, hw_int⟩ ↦ ?_⟩
  exact (strictAntiOn_generalExpFrontThreshold hA hb hγ hν ξ₀).injOn (mem_Ici.mpr hw_pos.le)
    (mem_Ici.mpr hv_pos.le) (((heq w hw_pos).mp hw_int).trans hv_eq.symm)

/-- Non-vacuity witness at the Figure 3.1 parameters `(ξ₀, ν, γ, κ, θ) = (1, 0.4, 1, 3, 0.01)`
guaranteeing a unique positive wave speed `vStar > 0` for `expSomaticKernel 3`. -/
theorem fig1_params_existsUnique_front_speed :
    ∃! vStar : ℝ, 0 < vStar ∧
      (∫ s in Set.Ioi 0, cableGreen 1 (2 / 5) (-1) s *
        (∫ u in Set.Ioi (vStar * s), expSomaticKernel 3 u)) = 1 / 100 := by
  have hsqrt_lt : Real.sqrt ((1 : ℝ) / (2 / 5)) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at h1; simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
  have hexp2_le : Real.exp (2 : ℝ) ≤ 16 := by
    rw [show (2 : ℝ) = (4 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 4).trans_eq (by norm_num)
  have hexp_lb : (1 : ℝ) / 16 < Real.exp (-Real.sqrt ((1 : ℝ) / (2 / 5)) * |1|) := by
    rw [abs_one, mul_one, Real.exp_neg]
    have h2 : Real.exp (-2 : ℝ) < Real.exp (-Real.sqrt ((1 : ℝ) / (2 / 5))) :=
      Real.exp_lt_exp.mpr (by linarith)
    simp_rw [Real.exp_neg] at h2
    exact ((by norm_num : (1 : ℝ) / 16 = 16⁻¹) ▸ inv_anti₀ (Real.exp_pos _) hexp2_le).trans_lt h2
  have hθ_lt : (1 : ℝ) / 100 <
      ((3 / 2 : ℝ) / (1 / 2)) * Real.exp (-Real.sqrt ((1 : ℝ) / (2 / 5)) * |1|) /
        (2 * Real.sqrt ((1 : ℝ) / (2 / 5)) * (2 / 5)) := by
    calc (1 : ℝ) / 100 < (3 * (1 / 16)) / (8 / 5) := by norm_num
      _ < (((3 / 2 : ℝ) / (1 / 2)) * Real.exp (-Real.sqrt ((1 : ℝ) / (2 / 5)) * |1|)) /
            (2 * Real.sqrt ((1 : ℝ) / (2 / 5)) * (2 / 5)) :=
        div_lt_div₀ (by nlinarith) (by linarith) (by positivity) (by positivity)
  simp_rw [expSomaticKernel_eq_generalExpKernel]
  exact existsUnique_heaviside_front_speed
    (A := 3 / 2) (b := 1 / 2) (γ := 1) (ν := 2 / 5) (ξ₀ := 1) (θ := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ_lt

end TravellingFrontSpeed

end Papers.arxiv_2003_12761
