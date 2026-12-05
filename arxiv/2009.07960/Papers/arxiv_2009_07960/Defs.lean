module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Avitabile, J. L. Davis, K. C. A.
   Wedgwood, "Bump attractors and waves in networks of leaky integrate-and-fire neurons",
   arXiv:2009.07960 (v2), https://arxiv.org/abs/2009.07960. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Core Definitions for the Continuous Integrate-and-Fire Model

This module defines the fundamental objects of the continuous integrate-and-fire model (CIFM)
studied by Avitabile, Davis, and Wedgwood (`arXiv:2009.07960v2`): the left-continuous Heaviside
step function, post-synaptic response function, exponentially weighted `L^1_η` space, coupling
hypotheses, synaptic and reset operators, the voltage mapping, `m`-spike CIFM solutions,
travelling wave firing functions and profiles, the coarse travelling-wave problem, grazing points,
and the concrete exponential coupling kernels.

## Main declarations

- `heaviside`, `alpha`: left-continuous Heaviside function (`H(0) = 0`) and causal post-synaptic
  function `α(t) = p(t) H(t)`.
- `MemWeightedL1`, `weightedL1Norm`: exponentially weighted space `L^1_η(ℝ)`.
- `CouplingHyp`: coupling hypotheses on the connectivity kernel `w` and potential `p`.
- `firingSet`, `synapticOp`, `resetOp`, `voltageMapping`: firing set, synaptic operator `S`,
  reset operator `R`, and voltage mapping `V_m`.
- `IsMSpikeSolutionWithFiring`, `IsMSpikeSolution`: `m`-spike CIFM solutions.
- `twFiringFun`, `IsTravellingWave`, `nuProfile`: `m`-spike travelling waves and wave profiles.
- `IsCoarseTWSolution`, `IsGrazingPoint`: coarse travelling-wave and grazing-point problems.
- `expKernel`, `expPostSynaptic`, `couplingHyp_expKernel_expPostSynaptic`: concrete exponential
  coupling functions verifying `CouplingHyp`.

## Source correspondence

All references below are to `da-jd-kw-SIREV.tex` (`arXiv:2009.07960v2`):
- Eq. (2.3) (`da-jd-kw-SIREV.tex:588-591`): `expKernel`, `expPostSynaptic`
- Section 3.1 (`da-jd-kw-SIREV.tex:921-956`): `MemWeightedL1`, `weightedL1Norm`
- Hypothesis 3.1 (`da-jd-kw-SIREV.tex:971-977`): `CouplingHyp`
- Definition 3.2, eqs. (3.2)–(3.4) (`da-jd-kw-SIREV.tex:984-1008`):
  `firingSet`, `IsMSpikeSolutionWithFiring`, `IsMSpikeSolution`
- Definition 3.3, eqs. (3.5)–(3.7) (`da-jd-kw-SIREV.tex:1027-1041`):
  `synapticOp`, `resetOp`, `voltageMapping`
- Definition 3.5 (`da-jd-kw-SIREV.tex:1110-1116`): `twFiringFun`, `IsTravellingWave`
- Proposition 3.6, eq. (3.10) (`da-jd-kw-SIREV.tex:1123-1136`): `nuProfile`
- Eq. (3.11) (`da-jd-kw-SIREV.tex:1150-1155`): `unfilteredSynapticProfile`, `printedSigmaProfile`
- Problem 3.7, eqs. (3.12)–(3.14) (`da-jd-kw-SIREV.tex:1174-1187`): `IsCoarseTWSolution`
- Problem E.1 (`da-jd-kw-SIREV.tex:2601-2610`): `IsGrazingPoint`
-/

public section

namespace Papers.arxiv_2009_07960

open Filter MeasureTheory Set Topology

/-! ### Heaviside and post-synaptic functions -/

/-- Left-continuous Heaviside step function (`H(t) = 1` for `t > 0` and `0` for `t ≤ 0`), matching
the threshold evaluation convention `v_m(x, τ_i(x)) = v_m(x, τ_i(x)^-)` of the CIFM. -/
noncomputable def heaviside (t : ℝ) : ℝ :=
  if 0 < t then 1 else 0

lemma heaviside_def (t : ℝ) : heaviside t = if 0 < t then 1 else 0 := by
  unfold heaviside
  rfl

@[simp]
lemma heaviside_of_pos {t : ℝ} (ht : 0 < t) : heaviside t = 1 := by
  simp [heaviside_def, ht]

@[simp]
lemma heaviside_of_nonpos {t : ℝ} (ht : t ≤ 0) : heaviside t = 0 := by
  simp [heaviside_def, not_lt.mpr ht]

lemma heaviside_zero : heaviside 0 = 0 :=
  heaviside_of_nonpos le_rfl

lemma heaviside_nonneg (t : ℝ) : 0 ≤ heaviside t := by
  rw [heaviside_def]
  split_ifs <;> norm_num

lemma heaviside_le_one (t : ℝ) : heaviside t ≤ 1 := by
  rw [heaviside_def]
  split_ifs <;> norm_num

lemma abs_heaviside_le_one (t : ℝ) : |heaviside t| ≤ 1 := by
  rw [abs_of_nonneg (heaviside_nonneg t)]
  exact heaviside_le_one t

lemma heaviside_eq_indicator : heaviside = Set.indicator (Set.Ioi (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  ext t
  simp [heaviside_def, Set.indicator, Set.mem_Ioi]

lemma measurable_heaviside : Measurable heaviside := by
  rw [heaviside_eq_indicator]
  exact measurable_const.indicator measurableSet_Ioi

/-- Causal post-synaptic current function `α(t) = p(t) H(t)`. -/
noncomputable def alpha (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t * heaviside t

lemma alpha_def (p : ℝ → ℝ) (t : ℝ) : alpha p t = p t * heaviside t := by
  unfold alpha
  rfl

@[simp]
lemma alpha_of_pos (p : ℝ → ℝ) {t : ℝ} (ht : 0 < t) : alpha p t = p t := by
  rw [alpha_def, heaviside_of_pos ht, mul_one]

@[simp]
lemma alpha_of_nonpos (p : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : alpha p t = 0 := by
  rw [alpha_def, heaviside_of_nonpos ht, mul_zero]

lemma alpha_zero (p : ℝ → ℝ) : alpha p 0 = 0 :=
  alpha_of_nonpos p le_rfl

lemma alpha_nonneg {p : ℝ → ℝ} (hp : ∀ t ≥ 0, 0 ≤ p t) (t : ℝ) : 0 ≤ alpha p t := by
  by_cases ht : 0 < t
  · rw [alpha_of_pos p ht]
    exact hp t ht.le
  · rw [alpha_of_nonpos p (le_of_not_gt ht)]

lemma abs_alpha_le {p : ℝ → ℝ} {Kp : ℝ} (hKp0 : 0 ≤ Kp) (hKp : ∀ t ≥ 0, |p t| ≤ Kp) (t : ℝ) :
    |alpha p t| ≤ Kp := by
  by_cases ht : 0 < t
  · rw [alpha_of_pos p ht]
    exact hKp t ht.le
  · rw [alpha_of_nonpos p (le_of_not_gt ht), abs_zero]
    exact hKp0

/-! ### Exponentially weighted `L^1_η(ℝ)` space and coupling hypotheses -/

/-- Membership predicate for the exponentially weighted space `L^1_η(ℝ)`:
`∫ x, exp(η x) |u(x)| dx < ∞`. -/
def MemWeightedL1 (η : ℝ) (u : ℝ → ℝ) : Prop :=
  Integrable (fun x : ℝ ↦ Real.exp (η * x) * |u x|) volume

lemma memWeightedL1_def (η : ℝ) (u : ℝ → ℝ) :
    MemWeightedL1 η u = Integrable (fun x : ℝ ↦ Real.exp (η * x) * |u x|) volume := by
  unfold MemWeightedL1
  rfl

@[simp]
lemma memWeightedL1_iff (η : ℝ) (u : ℝ → ℝ) :
    MemWeightedL1 η u ↔ Integrable (fun x : ℝ ↦ Real.exp (η * x) * |u x|) volume := by
  rw [memWeightedL1_def]

/-- Norm on the exponentially weighted space `L^1_η(ℝ)`: `‖u‖_{L^1_η} = ∫ x, exp(η x) |u(x)|`. -/
noncomputable def weightedL1Norm (η : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (η * x) * |u x|

lemma weightedL1Norm_def (η : ℝ) (u : ℝ → ℝ) :
    weightedL1Norm η u = ∫ x : ℝ, Real.exp (η * x) * |u x| := by
  unfold weightedL1Norm
  rfl

lemma weightedL1Norm_nonneg (η : ℝ) (u : ℝ → ℝ) : 0 ≤ weightedL1Norm η u := by
  rw [weightedL1Norm_def]
  exact integral_nonneg fun x ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

/-- Coupling hypotheses on the connectivity kernel `w`, potential `p`, and decay rate `η > 0`:
- `w` is even, continuous, and belongs to `L^1_η(ℝ)` for `η > 0`;
- `p` is nonnegative, bounded, everywhere differentiable, and Lipschitz on `[0, ∞)`. -/
structure CouplingHyp (w p : ℝ → ℝ) (η : ℝ) : Prop where
  /-- Positive exponential decay rate `η > 0`. -/
  eta_pos : 0 < η
  /-- Spatial symmetry `w(-x) = w(x)`. -/
  w_even : Function.Even w
  /-- Continuity of the connectivity kernel `w`. -/
  w_cont : Continuous w
  /-- Exponentially weighted integrability `w ∈ L^1_η(ℝ)`. -/
  w_weightedL1 : MemWeightedL1 η w
  /-- Nonnegativity of `p` on `[0, ∞)` so `α(t) = p(t) H(t) ≥ 0`. -/
  p_nonneg : ∀ t ≥ 0, 0 ≤ p t
  /-- Boundedness of `p` on `[0, ∞)`. -/
  p_bdd : ∃ Kp : ℝ, ∀ t ≥ 0, |p t| ≤ Kp
  /-- Differentiability of `p` on `[0, ∞)`. -/
  p_diff : DifferentiableOn ℝ p (Set.Ici 0)
  /-- Lipschitz continuity of `p` on `[0, ∞)` (ensuring bounded `p'`). -/
  p_lip : ∃ K : NNReal, LipschitzOnWith K p (Set.Ici 0)

namespace CouplingHyp

/-- For an even function `w ∈ L^1_η(ℝ)`, the reflection `x ↦ exp(-η x) |w(x)|` is integrable. -/
lemma exp_neg_mul_abs_w_integrable {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    Integrable (fun x : ℝ ↦ Real.exp (-(η * x)) * |w x|) volume := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (η * x) * |w x|) volume :=
    (memWeightedL1_iff η w).mp h.w_weightedL1
  have hcomp : Integrable (fun x : ℝ ↦ Real.exp (η * (-x)) * |w (-x)|) volume :=
    h1.comp_neg
  refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_neg, h.w_even x]

/-- For an even function `w ∈ L^1_η(ℝ)`, `x ↦ exp(η |x|) |w(x)|` is integrable on `ℝ`. -/
lemma exp_abs_mul_abs_w_integrable {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    Integrable (fun x : ℝ ↦ Real.exp (η * |x|) * |w x|) volume := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (η * x) * |w x|) volume :=
    (memWeightedL1_iff η w).mp h.w_weightedL1
  have hsum : Integrable
      (fun x : ℝ ↦ Real.exp (η * x) * |w x| + Real.exp (-(η * x)) * |w x|) volume :=
    h1.add h.exp_neg_mul_abs_w_integrable
  refine hsum.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((continuous_const.mul continuous_abs).rexp.mul h.w_cont.abs).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [mul_nonneg (Real.exp_pos (-(η * x))).le (abs_nonneg (w x))]
    · rw [abs_of_nonpos hx, mul_neg]
      linarith [mul_nonneg (Real.exp_pos (η * x)).le (abs_nonneg (w x))]

/-- For even `w ∈ L^1_η(ℝ)`, `∫ x, exp(η |x|) |w(x)| ≤ 2 ‖w‖_{L^1_η}`. -/
lemma integral_exp_abs_mul_abs_w_le {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    ∫ x : ℝ, Real.exp (η * |x|) * |w x| ≤ 2 * weightedL1Norm η w := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (η * x) * |w x|) volume :=
    (memWeightedL1_iff η w).mp h.w_weightedL1
  have hneg_eq :
      ∫ x : ℝ, Real.exp (-(η * x)) * |w x| = weightedL1Norm η w := by
    rw [weightedL1Norm_def,
      ← MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ Real.exp (η * x) * |w x|) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_neg, h.w_even x]
  have hle : ∫ x : ℝ, Real.exp (η * |x|) * |w x| ≤
      ∫ x : ℝ, (Real.exp (η * x) * |w x| + Real.exp (-(η * x)) * |w x|) := by
    refine integral_mono h.exp_abs_mul_abs_w_integrable
      (h1.add h.exp_neg_mul_abs_w_integrable) fun x ↦ ?_
    dsimp only
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [mul_nonneg (Real.exp_pos (-(η * x))).le (abs_nonneg (w x))]
    · rw [abs_of_nonpos hx, mul_neg]
      linarith [mul_nonneg (Real.exp_pos (η * x)).le (abs_nonneg (w x))]
  calc
    ∫ x : ℝ, Real.exp (η * |x|) * |w x|
        ≤ ∫ x : ℝ, (Real.exp (η * x) * |w x| + Real.exp (-(η * x)) * |w x|) := hle
    _ = weightedL1Norm η w + weightedL1Norm η w := by
      rw [integral_add h1 h.exp_neg_mul_abs_w_integrable, ← weightedL1Norm_def, hneg_eq]
    _ = 2 * weightedL1Norm η w := by ring

/-- Under `CouplingHyp`, the connectivity kernel `w` is Lebesgue integrable on `ℝ`. -/
lemma w_integrable {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    Integrable w volume := by
  refine h.exp_abs_mul_abs_w_integrable.mono' h.w_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : (1 : ℝ) ≤ Real.exp (η * |x|) :=
    Real.one_le_exp (mul_nonneg h.eta_pos.le (abs_nonneg x))
  nlinarith [abs_nonneg (w x)]

/-- Under `CouplingHyp`, `|w|` is Lebesgue integrable on `ℝ`. -/
lemma w_abs_integrable {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    Integrable (fun x : ℝ ↦ |w x|) volume :=
  h.w_integrable.norm

/-- For even `w ∈ L^1_η(ℝ)`, `∫ |w| ≤ ‖w‖_{L^1_η}` by AM-GM (`2 ≤ e^{η x} + e^{-η x}`). -/
lemma integral_abs_w_le_weightedL1Norm {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    ∫ x : ℝ, |w x| ≤ weightedL1Norm η w := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (η * x) * |w x|) volume :=
    (memWeightedL1_iff η w).mp h.w_weightedL1
  have hneg_eq :
      ∫ x : ℝ, Real.exp (-(η * x)) * |w x| = weightedL1Norm η w := by
    rw [weightedL1Norm_def,
      ← MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ Real.exp (η * x) * |w x|) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_neg, h.w_even x]
  have h2 : ∀ x : ℝ, 2 * |w x| ≤ Real.exp (η * x) * |w x| + Real.exp (-(η * x)) * |w x| := by
    intro x
    have hexp : 2 ≤ Real.exp (η * x) + Real.exp (-(η * x)) := by
      have hpos : 0 < Real.exp (η * x) := Real.exp_pos _
      have hsq : 0 ≤ (Real.exp (η * x) - 1) ^ 2 := sq_nonneg _
      have hinv : Real.exp (-(η * x)) = (Real.exp (η * x))⁻¹ := Real.exp_neg _
      rw [hinv]
      have hmul : 2 * Real.exp (η * x) ≤ (Real.exp (η * x) + (Real.exp (η * x))⁻¹) *
          Real.exp (η * x) := by
        rw [add_mul, inv_mul_cancel₀ hpos.ne']
        nlinarith
      exact le_of_mul_le_mul_right hmul hpos
    nlinarith [abs_nonneg (w x)]
  have hint : ∫ x : ℝ, 2 * |w x| ≤
      ∫ x : ℝ, (Real.exp (η * x) * |w x| + Real.exp (-(η * x)) * |w x|) :=
    integral_mono (h.w_abs_integrable.const_mul 2) (h1.add h.exp_neg_mul_abs_w_integrable) h2
  rw [integral_const_mul, integral_add h1 h.exp_neg_mul_abs_w_integrable,
    ← weightedL1Norm_def, hneg_eq] at hint
  linarith

/-- Nonnegative uniform bound on `p` on `[0, ∞)` (and hence on `α` on `ℝ`). -/
lemma exists_nonneg_p_bound {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ t ≥ 0, |p t| ≤ Kp := by
  rcases h.p_bdd with ⟨Kp, hKp⟩
  exact ⟨max Kp 0, le_max_right _ _, fun t ht ↦ (hKp t ht).trans (le_max_left _ _)⟩

/-- Uniform bound on `|deriv p t|` on `(0, ∞)` deduced from Lipschitz continuity of `p`. -/
lemma exists_nonneg_deriv_p_bound {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    ∃ Kp' : ℝ, 0 ≤ Kp' ∧ ∀ t > 0, |deriv p t| ≤ Kp' := by
  rcases h.p_lip with ⟨K, hK⟩
  refine ⟨(K : ℝ), K.coe_nonneg, fun t ht ↦ ?_⟩
  have hmem : Set.Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
  have hdiff : DifferentiableAt ℝ p t := (h.p_diff t ht.le).differentiableAt hmem
  have hlip : ∀ᶠ y in 𝓝 t, ‖p y - p t‖ ≤ (K : ℝ) * ‖y - t‖ := by
    filter_upwards [hmem] with y hy
    simpa [dist_eq_norm] using hK.dist_le_mul y hy t ht.le
  have hle : ‖deriv p t‖ ≤ (K : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hhas := hdiff.hasDerivAt
    have hlim : Tendsto (fun y ↦ ‖y - t‖⁻¹ * ‖p y - p t‖) (𝓝[≠] t) (𝓝 ‖deriv p t‖) := by
      have h1 : Tendsto (fun y ↦ (y - t)⁻¹ * (p y - p t)) (𝓝[≠] t) (𝓝 (deriv p t)) := by
        refine (hasDerivAt_iff_tendsto_slope.mp hhas).congr fun y ↦ ?_
        simp [slope_def_field, div_eq_inv_mul, mul_comm]
      simpa [norm_mul, norm_inv] using h1.norm
    have hev : ∀ᶠ y in 𝓝[≠] t, ‖y - t‖⁻¹ * ‖p y - p t‖ ≤ (K : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds hlip, self_mem_nhdsWithin] with y hy hne
      have hpos : 0 < ‖y - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [inv_mul_le_iff₀ hpos]
      simpa [mul_comm] using hy
    exact not_le_of_gt hlt (le_of_tendsto hlim hev)
  simpa [Real.norm_eq_abs] using hle

/-- The post-synaptic function `α = p · H` is measurable on `ℝ`. -/
lemma measurable_alpha {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    Measurable (alpha p) := by
  have hcont_ext : Continuous (fun t : ℝ ↦ p (max t 0)) :=
    h.p_diff.continuousOn.comp_continuous (continuous_id.max continuous_const)
      fun t ↦ Set.mem_Ici.mpr (le_max_right t 0)
  have heq : alpha p = fun t : ℝ ↦ p (max t 0) * heaviside t := by
    ext t
    by_cases ht : 0 < t
    · rw [alpha_of_pos p ht, heaviside_of_pos ht, mul_one, max_eq_left ht.le]
    · rw [alpha_of_nonpos p (le_of_not_gt ht), heaviside_of_nonpos (le_of_not_gt ht), mul_zero]
  rw [heq]
  exact hcont_ext.measurable.mul measurable_heaviside

end CouplingHyp

/-! ### Firing set, synaptic/reset operators, voltage mapping, and `m`-spike CIFM solutions -/

/-- Firing set `𝔽_τ = ⋃ j, { (x, t) ∈ ℝ² | t = τ_j(x) }` of firing functions `τ : ℝ → Fin m → ℝ`. -/
def firingSet {m : ℕ} (τ : ℝ → Fin m → ℝ) : Set (ℝ × ℝ) :=
  ⋃ j : Fin m, { q : ℝ × ℝ | q.2 = τ q.1 j }

lemma firingSet_def {m : ℕ} (τ : ℝ → Fin m → ℝ) :
    firingSet τ = ⋃ j : Fin m, { q : ℝ × ℝ | q.2 = τ q.1 j } := by
  unfold firingSet
  rfl

@[simp]
lemma mem_firingSet_iff {m : ℕ} (τ : ℝ → Fin m → ℝ) (q : ℝ × ℝ) :
    q ∈ firingSet τ ↔ ∃ j : Fin m, q.2 = τ q.1 j := by
  simp [firingSet_def]

/-- Synaptic operator `(S u)(x, t) = ∫_{-∞}^t ∫_{-∞}^∞ exp(z - t) w(x - y) α(z - u(y)) dy dz`. -/
noncomputable def synapticOp (w p : ℝ → ℝ) (u : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ z in Set.Iic q.2, ∫ y : ℝ, Real.exp (z - q.2) * w (q.1 - y) * alpha p (z - u y)

lemma synapticOp_def (w p : ℝ → ℝ) (u : ℝ → ℝ) (q : ℝ × ℝ) :
    synapticOp w p u q =
      ∫ z in Set.Iic q.2, ∫ y : ℝ, Real.exp (z - q.2) * w (q.1 - y) * alpha p (z - u y) := by
  unfold synapticOp
  rfl

/-- Reset operator `(R u)(x, t) = -exp(u(x) - t) H(t - u(x))`. -/
noncomputable def resetOp (u : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -Real.exp (u q.1 - q.2) * heaviside (q.2 - u q.1)

lemma resetOp_def (u : ℝ → ℝ) (q : ℝ × ℝ) :
    resetOp u q = -Real.exp (u q.1 - q.2) * heaviside (q.2 - u q.1) := by
  unfold resetOp
  rfl

lemma abs_resetOp_le_one (u : ℝ → ℝ) (q : ℝ × ℝ) : |resetOp u q| ≤ 1 := by
  rw [resetOp_def]
  by_cases h : 0 < q.2 - u q.1
  · rw [heaviside_of_pos h, mul_one, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · rw [heaviside_of_nonpos (le_of_not_gt h), mul_zero, abs_zero]
    norm_num

/-- The `m`-spike voltage mapping `(V_m τ)(x, t) = I + ∑_j ((S τ_j)(x, t) + (R τ_j)(x, t))`. -/
noncomputable def voltageMapping {m : ℕ} (w p : ℝ → ℝ) (I : ℝ)
    (τ : ℝ → Fin m → ℝ) (q : ℝ × ℝ) : ℝ :=
  I + ∑ j : Fin m, (synapticOp w p (fun y ↦ τ y j) q + resetOp (fun y ↦ τ y j) q)

lemma voltageMapping_def {m : ℕ} (w p : ℝ → ℝ) (I : ℝ) (τ : ℝ → Fin m → ℝ) (q : ℝ × ℝ) :
    voltageMapping w p I τ q =
      I + ∑ j : Fin m, (synapticOp w p (fun y ↦ τ y j) q + resetOp (fun y ↦ τ y j) q) := by
  unfold voltageMapping
  rfl

/-- Predicate that `v : ℝ × ℝ → ℝ` is an `m`-spike CIFM solution with specified firing functions
`τ : ℝ → Fin m → ℝ`. -/
def IsMSpikeSolutionWithFiring (w p : ℝ → ℝ) (I : ℝ) {m : ℕ}
    (τ : ℝ → Fin m → ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  Continuous τ ∧
  (∀ x : ℝ, StrictMono (τ x)) ∧
  (∀ q : ℝ × ℝ, v q =
    I + ∑ j : Fin m, (∫ z in Set.Iic q.2,
          ∫ y : ℝ, Real.exp (z - q.2) * w (q.1 - y) * alpha p (z - τ y j))
      - ∑ j : Fin m, Real.exp (τ q.1 j - q.2) * heaviside (q.2 - τ q.1 j)) ∧
  (∀ q ∈ firingSet τ, v q = 1) ∧
  (∀ q ∉ firingSet τ, v q < 1)

lemma isMSpikeSolutionWithFiring_iff (w p : ℝ → ℝ) (I : ℝ) {m : ℕ}
    (τ : ℝ → Fin m → ℝ) (v : ℝ × ℝ → ℝ) :
    IsMSpikeSolutionWithFiring w p I τ v ↔
      Continuous τ ∧
      (∀ x : ℝ, StrictMono (τ x)) ∧
      (∀ q : ℝ × ℝ, v q = voltageMapping w p I τ q) ∧
      (∀ q ∈ firingSet τ, v q = 1) ∧
      (∀ q ∉ firingSet τ, v q < 1) := by
  unfold IsMSpikeSolutionWithFiring
  have hsum : ∀ q : ℝ × ℝ,
      I + ∑ j : Fin m, (∫ z in Set.Iic q.2,
            ∫ y : ℝ, Real.exp (z - q.2) * w (q.1 - y) * alpha p (z - τ y j))
        - ∑ j : Fin m, Real.exp (τ q.1 j - q.2) * heaviside (q.2 - τ q.1 j)
      = voltageMapping w p I τ q := by
    intro q
    simp [voltageMapping_def, synapticOp_def, resetOp_def, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun q ↦ (h3 q).trans (hsum q), h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun q ↦ (h3 q).trans (hsum q).symm, h4, h5⟩

/-- Predicate that `v : ℝ × ℝ → ℝ` is an `m`-spike CIFM solution (there exist continuous strictly
ordered firing functions `τ` witnessing `v`). -/
def IsMSpikeSolution (w p : ℝ → ℝ) (I : ℝ) (m : ℕ) (v : ℝ × ℝ → ℝ) : Prop :=
  ∃ τ : ℝ → Fin m → ℝ, IsMSpikeSolutionWithFiring w p I τ v

lemma isMSpikeSolution_iff (w p : ℝ → ℝ) (I : ℝ) (m : ℕ) (v : ℝ × ℝ → ℝ) :
    IsMSpikeSolution w p I m v ↔ ∃ τ : ℝ → Fin m → ℝ, IsMSpikeSolutionWithFiring w p I τ v := by
  unfold IsMSpikeSolution
  rfl

/-! ### Travelling waves `TW_m`, wave profile `ν_m`, and coarse problems -/

/-- Parallel linear firing functions `τ_j(x) = x / c + T_j` of a travelling wave with coarse
variables `(c, T)`. -/
noncomputable def twFiringFun {m : ℕ} (c : ℝ) (T : Fin m → ℝ) (x : ℝ) (j : Fin m) : ℝ :=
  x / c + T j

lemma twFiringFun_def {m : ℕ} (c : ℝ) (T : Fin m → ℝ) (x : ℝ) (j : Fin m) :
    twFiringFun c T x j = x / c + T j := by
  unfold twFiringFun
  rfl

lemma continuous_twFiringFun {m : ℕ} (c : ℝ) (T : Fin m → ℝ) :
    Continuous (twFiringFun c T) := by
  refine continuous_pi fun j ↦ ?_
  unfold twFiringFun
  exact (continuous_id.div_const c).add continuous_const

lemma strictMono_twFiringFun {m : ℕ} (c : ℝ) {T : Fin m → ℝ} (hT : StrictMono T) (x : ℝ) :
    StrictMono (twFiringFun c T x) := by
  intro i j hij
  rw [twFiringFun_def, twFiringFun_def]
  linarith [hT hij]

/-- Predicate that `v` is an `m`-spike travelling wave (`TW_m`) with speed `c > 0` and strictly
increasing threshold offsets `T_1 < ⋯ < T_m`. -/
def IsTravellingWave (w p : ℝ → ℝ) (I : ℝ) {m : ℕ} (c : ℝ) (T : Fin m → ℝ)
    (v : ℝ × ℝ → ℝ) : Prop :=
  0 < c ∧ StrictMono T ∧ IsMSpikeSolutionWithFiring w p I (twFiringFun c T) v

lemma isTravellingWave_iff (w p : ℝ → ℝ) (I : ℝ) {m : ℕ} (c : ℝ) (T : Fin m → ℝ)
    (v : ℝ × ℝ → ℝ) :
    IsTravellingWave w p I c T v ↔
      0 < c ∧ StrictMono T ∧ IsMSpikeSolutionWithFiring w p I (twFiringFun c T) v := by
  unfold IsTravellingWave
  rfl

/-- Travelling wave profile `ν_m(ξ; c, T)` from eq. (3.10):
`I - ∑_j exp(-(ξ - c T_j)/c) H((ξ - c T_j)/c)` plus the synaptic double integral
`(1/c) ∑_j ∫_{-∞}^ξ exp((z - ξ)/c) ∫_0^∞ w(y - z + c T_j) p(y/c) dy dz`. -/
noncomputable def nuProfile {m : ℕ} (w p : ℝ → ℝ) (I c : ℝ) (T : Fin m → ℝ) (ξ : ℝ) : ℝ :=
  I - ∑ j : Fin m, Real.exp (-((ξ - c * T j) / c)) * heaviside ((ξ - c * T j) / c)
    + (1 / c) * ∑ j : Fin m,
        ∫ z in Set.Iic ξ, Real.exp ((z - ξ) / c) *
          ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T j) * p (y / c)

lemma nuProfile_def {m : ℕ} (w p : ℝ → ℝ) (I c : ℝ) (T : Fin m → ℝ) (ξ : ℝ) :
    nuProfile w p I c T ξ =
      I - ∑ j : Fin m, Real.exp (-((ξ - c * T j) / c)) * heaviside ((ξ - c * T j) / c)
        + (1 / c) * ∑ j : Fin m,
            ∫ z in Set.Iic ξ, Real.exp ((z - ξ) / c) *
              ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T j) * p (y / c) := by
  unfold nuProfile
  rfl

/-- Unfiltered synaptic input profile `∑_j ∫_0^∞ w(y - ξ + c T_j) p(y / c) dy` of a `TW_m`. -/
noncomputable def unfilteredSynapticProfile {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ)
    (ξ : ℝ) : ℝ :=
  ∑ j : Fin m, ∫ y in Set.Ioi (0 : ℝ), w (y - ξ + c * T j) * p (y / c)

lemma unfilteredSynapticProfile_def {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (ξ : ℝ) :
    unfilteredSynapticProfile w p c T ξ =
      ∑ j : Fin m, ∫ y in Set.Ioi (0 : ℝ), w (y - ξ + c * T j) * p (y / c) := by
  unfold unfilteredSynapticProfile
  rfl

/-- The formula `σ_m(ξ; c, T) = (1 / c) ∑_j ∫_0^∞ w(y - ξ + c T_j) p(y / c) dy` printed in
eq. (3.11), retained to formalize the counterexample documented in `README.md`. -/
noncomputable def printedSigmaProfile {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ)
    (ξ : ℝ) : ℝ :=
  (1 / c) * unfilteredSynapticProfile w p c T ξ

lemma printedSigmaProfile_def {m : ℕ} (w p : ℝ → ℝ) (c : ℝ) (T : Fin m → ℝ) (ξ : ℝ) :
    printedSigmaProfile w p c T ξ = (1 / c) * unfilteredSynapticProfile w p c T ξ := by
  unfold printedSigmaProfile
  rfl

/-- Coarse problem for computing a `TW_m` (Problem 3.7): find `c > 0` and strictly increasing `T`
with phase condition `T_0 = 0`, left-limit threshold crossings `ν_m((c T_i)^-; c, T) = 1`, and
`ν_m(ξ; c, T) < 1` off `{c T_j}`. -/
def IsCoarseTWSolution (w p : ℝ → ℝ) (I : ℝ) {m : ℕ} (hm : 0 < m)
    (c : ℝ) (T : Fin m → ℝ) : Prop :=
  0 < c ∧
  StrictMono T ∧
  T ⟨0, hm⟩ = 0 ∧
  (∀ i : Fin m,
    Tendsto (fun μ : ℝ ↦ nuProfile w p I c T (c * T i - μ)) (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
  (∀ ξ : ℝ, (∀ j : Fin m, ξ ≠ c * T j) → nuProfile w p I c T ξ < 1)

lemma isCoarseTWSolution_iff (w p : ℝ → ℝ) (I : ℝ) {m : ℕ} (hm : 0 < m)
    (c : ℝ) (T : Fin m → ℝ) :
    IsCoarseTWSolution w p I hm c T ↔
      0 < c ∧ StrictMono T ∧ T ⟨0, hm⟩ = 0 ∧
      (∀ i : Fin m,
        Tendsto (fun μ : ℝ ↦ nuProfile w p I c T (c * T i - μ)) (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
      (∀ ξ : ℝ, (∀ j : Fin m, ξ ≠ c * T j) → nuProfile w p I c T ξ < 1) := by
  unfold IsCoarseTWSolution
  rfl

/-- Grazing point problem (Problem E.1): a parameter tuple `(c, T, T_G, β_G)` with `T_0 = 0`,
`T_0 < ⋯ < T_{m-1} < T_G`, `m` left-limit threshold crossings at `c T_i`, and a tangential
threshold contact `ν(c T_G) = 1`, `ν'(c T_G) = 0`. -/
def IsGrazingPoint (w : ℝ → ℝ) (pFamily : ℝ → ℝ → ℝ) (I : ℝ) {m : ℕ} (hm : 0 < m)
    (c : ℝ) (T : Fin m → ℝ) (TG βG : ℝ) : Prop :=
  0 < c ∧
  StrictMono T ∧
  T ⟨0, hm⟩ = 0 ∧
  (∀ i : Fin m, T i < TG) ∧
  (∀ i : Fin m,
    Tendsto (fun μ : ℝ ↦ nuProfile w (pFamily βG) I c T (c * T i - μ)) (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
  nuProfile w (pFamily βG) I c T (c * TG) = 1 ∧
  HasDerivAt (nuProfile w (pFamily βG) I c T) 0 (c * TG)

lemma isGrazingPoint_iff (w : ℝ → ℝ) (pFamily : ℝ → ℝ → ℝ) (I : ℝ) {m : ℕ} (hm : 0 < m)
    (c : ℝ) (T : Fin m → ℝ) (TG βG : ℝ) :
    IsGrazingPoint w pFamily I hm c T TG βG ↔
      0 < c ∧ StrictMono T ∧ T ⟨0, hm⟩ = 0 ∧ (∀ i : Fin m, T i < TG) ∧
      (∀ i : Fin m,
        Tendsto (fun μ : ℝ ↦ nuProfile w (pFamily βG) I c T (c * T i - μ))
          (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
      nuProfile w (pFamily βG) I c T (c * TG) = 1 ∧
      HasDerivAt (nuProfile w (pFamily βG) I c T) 0 (c * TG) := by
  unfold IsGrazingPoint
  rfl

/-! ### Concrete exponential coupling functions (eq. (2.3)) -/

/-- Concrete connectivity kernel `w(x) = a₁ exp(-b₁ |x|) - a₂ exp(-b₂ |x|)` from eq. (2.3). -/
noncomputable def expKernel (a₁ b₁ a₂ b₂ : ℝ) (x : ℝ) : ℝ :=
  a₁ * Real.exp (-b₁ * |x|) - a₂ * Real.exp (-b₂ * |x|)

lemma expKernel_def (a₁ b₁ a₂ b₂ x : ℝ) :
    expKernel a₁ b₁ a₂ b₂ x = a₁ * Real.exp (-b₁ * |x|) - a₂ * Real.exp (-b₂ * |x|) := by
  unfold expKernel
  rfl

/-- Concrete post-synaptic potential `p(t) = β exp(-β t)` from eq. (2.3). -/
noncomputable def expPostSynaptic (β : ℝ) (t : ℝ) : ℝ :=
  β * Real.exp (-β * t)

lemma expPostSynaptic_def (β t : ℝ) :
    expPostSynaptic β t = β * Real.exp (-β * t) := by
  unfold expPostSynaptic
  rfl

private lemma integrable_exp_mul_exp_neg_abs {η b : ℝ} (hη : 0 < η) (hηb : η < b) :
    Integrable (fun x : ℝ ↦ Real.exp (η * x) * Real.exp (-b * |x|)) volume := by
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (η * x) * Real.exp (-b * |x|))
      (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(b - η) * x)) (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hx
    rw [abs_of_pos hx, ← Real.exp_add]
    ring_nf
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (η * x) * Real.exp (-b * |x|))
      (Set.Iic (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp ((η + b) * x)) (Set.Iic (0 : ℝ)) volume :=
      integrableOn_exp_mul_Iic (by linarith) 0
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    rw [Set.mem_Iic] at hx
    rw [abs_of_nonpos hx, ← Real.exp_add]
    ring_nf
  have hunion : IntegrableOn (fun x : ℝ ↦ Real.exp (η * x) * Real.exp (-b * |x|))
      (Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) volume := hneg.union hpos
  simpa [Set.Iic_union_Ioi, integrableOn_univ] using hunion

/-- The concrete exponential coupling functions `w(x) = a₁ e^{-b₁ |x|} - a₂ e^{-b₂ |x|}` and
`p(t) = β e^{-β t}` (eq. (2.3)) satisfy `CouplingHyp` for every `0 < η < min b₁ b₂`
(allowing `a₂ = 0` for the purely excitatory case as well as `a₂ > 0`). -/
theorem couplingHyp_expKernel_expPostSynaptic
    {a₁ b₁ a₂ b₂ β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hη₁ : η < b₁) (hη₂ : η < b₂) :
    CouplingHyp (expKernel a₁ b₁ a₂ b₂) (expPostSynaptic β) η := by
  refine
    { eta_pos := hη
      w_even := fun x ↦ by simp [expKernel_def]
      w_cont := by
        unfold expKernel
        fun_prop
      w_weightedL1 := ?_
      p_nonneg := fun t _ ↦ mul_nonneg hβ.le (Real.exp_pos _).le
      p_bdd := ⟨β, fun t ht ↦ by
        rw [expPostSynaptic_def, abs_of_nonneg (mul_nonneg hβ.le (Real.exp_pos _).le)]
        have hle : Real.exp (-β * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith⟩
      p_diff := by
        refine (Differentiable.differentiableOn ?_)
        unfold expPostSynaptic
        fun_prop
      p_lip := ?_ }
  · have h1 := (integrable_exp_mul_exp_neg_abs hη hη₁).const_mul |a₁|
    have h2 := (integrable_exp_mul_exp_neg_abs hη hη₂).const_mul |a₂|
    refine (h1.add h2).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · unfold expKernel
      fun_prop
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)), expKernel_def]
      dsimp only [Pi.add_apply]
      have htri : |a₁ * Real.exp (-b₁ * |x|) - a₂ * Real.exp (-b₂ * |x|)| ≤
          |a₁| * Real.exp (-b₁ * |x|) + |a₂| * Real.exp (-b₂ * |x|) := by
        calc
          |a₁ * Real.exp (-b₁ * |x|) - a₂ * Real.exp (-b₂ * |x|)|
              ≤ |a₁ * Real.exp (-b₁ * |x|)| + |a₂ * Real.exp (-b₂ * |x|)| := abs_sub _ _
          _ = |a₁| * Real.exp (-b₁ * |x|) + |a₂| * Real.exp (-b₂ * |x|) := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      have hexp := (Real.exp_pos (η * x)).le
      nlinarith
  · refine ⟨⟨β ^ 2, sq_nonneg β⟩, ?_⟩
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_ (convex_Ici 0)
    · exact fun t _ ↦ (by unfold expPostSynaptic; fun_prop : Differentiable ℝ _).differentiableAt
    · intro t ht
      rw [Set.mem_Ici] at ht
      have hd : deriv (expPostSynaptic β) t = -(β ^ 2) * Real.exp (-β * t) := by
        have hhd : HasDerivAt (fun s : ℝ ↦ β * Real.exp (-β * s))
            (β * (Real.exp (-β * t) * (-β))) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) t := by
            simpa using (hasDerivAt_id t).const_mul (-β)
          exact (h1.exp).const_mul β
        rw [show expPostSynaptic β = fun s : ℝ ↦ β * Real.exp (-β * s) from rfl, hhd.deriv]
        ring
      rw [hd]
      have hle_real : ‖-(β ^ 2) * Real.exp (-β * t)‖ ≤ β ^ 2 := by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg β),
          abs_of_pos (Real.exp_pos _)]
        have hle : Real.exp (-β * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [sq_nonneg β]
      exact_mod_cast hle_real

end Papers.arxiv_2009_07960
