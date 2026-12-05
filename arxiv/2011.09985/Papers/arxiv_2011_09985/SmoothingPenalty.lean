module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smooth Indicator Approximation, Exterior Quadratic Penalty, and Continuation Schedule

This module formalizes the analytical components of the gradient-based continuation optimization
method in Section 4 of Chen and Ghattas (`arXiv:2011.09985v1`):

1. **Smooth logistic approximation of the indicator function**: the scaled logistic map
   `logisticSmooth β x = (1 + exp (-2 * β * x))⁻¹`, its derivative `logisticSmoothDeriv`, its
   `C^∞` regularity, pointwise convergence to the half-valued indicator `halfIndicator` as
   `β → ∞`, dominated convergence for expectations under any probability measure, unit total
   integral, and distributional convergence of `logisticSmoothDeriv β` to the Dirac delta `δ₀`.
2. **Quadratic exterior penalty method**: `quadPenalty γ x = (γ / 2) * (max 0 x) ^ 2`, its
   exact `C¹` derivative `quadPenaltyDeriv γ x = γ * max 0 x`, convexity, monotonicity of
   penalized minimizers as `γ → ∞`, and convergence of cluster points of penalized minimizers to
   solutions of the inequality-constrained problem.
3. **Continuation schedule**: the super-geometric schedule `p_{l+1} = σ ^ (l + 1) * p_l`, its
   closed form `σ ^ (l * (l + 1) / 2) * p_0`, divergence to `+∞` for `p_0 > 0` and `σ > 1`, and
   the outer-loop stopping equivalence.

## Main declarations

- `Papers.arxiv_2011_09985.logisticSmooth`, `Papers.arxiv_2011_09985.logisticSmoothDeriv`,
  `Papers.arxiv_2011_09985.halfIndicator`: smooth logistic approximation, its derivative, and
  the half-valued indicator limit.
- `Papers.arxiv_2011_09985.hasDerivAt_logisticSmooth`,
  `Papers.arxiv_2011_09985.contDiff_logisticSmooth`,
  `Papers.arxiv_2011_09985.tendsto_logisticSmooth_atTop`,
  `Papers.arxiv_2011_09985.tendsto_integral_logisticSmooth`,
  `Papers.arxiv_2011_09985.tendsto_integral_logisticSmooth_eq_measureReal`: regularity,
  pointwise limit, and expectation convergence of `logisticSmooth`.
- `Papers.arxiv_2011_09985.integral_logisticSmoothDeriv`,
  `Papers.arxiv_2011_09985.tendsto_integral_logisticSmoothDeriv_mul`: unit mass and
  distributional convergence of `logisticSmoothDeriv β` to the Dirac measure at `0`.
- `Papers.arxiv_2011_09985.quadPenalty`, `Papers.arxiv_2011_09985.quadPenaltyDeriv`,
  `Papers.arxiv_2011_09985.penalizedObj`: exterior quadratic penalty function, derivative, and
  penalized objective.
- `Papers.arxiv_2011_09985.hasDerivAt_quadPenalty`,
  `Papers.arxiv_2011_09985.contDiff_one_quadPenalty`,
  `Papers.arxiv_2011_09985.convexOn_quadPenalty`: `C¹` differentiability and convexity of
  `quadPenalty`.
- `Papers.arxiv_2011_09985.limit_feasible_of_penalty_minimizers`,
  `Papers.arxiv_2011_09985.limit_isMinOn_of_penalty_minimizers`: convergence of exterior
  quadratic penalty minimizers to constrained minimizers.
- `Papers.arxiv_2011_09985.quadPenalty_sub_ne_reverse`,
  `Papers.arxiv_2011_09985.quadPenalty_smoothChance_sub_eq_zero_and_pos`: sign-order sensitivity
  of `quadPenalty` on smoothed chance expectations.
- `Papers.arxiv_2011_09985.continuationParam`,
  `Papers.arxiv_2011_09985.continuationParam_eq_pow_triangular`,
  `Papers.arxiv_2011_09985.tendsto_continuationParam_atTop`,
  `Papers.arxiv_2011_09985.continuationBFGSIter`,
  `Papers.arxiv_2011_09985.continuationBFGSRun`,
  `Papers.arxiv_2011_09985.continuationBFGSRun_terminates_and_schedule`,
  `Papers.arxiv_2011_09985.continuationBFGSRun_mem_Icc`,
  `Papers.arxiv_2011_09985.not_outer_stop_iff`: continuation BFGS outer loop, parameter
  schedule, box-constraint preservation, and loop termination under standard Lean axioms.

## Source correspondence

- `eq:logistic`, `eq:logistic_grad` (Section 4.1): `logisticSmooth`, `logisticSmoothDeriv`,
  `halfIndicator`, `hasDerivAt_logisticSmooth`, `tendsto_logisticSmooth_atTop`,
  `tendsto_logisticSmoothDeriv_ne_zero`, `tendsto_logisticSmoothDeriv_zero`,
  `integral_logisticSmoothDeriv`, `tendsto_integral_logisticSmoothDeriv_mul`.
- `eq:penalty`, `eq:OptUnC`, Nocedal–Wright penalty convergence (Section 4.2): `quadPenalty`,
  `quadPenaltyDeriv`, `penalizedObj`, `hasDerivAt_quadPenalty`, `contDiff_one_quadPenalty`,
  `convexOn_quadPenalty`, `penalizedObj_min_le_feasible`,
  `limit_feasible_of_penalty_minimizers`, `limit_isMinOn_of_penalty_minimizers`.
- `alg:adaptiveBFGS` (Section 4.3, Lines 1–7): `continuationParam`,
  `continuationParam_eq_pow_triangular`, `tendsto_continuationParam_atTop`,
  `continuationBFGSIter`, `continuationBFGSRun`, `continuationBFGSRun_terminates_and_schedule`,
  `continuationBFGSRun_mem_Icc`, `not_outer_stop_iff`, `outer_while_or_counterexample`.
- `eq:CostApproxSAA` and `eq:CostApprox` (Section 4.4, lines 657 and 755):
  `quadPenalty_sub_ne_reverse`, `quadPenalty_smoothChance_sub_eq_zero_and_pos`.

## Formalization Notes

1. In `eq:CostApproxSAA` (line 657) and `eq:CostApprox` (line 755) of `arXiv:2011.09985v1`, the
   left-hand side writes `S_γ(α - E[ℓ_β(f)])`, whereas `eq:OptUnC` (line 599) and the right-hand
   sides write `S_γ(E[ℓ_β(f)] - α)`. Because `S_γ` vanishes on `(-∞, 0]` and is strictly positive
   on `(0, ∞)`, these two expressions disagree whenever `E[ℓ_β(f)] ≠ α`
   (`quadPenalty_sub_ne_reverse`, `quadPenalty_smoothChance_sub_eq_zero_and_pos`).
2. In Algorithm 2 (`alg:adaptiveBFGS`, Line 4, line 617) of `arXiv:2011.09985v1`, the loop guard
   reads `while l ≤ l_max or |fHat - α| ≥ ε_out`, whereas the text (line 607) states that the
   outer loop stops if `l > l_max` or `|fHat - α| < ε_out`. By De Morgan's law the negation of the
   stopping condition is a conjunction `l ≤ l_max ∧ ε_out ≤ |fHat - α|` (`not_outer_stop_iff`),
   while the disjunction in Line 4 remains true for `l > l_max` whenever `ε_out ≤ |fHat - α|`
   (`outer_while_or_counterexample`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2011_09985

/-! ### Section 4.1: Smooth logistic approximation of the indicator function -/

section LogisticSmoothing

/-- Smooth logistic approximation `ℓ_β(x) = (1 + exp (-2 β x))⁻¹` of the indicator function
`I_{[0, ∞)}(x)`. -/
noncomputable def logisticSmooth (β x : ℝ) : ℝ :=
  (1 + Real.exp (-(2 * β * x)))⁻¹

/-- Explicit formula for the spatial derivative
`ℓ_β'(x) = 2 β exp (-2 β x) / (1 + exp (-2 β x)) ^ 2`. -/
noncomputable def logisticSmoothDeriv (β x : ℝ) : ℝ :=
  2 * β * Real.exp (-(2 * β * x)) / (1 + Real.exp (-(2 * β * x))) ^ 2

/-- Half-valued indicator function equal to `1` on `(0, ∞)`, `1 / 2` at `0`, and `0` on `(-∞, 0)`,
matching the pointwise limit of `logisticSmooth β` as `β → ∞`. -/
noncomputable def halfIndicator (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x = 0 then (1 / 2 : ℝ) else 0

/-- Definitional unfolding of `logisticSmooth`. -/
lemma logisticSmooth_def (β x : ℝ) :
    logisticSmooth β x = (1 + Real.exp (-(2 * β * x)))⁻¹ := by
  rfl

/-- Definitional unfolding of `logisticSmoothDeriv`. -/
lemma logisticSmoothDeriv_def (β x : ℝ) :
    logisticSmoothDeriv β x =
      2 * β * Real.exp (-(2 * β * x)) / (1 + Real.exp (-(2 * β * x))) ^ 2 := by
  rfl

/-- Definitional unfolding of `halfIndicator`. -/
lemma halfIndicator_def (x : ℝ) :
    halfIndicator x = if 0 < x then 1 else if x = 0 then (1 / 2 : ℝ) else 0 := by
  rfl

/-- `logisticSmooth β x` equals `Real.sigmoid (2 * β * x)`. -/
lemma logisticSmooth_eq_sigmoid (β x : ℝ) :
    logisticSmooth β x = Real.sigmoid (2 * β * x) := by
  rfl

@[simp]
lemma halfIndicator_pos {x : ℝ} (hx : 0 < x) : halfIndicator x = 1 := by
  simp [halfIndicator, hx]

@[simp]
lemma halfIndicator_zero : halfIndicator 0 = 1 / 2 := by
  simp [halfIndicator]

@[simp]
lemma halfIndicator_neg {x : ℝ} (hx : x < 0) : halfIndicator x = 0 := by
  simp [halfIndicator, hx.not_gt, hx.ne]

/-- `logisticSmooth β x` is strictly positive for all `β, x : ℝ`. -/
lemma logisticSmooth_pos (β x : ℝ) : 0 < logisticSmooth β x :=
  Real.sigmoid_pos (2 * β * x)

/-- `logisticSmooth β x` is strictly less than `1` for all `β, x : ℝ`. -/
lemma logisticSmooth_lt_one (β x : ℝ) : logisticSmooth β x < 1 :=
  Real.sigmoid_lt_one (2 * β * x)

/-- At `x = 0`, `logisticSmooth β 0 = 1 / 2` for every `β : ℝ`. -/
@[simp]
lemma logisticSmooth_zero (β : ℝ) : logisticSmooth β 0 = 1 / 2 := by
  simp [logisticSmooth]
  norm_num

/-- Reflection symmetry `ℓ_β(-x) = 1 - ℓ_β(x)`. -/
lemma logisticSmooth_neg_eq (β x : ℝ) : logisticSmooth β (-x) = 1 - logisticSmooth β x := by
  simpa [logisticSmooth_eq_sigmoid, mul_neg] using Real.sigmoid_neg (2 * β * x)

/-- For `β > 0`, `x ↦ logisticSmooth β x` is strictly increasing on `ℝ`. -/
lemma strictMono_logisticSmooth {β : ℝ} (hβ : 0 < β) : StrictMono (logisticSmooth β) := by
  intro x y hxy
  exact Real.sigmoid_strictMono (by nlinarith)

/-- Exact derivative of `x ↦ logisticSmooth β x` at every `x : ℝ`. -/
theorem hasDerivAt_logisticSmooth (β x : ℝ) :
    HasDerivAt (logisticSmooth β) (logisticSmoothDeriv β x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * β * t) (2 * β) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * β)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sigmoid (2 * β * t))
      (Real.sigmoid (2 * β * x) * (1 - Real.sigmoid (2 * β * x)) * (2 * β)) x :=
    (Real.hasDerivAt_sigmoid (2 * β * x)).comp x h1
  have heq : logisticSmooth β = fun t : ℝ ↦ Real.sigmoid (2 * β * t) :=
    funext (logisticSmooth_eq_sigmoid β)
  rw [heq]
  convert h2 using 1
  rw [logisticSmoothDeriv_def, Real.sigmoid_def]
  have hpos : 0 < 1 + Real.exp (-(2 * β * x)) := by positivity
  field_simp [hpos.ne']
  ring

/-- `deriv (logisticSmooth β) x = logisticSmoothDeriv β x`. -/
@[simp]
lemma deriv_logisticSmooth (β x : ℝ) :
    deriv (logisticSmooth β) x = logisticSmoothDeriv β x :=
  (hasDerivAt_logisticSmooth β x).deriv

/-- `x ↦ logisticSmooth β x` is `C^∞` on `ℝ`. -/
theorem contDiff_logisticSmooth (β : ℝ) : ContDiff ℝ ⊤ (logisticSmooth β) := by
  have hlin : ContDiff ℝ ⊤ (fun x : ℝ ↦ 2 * β * x) := contDiff_const.mul contDiff_id
  have hcomp : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.sigmoid (2 * β * x)) :=
    (contDiff_sigmoid.of_le le_top).comp hlin
  have heq : logisticSmooth β = fun x : ℝ ↦ Real.sigmoid (2 * β * x) :=
    funext (logisticSmooth_eq_sigmoid β)
  rw [heq]
  exact hcomp

/-- For `β ≥ 0`, `logisticSmoothDeriv β x` is nonnegative everywhere. -/
lemma logisticSmoothDeriv_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    0 ≤ logisticSmoothDeriv β x := by
  unfold logisticSmoothDeriv
  positivity

/-- Uniform upper bound `logisticSmoothDeriv β x ≤ β / 2` for `β ≥ 0`. -/
lemma logisticSmoothDeriv_le_half_beta {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    logisticSmoothDeriv β x ≤ β / 2 := by
  unfold logisticSmoothDeriv
  set e := Real.exp (-(2 * β * x))
  have he : 0 < e := Real.exp_pos _
  have hden : 0 < (1 + e) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg (1 - e)]

/-- At `x = 0`, `logisticSmoothDeriv β 0 = β / 2`. -/
@[simp]
lemma logisticSmoothDeriv_zero (β : ℝ) : logisticSmoothDeriv β 0 = β / 2 := by
  unfold logisticSmoothDeriv
  norm_num
  ring

/-- Scaling identity `logisticSmoothDeriv β x = β * logisticSmoothDeriv 1 (β * x)`. -/
lemma logisticSmoothDeriv_eq_mul_one (β x : ℝ) :
    logisticSmoothDeriv β x = β * logisticSmoothDeriv 1 (β * x) := by
  simp only [logisticSmoothDeriv_def, mul_one]
  have harg : -(2 * (β * x)) = -(2 * β * x) := by ring
  rw [harg]
  ring

/-- Pointwise convergence `lim_{β → ∞} ℓ_β(x) = halfIndicator x` for every `x : ℝ`. -/
theorem tendsto_logisticSmooth_atTop (x : ℝ) :
    Tendsto (fun β ↦ logisticSmooth β x) atTop (𝓝 (halfIndicator x)) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [halfIndicator_neg hx]
    have hmul : Tendsto (fun β : ℝ ↦ 2 * β * x) atTop atBot := by
      have : Tendsto (fun β : ℝ ↦ β * (2 * x)) atTop atBot :=
        Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_id
      refine this.congr fun β ↦ by ring
    exact Real.tendsto_sigmoid_atBot.comp hmul
  · simp only [logisticSmooth_zero, halfIndicator_zero]
    exact tendsto_const_nhds
  · rw [halfIndicator_pos hx]
    have hmul : Tendsto (fun β : ℝ ↦ 2 * β * x) atTop atTop := by
      have : Tendsto (fun β : ℝ ↦ β * (2 * x)) atTop atTop :=
        Tendsto.atTop_mul_const (by linarith) tendsto_id
      refine this.congr fun β ↦ by ring
    exact Real.tendsto_sigmoid_atTop.comp hmul

/-- Dominated convergence for expectations of the smoothed indicator under any probability
measure. -/
theorem tendsto_integral_logisticSmooth {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] {g : M → ℝ} (hg : Measurable g) :
    Tendsto (fun β ↦ ∫ m, logisticSmooth β (g m) ∂μ) atTop
      (𝓝 (∫ m, halfIndicator (g m) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · exact Eventually.of_forall fun β ↦
      ((contDiff_logisticSmooth β).continuous.measurable.comp hg).aestronglyMeasurable
  · exact Eventually.of_forall fun β ↦ ae_of_all μ fun m ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (logisticSmooth_pos β (g m))]
      exact (logisticSmooth_lt_one β (g m)).le
  · exact ae_of_all μ fun m ↦ tendsto_logisticSmooth_atTop (g m)

/-- When the boundary `{m | g m = 0}` has measure zero, the expectation of `logisticSmooth β (g m)`
converges to the chance probability `μ.real {m | 0 ≤ g m}` as `β → ∞`. -/
theorem tendsto_integral_logisticSmooth_eq_measureReal {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] {g : M → ℝ} (hg : Measurable g)
    (hzero : μ {m | g m = 0} = 0) :
    Tendsto (fun β ↦ ∫ m, logisticSmooth β (g m) ∂μ) atTop
      (𝓝 (μ.real {m | 0 ≤ g m})) := by
  have heq : (∫ m, halfIndicator (g m) ∂μ) = μ.real {m | 0 ≤ g m} := by
    have hae : (fun m ↦ halfIndicator (g m)) =ᵐ[μ]
        Set.indicator {m | 0 ≤ g m} (fun _ ↦ (1 : ℝ)) := by
      have hne : ∀ᵐ m ∂μ, g m ≠ 0 := by
        simpa [ae_iff, Set.compl_ofPred] using hzero
      filter_upwards [hne] with m hm
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hnot : m ∉ ({m | 0 ≤ g m} : Set M) := not_le.mpr hlt
        simp [halfIndicator_neg hlt, Set.indicator_of_notMem hnot]
      · have hmem : m ∈ ({m | 0 ≤ g m} : Set M) := hgt.le
        simp [halfIndicator_pos hgt, Set.indicator_of_mem hmem]
    rw [integral_congr_ae hae]
    have hmeas : MeasurableSet {m | 0 ≤ g m} := measurableSet_le measurable_const hg
    rw [integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one]
  simpa only [heq] using tendsto_integral_logisticSmooth μ hg

/-- Even symmetry `logisticSmoothDeriv β (-x) = logisticSmoothDeriv β x`. -/
private lemma logisticSmoothDeriv_neg (β x : ℝ) :
    logisticSmoothDeriv β (-x) = logisticSmoothDeriv β x := by
  unfold logisticSmoothDeriv
  set e := Real.exp (-(2 * β * x))
  have hneg : Real.exp (-(2 * β * -x)) = e⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hneg]
  have he : 0 < e := Real.exp_pos _
  have h1e : 0 < 1 + e := by positivity
  have h1ei : 0 < 1 + e⁻¹ := by positivity
  field_simp [he.ne', h1e.ne', h1ei.ne']
  ring

/-- For `x ≠ 0`, `logisticSmoothDeriv β x → 0` as `β → ∞`. -/
theorem tendsto_logisticSmoothDeriv_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun β ↦ logisticSmoothDeriv β x) atTop (𝓝 0) := by
  suffices hpos : ∀ {y : ℝ}, 0 < y → Tendsto (fun β ↦ logisticSmoothDeriv β y) atTop (𝓝 0) by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · simpa [logisticSmoothDeriv_neg] using hpos (neg_pos.mpr hlt)
    · exact hpos hgt
  intro y hy
  have htop : Tendsto (fun β : ℝ ↦ 2 * β * y) atTop atTop := by
    have : Tendsto (fun β : ℝ ↦ β * (2 * y)) atTop atTop :=
      Tendsto.atTop_mul_const (by linarith) tendsto_id
    refine this.congr fun β ↦ by ring
  have hdecay : Tendsto (fun β : ℝ ↦ (2 * β * y) * Real.exp (-(2 * β * y))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp htop
    simpa [Function.comp_def, pow_one] using h
  have hnum : Tendsto (fun β : ℝ ↦ 2 * β * Real.exp (-(2 * β * y))) atTop (𝓝 0) := by
    have hscaled := hdecay.div_const y
    simp only [zero_div] at hscaled
    refine hscaled.congr fun β ↦ ?_
    field_simp [hy.ne']
  have hden : Tendsto (fun β : ℝ ↦ (1 + Real.exp (-(2 * β * y))) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) := by
    have hexp : Tendsto (fun β : ℝ ↦ Real.exp (-(2 * β * y))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)
    exact (tendsto_const_nhds.add hexp).pow 2
  have hdiv : Tendsto (fun β : ℝ ↦
      2 * β * Real.exp (-(2 * β * y)) * ((1 + Real.exp (-(2 * β * y))) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using hnum.mul (hden.inv₀ (by norm_num : ((1 : ℝ) + 0) ^ 2 ≠ 0))
  refine hdiv.congr fun β ↦ ?_
  rw [logisticSmoothDeriv_def, div_eq_mul_inv]

/-- At `x = 0`, `logisticSmoothDeriv β 0 = β / 2 → +∞` as `β → ∞`. -/
theorem tendsto_logisticSmoothDeriv_zero :
    Tendsto (fun β ↦ logisticSmoothDeriv β 0) atTop atTop := by
  simp only [logisticSmoothDeriv_zero]
  exact Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id

/-- For `β > 0`, `logisticSmoothDeriv β` is Lebesgue integrable on `ℝ`. -/
lemma integrable_logisticSmoothDeriv {β : ℝ} (hβ : 0 < β) :
    Integrable (logisticSmoothDeriv β) := by
  have htop : Tendsto (logisticSmooth β) atTop (𝓝 1) := by
    have hmul : Tendsto (fun x : ℝ ↦ 2 * β * x) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) tendsto_id
    exact Real.tendsto_sigmoid_atTop.comp hmul
  have hIoi : IntegrableOn (logisticSmoothDeriv β) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ ↦ hasDerivAt_logisticSmooth β x)
      (fun x _ ↦ logisticSmoothDeriv_nonneg hβ.le x) htop
  have hIic : IntegrableOn (logisticSmoothDeriv β) (Iic 0) := by
    have hneg_int : IntegrableOn (fun x ↦ logisticSmoothDeriv β (-x)) (Iio 0) := by
      have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (f := logisticSmoothDeriv β) (s := Ioi 0)
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi 0 = Iio 0 := by
        ext x
        simp
      rw [hpre] at this
      exact this.mpr hIoi
    have hIio : IntegrableOn (logisticSmoothDeriv β) (Iio 0) :=
      hneg_int.congr_fun (fun x _ ↦ logisticSmoothDeriv_neg β x) measurableSet_Iio
    have hae : (Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] Iic 0 := Iio_ae_eq_Iic
    exact hIio.congr_set_ae hae.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- For every `β > 0`, the smooth logistic derivative has unit total integral on `ℝ`. -/
theorem integral_logisticSmoothDeriv {β : ℝ} (hβ : 0 < β) :
    ∫ x, logisticSmoothDeriv β x = 1 := by
  have htop : Tendsto (logisticSmooth β) atTop (𝓝 1) := by
    have hmul : Tendsto (fun x : ℝ ↦ 2 * β * x) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) tendsto_id
    exact Real.tendsto_sigmoid_atTop.comp hmul
  have hbot : Tendsto (logisticSmooth β) atBot (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ 2 * β * x) atBot atBot :=
      Tendsto.const_mul_atBot (by linarith) tendsto_id
    exact Real.tendsto_sigmoid_atBot.comp hmul
  simpa using integral_of_hasDerivAt_of_tendsto (hasDerivAt_logisticSmooth β)
    (integrable_logisticSmoothDeriv hβ) hbot htop

/-- Distributional convergence of `logisticSmoothDeriv β` to the Dirac delta `δ₀`: for every
bounded continuous test function `φ : ℝ → ℝ`, `∫ x, ℓ_β'(x) * φ x → φ 0` as `β → ∞`. -/
theorem tendsto_integral_logisticSmoothDeriv_mul {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hbdd : ∃ C, ∀ x, |φ x| ≤ C) :
    Tendsto (fun β ↦ ∫ x, logisticSmoothDeriv β x * φ x) atTop (𝓝 (φ 0)) := by
  obtain ⟨C, hC⟩ := hbdd
  have hch : ∀ᶠ β : ℝ in atTop,
      (∫ x, logisticSmoothDeriv β x * φ x) =
        ∫ y, logisticSmoothDeriv 1 y * φ (y / β) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hsub := Measure.integral_comp_mul_left
      (fun y : ℝ ↦ logisticSmoothDeriv 1 y * φ (y / β)) β
    simp only [smul_eq_mul, abs_inv, abs_of_pos hβ] at hsub
    have hmul : (∫ x : ℝ, logisticSmoothDeriv β x * φ x) =
        β * ∫ x : ℝ, logisticSmoothDeriv 1 (β * x) * φ (β * x / β) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [logisticSmoothDeriv_eq_mul_one, mul_div_cancel_left₀ x hβ.ne', mul_assoc]
    rw [hmul, hsub, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  rw [tendsto_congr' hch]
  have htarget : φ 0 = ∫ y, logisticSmoothDeriv 1 y * φ 0 := by
    rw [integral_mul_const, integral_logisticSmoothDeriv one_pos, one_mul]
  rw [htarget]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ logisticSmoothDeriv 1 y * C) ?_ ?_
    ((integrable_logisticSmoothDeriv one_pos).mul_const C) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β _hβ
    have hcont1 : Continuous (logisticSmoothDeriv 1) := by
      have heq : logisticSmoothDeriv 1 = deriv (logisticSmooth 1) :=
        funext fun x ↦ (deriv_logisticSmooth 1 x).symm
      rw [heq]
      exact (contDiff_logisticSmooth 1).continuous_deriv (by simp)
    exact (hcont1.mul (hcont.comp (continuous_id.div_const β))).aestronglyMeasurable
  · exact Eventually.of_forall fun β ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (logisticSmoothDeriv_nonneg zero_le_one y)]
      exact mul_le_mul_of_nonneg_left (hC (y / β)) (logisticSmoothDeriv_nonneg zero_le_one y)
  · exact ae_of_all _ fun y ↦ by
      have hdiv : Tendsto (fun β : ℝ ↦ y / β) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      exact tendsto_const_nhds.mul ((hcont.tendsto 0).comp hdiv)

end LogisticSmoothing

/-! ### Section 4.2: Quadratic exterior penalty method -/

section ExteriorPenalty

/-- Quadratic exterior penalty function `S_γ(x) = (γ / 2) * (max 0 x) ^ 2`. -/
noncomputable def quadPenalty (γ x : ℝ) : ℝ :=
  (γ / 2) * (max 0 x) ^ 2

/-- Derivative `S_γ'(x) = γ * max 0 x` of the quadratic exterior penalty function. -/
noncomputable def quadPenaltyDeriv (γ x : ℝ) : ℝ :=
  γ * max 0 x

/-- Penalized objective `J(z) + S_γ(c(z))` for inequality constraint `c(z) ≤ 0`. -/
noncomputable def penalizedObj {Z : Type*} (J c : Z → ℝ) (γ : ℝ) (z : Z) : ℝ :=
  J z + quadPenalty γ (c z)

/-- Definitional unfolding of `quadPenalty`. -/
lemma quadPenalty_def (γ x : ℝ) : quadPenalty γ x = (γ / 2) * (max 0 x) ^ 2 := by
  rfl

/-- Definitional unfolding of `quadPenaltyDeriv`. -/
lemma quadPenaltyDeriv_def (γ x : ℝ) : quadPenaltyDeriv γ x = γ * max 0 x := by
  rfl

/-- Definitional unfolding of `penalizedObj`. -/
lemma penalizedObj_def {Z : Type*} (J c : Z → ℝ) (γ : ℝ) (z : Z) :
    penalizedObj J c γ z = J z + quadPenalty γ (c z) := by
  rfl

/-- For `γ ≥ 0`, `quadPenalty γ x ≥ 0`. -/
lemma quadPenalty_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : 0 ≤ quadPenalty γ x := by
  unfold quadPenalty
  positivity

/-- For `x ≤ 0`, `quadPenalty γ x = 0`. -/
@[simp]
lemma quadPenalty_of_nonpos (γ : ℝ) {x : ℝ} (hx : x ≤ 0) : quadPenalty γ x = 0 := by
  simp [quadPenalty, max_eq_left hx]

/-- For `γ > 0`, `quadPenalty γ x = 0` if and only if `x ≤ 0`. -/
lemma quadPenalty_eq_zero_iff {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    quadPenalty γ x = 0 ↔ x ≤ 0 := by
  unfold quadPenalty
  have hγ2 : (γ / 2 : ℝ) ≠ 0 := by linarith
  simp [hγ2]

/-- For `γ ≥ 0`, `x ↦ quadPenalty γ x` is monotone nondecreasing. -/
lemma quadPenalty_mono {γ : ℝ} (hγ : 0 ≤ γ) : Monotone (quadPenalty γ) := by
  intro x y hxy
  unfold quadPenalty
  have hm : max (0 : ℝ) x ≤ max 0 y := max_le_max le_rfl hxy
  have h0 : 0 ≤ max (0 : ℝ) x := le_max_left 0 x
  have hsq : (max (0 : ℝ) x) ^ 2 ≤ (max 0 y) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left hsq (by linarith)

/-- Exact derivative of `x ↦ quadPenalty γ x` at every `x : ℝ`, including `x = 0`. -/
theorem hasDerivAt_quadPenalty (γ x : ℝ) :
    HasDerivAt (quadPenalty γ) (quadPenaltyDeriv γ x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : quadPenalty γ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      exact quadPenalty_of_nonpos γ hy.le
    have h0 : quadPenaltyDeriv γ x = 0 := by
      simp [quadPenaltyDeriv, max_eq_left hx.le]
    rw [h0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, quadPenalty_of_nonpos γ le_rfl, sub_zero, quadPenaltyDeriv,
      max_self, mul_zero, smul_eq_mul]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    by_cases hγ : γ = 0
    · filter_upwards with h
      simp only [quadPenalty, hγ, zero_div, zero_mul, norm_zero, Real.norm_eq_abs]
      exact mul_nonneg hc.le (abs_nonneg h)
    · have hγpos : 0 < |γ| := abs_pos.mpr hγ
      have hδ : 0 < 2 * c / |γ| := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      simp only [Real.norm_eq_abs]
      have hmax_le : max (0 : ℝ) h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
      have hmax0 : 0 ≤ max (0 : ℝ) h := le_max_left 0 h
      have hsq : (max (0 : ℝ) h) ^ 2 ≤ |h| ^ 2 := by nlinarith
      calc |quadPenalty γ h|
          = |γ| / 2 * (max 0 h) ^ 2 := by
            rw [quadPenalty, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (sq_nonneg (max 0 h))]
        _ ≤ |γ| / 2 * |h| ^ 2 := by nlinarith
        _ = (|γ| * |h| / 2) * |h| := by ring
        _ ≤ c * |h| := by
            have h1 : |γ| * |h| / 2 ≤ c := by
              rw [lt_div_iff₀ hγpos] at hh
              linarith
            exact mul_le_mul_of_nonneg_right h1 (abs_nonneg h)
  · have hev : quadPenalty γ =ᶠ[𝓝 x] fun y ↦ (γ / 2) * y ^ 2 := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp [quadPenalty, max_eq_right hy.le]
    have hd : HasDerivAt (fun y : ℝ ↦ (γ / 2) * y ^ 2) (γ * x) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hsq.const_mul (γ / 2) using 1
      ring
    have hderiv_eq : quadPenaltyDeriv γ x = γ * x := by
      simp [quadPenaltyDeriv, max_eq_right hx.le]
    rw [hderiv_eq]
    exact hd.congr_of_eventuallyEq hev

/-- `deriv (quadPenalty γ) x = quadPenaltyDeriv γ x`. -/
@[simp]
lemma deriv_quadPenalty (γ x : ℝ) : deriv (quadPenalty γ) x = quadPenaltyDeriv γ x :=
  (hasDerivAt_quadPenalty γ x).deriv

/-- `x ↦ quadPenalty γ x` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_one_quadPenalty (γ : ℝ) : ContDiff ℝ 1 (quadPenalty γ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_quadPenalty γ x).differentiableAt, ?_⟩
  have hderiv : deriv (quadPenalty γ) = fun x ↦ γ * max 0 x :=
    funext fun x ↦ deriv_quadPenalty γ x
  rw [hderiv]
  exact continuous_const.mul (continuous_const.max continuous_id)

/-- For `γ ≥ 0`, `x ↦ quadPenalty γ x` is convex on `ℝ`. -/
theorem convexOn_quadPenalty {γ : ℝ} (hγ : 0 ≤ γ) : ConvexOn ℝ Set.univ (quadPenalty γ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, quadPenalty]
  have hm : max (0 : ℝ) (a * x + b * y) ≤ a * max 0 x + b * max 0 y := by
    apply max_le
    · exact add_nonneg (mul_nonneg ha (le_max_left 0 x)) (mul_nonneg hb (le_max_left 0 y))
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 x) ha)
        (mul_le_mul_of_nonneg_left (le_max_right 0 y) hb)
  have h0 : 0 ≤ max (0 : ℝ) (a * x + b * y) := le_max_left 0 _
  have hsq1 : (max (0 : ℝ) (a * x + b * y)) ^ 2 ≤ (a * max 0 x + b * max 0 y) ^ 2 := by
    nlinarith
  have hsq2 : (a * max 0 x + b * max 0 y) ^ 2 ≤ a * (max 0 x) ^ 2 + b * (max 0 y) ^ 2 := by
    have hsub :
        a * (max 0 x) ^ 2 + b * (max 0 y) ^ 2 - (a * max 0 x + b * max 0 y) ^ 2 =
          a * b * (max 0 x - max 0 y) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]
      ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max 0 x - max 0 y))]
  nlinarith

/-- Asymmetry of `quadPenalty` under sign reversal: for `γ > 0` and `p ≠ α`,
`S_γ(α - p) ≠ S_γ(p - α)`. -/
theorem quadPenalty_sub_ne_reverse {γ α p : ℝ} (hγ : 0 < γ) (hne : p ≠ α) :
    quadPenalty γ (α - p) ≠ quadPenalty γ (p - α) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : 0 < quadPenalty γ (α - p) := by
      unfold quadPenalty
      rw [max_eq_right (sub_nonneg.mpr hlt.le)]
      have hpos : 0 < α - p := sub_pos.mpr hlt
      positivity
    have h2 : quadPenalty γ (p - α) = 0 := quadPenalty_of_nonpos γ (sub_nonpos.mpr hlt.le)
    linarith
  · have h1 : quadPenalty γ (α - p) = 0 := quadPenalty_of_nonpos γ (sub_nonpos.mpr hgt.le)
    have h2 : 0 < quadPenalty γ (p - α) := by
      unfold quadPenalty
      rw [max_eq_right (sub_nonneg.mpr hgt.le)]
      have hpos : 0 < p - α := sub_pos.mpr hgt
      positivity
    linarith

private lemma quadPenalty_sub_eq_zero_and_pos {γ α p : ℝ} (hγ : 0 < γ) (hviol : α < p) :
    quadPenalty γ (α - p) = 0 ∧ 0 < quadPenalty γ (p - α) := by
  refine ⟨quadPenalty_of_nonpos γ (sub_nonpos.mpr hviol.le), ?_⟩
  unfold quadPenalty
  rw [max_eq_right (sub_nonneg.mpr hviol.le)]
  have hpos : 0 < p - α := sub_pos.mpr hviol
  positivity

/-- Whenever a smoothed chance expectation `∫ m, logisticSmooth β (g m) ∂μ` exceeds the critical
level `α` (`γ > 0`), the reversed-sign penalty `S_γ(α - E[ℓ_β(g)])` vanishes whereas the exterior
violation penalty `S_γ(E[ℓ_β(g)] - α)` is strictly positive; for instance, on any probability
space `μ` with `g > 0` (`β > 0`, `α < 1 / 2`), `E[ℓ_β(g)] > 1 / 2 > α`. -/
theorem quadPenalty_smoothChance_sub_eq_zero_and_pos {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (g : M → ℝ) {β γ α : ℝ} (hγ : 0 < γ)
    (hviol : α < ∫ m, logisticSmooth β (g m) ∂μ) :
    quadPenalty γ (α - ∫ m, logisticSmooth β (g m) ∂μ) = 0 ∧
      0 < quadPenalty γ ((∫ m, logisticSmooth β (g m) ∂μ) - α) :=
  quadPenalty_sub_eq_zero_and_pos hγ hviol

/-- Concrete probability-measure counterexample for the reversed-sign penalty: for
`μ = Measure.dirac 0` on `ℝ`, constant constraint `g = 1`, `β = 1`, `γ = 1`, and critical chance
`α = 1 / 20 ∈ (0, 1)`, `S_γ(α - E[ℓ_β(g)]) = 0` while `0 < S_γ(E[ℓ_β(g)] - α)`. -/
theorem quadPenalty_smoothChance_counterexample :
    let μ : Measure ℝ := Measure.dirac 0
    let g : ℝ → ℝ := fun _ ↦ 1
    let p := ∫ m, logisticSmooth 1 (g m) ∂μ
    quadPenalty 1 (1 / 20 - p) = 0 ∧ 0 < quadPenalty 1 (p - 1 / 20) := by
  intro μ g p
  have hp : (1 / 20 : ℝ) < p := by
    have hp_eq : p = logisticSmooth 1 1 := by simp [p, μ, g]
    have hgt : logisticSmooth 1 0 < logisticSmooth 1 1 :=
      strictMono_logisticSmooth zero_lt_one zero_lt_one
    rw [logisticSmooth_zero] at hgt
    linarith
  exact quadPenalty_smoothChance_sub_eq_zero_and_pos μ g zero_lt_one hp

/-- A global minimizer of `penalizedObj J c γ` on `K` achieves objective value at most `J x` for
every feasible point `x ∈ K` with `c x ≤ 0`. -/
theorem penalizedObj_min_le_feasible {Z : Type*} {J c : Z → ℝ} {K : Set Z} {γ : ℝ} {z x : Z}
    (hmin : IsMinOn (penalizedObj J c γ) K z) (hxK : x ∈ K) (hxc : c x ≤ 0) :
    penalizedObj J c γ z ≤ J x := by
  have hle : penalizedObj J c γ z ≤ penalizedObj J c γ x := hmin hxK
  simpa [penalizedObj, quadPenalty_of_nonpos γ hxc] using hle

/-- Monotonicity of penalized optimal values: if `γ₁ ≤ γ₂`, then the minimum of
`penalizedObj J c γ₁` on `K` is at most `penalizedObj J c γ₂ z₂` for any `z₂ ∈ K`. -/
theorem penalizedObj_min_mono {Z : Type*} {J c : Z → ℝ} {K : Set Z} {γ₁ γ₂ : ℝ} {z₁ z₂ : Z}
    (hγ : γ₁ ≤ γ₂) (hz₂K : z₂ ∈ K) (hmin₁ : IsMinOn (penalizedObj J c γ₁) K z₁) :
    penalizedObj J c γ₁ z₁ ≤ penalizedObj J c γ₂ z₂ := by
  calc penalizedObj J c γ₁ z₁
      ≤ penalizedObj J c γ₁ z₂ := hmin₁ hz₂K
    _ ≤ penalizedObj J c γ₂ z₂ := by
        simp only [penalizedObj, quadPenalty]
        have hsq : 0 ≤ (max 0 (c z₂)) ^ 2 := sq_nonneg _
        nlinarith

/-- Monotonicity of constraint violation: for `γ₁ < γ₂`, a minimizer `z₂` of
`penalizedObj J c γ₂` on `K` has no greater constraint violation `max 0 (c z₂)` than a minimizer
`z₁` of `penalizedObj J c γ₁` on `K`. -/
theorem penalty_violation_antitone {Z : Type*} {J c : Z → ℝ} {K : Set Z} {γ₁ γ₂ : ℝ} {z₁ z₂ : Z}
    (hγ : γ₁ < γ₂) (hz₁K : z₁ ∈ K) (hz₂K : z₂ ∈ K)
    (hmin₁ : IsMinOn (penalizedObj J c γ₁) K z₁)
    (hmin₂ : IsMinOn (penalizedObj J c γ₂) K z₂) :
    max 0 (c z₂) ≤ max 0 (c z₁) := by
  have h1 : penalizedObj J c γ₁ z₁ ≤ penalizedObj J c γ₁ z₂ := hmin₁ hz₂K
  have h2 : penalizedObj J c γ₂ z₂ ≤ penalizedObj J c γ₂ z₁ := hmin₂ hz₁K
  simp only [penalizedObj, quadPenalty] at h1 h2
  have hdiff : (γ₂ - γ₁) / 2 * ((max 0 (c z₂)) ^ 2 - (max 0 (c z₁)) ^ 2) ≤ 0 := by linarith
  have hγpos : 0 < (γ₂ - γ₁) / 2 := by linarith
  have hsq : (max 0 (c z₂)) ^ 2 ≤ (max 0 (c z₁)) ^ 2 := by nlinarith
  have h0₁ : 0 ≤ max 0 (c z₁) := le_max_left 0 _
  have h0₂ : 0 ≤ max 0 (c z₂) := le_max_left 0 _
  nlinarith

/-- Monotonicity of unpenalized objective values: for `0 ≤ γ₁ < γ₂`, `J z₁ ≤ J z₂`. -/
theorem objective_mono_of_penalty_minimizers {Z : Type*} {J c : Z → ℝ} {K : Set Z}
    {γ₁ γ₂ : ℝ} {z₁ z₂ : Z} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ < γ₂) (hz₁K : z₁ ∈ K) (hz₂K : z₂ ∈ K)
    (hmin₁ : IsMinOn (penalizedObj J c γ₁) K z₁)
    (hmin₂ : IsMinOn (penalizedObj J c γ₂) K z₂) :
    J z₁ ≤ J z₂ := by
  have hviol := penalty_violation_antitone hγ hz₁K hz₂K hmin₁ hmin₂
  have h1 : penalizedObj J c γ₁ z₁ ≤ penalizedObj J c γ₁ z₂ := hmin₁ hz₂K
  simp only [penalizedObj, quadPenalty] at h1
  have h0₁ : 0 ≤ max 0 (c z₁) := le_max_left 0 _
  have h0₂ : 0 ≤ max 0 (c z₂) := le_max_left 0 _
  have hsq : (max 0 (c z₂)) ^ 2 ≤ (max 0 (c z₁)) ^ 2 := by nlinarith
  nlinarith

/-- Feasibility of limits of exterior quadratic penalty minimizers as `γ k → ∞`. -/
theorem limit_feasible_of_penalty_minimizers {Z : Type*} [TopologicalSpace Z]
    {J c : Z → ℝ} {K : Set Z} (hK : IsClosed K) (hJ : Continuous J) (hc : Continuous c)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_top : Tendsto γ atTop atTop)
    {z : ℕ → Z} {zStar : Z} (hzK : ∀ k, z k ∈ K)
    (hmin : ∀ k, IsMinOn (penalizedObj J c (γ k)) K (z k))
    (hfeas : ∃ x ∈ K, c x ≤ 0) (htend : Tendsto z atTop (𝓝 zStar)) :
    zStar ∈ K ∧ c zStar ≤ 0 := by
  have hzStarK : zStar ∈ K := hK.mem_of_tendsto htend (Eventually.of_forall hzK)
  refine ⟨hzStarK, ?_⟩
  obtain ⟨x₀, hx₀K, hx₀c⟩ := hfeas
  have hJ_tend : Tendsto (fun k ↦ J (z k)) atTop (𝓝 (J zStar)) := (hJ.tendsto zStar).comp htend
  have hc_tend : Tendsto (fun k ↦ c (z k)) atTop (𝓝 (c zStar)) := (hc.tendsto zStar).comp htend
  have hsq_tend : Tendsto (fun k ↦ (max 0 (c (z k))) ^ 2) atTop (𝓝 ((max 0 (c zStar)) ^ 2)) :=
    ((tendsto_const_nhds.max hc_tend).pow 2)
  have hsq_le : ∀ k, (max 0 (c (z k))) ^ 2 ≤ 2 * (J x₀ - J (z k)) / γ k := by
    intro k
    have hbound := penalizedObj_min_le_feasible (hmin k) hx₀K hx₀c
    simp only [penalizedObj, quadPenalty] at hbound
    rw [le_div_iff₀ (hγ_pos k)]
    linarith
  have hrhs : Tendsto (fun k ↦ 2 * (J x₀ - J (z k)) / γ k) atTop (𝓝 0) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hJ_tend)).div_atTop hγ_top
  have hsq_zero : (max 0 (c zStar)) ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto hsq_tend hrhs (Eventually.of_forall hsq_le)
  have hmax_zero : max 0 (c zStar) = 0 := by
    nlinarith [sq_nonneg (max 0 (c zStar)), le_max_left 0 (c zStar)]
  exact max_eq_left_iff.mp hmax_zero

/-- Convergence theorem for the exterior quadratic penalty method (Nocedal and Wright): any limit
`zStar` of minimizers of `J(z) + S_{γ_k}(c(z))` on a closed set `K` as `γ_k → ∞` minimizes `J` on
the feasible set `{x ∈ K | c x ≤ 0}`, and the penalized optimal values converge to `J zStar`. -/
theorem limit_isMinOn_of_penalty_minimizers {Z : Type*} [TopologicalSpace Z]
    {J c : Z → ℝ} {K : Set Z} (hK : IsClosed K) (hJ : Continuous J) (hc : Continuous c)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_top : Tendsto γ atTop atTop)
    {z : ℕ → Z} {zStar : Z} (hzK : ∀ k, z k ∈ K)
    (hmin : ∀ k, IsMinOn (penalizedObj J c (γ k)) K (z k))
    (hfeas : ∃ x ∈ K, c x ≤ 0) (htend : Tendsto z atTop (𝓝 zStar)) :
    IsMinOn J {x ∈ K | c x ≤ 0} zStar ∧
      Tendsto (fun k ↦ penalizedObj J c (γ k) (z k)) atTop (𝓝 (J zStar)) := by
  have hzStar_feas := limit_feasible_of_penalty_minimizers hK hJ hc hγ_pos hγ_top hzK hmin hfeas
    htend
  have hJ_tend : Tendsto (fun k ↦ J (z k)) atTop (𝓝 (J zStar)) := (hJ.tendsto zStar).comp htend
  have hisMin : IsMinOn J {x ∈ K | c x ≤ 0} zStar := by
    intro x hx
    have hle : ∀ k, J (z k) ≤ J x := fun k ↦ by
      have h1 := penalizedObj_min_le_feasible (hmin k) hx.1 hx.2
      have hpen : 0 ≤ quadPenalty (γ k) (c (z k)) := quadPenalty_nonneg (hγ_pos k).le (c (z k))
      simp only [penalizedObj] at h1
      linarith
    exact le_of_tendsto hJ_tend (Eventually.of_forall hle)
  refine ⟨hisMin, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hJ_tend tendsto_const_nhds ?_ ?_
  · intro k
    simp only [penalizedObj]
    linarith [quadPenalty_nonneg (hγ_pos k).le (c (z k))]
  · intro k
    exact penalizedObj_min_le_feasible (hmin k) hzStar_feas.1 hzStar_feas.2

end ExteriorPenalty

/-! ### Section 4.3: Continuation schedule and outer-loop termination -/

section ContinuationSchedule

/-- Super-geometric continuation parameter sequence:
`p_0 = p0` and `p_{l+1} = σ ^ (l + 1) * p_l`. -/
def continuationParam (p0 σ : ℝ) : ℕ → ℝ
  | 0 => p0
  | l + 1 => σ ^ (l + 1) * continuationParam p0 σ l

/-- Definitional base case `continuationParam p0 σ 0 = p0`. -/
@[simp]
lemma continuationParam_zero (p0 σ : ℝ) : continuationParam p0 σ 0 = p0 := by
  rfl

/-- Definitional recursion
`continuationParam p0 σ (l + 1) = σ ^ (l + 1) * continuationParam p0 σ l`. -/
@[simp]
lemma continuationParam_succ (p0 σ : ℝ) (l : ℕ) :
    continuationParam p0 σ (l + 1) = σ ^ (l + 1) * continuationParam p0 σ l := by
  rfl

/-- Closed form `continuationParam p0 σ l = σ ^ (l * (l + 1) / 2) * p0`. -/
theorem continuationParam_eq_pow_triangular (p0 σ : ℝ) (l : ℕ) :
    continuationParam p0 σ l = σ ^ (l * (l + 1) / 2) * p0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [continuationParam_succ, ih, ← mul_assoc, ← pow_add]
    congr 2
    have hdiv1 : 2 ∣ l * (l + 1) := (Nat.even_mul_succ_self l).two_dvd
    have hdiv2 : 2 ∣ (l + 1) * (l + 1 + 1) := (Nat.even_mul_succ_self (l + 1)).two_dvd
    have hmul : 2 * (l + 1 + l * (l + 1) / 2) = 2 * ((l + 1) * (l + 1 + 1) / 2) := by
      rw [mul_add, Nat.mul_div_cancel' hdiv1, Nat.mul_div_cancel' hdiv2]
      ring
    omega

/-- For `p0 > 0` and `σ > 1`, the continuation parameter sequence diverges to `+∞`. -/
theorem tendsto_continuationParam_atTop {p0 σ : ℝ} (hp0 : 0 < p0) (hσ : 1 < σ) :
    Tendsto (continuationParam p0 σ) atTop atTop := by
  have hpow : Tendsto (fun l : ℕ ↦ σ ^ (l * (l + 1) / 2)) atTop atTop := by
    have htri : Tendsto (fun l : ℕ ↦ l * (l + 1) / 2) atTop atTop := by
      refine tendsto_atTop_mono (f := id) ?_ tendsto_id
      intro l
      change l ≤ l * (l + 1) / 2
      have h2 : 2 * l ≤ l * (l + 1) := by
        cases l with
        | zero => simp
        | succ n => nlinarith
      omega
    exact (tendsto_pow_atTop_atTop_of_one_lt hσ).comp htri
  have hmul : Tendsto (fun l : ℕ ↦ σ ^ (l * (l + 1) / 2) * p0) atTop atTop :=
    hpow.atTop_mul_const hp0
  exact hmul.congr fun l ↦ (continuationParam_eq_pow_triangular p0 σ l).symm

/-- De Morgan equivalence for the outer-loop stopping condition:
the loop does not stop (`¬ (l_max < l ∨ |fHat - α| < ε_out)`) if and only if
`l ≤ l_max ∧ ε_out ≤ |fHat - α|`. -/
theorem not_outer_stop_iff (l l_max : ℕ) (fHat α ε_out : ℝ) :
    ¬ (l_max < l ∨ |fHat - α| < ε_out) ↔ l ≤ l_max ∧ ε_out ≤ |fHat - α| := by
  push Not
  rfl

/-- Counterexample showing that the `or` loop guard `l ≤ l_max ∨ ε_out ≤ |fHat - α|` remains true
even after `l > l_max` whenever the residual tolerance is not yet met (`ε_out ≤ |fHat - α|`). -/
theorem outer_while_or_counterexample :
    ∃ (l l_max : ℕ) (fHat α ε_out : ℝ),
      0 < α ∧ α < 1 ∧ 0 ≤ fHat ∧ fHat ≤ 1 ∧ 0 < ε_out ∧ 0 < l_max ∧
      l_max < l ∧ ε_out ≤ |fHat - α| ∧ (l ≤ l_max ∨ ε_out ≤ |fHat - α|) := by
  refine ⟨2, 1, 1 / 2, 1 / 20, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by omega, by omega, ?_, Or.inr ?_⟩ <;> norm_num

/-- Bounded-budget outer continuation loop: given an inner bound-constrained optimizer
`innerSolve : ℝ → ℝ → Z → Z` (accepting `(β, γ)` and warm-start `z`), an approximate chance
evaluator `fHat : Z → ℝ`, critical chance `α`, outer tolerance `ε_out`, scaling factors `(σβ, σγ)`,
and iteration cap `l_max`, executes up to `rem` outer steps while
`l ≤ l_max ∧ ε_out ≤ |fHat z - α|`. -/
noncomputable def continuationBFGSIter {Z : Type*} (innerSolve : ℝ → ℝ → Z → Z)
    (fHat : Z → ℝ) (α ε_out σβ σγ : ℝ) (l_max : ℕ) :
    ℕ → Z → ℝ → ℝ → ℕ → Z × ℝ × ℝ × ℕ
  | 0, z, β, γ, l => (z, β, γ, l)
  | rem + 1, z, β, γ, l =>
      by
        classical
        exact if l ≤ l_max ∧ ε_out ≤ |fHat z - α| then
          continuationBFGSIter innerSolve fHat α ε_out σβ σγ l_max rem
            (innerSolve β γ z) (σβ ^ (l + 1) * β) (σγ ^ (l + 1) * γ) (l + 1)
        else
          (z, β, γ, l)

/-- Complete outer continuation BFGS run initialized at `(z0, β0, γ0, 0)` with budget `l_max + 1`.
-/
noncomputable def continuationBFGSRun {Z : Type*} (innerSolve : ℝ → ℝ → Z → Z)
    (fHat : Z → ℝ) (z0 : Z) (β0 γ0 σβ σγ α ε_out : ℝ) (l_max : ℕ) : Z × ℝ × ℝ × ℕ :=
  continuationBFGSIter innerSolve fHat α ε_out σβ σγ l_max (l_max + 1) z0 β0 γ0 0

private lemma continuationBFGSIter_invariant {Z : Type*} (innerSolve : ℝ → ℝ → Z → Z)
    (fHat : Z → ℝ) (β0 γ0 α ε_out σβ σγ : ℝ) (l_max : ℕ) :
    ∀ (rem : ℕ) (z : Z) (β γ : ℝ) (l : ℕ),
      l + rem = l_max + 1 →
      β = continuationParam β0 σβ l →
      γ = continuationParam γ0 σγ l →
      let out := continuationBFGSIter innerSolve fHat α ε_out σβ σγ l_max rem z β γ l
      out.2.2.2 ≤ l_max + 1 ∧
        (l_max < out.2.2.2 ∨ |fHat out.1 - α| < ε_out) ∧
        out.2.1 = continuationParam β0 σβ out.2.2.2 ∧
        out.2.2.1 = continuationParam γ0 σγ out.2.2.2
  | 0, z, β, γ, l, hsum, hβ, hγ => by
      change l ≤ l_max + 1 ∧ (l_max < l ∨ |fHat z - α| < ε_out) ∧
        β = continuationParam β0 σβ l ∧ γ = continuationParam γ0 σγ l
      exact ⟨by omega, Or.inl (by omega), hβ, hγ⟩
  | rem + 1, z, β, γ, l, hsum, hβ, hγ => by
      classical
      dsimp only [continuationBFGSIter]
      split_ifs with hcond
      · exact continuationBFGSIter_invariant innerSolve fHat β0 γ0 α ε_out σβ σγ l_max rem
          (innerSolve β γ z) (σβ ^ (l + 1) * β) (σγ ^ (l + 1) * γ) (l + 1)
          (by omega) (by rw [continuationParam_succ, hβ]) (by rw [continuationParam_succ, hγ])
      · have hstop : l_max < l ∨ |fHat z - α| < ε_out := by
          by_contra hnot
          exact hcond ((not_outer_stop_iff l l_max (fHat z) α ε_out).mp hnot)
        change l ≤ l_max + 1 ∧ (l_max < l ∨ |fHat z - α| < ε_out) ∧
          β = continuationParam β0 σβ l ∧ γ = continuationParam γ0 σγ l
        exact ⟨by omega, hstop, hβ, hγ⟩

/-- **Termination and exact parameter-schedule guarantee for `continuationBFGSRun`.**
Starting from `(z0, β0, γ0, 0)`, the continuation outer loop terminates at step `lOut ≤ l_max + 1`
satisfying the stopping condition `l_max < lOut ∨ |fHat zOut - α| < ε_out`, with
`βOut = continuationParam β0 σβ lOut` and `γOut = continuationParam γ0 σγ lOut`. -/
theorem continuationBFGSRun_terminates_and_schedule {Z : Type*} (innerSolve : ℝ → ℝ → Z → Z)
    (fHat : Z → ℝ) (z0 : Z) (β0 γ0 σβ σγ α ε_out : ℝ) (l_max : ℕ) :
    let out := continuationBFGSRun innerSolve fHat z0 β0 γ0 σβ σγ α ε_out l_max
    out.2.2.2 ≤ l_max + 1 ∧
      (l_max < out.2.2.2 ∨ |fHat out.1 - α| < ε_out) ∧
      out.2.1 = continuationParam β0 σβ out.2.2.2 ∧
      out.2.2.1 = continuationParam γ0 σγ out.2.2.2 :=
  continuationBFGSIter_invariant innerSolve fHat β0 γ0 α ε_out σβ σγ l_max
    (l_max + 1) z0 β0 γ0 0 (by omega) rfl rfl

/-- **Feasible box preservation for `continuationBFGSRun`.** If `z0 ∈ Set.Icc zMin zMax` and the
inner bound-constrained solver `innerSolve` preserves `Set.Icc zMin zMax`, then the output iterate
`zOut` of `continuationBFGSRun` lies in `Set.Icc zMin zMax`. -/
theorem continuationBFGSRun_mem_Icc {Z : Type*} [Preorder Z] (innerSolve : ℝ → ℝ → Z → Z)
    (fHat : Z → ℝ) {zMin zMax z0 : Z} (hz0 : z0 ∈ Set.Icc zMin zMax)
    (hinner : ∀ β γ z, z ∈ Set.Icc zMin zMax → innerSolve β γ z ∈ Set.Icc zMin zMax)
    (β0 γ0 σβ σγ α ε_out : ℝ) (l_max : ℕ) :
    (continuationBFGSRun innerSolve fHat z0 β0 γ0 σβ σγ α ε_out l_max).1 ∈ Set.Icc zMin zMax := by
  suffices h : ∀ (rem : ℕ) (z : Z) (β γ : ℝ) (l : ℕ), z ∈ Set.Icc zMin zMax →
      (continuationBFGSIter innerSolve fHat α ε_out σβ σγ l_max rem z β γ l).1 ∈
        Set.Icc zMin zMax from
    h (l_max + 1) z0 β0 γ0 0 hz0
  intro rem
  induction rem with
  | zero =>
      intro z β γ l hz
      exact hz
  | succ rem ih =>
      intro z β γ l hz
      classical
      dsimp [continuationBFGSIter]
      split_ifs with hcond
      · exact ih (innerSolve β γ z) (σβ ^ (l + 1) * β) (σγ ^ (l + 1) * γ) (l + 1)
          (hinner β γ z hz)
      · exact hz

end ContinuationSchedule

end Papers.arxiv_2011_09985
