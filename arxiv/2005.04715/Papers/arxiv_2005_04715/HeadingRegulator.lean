module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioele Zardini, David I. Spivak, Andrea
   Censi, Emilio Frazzoli, "A Compositional Sheaf-Theoretic Framework for Event-Based Systems
   (Extended Version)", arXiv:2005.04715 (v1), https://arxiv.org/abs/2005.04715v1, DOI:
   https://doi.org/10.4204/EPTCS.333.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2005_04715.EventMonoidal
public import Papers.arxiv_2005_04715.EventSystems

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Neuromorphic Optomotor Heading Regulator

Formalization of Section 4.2.2 (`\eqref{eq:functionForStats}`, )
of G. Zardini, D. I. Spivak, A. Censi, and E. Frazzoli, *A Compositional Sheaf-Theoretic
Framework for Event-Based Systems (Extended Version)* (`arXiv:2005.04715v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2005_04715.IsHeadingEstimator`,
  `Papers.arxiv_2005_04715.IsHeadingEstimatorNear`,
  `Papers.arxiv_2005_04715.not_isHeadingEstimator_const_one_zero`,
  `Papers.arxiv_2005_04715.convHeadingEstimator`,
  `Papers.arxiv_2005_04715.circleConvHeadingEstimator`,
  `Papers.arxiv_2005_04715.circleConvHeadingEstimator_exp_eq`,
  `Papers.arxiv_2005_04715.convHeadingEstimator_eq_integral_half`,
  `Papers.arxiv_2005_04715.convHeadingEstimator_pos`,
  `Papers.arxiv_2005_04715.isHeadingEstimator_unbiased_example`,
  `Papers.arxiv_2005_04715.convHeadingEstimator_quadratic_eval`: `Integrable`-guarded
  unbiasedness specification `\eqref{eq:functionForStats}`, real-line and $\mathbb{S}^1$-domain
  convolution estimators on `ContinuousMap` with `δ : ℝ≥0`, half-window antisymmetric positivity
  theorem, and explicit unbiased/positive/sharpness witnesses.
* `Papers.arxiv_2005_04715.RegulatorState`,
  `Papers.arxiv_2005_04715.regulatorStepUpd`,
  `Papers.arxiv_2005_04715.regulatorStepUpd_singleton`,
  `Papers.arxiv_2005_04715.regulatorStepUpd_multi_factor`,
  `Papers.arxiv_2005_04715.regulator_nnreal_lastTime_fails_restriction`: state space
  `ℝ × ℝ`, firing-set exponential decay update with positive parameters `a, κ > 0`, singleton
  reduction, multi-pixel scaling witness, and $\mathbb{R}_{\ge 0}$ restriction counterexample.
* `Papers.arxiv_2005_04715.regulatorRunState`,
  `Papers.arxiv_2005_04715.RegulatorSection`,
  `Papers.arxiv_2005_04715.regulatorPresheaf`,
  `Papers.arxiv_2005_04715.regulatorSheaf`,
  `Papers.arxiv_2005_04715.not_isIntSheaf_naiveRegulatorPresheaf`: initial-state-anchored
  `IntSheaf` for the heading regulator (guarded by `0 < a` and `0 < κ`) and non-sheaf
  counterexample for the un-anchored presheaf.
* `Papers.arxiv_2005_04715.headingRegulator`,
  `Papers.arxiv_2005_04715.headingRegulatorSubmap`,
  `Papers.arxiv_2005_04715.headingRegulator_isInputTotal`,
  `Papers.arxiv_2005_04715.headingRegulator_isInputDeterministic`,
  `Papers.arxiv_2005_04715.headingRegulator_time_shift_invariant`: heading regulator
  event-based system (`IndexedEventProd` and `NonemptySubmap`) for `0 < a`, `0 < κ`, totality,
  determinism, time-shift invariance, and concrete non-vacuous instantiation.

## Source correspondence

* Section 4.2.2, Equation `\eqref{eq:functionForStats}` and convolution estimator Remark
  (`chapters/40_examples.tex` lines 98–114): `IsHeadingEstimator`, `IsHeadingEstimatorNear`,
  `convHeadingEstimator`, `circleConvHeadingEstimator`, `circleConvHeadingEstimator_exp_eq`,
  `convHeadingEstimator_eq_integral_symm`, `convHeadingEstimator_eq_integral_half`,
  `convHeadingEstimator_pos`.
* Section 4.2.2, Definition  (`chapters/40_examples.tex` lines
  115–147): `RegulatorState`, `regulatorStepUpd`, `regulatorRunState`, `RegulatorSection`,
  `regulatorPresheaf`, `regulatorSheaf`, `headingRegulator`, `headingRegulatorSubmap`, totality,
  determinism, and time-shift invariance.

## Formalization Notes

*  (`chapters/40_examples.tex` line 121): `X = ℝ≥0 × ℝ` cannot
  represent `lastTime ↦ lastTime - α` when `lastTime < α`
  (`regulator_nnreal_lastTime_fails_restriction`), so `RegulatorState` uses `ℝ × ℝ`.
*  (`chapters/40_examples.tex` lines 122–126): un-anchored state
  streams fail sheaf gluing (`not_isIntSheaf_naiveRegulatorPresheaf`), repaired by anchoring the
  entering `init : ℝ × ℝ` in `RegulatorSection`.

## Formalization notes

* `\eqref{eq:functionForStats}` (`chapters/40_examples.tex` line 98): `IsHeadingEstimator` requires
  `Integrable (fun s ↦ f s * p_e s) μ` alongside `∫ s, f s * p_e s ∂μ = θ`, ruling out vacuous
  satisfaction via `integral_undef = 0` (`not_isHeadingEstimator_const_one_zero`).
*  (`chapters/40_examples.tex` line 130): `regulatorStepUpd`
  enforces `a, κ ∈ Set.Ioi (0 : ℝ)` (and Sections 3–4 enforce `0 < a` and `0 < κ`), formalizes the
  literal compiled update formula verbatim (with `exp (-a (t - x.1)) * x.2` inside the sum over
  `s ∈ S`), and proves its algebraic expansion (`regulatorStepUpd_snd_eq_card_mul`), singleton
  reduction (`regulatorStepUpd_singleton`), and multi-pixel scaling behavior
  (`regulatorStepUpd_multi_factor`).
-/

public section

noncomputable section

open scoped NNReal Topology

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits MeasureTheory Opposite

/-! ### 1. Heading Estimator Specification and Convolution Formula -/

section HeadingEstimator

/-- Unbiasedness (`\eqref{eq:functionForStats}`) for `f` vs density `p_e` at heading `θ`,
requiring Bochner integrability of `s ↦ f s * p_e s` so non-integrable integrands do not
vacuously satisfy `θ = 0` via `integral_undef`. -/
def IsHeadingEstimator {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f p_e : S → ℝ) (θ : ℝ) : Prop :=
  Integrable (fun s ↦ f s * p_e s) μ ∧ ∫ s, f s * p_e s ∂μ = θ

lemma isHeadingEstimator_def {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f p_e : S → ℝ) (θ : ℝ) :
    IsHeadingEstimator μ f p_e θ =
      (Integrable (fun s ↦ f s * p_e s) μ ∧ ∫ s, f s * p_e s ∂μ = θ) := by rfl

lemma isHeadingEstimator_iff {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f p_e : S → ℝ) (θ : ℝ) :
    IsHeadingEstimator μ f p_e θ ↔
      Integrable (fun s ↦ f s * p_e s) μ ∧ ∫ s, f s * p_e s ∂μ = θ := Iff.rfl

lemma IsHeadingEstimator.integrable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f p_e : S → ℝ} {θ : ℝ} (h : IsHeadingEstimator μ f p_e θ) :
    Integrable (fun s ↦ f s * p_e s) μ := h.1

lemma IsHeadingEstimator.integral_eq {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f p_e : S → ℝ} {θ : ℝ} (h : IsHeadingEstimator μ f p_e θ) :
    ∫ s, f s * p_e s ∂μ = θ := h.2

/-- Any non-integrable product `f * p_e` fails `IsHeadingEstimator` for every heading `θ`. -/
theorem not_isHeadingEstimator_of_not_integrable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f p_e : S → ℝ} {θ : ℝ} (h : ¬ Integrable (fun s ↦ f s * p_e s) μ) :
    ¬ IsHeadingEstimator μ f p_e θ :=
  fun hest ↦ h hest.integrable

/-- Sharpness witness: the strictly positive non-integrable constant integrand `1 * 1` on `ℝ`
does not satisfy `IsHeadingEstimator` at `θ = 0` (preventing `integral_undef = 0` vacuity). -/
theorem not_isHeadingEstimator_const_one_zero :
    ¬ IsHeadingEstimator volume (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) 0 := by
  refine not_isHeadingEstimator_of_not_integrable fun hint ↦ ?_
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by simpa using hint
  exact ((integrable_const_iff_isFiniteMeasure one_ne_zero).mp h1).measure_univ_lt_top.ne
    Real.volume_univ

/-- Local unbiasedness of `f` in a neighborhood of goal heading `θ_g`. -/
def IsHeadingEstimatorNear {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f : S → ℝ) (p_e : ℝ → S → ℝ) (θ_g : ℝ) : Prop :=
  ∃ U ∈ 𝓝 θ_g, ∀ θ ∈ U, IsHeadingEstimator μ f (p_e θ) θ

lemma isHeadingEstimatorNear_def {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f : S → ℝ) (p_e : ℝ → S → ℝ) (θ_g : ℝ) : IsHeadingEstimatorNear μ f p_e θ_g =
      (∃ U ∈ 𝓝 θ_g, ∀ θ ∈ U, IsHeadingEstimator μ f (p_e θ) θ) := by rfl

lemma isHeadingEstimatorNear_iff {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f : S → ℝ) (p_e : ℝ → S → ℝ) (θ_g : ℝ) : IsHeadingEstimatorNear μ f p_e θ_g ↔
      ∃ U ∈ 𝓝 θ_g, ∀ θ ∈ U, IsHeadingEstimator μ f (p_e θ) θ := Iff.rfl

/-- Concrete convolution heading estimator (`chapters/40_examples.tex` lines 106–113):
`∫ v in (s - δ)..(s + δ), p_θ (s - v) * |dm v| * (s - v)` with continuous `p_θ, dm` and
nonnegative half-window `δ : ℝ≥0`. -/
def convHeadingEstimator (p_θ dm : C(ℝ, ℝ)) (δ : ℝ≥0) (s : ℝ) : ℝ :=
  ∫ v in (s - (δ : ℝ))..(s + (δ : ℝ)), p_θ (s - v) * |dm v| * (s - v)

lemma convHeadingEstimator_def :
    convHeadingEstimator = fun (p_θ dm : C(ℝ, ℝ)) (δ : ℝ≥0) (s : ℝ) ↦
      ∫ v in (s - (δ : ℝ))..(s + (δ : ℝ)), p_θ (s - v) * |dm v| * (s - v) := by rfl

lemma convHeadingEstimator_apply (p_θ dm : C(ℝ, ℝ)) (δ : ℝ≥0) (s : ℝ) :
    convHeadingEstimator p_θ dm δ s =
      ∫ v in (s - (δ : ℝ))..(s + (δ : ℝ)), p_θ (s - v) * |dm v| * (s - v) := by rfl

/-- The integrand of `convHeadingEstimator` is automatically interval-integrable on
`[s - δ, s + δ]` by continuity of `p_θ` and `dm`. -/
theorem convHeadingEstimator_intervalIntegrable (p_θ dm : C(ℝ, ℝ)) (δ : ℝ≥0) (s : ℝ) :
    IntervalIntegrable (fun v ↦ p_θ (s - v) * |dm v| * (s - v)) volume
      (s - (δ : ℝ)) (s + (δ : ℝ)) :=
  (((p_θ.continuous.comp (continuous_const.sub continuous_id)).mul dm.continuous.abs).mul
    (continuous_const.sub continuous_id)).intervalIntegrable _ _

/-- Change of variables `u = s - v` writes `convHeadingEstimator` over `(-δ)..δ`. -/
theorem convHeadingEstimator_eq_integral_symm (p_θ dm : C(ℝ, ℝ)) (δ : ℝ≥0) (s : ℝ) :
    convHeadingEstimator p_θ dm δ s =
      ∫ u in (-(δ : ℝ))..(δ : ℝ), p_θ u * |dm (s - u)| * u := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun u ↦ p_θ u * |dm (s - u)| * u) s (a := s - (δ : ℝ)) (b := s + (δ : ℝ))
  simp only [sub_sub_cancel] at h
  rw [convHeadingEstimator_apply, h, show s - (s + (δ : ℝ)) = -(δ : ℝ) by ring]

/-- Antisymmetric half-window representation of `convHeadingEstimator` on `0..δ`. -/
theorem convHeadingEstimator_eq_integral_half (p_θ dm : C(ℝ, ℝ)) (δ : ℝ≥0) (s : ℝ) :
    convHeadingEstimator p_θ dm δ s =
      ∫ u in (0 : ℝ)..(δ : ℝ), u * (p_θ u * |dm (s - u)| - p_θ (-u) * |dm (s + u)|) := by
  let g : ℝ → ℝ := fun u ↦ p_θ u * |dm (s - u)| * u
  have hg : Continuous g :=
    (p_θ.continuous.mul (dm.continuous.comp (continuous_const.sub continuous_id)).abs).mul
      continuous_id
  have hint (x y : ℝ) : IntervalIntegrable g volume x y := hg.intervalIntegrable x y
  have hint_neg : IntervalIntegrable (fun u ↦ g (-u)) volume 0 (δ : ℝ) :=
    (hg.comp continuous_neg).intervalIntegrable 0 (δ : ℝ)
  have hneg := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := (δ : ℝ))
  rw [neg_zero] at hneg
  rw [convHeadingEstimator_eq_integral_symm,
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-(δ : ℝ)) 0) (hint 0 (δ : ℝ)),
    ← hneg, ← intervalIntegral.integral_add hint_neg (hint 0 (δ : ℝ))]
  exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [g]; rw [sub_neg_eq_add]; ring

/-- Circle-domain convolution heading estimator on `S¹ = _root_.Circle`
(`chapters/40_examples.tex` lines 106–113):
`∫ u in (-δ)..δ, p_θ u * |dm (Circle.exp (-u) * z)| * u`. -/
def circleConvHeadingEstimator (p_θ : C(ℝ, ℝ)) (dm : C(_root_.Circle, ℝ))
    (δ : ℝ≥0) (z : _root_.Circle) : ℝ :=
  ∫ u in (-(δ : ℝ))..(δ : ℝ), p_θ u * |dm (_root_.Circle.exp (-u) * z)| * u

lemma circleConvHeadingEstimator_def :
    circleConvHeadingEstimator = fun (p_θ : C(ℝ, ℝ)) (dm : C(_root_.Circle, ℝ))
      (δ : ℝ≥0) (z : _root_.Circle) ↦
      ∫ u in (-(δ : ℝ))..(δ : ℝ), p_θ u * |dm (_root_.Circle.exp (-u) * z)| * u := by rfl

lemma circleConvHeadingEstimator_apply (p_θ : C(ℝ, ℝ)) (dm : C(_root_.Circle, ℝ))
    (δ : ℝ≥0) (z : _root_.Circle) :
    circleConvHeadingEstimator p_θ dm δ z =
      ∫ u in (-(δ : ℝ))..(δ : ℝ), p_θ u * |dm (_root_.Circle.exp (-u) * z)| * u := by rfl

/-- The integrand of `circleConvHeadingEstimator` is automatically interval-integrable on
`[-δ, δ]` by continuity of `p_θ`, `dm`, and `_root_.Circle.exp`. -/
theorem circleConvHeadingEstimator_intervalIntegrable (p_θ : C(ℝ, ℝ))
    (dm : C(_root_.Circle, ℝ)) (δ : ℝ≥0) (z : _root_.Circle) :
    IntervalIntegrable (fun u ↦ p_θ u * |dm (_root_.Circle.exp (-u) * z)| * u) volume
      (-(δ : ℝ)) (δ : ℝ) :=
  ((p_θ.continuous.mul
    (dm.continuous.comp
      ((_root_.Circle.exp.continuous.comp continuous_neg).mul continuous_const)).abs).mul
    continuous_id).intervalIntegrable _ _

/-- On the exponential covering `z = Circle.exp s`, `circleConvHeadingEstimator` agrees with the
real-line estimator `convHeadingEstimator` applied to `dm.comp Circle.exp`. -/
theorem circleConvHeadingEstimator_exp_eq (p_θ : C(ℝ, ℝ)) (dm : C(_root_.Circle, ℝ))
    (δ : ℝ≥0) (s : ℝ) :
    circleConvHeadingEstimator p_θ dm δ (_root_.Circle.exp s) =
      convHeadingEstimator p_θ (dm.comp _root_.Circle.exp) δ s := by
  rw [circleConvHeadingEstimator_apply, convHeadingEstimator_eq_integral_symm]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [ContinuousMap.comp_apply, ← _root_.Circle.exp_add, neg_add_eq_sub]

private lemma intervalIntegral_pos_of_nonneg_of_pos_at {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hpos : ∃ x₀ ∈ Set.Ioo a b, 0 < g x₀) : 0 < ∫ x in a..b, g x := by
  have hg_u : ContinuousOn g (Set.uIcc a b) := Set.uIcc_of_le hab.le ▸ hg
  obtain ⟨x₀, hx₀, hg₀⟩ := hpos
  obtain ⟨η₀, hη₀, hball⟩ :=
    Metric.continuousOn_iff.mp hg x₀ ⟨hx₀.1.le, hx₀.2.le⟩ (g x₀ / 2) (half_pos hg₀)
  let η : ℝ := min (min (η₀ / 2) ((x₀ - a) / 2)) ((b - x₀) / 2)
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith [hx₀.1])) (by linarith [hx₀.2])
  have hη₁ : η ≤ (x₀ - a) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη₂ : η ≤ (b - x₀) / 2 := min_le_right _ _
  have hη₀' : η ≤ η₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hint (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) : IntervalIntegrable g volume x y :=
    (hg_u.mono (by rw [Set.uIcc_of_le hxy,
      Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc hx hy)).intervalIntegrable
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint a (x₀ - η) le_rfl (by linarith) (by linarith))
    (hint (x₀ - η) b (by linarith) (by linarith) le_rfl)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint (x₀ - η) (x₀ + η) (by linarith) (by linarith) (by linarith))
    (hint (x₀ + η) b (by linarith) (by linarith) le_rfl)
  have hnn1 := intervalIntegral.integral_nonneg (μ := volume) (a := a) (b := x₀ - η) (by linarith)
    fun x hx ↦ hnn x ⟨hx.1, by linarith [hx.2]⟩
  have hnn2 := intervalIntegral.integral_nonneg (μ := volume) (a := x₀ + η) (b := b) (by linarith)
    fun x hx ↦ hnn x ⟨by linarith [hx.1], hx.2⟩
  have hmid : 0 < ∫ x in (x₀ - η)..(x₀ + η), g x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hint (x₀ - η) (x₀ + η) (by linarith) (by linarith) (by linarith))
      (fun x hx ↦ ?_) (by linarith)
    have hb := hball x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    rw [Real.dist_eq, abs_lt] at hb; linarith [hb.1]
  linarith

/-- Positivity of `convHeadingEstimator` when left-side event weights dominate right-side event
weights across `[0, δ]` with strict dominance at an interior offset `u₀ ∈ (0, δ)`. -/
theorem convHeadingEstimator_pos {p_θ dm : C(ℝ, ℝ)} {δ : ℝ≥0} (s : ℝ) (hδ : 0 < δ)
    (hle : ∀ u ∈ Set.Icc (0 : ℝ) (δ : ℝ), p_θ (-u) * |dm (s + u)| ≤ p_θ u * |dm (s - u)|)
    (hpos : ∃ u₀ ∈ Set.Ioo (0 : ℝ) (δ : ℝ),
      p_θ (-u₀) * |dm (s + u₀)| < p_θ u₀ * |dm (s - u₀)|) :
    0 < convHeadingEstimator p_θ dm δ s := by
  rw [convHeadingEstimator_eq_integral_half]
  have hcont : ContinuousOn (fun u ↦ u * (p_θ u * |dm (s - u)| - p_θ (-u) * |dm (s + u)|))
      (Set.Icc 0 (δ : ℝ)) :=
    (continuous_id.mul ((p_θ.continuous.mul
      (dm.continuous.comp (continuous_const.sub continuous_id)).abs).sub
      ((p_θ.continuous.comp continuous_neg).mul
        (dm.continuous.comp (continuous_const.add continuous_id)).abs))).continuousOn
  obtain ⟨u₀, hu₀, hlt⟩ := hpos
  exact intervalIntegral_pos_of_nonneg_of_pos_at (NNReal.coe_pos.mpr hδ) hcont
    (fun u hu ↦ mul_nonneg hu.1 (sub_nonneg.mpr (hle u hu)))
    ⟨u₀, hu₀, mul_pos hu₀.1 (sub_pos.mpr hlt)⟩

/-- Non-vacuous witness for `IsHeadingEstimator`: `f = id` with uniform density `1 / 2` on
`[θ - 1, θ + 1]` is integrable and recovers every heading `θ`. -/
theorem isHeadingEstimator_unbiased_example (θ : ℝ) :
    IsHeadingEstimator volume _root_.id
      (Set.indicator (Set.Icc (θ - 1) (θ + 1)) fun _ ↦ (1 / 2 : ℝ)) θ := by
  rw [isHeadingEstimator_iff]
  have hfun : (fun s : ℝ ↦ _root_.id s *
      Set.indicator (Set.Icc (θ - 1) (θ + 1)) (fun _ ↦ (1 / 2 : ℝ)) s) =
      Set.indicator (Set.Icc (θ - 1) (θ + 1)) (fun s ↦ s * (1 / 2)) := by
    ext s; by_cases hs : s ∈ Set.Icc (θ - 1) (θ + 1) <;> simp [hs]
  rw [hfun]
  refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr
    (continuous_id.mul continuous_const).continuousOn.integrableOn_Icc, ?_⟩
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_mul_const, integral_id]; ring

/-- Global unbiasedness neighborhood witness for `isHeadingEstimator_unbiased_example`. -/
theorem isHeadingEstimatorNear_unbiased_example (θ_g : ℝ) :
    IsHeadingEstimatorNear volume _root_.id
      (fun θ ↦ Set.indicator (Set.Icc (θ - 1) (θ + 1)) fun _ ↦ (1 / 2 : ℝ)) θ_g :=
  ⟨Set.univ, Filter.univ_mem, fun θ _ ↦ isHeadingEstimator_unbiased_example θ⟩

/-- Non-vacuous evaluation and positivity of `convHeadingEstimator` on quadratic reflectance
`m x = x ^ 2` (`deriv m x = 2 * x`), window `δ = 1`, constant prior `1`, and `s = -1`. -/
theorem convHeadingEstimator_quadratic_eval :
    let p_θ : C(ℝ, ℝ) := ContinuousMap.const ℝ 1
    let dm : C(ℝ, ℝ) := ⟨deriv (fun x : ℝ ↦ x ^ 2), by
      have h : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
        ext x; simp [deriv_pow_field (𝕜 := ℝ) (x := x) 2]
      rw [h]; exact continuous_const.mul continuous_id⟩
    convHeadingEstimator p_θ dm 1 (-1) = 4 / 3 ∧
      0 < convHeadingEstimator p_θ dm 1 (-1) := by
  intro p_θ dm
  have hderiv : ∀ x : ℝ, dm x = 2 * x := fun x ↦ by
    change deriv (fun y : ℝ ↦ y ^ 2) x = 2 * x
    simp [deriv_pow_field (𝕜 := ℝ) (x := x) 2]
  have heval : convHeadingEstimator p_θ dm 1 (-1) = 4 / 3 := by
    rw [convHeadingEstimator_apply, NNReal.coe_one, show (-1 : ℝ) - 1 = -2 by ring,
      show (-1 : ℝ) + 1 = 0 by ring]
    have hcongr : (∫ v in (-2 : ℝ)..0, p_θ (-1 - v) * |dm v| * (-1 - v)) =
        ∫ v in (-2 : ℝ)..0, (2 * v + 2 * v ^ 2) :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hv
        rw [show p_θ (-1 - v) = 1 from rfl, hderiv v, one_mul,
          abs_of_nonpos (by linarith [hv.2])]
        ring
    rw [hcongr, intervalIntegral.integral_add (f := fun v : ℝ ↦ 2 * v)
      (g := fun v : ℝ ↦ 2 * v ^ 2) ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]; norm_num
  exact ⟨heval, by linarith⟩

end HeadingEstimator

/-! ### 2. Regulator State, Step Update, and $\mathbb{R}_{\ge 0}$ Restriction Erratum -/

section RegulatorUpdate

universe u

/-- State space `ℝ × ℝ` storing `(lastTime, stat)` so restriction can shift `lastTime` below `0`.
-/
abbrev RegulatorState : Type := ℝ × ℝ

lemma regulatorState_def : RegulatorState = (ℝ × ℝ) := by rfl

/-- Single-event state update `f^{upd}((S, q), t, x)` literally matching `chapters/40_examples.tex`
line 130 for positive parameters `a, κ ∈ Set.Ioi (0 : ℝ)`:
`(t, ∑ s ∈ p.support, (Real.exp (-a.1 * (t - x.1)) * x.2 - (κ.1 / a.1) * est s))`. -/
def regulatorStepUpd {S Q : Type u} (est : S → ℝ) (a κ : Set.Ioi (0 : ℝ))
    (p : IndexedEventProd S Q) (t : ℝ) (x : RegulatorState) : RegulatorState :=
  (t, ∑ s ∈ p.support, (Real.exp (-a.1 * (t - x.1)) * x.2 - (κ.1 / a.1) * est s))

lemma regulatorStepUpd_def {S Q : Type u} (est : S → ℝ) (a κ : Set.Ioi (0 : ℝ))
    (p : IndexedEventProd S Q) (t : ℝ) (x : RegulatorState) : regulatorStepUpd est a κ p t x =
      (t, ∑ s ∈ p.support, (Real.exp (-a.1 * (t - x.1)) * x.2 - (κ.1 / a.1) * est s)) := by rfl

@[simp] lemma regulatorStepUpd_fst {S Q : Type u} (est : S → ℝ) (a κ : Set.Ioi (0 : ℝ))
    (p : IndexedEventProd S Q) (t : ℝ) (x : RegulatorState) :
    (regulatorStepUpd est a κ p t x).1 = t := by rfl

@[simp] lemma regulatorStepUpd_snd {S Q : Type u} (est : S → ℝ) (a κ : Set.Ioi (0 : ℝ))
    (p : IndexedEventProd S Q) (t : ℝ) (x : RegulatorState) : (regulatorStepUpd est a κ p t x).2 =
      ∑ s ∈ p.support, (Real.exp (-a.1 * (t - x.1)) * x.2 - (κ.1 / a.1) * est s) := by rfl

private lemma regulatorStepUpd_shift {S Q : Type u} (est : S → ℝ) (a κ : Set.Ioi (0 : ℝ))
    (p : IndexedEventProd S Q) (t c : ℝ) (x : RegulatorState) :
    regulatorStepUpd est a κ p (t + c) (x.1 + c, x.2) =
      ((regulatorStepUpd est a κ p t x).1 + c, (regulatorStepUpd est a κ p t x).2) := by
  refine _root_.Prod.ext rfl ?_
  simp only [regulatorStepUpd_snd]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [show (t + c) - (x.1 + c) = t - x.1 by ring]

private lemma regulatorStepUpd_sub_shift {S Q : Type u} (est : S → ℝ) (a κ : Set.Ioi (0 : ℝ))
    (p : IndexedEventProd S Q) (t α : ℝ) (x : RegulatorState) :
    regulatorStepUpd est a κ p t (x.1 - α, x.2) =
      ((regulatorStepUpd est a κ p (α + t) x).1 - α, (regulatorStepUpd est a κ p (α + t) x).2) := by
  refine _root_.Prod.ext (by simp) ?_
  simp only [regulatorStepUpd_snd]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [show t - (x.1 - α) = (α + t) - x.1 by ring]

/-- On a singleton firing set `p.support = {s}`, `regulatorStepUpd` reduces to the scalar rule. -/
theorem regulatorStepUpd_singleton {S Q : Type u} (est : S → ℝ) (a κ : Set.Ioi (0 : ℝ))
    (p : IndexedEventProd S Q) {s : S} (hs : p.support = {s}) (t : ℝ) (x : RegulatorState) :
    (regulatorStepUpd est a κ p t x).2 =
      Real.exp (-a.1 * (t - x.1)) * x.2 - (κ.1 / a.1) * est s := by
  simp [regulatorStepUpd_snd, hs]

/-- Algebraic expansion of `regulatorStepUpd`: the decay term is scaled by `p.support.card`. -/
theorem regulatorStepUpd_snd_eq_card_mul {S Q : Type u} (est : S → ℝ) (a κ : Set.Ioi (0 : ℝ))
    (p : IndexedEventProd S Q) (t : ℝ) (x : RegulatorState) : (regulatorStepUpd est a κ p t x).2 =
      (p.support.card : ℝ) * (Real.exp (-a.1 * (t - x.1)) * x.2) -
        ∑ s ∈ p.support, (κ.1 / a.1) * est s := by
  rw [regulatorStepUpd_snd, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Multi-pixel separation witness: for `2 ≤ p.support.card` and `x.2 ≠ 0`, line 130 differs from
`Real.exp (-a.1 * (t - x.1)) * x.2 - ∑ s ∈ p.support, (κ.1 / a.1) * est s` by
`((p.support.card : ℝ) - 1) * (Real.exp (-a.1 * (t - x.1)) * x.2) ≠ 0`. -/
theorem regulatorStepUpd_multi_factor {S Q : Type u} (est : S → ℝ) (a κ : Set.Ioi (0 : ℝ))
    (p : IndexedEventProd S Q) (t : ℝ) (x : RegulatorState)
    (hcard : 2 ≤ p.support.card) (hx : x.2 ≠ 0) :
    (regulatorStepUpd est a κ p t x).2 -
        (Real.exp (-a.1 * (t - x.1)) * x.2 - ∑ s ∈ p.support, (κ.1 / a.1) * est s) =
      ((p.support.card : ℝ) - 1) * (Real.exp (-a.1 * (t - x.1)) * x.2) ∧
    (regulatorStepUpd est a κ p t x).2 ≠
      Real.exp (-a.1 * (t - x.1)) * x.2 - ∑ s ∈ p.support, (κ.1 / a.1) * est s := by
  have hdiff : (regulatorStepUpd est a κ p t x).2 - (Real.exp (-a.1 * (t - x.1)) * x.2 -
      ∑ s ∈ p.support, (κ.1 / a.1) * est s) =
      ((p.support.card : ℝ) - 1) * (Real.exp (-a.1 * (t - x.1)) * x.2) := by
    rw [regulatorStepUpd_snd_eq_card_mul]; ring
  refine ⟨hdiff, fun heq ↦ ?_⟩; rw [heq, sub_self] at hdiff
  have hcard' : (1 : ℝ) < (p.support.card : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num) hcard
  exact mul_ne_zero (sub_ne_zero.mpr hcard'.ne') (mul_ne_zero (Real.exp_ne_zero _) hx) hdiff.symm

/-- Erratum witness for  (`chapters/40_examples.tex` line 121):
`lastTime : ℝ≥0` cannot represent `lastTime ↦ lastTime - α` when `lastTime < α`. -/
theorem regulator_nnreal_lastTime_fails_restriction :
    (∀ (lastTime α : ℝ≥0), lastTime < α → ¬ ∃ r : ℝ≥0, (r : ℝ) = (lastTime : ℝ) - (α : ℝ)) ∧
    ∃ (est : Unit → ℝ) (a κ : Set.Ioi (0 : ℝ)) (p : IndexedEventProd Unit Unit)
      (lastTime α : ℝ≥0) (stat t' : ℝ),
      (regulatorStepUpd est a κ p t' (((lastTime - α : ℝ≥0) : ℝ), stat)).2 ≠
        (regulatorStepUpd est a κ p ((α : ℝ) + t') ((lastTime : ℝ), stat)).2 := by
  refine ⟨fun lastTime α hlt ⟨r, hr⟩ ↦ ?_, ?_⟩
  · have hlt' : (lastTime : ℝ) < (α : ℝ) := by exact_mod_cast hlt
    linarith [r.coe_nonneg]
  · refine ⟨fun _ ↦ 0, ⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩,
      ⟨{()}, Finset.singleton_nonempty (), fun _ _ ↦ ()⟩, 0, 1, 1, 0, ?_⟩
    simp only [zero_tsub, NNReal.coe_zero, NNReal.coe_one, add_zero, regulatorStepUpd_snd,
      Finset.sum_singleton]; norm_num
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne'

end RegulatorUpdate

/-! ### 3. Regulator Run State, Presheaf, Sheaf, and Un-Anchored Counterexample -/

section RegulatorSheafSection

universe u

/-- Single-timestamp step helper for `regulatorRunState`. -/
noncomputable def regulatorStep {S Q : Type u} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) {ℓ : ℝ≥0} (e : EventStream (IndexedEventProd S Q) ℓ) (x : RegulatorState)
    (t : ℝ) : RegulatorState :=
  if h : t ∈ e.timestamps then regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩ (e.val t h) t x else x

lemma regulatorStep_def {S Q : Type u} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ)
    {ℓ : ℝ≥0} (e : EventStream (IndexedEventProd S Q) ℓ) (x : RegulatorState) (t : ℝ) :
    regulatorStep est a ha κ hκ e x t =
      if h : t ∈ e.timestamps then regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩ (e.val t h) t x else x := by
  rfl

private lemma regulatorStep_of_mem {S Q : Type u} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) {ℓ : ℝ≥0} (e : EventStream (IndexedEventProd S Q) ℓ) (x : RegulatorState)
    {t : ℝ} (ht : t ∈ e.timestamps) :
    regulatorStep est a ha κ hκ e x t = regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩ (e.val t ht) t x := by
  simp [regulatorStep, ht]

/-- Evolves the heading regulator state from `init : ℝ × ℝ` along timestamps of `e` `< t`. -/
noncomputable def regulatorRunState {S Q : Type u} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (init : RegulatorState) {ℓ : ℝ≥0} (e : EventStream (IndexedEventProd S Q) ℓ)
    (t : ℝ) : RegulatorState :=
  ((e.timestamps.filter (· < t)).sort (· ≤ ·)).foldl (regulatorStep est a ha κ hκ e) init

lemma regulatorRunState_def {S Q : Type u} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (init : RegulatorState) {ℓ : ℝ≥0} (e : EventStream (IndexedEventProd S Q) ℓ)
    (t : ℝ) :
    regulatorRunState est a ha κ hκ init e t =
      ((e.timestamps.filter (· < t)).sort (· ≤ ·)).foldl
        (regulatorStep est a ha κ hκ e) init := by rfl

/-- For `t ≤ 0`, no timestamp of `e` precedes `t`, so `regulatorRunState` equals `init`. -/
@[simp] lemma regulatorRunState_of_le_zero {S Q : Type u} (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) (init : RegulatorState) {ℓ : ℝ≥0}
    (e : EventStream (IndexedEventProd S Q) ℓ) {t : ℝ} (ht : t ≤ 0) :
    regulatorRunState est a ha κ hκ init e t = init := by
  have hempty : e.timestamps.filter (· < t) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact fun hx ↦ not_lt_of_ge (le_trans ht (e.zero_le_of_mem hx))
  rw [regulatorRunState_def, hempty, Finset.sort_empty, List.foldl_nil]

lemma regulatorRunState_zero {S Q : Type u} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (init : RegulatorState) {ℓ : ℝ≥0} (e : EventStream (IndexedEventProd S Q) ℓ) :
    regulatorRunState est a ha κ hκ init e 0 = init :=
  regulatorRunState_of_le_zero est a ha κ hκ init e le_rfl

private lemma sort_strictMono_getElem_hr {T : Finset ℝ} {i j : ℕ}
    (hi : i < (T.sort (· ≤ ·)).length) (hj : j < (T.sort (· ≤ ·)).length) (hij : i < j) :
    (T.sort (· ≤ ·))[i] < (T.sort (· ≤ ·))[j] :=
  lt_of_le_of_ne ((List.pairwise_iff_getElem.mp (T.pairwise_sort (· ≤ ·))) i j hi hj hij)
    ((List.pairwise_iff_getElem.mp (T.sort_nodup (· ≤ ·))) i j hi hj hij)

private lemma sort_idx_lt_of_lt_hr {T : Finset ℝ} {i j : ℕ}
    (hi : i < (T.sort (· ≤ ·)).length) (hj : j < (T.sort (· ≤ ·)).length)
    (h : (T.sort (· ≤ ·))[i] < (T.sort (· ≤ ·))[j]) : i < j := by
  by_contra hji; push Not at hji; rcases eq_or_lt_of_le hji with rfl | hlt
  · exact lt_irrefl _ h
  · exact absurd (sort_strictMono_getElem_hr hj hi hlt) (not_lt.mpr h.le)

private lemma sort_filter_split_hr {T : Finset ℝ} {a b : ℝ} (hab : a ≤ b) :
    (T.filter (· < b)).sort (· ≤ ·) =
      (T.filter (· < a)).sort (· ≤ ·) ++ (T.filter (fun t ↦ a ≤ t ∧ t < b)).sort (· ≤ ·) := by
  let L₁ := (T.filter (· < a)).sort (· ≤ ·)
  let L₂ := (T.filter (fun t ↦ a ≤ t ∧ t < b)).sort (· ≤ ·)
  have hlt (x y : ℝ) (hx : x ∈ L₁) (hy : y ∈ L₂) : x < y := by
    have h1 := (Finset.mem_filter.mp ((T.filter _).mem_sort (· ≤ ·) |>.mp hx)).2
    have h2 := (Finset.mem_filter.mp ((T.filter _).mem_sort (· ≤ ·) |>.mp hy)).2.1; linarith
  have hfin : (L₁ ++ L₂).toFinset = T.filter (· < b) := by
    ext x; simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, Finset.mem_sort,
      Finset.mem_filter, L₁, L₂]
    exact ⟨fun h ↦ h.elim (fun ⟨hx, ha⟩ ↦ ⟨hx, lt_of_lt_of_le ha hab⟩) fun ⟨hx, _, hb⟩ ↦ ⟨hx, hb⟩,
      fun ⟨hx, hb⟩ ↦ (lt_or_ge x a).elim (fun ha ↦ Or.inl ⟨hx, ha⟩) fun ha ↦ Or.inr ⟨hx, ha, hb⟩⟩
  have hsort := (List.toFinset_sort (· ≤ ·) (List.nodup_append.mpr ⟨Finset.sort_nodup _ _,
    Finset.sort_nodup _ _, fun x hx y hy ↦ ne_of_lt (hlt x y hx hy)⟩)).mpr
    (List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _,
      fun x hx y hy ↦ (hlt x y hx hy).le⟩)
  rwa [hfin] at hsort

private lemma sort_map_add_hr (T₁ T₂ : Finset ℝ) (c : ℝ)
    (hmap : T₁.map ⟨(· + c), add_left_injective c⟩ = T₂) :
    (T₁.sort (· ≤ ·)).map (· + c) = T₂.sort (· ≤ ·) := by
  rw [← hmap]; exact Finset.map_sort ⟨(· + c), add_left_injective c⟩ T₁ (· ≤ ·) (· ≤ ·)
    fun _ _ _ _ ↦ (add_le_add_iff_right c).symm

private lemma foldl_regulatorStep_shift_hr {S Q : Type u} (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) (c : ℝ) {ℓ₁ ℓ₂ : ℝ≥0}
    (e₁ : EventStream (IndexedEventProd S Q) ℓ₁)
    (e₂ : EventStream (IndexedEventProd S Q) ℓ₂)
    (hval : ∀ (t : ℝ) (ht : t ∈ e₁.timestamps),
      ∃ htc : t + c ∈ e₂.timestamps, e₂.val (t + c) htc = e₁.val t ht)
    (L : List ℝ) (hL : ∀ t ∈ L, t ∈ e₁.timestamps) (x : RegulatorState) :
    (L.map (· + c)).foldl (regulatorStep est a ha κ hκ e₂) (x.1 + c, x.2) =
      ((L.foldl (regulatorStep est a ha κ hκ e₁) x).1 + c,
        (L.foldl (regulatorStep est a ha κ hκ e₁) x).2) := by
  induction L generalizing x with
  | nil => rfl
  | cons u us ih =>
    have hu : u ∈ e₁.timestamps := hL u List.mem_cons_self; obtain ⟨huc, hveq⟩ := hval u hu
    simp only [List.map_cons, List.foldl_cons, regulatorStep_of_mem est a ha κ hκ e₂ _ huc, hveq,
      regulatorStepUpd_shift est ⟨a, ha⟩ ⟨κ, hκ⟩ (e₁.val u hu) u c x,
      regulatorStep_of_mem est a ha κ hκ e₁ x hu]
    exact ih (fun t ht ↦ hL t (List.mem_cons_of_mem u ht)) _

/-- Semigroup restriction law for `regulatorRunState`. -/
theorem regulatorRunState_restrict {S Q : Type u} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (init : RegulatorState) {ℓ ℓ' : ℝ≥0} (α : ℝ≥0) (hα : α + ℓ' ≤ ℓ)
    (e : EventStream (IndexedEventProd S Q) ℓ) (t' : IntervalSubtype ℓ') :
    let r := regulatorRunState est a ha κ hκ init e (α : ℝ)
    regulatorRunState est a ha κ hκ (r.1 - (α : ℝ), r.2) (e.restrict α hα) t'.1 =
      ((regulatorRunState est a ha κ hκ init e ((α : ℝ) + t'.1)).1 - (α : ℝ),
        (regulatorRunState est a ha κ hκ init e ((α : ℝ) + t'.1)).2) := by
  intro r
  have hf_map : ((e.restrict α hα).timestamps.filter (· < t'.1)).map
      ⟨(· + (α : ℝ)), add_left_injective (α : ℝ)⟩ =
      e.timestamps.filter (fun t ↦ (α : ℝ) ≤ t ∧ t < (α : ℝ) + t'.1) := by
    ext y; simp only [Finset.mem_map, Finset.mem_filter, EventStream.mem_restrict_timestamps,
      Set.mem_Icc, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, ⟨⟨_, hua⟩, hut'⟩, huy⟩ ↦ huy ▸ ⟨hua, by linarith, by linarith⟩,
      fun ⟨hyT, hay, hyb⟩ ↦ ⟨y - (α : ℝ), ⟨⟨⟨by linarith, by linarith [t'.2.2]⟩,
        by simpa [sub_add_cancel] using hyT⟩, by linarith⟩, by ring⟩⟩
  have hfold := foldl_regulatorStep_shift_hr est a ha κ hκ (α : ℝ) (e.restrict α hα) e
    (fun u hu ↦ ⟨((EventStream.mem_restrict_timestamps α hα e u).mp hu).2,
      (EventStream.restrict_val α hα e u hu).symm⟩)
    (((e.restrict α hα).timestamps.filter (· < t'.1)).sort (· ≤ ·))
    (fun t ht ↦ (Finset.mem_filter.mp (((e.restrict α hα).timestamps.filter _).mem_sort _
      |>.mp ht)).1) (r.1 - (α : ℝ), r.2)
  rw [sort_map_add_hr _ _ (α : ℝ) hf_map,
    show ((r.1 - (α : ℝ), r.2).1 + (α : ℝ), (r.1 - (α : ℝ), r.2).2) = r from
      _root_.Prod.ext (by dsimp; ring) rfl] at hfold
  rw [regulatorRunState_def, show regulatorRunState est a ha κ hκ init e ((α : ℝ) + t'.1) =
      ((e.timestamps.filter (fun t ↦ (α : ℝ) ≤ t ∧ t < (α : ℝ) + t'.1)).sort (· ≤ ·)).foldl
        (regulatorStep est a ha κ hκ e) r by
    rw [regulatorRunState_def, show r = regulatorRunState est a ha κ hκ init e (α : ℝ) from rfl,
      regulatorRunState_def, ← List.foldl_append,
      ← sort_filter_split_hr (by linarith [t'.2.1] : (α : ℝ) ≤ (α : ℝ) + t'.1)]]
  exact _root_.Prod.ext (by linarith [congrArg Prod.fst hfold]) (congrArg Prod.snd hfold).symm

private lemma regulatorRunState_glue_left {S Q : Type u} (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) (init : RegulatorState) {ℓ ℓ' : ℝ≥0}
    (e₁ : EventStream (IndexedEventProd S Q) ℓ)
    (e₂ : EventStream (IndexedEventProd S Q) ℓ')
    (hcompat : (eventPresheaf (IndexedEventProd S Q)).Compatible e₁ e₂)
    {t : ℝ} (ht : t ≤ (ℓ : ℝ)) :
    regulatorRunState est a ha κ hκ init (e₁.glue e₂ hcompat) t =
      regulatorRunState est a ha κ hκ init e₁ t := by
  have hfilt : (e₁.glue e₂ hcompat).timestamps.filter (· < t) = e₁.timestamps.filter (· < t) := by
    ext x; simp only [Finset.mem_filter, EventStream.mem_glue_timestamps]
    exact ⟨fun ⟨hx, hxt⟩ ↦ ⟨hx.elim _root_.id (fun hx₂ ↦ by linarith [e₂.zero_le_of_mem hx₂]),
      hxt⟩, fun ⟨hx₁, hxt⟩ ↦ ⟨Or.inl hx₁, hxt⟩⟩
  rw [regulatorRunState_def, regulatorRunState_def, hfilt]
  suffices h : ∀ (L : List ℝ) (hL : ∀ x ∈ L, x ∈ e₁.timestamps) (s : RegulatorState),
      L.foldl (regulatorStep est a ha κ hκ (e₁.glue e₂ hcompat)) s =
        L.foldl (regulatorStep est a ha κ hκ e₁) s
    from h _ (fun x hx ↦ (Finset.mem_filter.mp ((e₁.timestamps.filter _).mem_sort _ |>.mp hx)).1)
      init
  intro L hL s; induction L generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have hx₁ : x ∈ e₁.timestamps := hL x List.mem_cons_self
    have hxg := (EventStream.mem_glue_timestamps e₁ e₂ hcompat x).mpr (Or.inl hx₁)
    simp only [List.foldl_cons, regulatorStep_of_mem est a ha κ hκ (e₁.glue e₂ hcompat) s hxg,
      EventStream.glue_val_left e₁ e₂ hcompat hx₁, regulatorStep_of_mem est a ha κ hκ e₁ s hx₁]
    exact ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy)) _

/-- Time-shift equivariance of `regulatorRunState`. -/
theorem regulatorRunState_shift {S Q : Type u} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (c : ℝ) (init : RegulatorState) {ℓ₁ ℓ₂ : ℝ≥0}
    (e₁ : EventStream (IndexedEventProd S Q) ℓ₁) (e₂ : EventStream (IndexedEventProd S Q) ℓ₂)
    (hts : e₂.timestamps = e₁.timestamps.image (· + c))
    (hval : ∀ (t : ℝ) (ht : t ∈ e₁.timestamps) (htc : t + c ∈ e₂.timestamps),
      e₂.val (t + c) htc = e₁.val t ht) (t : ℝ) :
    regulatorRunState est a ha κ hκ (init.1 + c, init.2) e₂ (t + c) =
      ((regulatorRunState est a ha κ hκ init e₁ t).1 + c,
        (regulatorRunState est a ha κ hκ init e₁ t).2) := by
  have hf_map : (e₁.timestamps.filter (· < t)).map ⟨(· + c), add_left_injective c⟩ =
      e₂.timestamps.filter (· < t + c) := by
    ext y; simp only [Finset.mem_map, Finset.mem_filter, hts, Finset.mem_image,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, ⟨hu₁, hut⟩, huy⟩ ↦ ⟨⟨u, hu₁, huy⟩, by linarith⟩,
      fun ⟨⟨u, hu₁, huy⟩, huc⟩ ↦ ⟨u, ⟨hu₁, by linarith⟩, huy⟩⟩
  rw [regulatorRunState_def, regulatorRunState_def, ← sort_map_add_hr _ _ c hf_map]
  refine foldl_regulatorStep_shift_hr est a ha κ hκ c e₁ e₂ (fun u hu ↦ ?_) _ (fun u hu ↦ ?_) init
  · have huc : u + c ∈ e₂.timestamps := hts ▸ Finset.mem_image_of_mem _ hu
    exact ⟨huc, hval u hu huc⟩
  · exact (Finset.mem_filter.mp ((e₁.timestamps.filter _).mem_sort _ |>.mp hu)).1

/-- A length-`ℓ` section of the faithful heading regulator sheaf, storing the entering initial
state `init : ℝ × ℝ` together with the input multi-pixel event stream `input`. -/
@[ext] structure RegulatorSection (S Q : Type) (ℓ : ℝ≥0) : Type where
  /-- State `(lastTime, stat)` entering `[0, ℓ]` just before `t = 0`. -/
  init : RegulatorState
  /-- Input event stream over `[0, ℓ]` valued in `IndexedEventProd S Q`. -/
  input : EventStream (IndexedEventProd S Q) ℓ

/-- Phase-shifted restriction of a `RegulatorSection S Q ℓ` along `Ph_α : ⟨ℓ'⟩ ⟶ ⟨ℓ⟩`. -/
@[expose] noncomputable def regulatorRestrict {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) {ℓ ℓ' : ℝ≥0} (α : ℝ≥0) (hα : α + ℓ' ≤ ℓ) (d : RegulatorSection S Q ℓ) :
    RegulatorSection S Q ℓ' where
  init := let r := regulatorRunState est a ha κ hκ d.init d.input (α : ℝ); (r.1 - (α : ℝ), r.2)
  input := d.input.restrict α hα

lemma regulatorRestrict_def {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ)
    {ℓ ℓ' : ℝ≥0} (α : ℝ≥0) (hα : α + ℓ' ≤ ℓ) (d : RegulatorSection S Q ℓ) :
    regulatorRestrict est a ha κ hκ α hα d =
      ⟨let r := regulatorRunState est a ha κ hκ d.init d.input (α : ℝ); (r.1 - (α : ℝ), r.2),
        d.input.restrict α hα⟩ := by rfl

@[simp] lemma regulatorRestrict_init {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) {ℓ ℓ' : ℝ≥0} (α : ℝ≥0) (hα : α + ℓ' ≤ ℓ) (d : RegulatorSection S Q ℓ) :
    (regulatorRestrict est a ha κ hκ α hα d).init =
      let r := regulatorRunState est a ha κ hκ d.init d.input (α : ℝ); (r.1 - (α : ℝ), r.2) := by
        rfl

@[simp] lemma regulatorRestrict_input {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) {ℓ ℓ' : ℝ≥0} (α : ℝ≥0) (hα : α + ℓ' ≤ ℓ) (d : RegulatorSection S Q ℓ) :
    (regulatorRestrict est a ha κ hκ α hα d).input = d.input.restrict α hα := by rfl

/-- The faithful `IntervalCat`-presheaf for the heading regulator. -/
@[expose] noncomputable def regulatorPresheaf (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) : IntPresheaf.{0} where
  obj x := RegulatorSection S Q x.unop.length
  map f := ↾fun d ↦
    regulatorRestrict est a ha κ hκ (IntervalHom.phase f.unop) (IntervalHom.le f.unop) d
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro d; apply RegulatorSection.ext
    · simp [regulatorRestrict]
    · exact EventStream.restrict_zero_self _ d.input
  map_comp {x y z} f g := by
    apply ConcreteCategory.hom_ext; intro d; let d' : RegulatorSection S Q x.unop.length := d
    have hle : (IntervalHom.phase g.unop : ℝ) + (z.unop.length : ℝ) ≤ (y.unop.length : ℝ) := by
      exact_mod_cast IntervalHom.le g.unop
    let t' : IntervalSubtype y.unop.length :=
      ⟨(IntervalHom.phase g.unop : ℝ), (IntervalHom.phase g.unop).coe_nonneg,
        by linarith [z.unop.length.coe_nonneg]⟩
    have hres := regulatorRunState_restrict est a ha κ hκ d'.init (IntervalHom.phase f.unop)
      (IntervalHom.le f.unop) d'.input t'
    apply RegulatorSection.ext
    · change (regulatorRestrict est a ha κ hκ (IntervalHom.phase (f ≫ g).unop)
          (IntervalHom.le (f ≫ g).unop) d').init =
        (regulatorRestrict est a ha κ hκ (IntervalHom.phase g.unop) (IntervalHom.le g.unop)
          (regulatorRestrict est a ha κ hκ (IntervalHom.phase f.unop)
            (IntervalHom.le f.unop) d')).init
      simp only [regulatorRestrict_init, regulatorRestrict_input]
      rw [show ((f ≫ g).unop.phase : ℝ) = (f.unop.phase : ℝ) + (g.unop.phase : ℝ) by
        simp [add_comm], hres]
      exact _root_.Prod.ext (by ring) rfl
    · exact (EventStream.restrict_restrict _ _ _ _ d'.input).symm

@[simp] lemma regulatorPresheaf_obj (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (x : IntervalCatᵒᵖ) :
    (regulatorPresheaf S Q est a ha κ hκ).obj x = RegulatorSection S Q x.unop.length := by rfl

@[simp] lemma regulatorPresheaf_map_apply (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) {x y : IntervalCatᵒᵖ} (f : x ⟶ y) (d : RegulatorSection S Q x.unop.length) :
    (regulatorPresheaf S Q est a ha κ hκ).map f d =
      regulatorRestrict est a ha κ hκ (IntervalHom.phase f.unop) (IntervalHom.le f.unop) d := by rfl

/-- The faithful heading regulator presheaf `regulatorPresheaf` is an `IntervalCat`-sheaf. -/
instance instIsIntSheafRegulatorPresheaf (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) : IsIntSheaf (regulatorPresheaf S Q est a ha κ hκ) where
  existsUnique_glue {ℓ ℓ' p₁ p₂} hcompat := by
    let p₁' : RegulatorSection S Q ℓ := p₁; let p₂' : RegulatorSection S Q ℓ' := p₂
    have hcompat_sec : regulatorRestrict est a ha κ hκ ℓ (le_of_eq (add_zero ℓ)) p₁' =
        regulatorRestrict est a ha κ hκ 0 (by simp) p₂' := hcompat
    have hinit : let r := regulatorRunState est a ha κ hκ p₁'.init p₁'.input (ℓ : ℝ)
        (r.1 - (ℓ : ℝ), r.2) = p₂'.init := by
      simpa [regulatorRestrict] using congrArg RegulatorSection.init hcompat_sec
    have hcompE : (eventPresheaf (IndexedEventProd S Q)).Compatible p₁'.input p₂'.input :=
      (eventPresheaf_map_apply (IndexedEventProd S Q) (IntervalHom.rightEnd ℓ).op p₁'.input).trans
        ((congrArg RegulatorSection.input hcompat_sec).trans (eventPresheaf_map_apply
          (IndexedEventProd S Q) (IntervalHom.leftEnd ℓ').op p₂'.input).symm)
    let q : RegulatorSection S Q (ℓ + ℓ') := ⟨p₁'.init, p₁'.input.glue p₂'.input hcompE⟩
    refine ⟨q, ⟨?_, ?_⟩, fun q' ⟨hq'l, hq'r⟩ ↦ ?_⟩
    · change regulatorRestrict est a ha κ hκ 0 (by simp) q = p₁'
      apply RegulatorSection.ext <;> simp [q]
    · change regulatorRestrict est a ha κ hκ ℓ (by simp) q = p₂'; apply RegulatorSection.ext
      · simp only [regulatorRestrict_init, q]
        rwa [regulatorRunState_glue_left est a ha κ hκ p₁'.init p₁'.input p₂'.input hcompE le_rfl]
      · simp [q]
    · let q'' : RegulatorSection S Q (ℓ + ℓ') := q'
      have hq'l_sec : regulatorRestrict est a ha κ hκ 0 (by simp) q'' = p₁' := hq'l
      have hq'r_sec : regulatorRestrict est a ha κ hκ ℓ (by simp) q'' = p₂' := hq'r
      have hglue_eq := (eventSheaf (IndexedEventProd S Q)).glue_unique hcompE
        ((eventPresheaf_map_apply _ _ _).trans (p₁'.input.glue_restrict_left p₂'.input hcompE))
        ((eventPresheaf_map_apply _ _ _).trans (p₁'.input.glue_restrict_right p₂'.input hcompE))
      exact RegulatorSection.ext
        (by simpa [regulatorRestrict] using congrArg RegulatorSection.init hq'l_sec)
        (((eventSheaf (IndexedEventProd S Q)).glue_unique hcompE
          ((eventPresheaf_map_apply _ _ _).trans (congrArg RegulatorSection.input hq'l_sec))
          ((eventPresheaf_map_apply _ _ _).trans (congrArg RegulatorSection.input hq'r_sec))).trans
          hglue_eq.symm)

/-- The faithful `IntervalCat`-sheaf for the heading regulator. -/
@[expose] noncomputable def regulatorSheaf (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) : IntSheaf.{0} :=
  IntSheaf.mk (regulatorPresheaf S Q est a ha κ hκ)

lemma regulatorSheaf_def (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    regulatorSheaf S Q est a ha κ hκ = IntSheaf.mk (regulatorPresheaf S Q est a ha κ hκ) := by rfl

@[simp] lemma regulatorSheaf_obj_obj (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (x : IntervalCatᵒᵖ) :
    (regulatorSheaf S Q est a ha κ hκ).obj.obj x = RegulatorSection S Q x.unop.length := by rfl

section NaiveRegulatorCounterexample

private lemma eventStream_val_eq_of_eq_hr {A : Type} {ℓ : ℝ≥0} {e₁ e₂ : EventStream A ℓ}
    (h : e₁ = e₂) {t : ℝ} (h₁ : t ∈ e₁.timestamps) (h₂ : t ∈ e₂.timestamps) :
    e₁.val t h₁ = e₂.val t h₂ := by subst h; rfl

private lemma map_restrict_val_hr {A B : Type} (f : A → B) {ℓ ℓ' : ℝ≥0} (α : ℝ≥0)
    (hα : α + ℓ' ≤ ℓ) (e : EventStream A ℓ) {t : ℝ}
    (ht' : t ∈ ((e.restrict α hα).map f).timestamps) (ht : t ∈ (e.restrict α hα).timestamps)
    (hm : t + (α : ℝ) ∈ e.timestamps) :
    ((e.restrict α hα).map f).val t ht' = f (e.val (t + (α : ℝ)) hm) :=
  (eventStream_val_eq_of_eq_hr (EventStream.map_def f (e.restrict α hα)) ht' ht).trans
    (congrArg f ((EventStream.restrict_val α hα e t ht).trans (e.val_congr rfl)))

/-- The literal un-anchored transition predicate from `chapters/40_examples.tex` lines 122–126
on `(IndexedEventProd S Q × RegulatorState)` streams. -/
def IsNaiveRegulatorValidStream {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) {ℓ : ℝ≥0} (e : EventStream (IndexedEventProd S Q × RegulatorState) ℓ) : Prop :=
  let L := e.timestamps.sort (· ≤ ·)
  ∀ (i : ℕ) (h1 : i < L.length) (h2 : i + 1 < L.length),
    (e.val L[i + 1] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h2))).2 =
      regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩
        (e.val L[i + 1] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h2))).1 L[i + 1]
        (e.val L[i] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h1))).2

lemma isNaiveRegulatorValidStream_def {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) {ℓ : ℝ≥0} (e : EventStream (IndexedEventProd S Q × RegulatorState) ℓ) :
    IsNaiveRegulatorValidStream est a ha κ hκ e = (let L := e.timestamps.sort (· ≤ ·)
      ∀ (i : ℕ) (h1 : i < L.length) (h2 : i + 1 < L.length),
        (e.val L[i + 1] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h2))).2 =
          regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩
            (e.val L[i + 1] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h2))).1 L[i + 1]
            (e.val L[i] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h1))).2) := by rfl

/-- Equivalent adjacent-timestamp formulation of `IsNaiveRegulatorValidStream`. -/
theorem isNaiveRegulatorValidStream_iff_adjacent {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) {ℓ : ℝ≥0}
    (e : EventStream (IndexedEventProd S Q × RegulatorState) ℓ) :
    IsNaiveRegulatorValidStream est a ha κ hκ e ↔
      ∀ (t₁ : ℝ) (h₁ : t₁ ∈ e.timestamps) (t₂ : ℝ) (h₂ : t₂ ∈ e.timestamps),
        t₁ < t₂ → (∀ t ∈ e.timestamps, ¬ (t₁ < t ∧ t < t₂)) →
        (e.val t₂ h₂).2 =
          regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩ (e.val t₂ h₂).1 t₂ (e.val t₁ h₁).2 := by
  let L := e.timestamps.sort (· ≤ ·); rw [isNaiveRegulatorValidStream_def]; dsimp only; constructor
  · intro hval t₁ ht₁ t₂ ht₂ ht₁₂ hgap
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp ((e.timestamps.mem_sort (· ≤ ·)).mpr ht₁)
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp ((e.timestamps.mem_sort (· ≤ ·)).mpr ht₂)
    have hij : i < j := sort_idx_lt_of_lt_hr hi hj (hi_eq.symm ▸ hj_eq.symm ▸ ht₁₂)
    have hj_succ : j = i + 1 := by
      by_contra hne; have hmid : i + 1 < j := by omega
      exact hgap L[i + 1] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem (lt_trans hmid hj)))
        ⟨hi_eq ▸ sort_strictMono_getElem_hr hi (lt_trans hmid hj) (by omega),
          hj_eq ▸ sort_strictMono_getElem_hr (lt_trans hmid hj) hj hmid⟩
    subst hj_succ
    have hL1 := (e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hL2 := (e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
    have heq2 : e.val t₂ ht₂ = e.val L[i + 1] hL2 := e.val_congr hj_eq.symm
    have heq1 : e.val L[i] hL1 = e.val t₁ ht₁ := e.val_congr hi_eq
    calc (e.val t₂ ht₂).2 = (e.val L[i + 1] hL2).2 := congrArg Prod.snd heq2
      _ = regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩ (e.val L[i + 1] hL2).1 L[i + 1]
          (e.val L[i] hL1).2 :=
        hval i hi hj
      _ = regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩ (e.val t₂ ht₂).1 t₂ (e.val t₁ ht₁).2 := by
        rw [congrArg Prod.fst heq2.symm, hj_eq, congrArg Prod.snd heq1]
  · intro hadj i h1 h2
    refine hadj L[i] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h1))
      L[i + 1] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h2))
      (sort_strictMono_getElem_hr h1 h2 (by omega)) fun t ht ⟨ht1, ht2⟩ ↦ ?_
    obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp ((e.timestamps.mem_sort (· ≤ ·)).mpr ht)
    have := sort_idx_lt_of_lt_hr h1 hk (hk_eq.symm ▸ ht1)
    have := sort_idx_lt_of_lt_hr hk h2 (hk_eq.symm ▸ ht2); omega

/-- Restriction with state-timestamp shift preserves `IsNaiveRegulatorValidStream`. -/
lemma IsNaiveRegulatorValidStream.restrict {S Q : Type} {est : S → ℝ} {a : ℝ} {ha : 0 < a}
    {κ : ℝ} {hκ : 0 < κ} {ℓ ℓ' : ℝ≥0} (α : ℝ≥0) (hα : α + ℓ' ≤ ℓ)
    {e : EventStream (IndexedEventProd S Q × RegulatorState) ℓ}
    (he : IsNaiveRegulatorValidStream est a ha κ hκ e) :
    IsNaiveRegulatorValidStream est a ha κ hκ
      ((e.restrict α hα).map fun px ↦ (px.1, (px.2.1 - (α : ℝ), px.2.2))) := by
  let sh : IndexedEventProd S Q × RegulatorState → IndexedEventProd S Q × RegulatorState :=
    fun px ↦ (px.1, (px.2.1 - (α : ℝ), px.2.2))
  change IsNaiveRegulatorValidStream est a ha κ hκ ((e.restrict α hα).map sh)
  rw [isNaiveRegulatorValidStream_iff_adjacent] at he ⊢; intro t₁ ht₁ t₂ ht₂ ht₁₂ hgap
  have ht₁' : t₁ ∈ (e.restrict α hα).timestamps := by simpa using ht₁
  have ht₂' : t₂ ∈ (e.restrict α hα).timestamps := by simpa using ht₂
  have hm₁ := (EventStream.mem_restrict_timestamps α hα e t₁).mp ht₁'
  have hm₂ := (EventStream.mem_restrict_timestamps α hα e t₂).mp ht₂'
  have h1 := he (t₁ + (α : ℝ)) hm₁.2 (t₂ + (α : ℝ)) hm₂.2 (by linarith) fun t ht ⟨hgt, hlt⟩ ↦ by
    have hm : t - (α : ℝ) ∈ ((e.restrict α hα).map sh).timestamps := by
      rw [EventStream.map_timestamps, EventStream.mem_restrict_timestamps, Set.mem_Icc]
      exact ⟨⟨by linarith [hm₁.1.1], by linarith [hm₂.1.2]⟩, by simpa [sub_add_cancel] using ht⟩
    exact hgap (t - (α : ℝ)) hm ⟨by linarith, by linarith⟩
  rw [map_restrict_val_hr sh α hα e ht₁ ht₁' hm₁.2, map_restrict_val_hr sh α hα e ht₂ ht₂' hm₂.2]
  have hstep := regulatorStepUpd_sub_shift est ⟨a, ha⟩ ⟨κ, hκ⟩
    (e.val (t₂ + (α : ℝ)) hm₂.2).1 t₂ (α : ℝ) (e.val (t₁ + (α : ℝ)) hm₁.2).2
  rw [add_comm (α : ℝ) t₂] at hstep; dsimp only [sh]; rw [hstep, ← h1]

/-- The literal un-anchored presheaf from `chapters/40_examples.tex` lines 122–126, storing
valid `(IndexedEventProd S Q × RegulatorState)` streams without an entering `init` state. -/
@[expose] noncomputable def naiveRegulatorPresheaf (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) : IntPresheaf.{0} where
  obj x := { e : EventStream (IndexedEventProd S Q × RegulatorState) x.unop.length //
    IsNaiveRegulatorValidStream est a ha κ hκ e }
  map f := ↾fun e ↦ ⟨(e.1.restrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop)).map
      (fun px ↦ (px.1, (px.2.1 - (IntervalHom.phase f.unop : ℝ), px.2.2))), e.2.restrict _ _⟩
  map_id x := by
    apply ConcreteCategory.hom_ext; intro e; apply Subtype.ext
    have hid : (fun px : IndexedEventProd S Q × RegulatorState ↦
        (px.1, (px.2.1 - ((IntervalHom.phase (𝟙 x).unop : ℝ≥0) : ℝ), px.2.2))) = _root_.id := by
      funext px; cases px; simp
    change (e.1.restrict _ _).map _ = e.1
    rw [hid, EventStream.map_id]; exact EventStream.restrict_zero_self _ e.1
  map_comp {x y z} f g := by
    apply ConcreteCategory.hom_ext; intro e; apply Subtype.ext
    let e' : EventStream (IndexedEventProd S Q × RegulatorState) x.unop.length := e.1
    let sh (α : ℝ) (px : IndexedEventProd S Q × RegulatorState) := (px.1, (px.2.1 - α, px.2.2))
    change (e'.restrict (IntervalHom.phase (f ≫ g).unop) (IntervalHom.le (f ≫ g).unop)).map
        (sh (IntervalHom.phase (f ≫ g).unop : ℝ)) =
      (((e'.restrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop)).map
          (sh (IntervalHom.phase f.unop : ℝ))).restrict
        (IntervalHom.phase g.unop) (IntervalHom.le g.unop)).map
        (sh (IntervalHom.phase g.unop : ℝ))
    have hle : (IntervalHom.phase g.unop : ℝ) + (z.unop.length : ℝ) ≤ (y.unop.length : ℝ) := by
      exact_mod_cast IntervalHom.le g.unop
    apply EventStream.ext
    · ext t; simp only [EventStream.map_timestamps, EventStream.mem_restrict_timestamps,
        Set.mem_Icc, unop_comp, IntervalHom.comp_phase_cat, NNReal.coe_add]
      exact ⟨fun ⟨⟨h0, hz⟩, ht⟩ ↦ ⟨⟨h0, hz⟩, ⟨by linarith [(IntervalHom.phase g.unop).coe_nonneg],
        by linarith⟩, by rw [← add_assoc] at ht; exact ht⟩,
        fun ⟨⟨h0, hz⟩, _, ht⟩ ↦ ⟨⟨h0, hz⟩, by rw [add_assoc] at ht; exact ht⟩⟩
    · intro t h₁ h₂
      have hr12 : t ∈ (e'.restrict (IntervalHom.phase (f ≫ g).unop)
          (IntervalHom.le (f ≫ g).unop)).timestamps := by simpa using h₁
      have hr2 : t ∈ (((e'.restrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop)).map
          (sh (IntervalHom.phase f.unop : ℝ))).restrict
          (IntervalHom.phase g.unop) (IntervalHom.le g.unop)).timestamps := by simpa using h₂
      have hm1_map := ((EventStream.mem_restrict_timestamps _ _ _ t).mp hr2).2
      have hr1 : t + (IntervalHom.phase g.unop : ℝ) ∈
          (e'.restrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop)).timestamps := by
        simpa using hm1_map
      have hm12 := ((EventStream.mem_restrict_timestamps _ _ e' t).mp hr12).2
      have hm1 := ((EventStream.mem_restrict_timestamps _ _ e' _).mp hr1).2
      rw [map_restrict_val_hr _ _ _ e' h₁ hr12 hm12, map_restrict_val_hr _ _ _ _ h₂ hr2 hm1_map,
        map_restrict_val_hr _ _ _ e' hm1_map hr1 hm1,
        e'.val_congr (h₁ := hm12) (h₂ := hm1) (by simp [unop_comp, add_assoc])]
      exact _root_.Prod.ext rfl (_root_.Prod.ext (by simp [sh, unop_comp]; ring) rfl)

@[simp] lemma naiveRegulatorPresheaf_obj (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (x : IntervalCatᵒᵖ) :
    (naiveRegulatorPresheaf S Q est a ha κ hκ).obj x =
      { e : EventStream (IndexedEventProd S Q × RegulatorState) x.unop.length //
        IsNaiveRegulatorValidStream est a ha κ hκ e } := by rfl

@[simp] lemma naiveRegulatorPresheaf_map_val (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (e : (naiveRegulatorPresheaf S Q est a ha κ hκ).obj x) :
    ((naiveRegulatorPresheaf S Q est a ha κ hκ).map f e).1 =
      (e.1.restrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop)).map
        (fun px ↦ (px.1, (px.2.1 - (IntervalHom.phase f.unop : ℝ), px.2.2))) := by rfl

/-- Erratum witness: `naiveRegulatorPresheaf` is not an `IntervalCat`-sheaf whenever `S` and `Q`
are nonempty. Two compatible length-`1` sections at `0` and `1` fail to glue on `[0, 2]`. -/
theorem not_isIntSheaf_naiveRegulatorPresheaf (S Q : Type) [Nonempty S] [Nonempty Q]
    (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    ¬ IsIntSheaf (naiveRegulatorPresheaf S Q est a ha κ hκ) := by
  intro hsh; obtain ⟨s₀⟩ := ‹Nonempty S›; obtain ⟨q₀⟩ := ‹Nonempty Q›
  let p₀ : IndexedEventProd S Q := ⟨{s₀}, Finset.singleton_nonempty s₀, fun _ _ ↦ q₀⟩
  let y : RegulatorState := regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩ p₀ 2 (0, 0)
  let sh (α : ℝ) (px : IndexedEventProd S Q × RegulatorState) := (px.1, (px.2.1 - α, px.2.2))
  let e₁ : EventStream (IndexedEventProd S Q × RegulatorState) 1 :=
    EventStream.singleton 0 (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) (p₀, (0, 0))
  let e₂ : EventStream (IndexedEventProd S Q × RegulatorState) 1 :=
    EventStream.singleton 1 (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) (p₀, (1, y.2 + 1))
  have hv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ))
      (v : IndexedEventProd S Q × RegulatorState) :
      IsNaiveRegulatorValidStream est a ha κ hκ (EventStream.singleton (ℓ := 1) t ht v) := by
    rw [isNaiveRegulatorValidStream_iff_adjacent]; intro _ h₁ _ h₂ _ _
    simp only [EventStream.mem_singleton_timestamps] at h₁ h₂; linarith
  let p₁ : (naiveRegulatorPresheaf S Q est a ha κ hκ).obj (op (IntervalCat.mk 1)) :=
    ⟨e₁, hv _ _ _⟩
  let p₂ : (naiveRegulatorPresheaf S Q est a ha κ hκ).obj (op (IntervalCat.mk 1)) :=
    ⟨e₂, hv _ _ _⟩
  have hcompat : (naiveRegulatorPresheaf S Q est a ha κ hκ).Compatible p₁ p₂ := by
    rw [IntPresheaf.compatible_def]; apply Subtype.ext; simp only [naiveRegulatorPresheaf_map_val]
    have hre (e : EventStream (IndexedEventProd S Q × RegulatorState) 1) (α : ℝ≥0)
        (hα : α + 0 ≤ 1) (hno : ∀ t ∈ Set.Icc (0 : ℝ) 0, t + (α : ℝ) ∉ e.timestamps) :
        (e.restrict (ℓ' := 0) α hα).map (sh (α : ℝ)) = EventStream.empty _ 0 := by
      rw [EventStream.eq_empty_iff]; ext t; simp only [EventStream.map_timestamps,
        EventStream.mem_restrict_timestamps, NNReal.coe_zero, Finset.notMem_empty, iff_false,
        not_and]; exact hno t
    refine (hre e₁ 1 (by simp) fun t ht hm ↦ ?_).trans
      (hre e₂ 0 (by simp) fun t ht hm ↦ ?_).symm <;>
    · simp only [Set.Icc_self, Set.mem_singleton_iff] at ht; subst ht
      simp only [e₁, e₂, EventStream.mem_singleton_timestamps] at hm
      linarith [NNReal.coe_one, NNReal.coe_zero]
  obtain ⟨q, ⟨hql, hqr⟩, _⟩ := hsh.existsUnique_glue hcompat
  let q' : EventStream (IndexedEventProd S Q × RegulatorState) (1 + 1) := q.1
  have hql' : (q'.restrict (ℓ' := 1) 0 (by simp)).map (sh 0) = e₁ := by
    simpa [naiveRegulatorPresheaf_map_val, q', sh] using congrArg Subtype.val hql
  have hqr' : (q'.restrict (ℓ' := 1) 1 (by simp)).map (sh 1) = e₂ := by
    simpa [naiveRegulatorPresheaf_map_val, q', sh] using congrArg Subtype.val hqr
  have h0r : (0 : ℝ) ∈ ((q'.restrict (ℓ' := 1) 0 (by simp)).map (sh 0)).timestamps := by
    rw [hql']; simp [e₁]
  have h1r : (1 : ℝ) ∈ ((q'.restrict (ℓ' := 1) 1 (by simp)).map (sh 1)).timestamps := by
    rw [hqr']; simp [e₂]
  have hq0 : (0 : ℝ) ∈ q'.timestamps := by
    simpa using ((EventStream.mem_restrict_timestamps (ℓ' := 1) 0 (by simp) q' 0).mp
      (by simpa using h0r)).2
  have hq2 : (2 : ℝ) ∈ q'.timestamps := by
    have hm := ((EventStream.mem_restrict_timestamps (ℓ' := 1) 1 (by simp) q' 1).mp
      (by simpa using h1r)).2; norm_num at hm; exact hm
  have hgap : ∀ t ∈ q'.timestamps, ¬ ((0 : ℝ) < t ∧ t < 2) := by
    intro t ht ⟨ht0, ht2⟩; rcases le_or_gt t 1 with ht1 | ht1
    · have htr : t ∈ ((q'.restrict (ℓ' := 1) 0 (by simp)).map (sh 0)).timestamps := by
        rw [EventStream.map_timestamps, EventStream.mem_restrict_timestamps, Set.mem_Icc]
        exact ⟨⟨ht0.le, ht1⟩, by simpa using ht⟩
      rw [hql'] at htr; simp only [e₁, EventStream.mem_singleton_timestamps] at htr; linarith
    · have htr : t - 1 ∈ ((q'.restrict (ℓ' := 1) 1 (by simp)).map (sh 1)).timestamps := by
        rw [EventStream.map_timestamps, EventStream.mem_restrict_timestamps, Set.mem_Icc,
          NNReal.coe_one]
        exact ⟨⟨by linarith, by linarith⟩, by rw [sub_add_cancel]; exact ht⟩
      rw [hqr'] at htr; simp only [e₂, EventStream.mem_singleton_timestamps] at htr; linarith
  have hstep := (isNaiveRegulatorValidStream_iff_adjacent est a ha κ hκ q').mp q.2 0 hq0 2 hq2
    (by norm_num) hgap
  have hm0 : (0 : ℝ) + ((0 : ℝ≥0) : ℝ) ∈ q'.timestamps := by simpa using hq0
  have heq0 := (map_restrict_val_hr (sh 0) (ℓ' := 1) 0 (by simp) q' h0r (by simpa using h0r)
    hm0).symm.trans (eventStream_val_eq_of_eq_hr hql' h0r (by simp [e₁]))
  have hval0 := q'.val_congr (h₁ := hm0) (h₂ := hq0) (by simp)
  have hm2 : (1 : ℝ) + ((1 : ℝ≥0) : ℝ) ∈ q'.timestamps := by norm_num; exact hq2
  have heq2 := (map_restrict_val_hr (sh 1) (ℓ' := 1) 1 (by simp) q' h1r (by simpa using h1r)
    hm2).symm.trans (eventStream_val_eq_of_eq_hr hqr' h1r (by simp [e₂]))
  have hval2 := q'.val_congr (h₁ := hm2) (h₂ := hq2) (by norm_num)
  simp only [e₁, e₂, EventStream.singleton_val, sh] at heq0 heq2
  have hv0 : (q'.val 0 hq0).2 = (0, 0) := by
    rw [← hval0]; exact _root_.Prod.ext (by linarith [congrArg (fun z ↦ z.2.1) heq0])
      (congrArg (fun z ↦ z.2.2) heq0)
  rw [hv0, (congrArg Prod.fst hval2).symm.trans (Prod.ext_iff.mp heq2).1] at hstep
  have hsnd := (congrArg (fun z ↦ z.2.2) hval2).symm.trans (congrArg (fun z ↦ z.2.2) heq2)
  rw [congrArg Prod.snd hstep] at hsnd; dsimp only at hsnd; change y.2 = y.2 + 1 at hsnd; linarith

end NaiveRegulatorCounterexample

end RegulatorSheafSection

/-! ### 4. Heading Regulator Machine, Submap Equivalence, Causality, and Time-Shift Invariance -/

section HeadingRegulatorSystem

/-- Output event stream produced by the heading regulator on `(init, e)`. -/
noncomputable def regulatorOutputStream {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (init : RegulatorState) {ℓ : ℝ≥0} (e : EventStream (IndexedEventProd S Q) ℓ) :
    EventStream ℝ ℓ where
  timestamps := e.timestamps; timestamps_mem := e.timestamps_mem
  val t ht :=
    (regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩ (e.val t ht) t
      (regulatorRunState est a ha κ hκ init e t)).2

lemma regulatorOutputStream_def {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (init : RegulatorState) {ℓ : ℝ≥0} (e : EventStream (IndexedEventProd S Q) ℓ) :
    regulatorOutputStream est a ha κ hκ init e =
      { timestamps := e.timestamps, timestamps_mem := e.timestamps_mem, val := fun t ht ↦
        (regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩ (e.val t ht) t
          (regulatorRunState est a ha κ hκ init e t)).2 } := by rfl

@[simp] lemma regulatorOutputStream_timestamps {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) (init : RegulatorState) {ℓ : ℝ≥0}
    (e : EventStream (IndexedEventProd S Q) ℓ) :
    (regulatorOutputStream est a ha κ hκ init e).timestamps = e.timestamps := by rfl

lemma regulatorOutputStream_val {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (init : RegulatorState) {ℓ : ℝ≥0} (e : EventStream (IndexedEventProd S Q) ℓ)
    (t : ℝ) {ht' : t ∈ (regulatorOutputStream est a ha κ hκ init e).timestamps}
    (ht : t ∈ e.timestamps) :
    (regulatorOutputStream est a ha κ hκ init e).val t ht' =
      (regulatorStepUpd est ⟨a, ha⟩ ⟨κ, hκ⟩ (e.val t ht) t
        (regulatorRunState est a ha κ hκ init e t)).2 := by
  simp [regulatorOutputStream]

private lemma regulatorOutputStream_restrict {S Q : Type} (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) (init : RegulatorState) {ℓ ℓ' : ℝ≥0} (α : ℝ≥0) (hα : α + ℓ' ≤ ℓ)
    (e : EventStream (IndexedEventProd S Q) ℓ) :
    regulatorOutputStream est a ha κ hκ
        (let r := regulatorRunState est a ha κ hκ init e (α : ℝ); (r.1 - (α : ℝ), r.2))
        (e.restrict α hα) = (regulatorOutputStream est a ha κ hκ init e).restrict α hα := by
  ext t h₁ h₂
  · simp [regulatorOutputStream_timestamps, EventStream.mem_restrict_timestamps]
  · have ht1 : t ∈ (e.restrict α hα).timestamps := by simpa using h₁
    have hm := (EventStream.mem_restrict_timestamps α hα e t).mp ht1
    rw [regulatorOutputStream_val est a ha κ hκ _ (e.restrict α hα) t ht1, EventStream.restrict_val,
      EventStream.restrict_val, regulatorOutputStream_val est a ha κ hκ init e (t + (α : ℝ)) hm.2]
    have hrun := regulatorRunState_restrict est a ha κ hκ init α hα e ⟨t, hm.1⟩
    dsimp only at hrun ⊢; rw [hrun]
    have hsnd := congrArg Prod.snd (regulatorStepUpd_sub_shift est ⟨a, ha⟩ ⟨κ, hκ⟩
      (e.val (t + (α : ℝ)) hm.2) t (α : ℝ)
      (regulatorRunState est a ha κ hκ init e ((α : ℝ) + t)))
    dsimp only at hsnd; rw [hsnd, ← show t + (α : ℝ) = (α : ℝ) + t from add_comm _ _]

/-- The heading regulator as an
`(IndexedEventProd S Q, ℝ)`-event-based system over any pixel set `S` and firing alphabet `Q`. -/
@[expose] noncomputable def headingRegulator (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) : EventSystem (IndexedEventProd S Q) ℝ where
  apex := regulatorSheaf S Q est a ha κ hκ
  fin := IntSheaf.homMk
    { app := fun _ ↦ ↾RegulatorSection.input
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext; intro d; let d' : RegulatorSection S Q _ := d
        exact (regulatorRestrict_input est a ha κ hκ (IntervalHom.phase f.unop)
          (IntervalHom.le f.unop) d').trans
          (eventPresheaf_map_apply (IndexedEventProd S Q) f d'.input).symm }
  fout := IntSheaf.homMk
    { app := fun _ ↦ ↾fun (d : RegulatorSection S Q _) ↦
        regulatorOutputStream est a ha κ hκ d.init d.input
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext; intro d; let d' : RegulatorSection S Q _ := d
        exact (regulatorOutputStream_restrict est a ha κ hκ d'.init
          (IntervalHom.phase f.unop) (IntervalHom.le f.unop) d'.input).trans
          (eventPresheaf_map_apply ℝ f _).symm }

lemma headingRegulator_apex (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    (headingRegulator S Q est a ha κ hκ).apex = regulatorSheaf S Q est a ha κ hκ := by rfl

@[simp] lemma headingRegulator_fin_app (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (x : IntervalCatᵒᵖ) (d : RegulatorSection S Q x.unop.length) :
    (headingRegulator S Q est a ha κ hκ).fin.hom.app x d = d.input := by rfl

@[simp] lemma headingRegulator_fout_app (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) (x : IntervalCatᵒᵖ) (d : RegulatorSection S Q x.unop.length) :
    (headingRegulator S Q est a ha κ hκ).fout.hom.app x d =
      regulatorOutputStream est a ha κ hκ d.init d.input := by rfl

/-- Transport of `headingRegulator` to `NonemptySubmap S Q` along
`IndexedEventProd.equivNonemptySubmap S Q` when `[Finite S]`. -/
@[expose] noncomputable def headingRegulatorSubmap (S Q : Type) [Finite S]
    (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    EventSystem (NonemptySubmap S Q) ℝ where
  apex := regulatorSheaf S Q est a ha κ hκ
  fin :=
    (headingRegulator S Q est a ha κ hκ).fin ≫ eventMap (IndexedEventProd.equivNonemptySubmap S Q)
  fout := (headingRegulator S Q est a ha κ hκ).fout

lemma headingRegulatorSubmap_apex (S Q : Type) [Finite S] (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) :
    (headingRegulatorSubmap S Q est a ha κ hκ).apex = regulatorSheaf S Q est a ha κ hκ := by rfl

@[simp] lemma headingRegulatorSubmap_fin_app (S Q : Type) [Finite S] (est : S → ℝ) (a : ℝ)
    (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (x : IntervalCatᵒᵖ)
    (d : RegulatorSection S Q x.unop.length) :
    (headingRegulatorSubmap S Q est a ha κ hκ).fin.hom.app x d =
      d.input.map (IndexedEventProd.equivNonemptySubmap S Q) := by rfl

@[simp] lemma headingRegulatorSubmap_fout_app (S Q : Type) [Finite S] (est : S → ℝ) (a : ℝ)
    (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (x : IntervalCatᵒᵖ)
    (d : RegulatorSection S Q x.unop.length) :
    (headingRegulatorSubmap S Q est a ha κ hκ).fout.hom.app x d =
      regulatorOutputStream est a ha κ hκ d.init d.input := by rfl

/-- The heading regulator event-based system is input-total. -/
theorem headingRegulator_isInputTotal (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ)
    (hκ : 0 < κ) : (headingRegulator S Q est a ha κ hκ).IsInputTotal := by
  rw [Machine.isInputTotal_iff, isTotalMorph_iff_forall_length]; intro ℓ ε s a' ha'
  let s' : RegulatorSection S Q ℓ := s; let a'' : EventStream (IndexedEventProd S Q) (ℓ + ε) := a'
  refine ⟨⟨s'.init, a''⟩, ?_, rfl⟩
  change regulatorRestrict est a ha κ hκ (ℓ' := ℓ) 0 (by simp) ⟨s'.init, a''⟩ = s'
  apply RegulatorSection.ext; · simp
  · rw [regulatorRestrict_input]
    exact (eventPresheaf_map_apply (IndexedEventProd S Q) (IntervalHom.leftIncl ℓ ε).op a''
      ).symm.trans ha'

/-- The heading regulator event-based system is input-deterministic. -/
theorem headingRegulator_isInputDeterministic (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) : (headingRegulator S Q est a ha κ hκ).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff, isDeterministicMorph_iff_forall_length]
  intro ℓ ε s₁ s₂ hl hr
  let s₁' : RegulatorSection S Q (ℓ + ε) := s₁; let s₂' : RegulatorSection S Q (ℓ + ε) := s₂
  have hl' : regulatorRestrict est a ha κ hκ (ℓ' := ℓ) 0 (by simp) s₁' =
      regulatorRestrict est a ha κ hκ (ℓ' := ℓ) 0 (by simp) s₂' := hl
  exact RegulatorSection.ext (by simpa [regulatorRestrict] using congrArg RegulatorSection.init hl')
    hr

private lemma isIso_eventMap_submap (S Q : Type) [Finite S] :
    IsIso (eventMap (IndexedEventProd.equivNonemptySubmap S Q)) := by
  change IsIso (eventSheafFunctor.mapIso (IndexedEventProd.equivNonemptySubmap S Q).toIso).hom
  infer_instance

/-- `headingRegulatorSubmap` is input-total whenever `[Finite S]`. -/
theorem headingRegulatorSubmap_isInputTotal (S Q : Type) [Finite S] (est : S → ℝ) (a : ℝ)
    (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    (headingRegulatorSubmap S Q est a ha κ hκ).IsInputTotal := by
  have := isIso_eventMap_submap S Q
  exact (Machine.isInputTotal_iff _).mpr <| isTotalMorph_comp
    ((Machine.isInputTotal_iff _).mp (headingRegulator_isInputTotal S Q est a ha κ hκ))
    (isTotalMorph_of_isIso _)

/-- `headingRegulatorSubmap` is input-deterministic whenever `[Finite S]`. -/
theorem headingRegulatorSubmap_isInputDeterministic (S Q : Type) [Finite S]
    (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    (headingRegulatorSubmap S Q est a ha κ hκ).IsInputDeterministic := by
  have := isIso_eventMap_submap S Q
  exact (Machine.isInputDeterministic_iff _).mpr <| isDeterministicMorph_comp
    ((Machine.isInputDeterministic_iff _).mp
      (headingRegulator_isInputDeterministic S Q est a ha κ hκ))
    (isDeterministicMorph_of_isIso _)

/-- Time-shift invariance of `headingRegulator`: adding `c : ℝ` to `init.1` and to all input
timestamps leaves every output value unchanged. -/
theorem headingRegulator_time_shift_invariant (S Q : Type) (est : S → ℝ) (a : ℝ) (ha : 0 < a)
    (κ : ℝ) (hκ : 0 < κ) (c : ℝ) {ℓ₁ ℓ₂ : ℝ≥0} (d₁ : RegulatorSection S Q ℓ₁)
    (d₂ : RegulatorSection S Q ℓ₂) (hinit : d₂.init = (d₁.init.1 + c, d₁.init.2))
    (hts : d₂.input.timestamps = d₁.input.timestamps.image (· + c))
    (hval : ∀ (t : ℝ) (ht : t ∈ d₁.input.timestamps) (htc : t + c ∈ d₂.input.timestamps),
      d₂.input.val (t + c) htc = d₁.input.val t ht) :
    let out₁ := (headingRegulator S Q est a ha κ hκ).fout.hom.app (op (IntervalCat.mk ℓ₁)) d₁
    let out₂ := (headingRegulator S Q est a ha κ hκ).fout.hom.app (op (IntervalCat.mk ℓ₂)) d₂
    out₂.timestamps = out₁.timestamps.image (· + c) ∧
      ∀ (t : ℝ) (ht : t ∈ out₁.timestamps) (htc : t + c ∈ out₂.timestamps),
        out₂.val (t + c) htc = out₁.val t ht := by
  intro out₁ out₂; refine ⟨hts, fun t ht htc ↦ ?_⟩
  have hrun := regulatorRunState_shift est a ha κ hκ c d₁.init d₁.input d₂.input hts hval t
  rw [← hinit] at hrun; dsimp only [out₁, out₂]; simp only [headingRegulator_fout_app]
  have ht₁ : t ∈ d₁.input.timestamps := ht; have ht₂ : t + c ∈ d₂.input.timestamps := htc
  rw [regulatorOutputStream_val est a ha κ hκ d₂.init d₂.input (t + c) ht₂,
    regulatorOutputStream_val est a ha κ hκ d₁.init d₁.input t ht₁, hrun, hval t ht₁ ht₂,
    regulatorStepUpd_shift]

/-- Non-vacuous joint instantiation of `headingRegulator` on `Fin 2` pixels with singleton and
two-pixel events at `t = 0` and `t = 1`, verifying totality, determinism, distinct output
statistics, and time-shift invariance. -/
theorem headingRegulator_nonvacuous_example :
    ∃ (est : Fin 2 → ℝ) (d₁ : RegulatorSection (Fin 2) Unit 2)
      (d₂ : RegulatorSection (Fin 2) Unit 3),
      let H := headingRegulator (Fin 2) Unit est 1 zero_lt_one 1 zero_lt_one
      H.IsInputTotal ∧ H.IsInputDeterministic ∧
        let out₁ := H.fout.hom.app (op (IntervalCat.mk 2)) d₁
        let out₂ := H.fout.hom.app (op (IntervalCat.mk 3)) d₂
        ∃ (h0 : (0 : ℝ) ∈ out₁.timestamps) (h1 : (1 : ℝ) ∈ out₁.timestamps)
          (hs1 : (1 : ℝ) ∈ out₂.timestamps) (hs2 : (2 : ℝ) ∈ out₂.timestamps),
          out₁.val 0 h0 = 1 ∧ out₁.val 1 h1 = 2 * Real.exp (-1) ∧
            out₁.val 0 h0 ≠ out₁.val 1 h1 ∧
            out₂.val 1 hs1 = out₁.val 0 h0 ∧ out₂.val 2 hs2 = out₁.val 1 h1 := by
  let est : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  let p₀ : IndexedEventProd (Fin 2) Unit := ⟨{0}, Finset.singleton_nonempty 0, fun _ _ ↦ ()⟩
  let p₁ : IndexedEventProd (Fin 2) Unit := ⟨Finset.univ, Finset.univ_nonempty, fun _ _ ↦ ()⟩
  let e₁ : EventStream (IndexedEventProd (Fin 2) Unit) 2 :=
    { timestamps := {0, 1}
      timestamps_mem := fun t ht ↦ by
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact ⟨le_rfl, by norm_num⟩
        · rw [Finset.mem_singleton.mp ht']; exact ⟨zero_le_one, by norm_num⟩
      val := fun t _ ↦ if t = 0 then p₀ else p₁ }
  let e₂ : EventStream (IndexedEventProd (Fin 2) Unit) 3 :=
    { timestamps := {1, 2}
      timestamps_mem := fun t ht ↦ by
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact ⟨zero_le_one, by norm_num⟩
        · rw [Finset.mem_singleton.mp ht']; exact ⟨by norm_num, by norm_num⟩
      val := fun t _ ↦ if t = 1 then p₀ else p₁ }
  let d₁ : RegulatorSection (Fin 2) Unit 2 := ⟨(0, 0), e₁⟩
  let d₂ : RegulatorSection (Fin 2) Unit 3 := ⟨(1, 0), e₂⟩
  let H := headingRegulator (Fin 2) Unit est 1 zero_lt_one 1 zero_lt_one
  refine ⟨est, d₁, d₂,
    headingRegulator_isInputTotal (Fin 2) Unit est 1 zero_lt_one 1 zero_lt_one,
    headingRegulator_isInputDeterministic (Fin 2) Unit est 1 zero_lt_one 1 zero_lt_one, ?_⟩
  have h0_in : (0 : ℝ) ∈ e₁.timestamps := by simp [e₁]
  have h1_in : (1 : ℝ) ∈ e₁.timestamps := by simp [e₁]
  have hs1_in : (1 : ℝ) ∈ e₂.timestamps := by simp [e₂]
  have hs2_in : (2 : ℝ) ∈ e₂.timestamps := by simp [e₂]
  have hhts : d₂.input.timestamps = d₁.input.timestamps.image (· + 1) := by
    ext t
    simp only [d₁, d₂, e₁, e₂, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, by norm_num⟩
      · exact ⟨1, Or.inr rfl, by norm_num⟩
    · rintro ⟨u, rfl | rfl, rfl⟩
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num)
  have hhval : ∀ (t : ℝ) (ht : t ∈ d₁.input.timestamps) (htc : t + 1 ∈ d₂.input.timestamps),
      d₂.input.val (t + 1) htc = d₁.input.val t ht := by
    intro t ht _; simp only [d₁, d₂, e₁, e₂, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases ht with rfl | rfl <;> simp
  obtain ⟨_, hsh⟩ := headingRegulator_time_shift_invariant (Fin 2) Unit est
    1 zero_lt_one 1 zero_lt_one 1 d₁ d₂ (by simp [d₁, d₂]) hhts hhval
  have hrun0 : regulatorRunState est 1 zero_lt_one 1 zero_lt_one (0, 0) e₁ 0 = (0, 0) :=
    regulatorRunState_zero est 1 zero_lt_one 1 zero_lt_one (0, 0) e₁
  have hrun1 : regulatorRunState est 1 zero_lt_one 1 zero_lt_one (0, 0) e₁ 1 = (0, 1) := by
    have hfilt : e₁.timestamps.filter (· < (1 : ℝ)) = {0} := by
      ext t; simp only [e₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨ht, hlt⟩ ↦ ht.elim _root_.id fun h ↦ absurd h (ne_of_lt hlt),
        fun h ↦ ⟨Or.inl h, h ▸ zero_lt_one⟩⟩
    rw [regulatorRunState_def, hfilt, Finset.sort_singleton, List.foldl_cons, List.foldl_nil,
      regulatorStep_of_mem est 1 zero_lt_one 1 zero_lt_one e₁ (0, 0) h0_in]
    refine _root_.Prod.ext rfl ?_
    simp [e₁, p₀, est, regulatorStepUpd_snd]
  have hout0 : (H.fout.hom.app (op (IntervalCat.mk 2)) d₁).val 0 h0_in = 1 := by
    simp only [H, headingRegulator_fout_app]
    rw [regulatorOutputStream_val est 1 zero_lt_one 1 zero_lt_one (0, 0) e₁ 0 h0_in, hrun0]
    simp [e₁, p₀, est, regulatorStepUpd_snd]
  have hout1 : (H.fout.hom.app (op (IntervalCat.mk 2)) d₁).val 1 h1_in = 2 * Real.exp (-1) := by
    simp only [H, headingRegulator_fout_app]
    rw [regulatorOutputStream_val est 1 zero_lt_one 1 zero_lt_one (0, 0) e₁ 1 h1_in, hrun1]
    simp only [e₁, p₁, est, regulatorStepUpd_snd]
    norm_num
  have hne : (1 : ℝ) ≠ 2 * Real.exp (-1) := by
    have h3 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hinv : (Real.exp 1)⁻¹ < 2⁻¹ := (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h3
    rw [← Real.exp_neg] at hinv
    linarith
  have hsh1 := hsh 0 h0_in (by norm_num; exact hs1_in)
  have hsh2 := hsh 1 h1_in (by norm_num; exact hs2_in)
  have hcong1 := EventStream.val_congr
    (H.fout.hom.app (op (IntervalCat.mk 3)) d₂) (h₁ := hs1_in)
    (h₂ := show (0 + 1 : ℝ) ∈ _ from by norm_num; exact hs1_in) (by norm_num)
  have hcong2 := EventStream.val_congr
    (H.fout.hom.app (op (IntervalCat.mk 3)) d₂) (h₁ := hs2_in)
    (h₂ := show (1 + 1 : ℝ) ∈ _ from by norm_num; exact hs2_in) (by norm_num)
  exact ⟨h0_in, h1_in, hs1_in, hs2_in, hout0, hout1, by rw [hout0, hout1]; exact hne,
    hcong1.trans hsh1, hcong2.trans hsh2⟩

end HeadingRegulatorSystem

end Papers.arxiv_2005_04715
