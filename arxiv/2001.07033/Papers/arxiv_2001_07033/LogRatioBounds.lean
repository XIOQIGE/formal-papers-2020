module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.UpperBoundedExpectation

import Mathlib.Analysis.Convex.Integral
import TauCeti.Probability.Independence.InfinitePi

/-!
# Expectations of Log Fitness Ratios (`Corollary 4`, Parts 1–3)

This module formalizes parts 1–3 of `Corollary 4` in Section 4.4.2 of Linglong Yuan,
*Kingman's model with random mutation probabilities: convergence and condensation I*
(`arXiv:2001.07033`):

- `Corollary 4` (part 1): well-definedness of `\E[\ln((1 - \beta_1)/\int y \mathcal{I}(dy))]`
  in `[-\infty, -\ln \int y Q(dy)]` and dependence only on the marginal distributions of `\beta_1`
  and `\mathcal{I}` (`expectation_log_ratio_bounds`).
- `Corollary 4` (part 2): non-positivity
  `\E[\ln(h(1 - \beta_1)/\int y \mathcal{I}(dy))] \le 0` whenever `Q({h}) = 0`
  (`expectation_scaledLog_nonpos`).
- `Corollary 4` (part 3): equality `\E[\ln(h(1 - \beta_1)/\int y \mathcal{I}(dy))] = 0`
  whenever `Q({h}) = 0` and `\mathcal{I}(h) > 0` a.s.
  (`expectation_scaledLog_eq_zero_of_condensation`).

## Main declarations

- `Papers.arxiv_2001_07033.expectation_log_ratio_bounds`
- `Papers.arxiv_2001_07033.expectation_scaledLog_nonpos`
- `Papers.arxiv_2001_07033.expectation_scaledLog_eq_zero_of_condensation`

## Source correspondence

- Section 4.4.2 (`Corollary 4`, parts 1–3): `expectation_log_ratio_bounds`,
  `expectation_scaledLog_nonpos`, `expectation_scaledLog_eq_zero_of_condensation`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### Helper lemmas for `sizeBiased`, `kingmanStep`, and stationarity shifts -/

lemma sizeBiased_diracLaw (h : Fitness) : sizeBiased (diracLaw h) = diracLaw h := by
  classical
  by_cases hh0 : h = 0
  · subst hh0; exact sizeBiased_diracLaw_zero
  · have hm : 0 < meanFitness (diracLaw h) := by
      rw [meanFitness_diracLaw]
      exact lt_of_le_of_ne (unitInterval.nonneg h) (Subtype.coe_ne_coe.mpr hh0).symm
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    rw [coe_sizeBiased_apply hm hs, coe_diracLaw,
      setLIntegral_dirac (fun x : Fitness ↦ ENNReal.ofReal (x : ℝ)) s,
      Measure.dirac_apply' _ hs, meanFitness_diracLaw]
    by_cases hhs : h ∈ s
    · simp only [hhs, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply]
      have hh_pos : 0 < (h : ℝ) := lt_of_le_of_ne (unitInterval.nonneg h)
        (Subtype.coe_ne_coe.mpr hh0).symm
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hh_pos) ENNReal.ofReal_ne_top
    · simp [hhs]

lemma meanFitness_kingmanStep (b : Fitness) (Q u : FitnessLaw) :
    meanFitness (kingmanStep b Q u) =
      (1 - (b : ℝ)) * meanFitness (sizeBiased u) + (b : ℝ) * meanFitness Q := by
  rw [meanFitness_def, coe_kingmanStep,
    integral_add_measure
      ((integrable_coe_fitness _).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_coe_fitness _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg b),
    ENNReal.toReal_ofReal (unitInterval.nonneg b), smul_eq_mul, smul_eq_mul,
    meanFitness_def, meanFitness_def]

lemma integrable_log_meanFitness_randomQuenchedLimit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (j : ℕ) :
    Integrable (fun ω ↦ Real.log (meanFitness (randomQuenchedLimit β Q h j ω))) μ := by
  have hmQ_pos : 0 < meanFitness Q := (meanFitness_pos_iff Q).mpr hQ0
  let B := max |Real.log (meanFitness Q)| |Real.log (h : ℝ)|
  refine Integrable.mono' (integrable_const B)
    ((Real.measurable_log.comp measurable_meanFitness).comp
      (measurable_randomQuenchedLimit hβ_meas Q h j)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hm_ge := meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt j ω
  have hm_le := meanFitness_randomQuenchedLimit_le β Q hQh j ω
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [Real.log_le_log hmQ_pos hm_ge, neg_abs_le (Real.log (meanFitness Q)),
      le_max_left |Real.log (meanFitness Q)| |Real.log (h : ℝ)|]
  · linarith [Real.log_le_log (hmQ_pos.trans_le hm_ge) hm_le,
      le_abs_self (Real.log (h : ℝ)),
      le_max_right |Real.log (meanFitness Q)| |Real.log (h : ℝ)|]

private lemma pos_params_of_supSupport_le {Q : FitnessLaw} {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) :
    0 < meanFitness Q ∧ h ≠ 0 ∧ 0 < (h : ℝ) := by
  have hmQ_pos : 0 < meanFitness Q := (meanFitness_pos_iff Q).mpr hQ0
  have hh_ne : h ≠ 0 := fun hh0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp
    (le_antisymm (hh0 ▸ hQh) bot_le))
  have hh_pos : 0 < (h : ℝ) := lt_of_le_of_ne (unitInterval.nonneg h)
    (Subtype.coe_ne_coe.mpr hh_ne).symm
  exact ⟨hmQ_pos, hh_ne, hh_pos⟩

lemma upperBoundedExpectation_scaledLog_shift_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (j : ℕ) :
    upperBoundedExpectation μ (Real.log ((h : ℝ) / meanFitness Q))
      (fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
        meanFitness (randomQuenchedLimit β Q h j ω))) =
    upperBoundedExpectation μ (Real.log ((h : ℝ) / meanFitness Q))
      (fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
        meanFitness (randomQuenchedLimit β Q h 0 ω))) := by
  obtain ⟨hmQ_pos, hh_ne, hh_pos⟩ := pos_params_of_supSupport_le hQ0 hQh
  have hlog_meas : Measurable (fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)))) :=
    Real.measurable_log.comp (measurable_const.mul
      (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas 1))))
  have hlog_le : ∀ ω, Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ))) ≤ Real.log (h : ℝ) := fun ω ↦
    Real.log_le_log (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
      (mul_le_of_le_one_right hh_pos.le (by linarith [unitInterval.nonneg (β 1 ω)]))
  have hsplit : ∀ k : ℕ,
      (fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
        meanFitness (randomQuenchedLimit β Q h k ω))) =
      fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ))) -
        Real.log (meanFitness (randomQuenchedLimit β Q h k ω)) := fun k ↦ by
    ext ω
    exact Real.log_div (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω)))).ne'
      (meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt k ω).ne'
  have hbound_k : ∀ (k : ℕ) (ω : Ω),
      Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
        meanFitness (randomQuenchedLimit β Q h k ω)) ≤
      Real.log ((h : ℝ) / meanFitness Q) := fun k ω ↦
    Real.log_le_log
      (div_pos (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
        (meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt k ω))
      (div_le_div₀ hh_pos.le
        (mul_le_of_le_one_right hh_pos.le (by linarith [unitInterval.nonneg (β 1 ω)]))
        hmQ_pos (meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt k ω))
  have hid :=
    ((randomQuenchedLimit_isStationaryProcess hβ_meas hβ_indep hβ_law Q h).identDistrib_coord
      j).comp (Real.measurable_log.comp measurable_meanFitness)
  have hcongr_k : ∀ k : ℕ,
      upperBoundedExpectation μ (Real.log ((h : ℝ) / meanFitness Q))
        (fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
          meanFitness (randomQuenchedLimit β Q h k ω))) =
      upperBoundedExpectation μ (Real.log (h : ℝ) + -Real.log (meanFitness Q))
        (fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ))) -
          Real.log (meanFitness (randomQuenchedLimit β Q h k ω))) := by
    intro k
    rw [hsplit k]
    exact upperBoundedExpectation_congr_const (μ := μ)
      (fun ω ↦ by rw [← congrFun (hsplit k) ω]; exact hbound_k k ω)
      (fun ω ↦ by
        have h1 := hlog_le ω
        have h2 := Real.log_le_log hmQ_pos
          (meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt k ω)
        linarith)
  rw [hcongr_k j, hcongr_k 0,
    upperBoundedExpectation_sub_integrable hlog_meas hlog_le
      (integrable_log_meanFitness_randomQuenchedLimit hβ_meas hβ_lt Q hQ0 hQh j)
      (fun ω ↦ by
        have h2 := Real.log_le_log hmQ_pos
          (meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt j ω)
        linarith),
    upperBoundedExpectation_sub_integrable hlog_meas hlog_le
      (integrable_log_meanFitness_randomQuenchedLimit hβ_meas hβ_lt Q hQ0 hQh 0)
      (fun ω ↦ by
        have h2 := Real.log_le_log hmQ_pos
          (meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt 0 ω)
        linarith)]
  have hid_eq : ∫ ω, Real.log (meanFitness (randomQuenchedLimit β Q h j ω)) ∂μ =
      ∫ ω, Real.log (meanFitness (randomQuenchedLimit β Q h 0 ω)) ∂μ := hid.integral_eq
  rw [hid_eq]

/-! ### `Corollary 4` (Parts 1–3) -/

/-- `Corollary 4` (part 1): `\E[\ln((1 - \beta_1) / \int y \mathcal{I}(dy))]` is well
defined in `[-\infty, -\ln \int y Q(dy)]` and depends only on the marginal laws of `\beta_1` and
`\mathcal{I}`. -/
theorem expectation_log_ratio_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n))
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) :
    let C := -Real.log (meanFitness Q)
    let f := fun ω ↦ Real.log ((1 - (β 1 ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h 0 ω))
    (∀ ω, f ω ≤ C) ∧
    upperBoundedExpectation μ C f ∈ Set.Icc (⊥ : EReal) (C : EReal) ∧
    upperBoundedExpectation μ C f =
      (upperBoundedExpectation (ℒ : Measure Fitness) 0 (fun x : Fitness ↦ Real.log (1 - (x : ℝ)))) -
        (((∫ u : FitnessLaw, Real.log (meanFitness u)
          ∂(μ.map (randomQuenchedLimit β Q h 0))) : ℝ) : EReal) := by
  intro C f
  have hmQ_pos : 0 < meanFitness Q := (meanFitness_pos_iff Q).mpr hQ0
  have hf_le : ∀ ω, f ω ≤ C := fun ω ↦ by
    dsimp only [f, C]
    have h1m : 1 - (β 1 ω : ℝ) ≤ 1 := by linarith [unitInterval.nonneg (β 1 ω)]
    have h1m_pos : 0 < 1 - (β 1 ω : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))
    have hm_ge := meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt 0 ω
    rw [Real.log_div h1m_pos.ne' (hmQ_pos.trans_le hm_ge).ne']
    linarith [Real.log_nonpos h1m_pos.le h1m, Real.log_le_log hmQ_pos hm_ge]
  have hf_split : f = fun ω ↦
      Real.log (1 - (β 1 ω : ℝ)) - Real.log (meanFitness (randomQuenchedLimit β Q h 0 ω)) := by
    ext ω
    have h1m_pos : 0 < 1 - (β 1 ω : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))
    have hm_pos := meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt 0 ω
    exact Real.log_div h1m_pos.ne' hm_pos.ne'
  have hlog_meas : Measurable (fun u : FitnessLaw ↦ Real.log (meanFitness u)) :=
    Real.measurable_log.comp measurable_meanFitness
  have hlog_int :=
    integrable_log_meanFitness_randomQuenchedLimit (μ := μ) hβ_meas hβ_lt Q hQ0 hQh 0
  refine ⟨hf_le, ⟨bot_le, upperBoundedExpectation_le_coe μ C f⟩, ?_⟩
  have hcongr : upperBoundedExpectation μ C f =
      upperBoundedExpectation μ (0 + -Real.log (meanFitness Q))
        (fun ω ↦ Real.log (1 - (β 1 ω : ℝ)) -
          Real.log (meanFitness (randomQuenchedLimit β Q h 0 ω))) := by
    rw [hf_split]
    exact upperBoundedExpectation_congr_const (μ := μ)
      (fun ω ↦ by rw [← congrFun hf_split ω]; exact hf_le ω)
      (fun ω ↦ by
        have h1 : Real.log (1 - (β 1 ω : ℝ)) ≤ 0 :=
          Real.log_nonpos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))).le
            (by linarith [unitInterval.nonneg (β 1 ω)])
        have h2 := Real.log_le_log hmQ_pos
          (meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt 0 ω)
        linarith)
  rw [hcongr,
    upperBoundedExpectation_sub_integrable (f := fun ω ↦ Real.log (1 - (β 1 ω : ℝ)))
      (Real.measurable_log.comp (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas 1))))
      (fun ω ↦ Real.log_nonpos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))).le
        (by linarith [unitInterval.nonneg (β 1 ω)]))
      hlog_int
      (fun ω ↦ by
        have h2 := Real.log_le_log hmQ_pos
          (meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt 0 ω)
        linarith)]
  have hmap_β : upperBoundedExpectation (ℒ : Measure Fitness) 0
      (fun x : Fitness ↦ Real.log (1 - (x : ℝ))) =
      upperBoundedExpectation μ 0 (fun ω ↦ Real.log (1 - (β 1 ω : ℝ))) := by
    rw [← hβ_law 1]
    exact upperBoundedExpectation_map (hβ_meas 1).aemeasurable
      (Real.measurable_log.comp (measurable_const.sub measurable_coe_fitness))
  have hmap_I : ∫ u : FitnessLaw, Real.log (meanFitness u) ∂(μ.map (randomQuenchedLimit β Q h 0)) =
      ∫ ω, Real.log (meanFitness (randomQuenchedLimit β Q h 0 ω)) ∂μ :=
    integral_map (measurable_randomQuenchedLimit hβ_meas Q h 0).aemeasurable
      hlog_meas.aestronglyMeasurable
  rw [hmap_β, hmap_I]

/-- `Corollary 4` (part 2): if `Q({h}) = 0`, then `\E[\ln(h(1 - \beta_1) / \int y
\mathcal{I}(dy))] \le 0`. -/
theorem expectation_scaledLog_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (_hQ_atom : (Q : Measure Fitness) {h} = 0) :
    let C := Real.log ((h : ℝ) / meanFitness Q)
    let f := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
      meanFitness (randomQuenchedLimit β Q h 0 ω))
    upperBoundedExpectation μ C f ≤ 0 := by
  intro C f
  rw [← upperBoundedExpectation_scaledLog_shift_eq hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh 1]
  obtain ⟨hmQ_pos, hh_ne, hh_pos⟩ := pos_params_of_supSupport_le hQ0 hQh
  let f₁ := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
    meanFitness (randomQuenchedLimit β Q h 1 ω))
  have hf₁_meas : Measurable f₁ := Real.measurable_log.comp
    ((measurable_const.mul (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas 1)))).div
      (measurable_meanFitness.comp (measurable_randomQuenchedLimit hβ_meas Q h 1)))
  have hf₁_le : ∀ ω, f₁ ω ≤ C := fun ω ↦ by
    apply Real.log_le_log
    · exact div_pos (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
        (meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt 1 ω)
    · exact div_le_div₀ hh_pos.le
        (mul_le_of_le_one_right hh_pos.le (unitInterval.one_sub_le_one _))
        hmQ_pos (meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt 1 ω)
  have hf₁_ge : ∀ ω, Real.log (1 - (β 1 ω : ℝ)) ≤ f₁ ω := fun ω ↦ by
    apply Real.log_le_log (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω)))
    have hnum_eq : ((1 : Fitness) : ℝ) - (β 1 ω : ℝ) = (h : ℝ) * (1 - (β 1 ω : ℝ)) / (h : ℝ) := by
      change (1 : ℝ) - (β 1 ω : ℝ) = _
      rw [mul_div_cancel_left₀ _ hh_pos.ne']
    conv_lhs => rw [hnum_eq]
    exact div_le_div_of_nonneg_left
      (mul_nonneg hh_pos.le (unitInterval.one_sub_nonneg _))
      (meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt 1 ω)
      (meanFitness_randomQuenchedLimit_le β Q hQh 1 ω)
  by_cases hbot : upperBoundedExpectation μ C f₁ = ⊥
  · rw [hbot]; exact bot_le
  · have hf₁_int : Integrable f₁ μ :=
      integrable_of_bot_lt_upperBoundedExpectation hf₁_meas hf₁_le
        (lt_of_le_of_ne bot_le (Ne.symm hbot))
    rw [upperBoundedExpectation_eq_integral hf₁_le hf₁_int]
    norm_cast
    have hdirac_ne : diracLaw h ≠ diracLaw 0 := fun h0 ↦
      hh_ne (by simpa using congrArg supSupport h0)
    have hlog1m_meas : Measurable (fun ω ↦ Real.log (1 - (β 1 ω : ℝ))) :=
      Real.measurable_log.comp (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas 1)))
    have hC0 : (0 : ℝ) ≤ |C| := abs_nonneg C
    have hf₁_le_add : ∀ ω, f₁ ω ≤ C + Real.log (1 - (β 1 ω : ℝ)) := fun ω ↦ by
      have h1m_pos : 0 < 1 - (β 1 ω : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))
      have hm_pos := meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt 1 ω
      have hm_ge := meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt 1 ω
      have hquot : (h : ℝ) * (1 - (β 1 ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h 1 ω) ≤
          ((h : ℝ) / meanFitness Q) * (1 - (β 1 ω : ℝ)) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg hh_pos.le h1m_pos.le) hmQ_pos hm_ge
      calc f₁ ω ≤ Real.log (((h : ℝ) / meanFitness Q) * (1 - (β 1 ω : ℝ))) :=
            Real.log_le_log (div_pos (mul_pos hh_pos h1m_pos) hm_pos) hquot
        _ = C + Real.log (1 - (β 1 ω : ℝ)) :=
            Real.log_mul (div_pos hh_pos hmQ_pos).ne' h1m_pos.ne'
    have hlog1m_int : Integrable (fun ω ↦ Real.log (1 - (β 1 ω : ℝ))) μ := by
      refine Integrable.mono' (hf₁_int.norm.add (integrable_const |C|))
        hlog1m_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs]
      have hnonpos : Real.log (1 - (β 1 ω : ℝ)) ≤ 0 :=
        Real.log_nonpos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))).le
          (unitInterval.one_sub_le_one _)
      exact ⟨by linarith [hf₁_le_add ω, neg_abs_le (f₁ ω), le_abs_self C],
        hnonpos.trans (by linarith [abs_nonneg (f₁ ω)])⟩
    let g : ℕ → Ω → ℝ := fun k ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
      meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) k 1))
    have hg_meas : ∀ k, Measurable (g k) := fun k ↦
      Real.measurable_log.comp
        ((measurable_const.mul (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas 1)))).div
          (measurable_meanFitness.comp
            ((measurable_backwardSeq_in_b Q (diracLaw h) k 1).comp (Measurable.of_eval hβ_meas))))
    have hg_bounds : ∀ k ω, Real.log (1 - (β 1 ω : ℝ)) ≤ g k ω ∧ g k ω ≤ C := fun k ω ↦ by
      have hm_pos := meanFitness_backwardSeq_pos (fun m ↦ β m ω) Q (diracLaw h) hQ0
        hdirac_ne (n := k) (j := 1) (fun m _ ↦ hβ_lt _ ω)
      have hm_ge : meanFitness Q ≤
          meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) k 1) :=
        (backwardSeq_stochOrder_of_le (fun m ↦ β m ω) Q (diracLaw h)
          (StochOrder.le_diracLaw_of_supSupport_le hQh) k 1).meanFitness_le
      have hm_le : meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) k 1) ≤ (h : ℝ) := by
        have hst := StochOrder.le_diracLaw_of_supSupport_le
          (supSupport_backwardSeq_le (fun m ↦ β m ω) Q (diracLaw h) hQh (by simp)
            (fun m _ ↦ hβ_lt _ ω) (n := k) (j := 1))
        simpa only [meanFitness_diracLaw] using hst.meanFitness_le
      refine ⟨?_, ?_⟩
      · apply Real.log_le_log (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω)))
        have hnum_eq :
            ((1 : Fitness) : ℝ) - (β 1 ω : ℝ) = (h : ℝ) * (1 - (β 1 ω : ℝ)) / (h : ℝ) := by
          change (1 : ℝ) - (β 1 ω : ℝ) = _
          rw [mul_div_cancel_left₀ _ hh_pos.ne']
        conv_lhs => rw [hnum_eq]
        exact div_le_div_of_nonneg_left
          (mul_nonneg hh_pos.le (unitInterval.one_sub_nonneg _)) hm_pos hm_le
      · apply Real.log_le_log
          (div_pos (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω)))) hm_pos)
        exact div_le_div₀ hh_pos.le
          (mul_le_of_le_one_right hh_pos.le (unitInterval.one_sub_le_one _)) hmQ_pos hm_ge
    have hg_int : ∀ k, Integrable (g k) μ := fun k ↦ by
      refine Integrable.mono' (hlog1m_int.norm.add (integrable_const |C|))
        (hg_meas k).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs]
      have hlog_abs : (0 : ℝ) ≤ |Real.log (1 - (β 1 ω : ℝ))| := abs_nonneg _
      exact ⟨(by linarith [(hg_bounds k ω).1, neg_abs_le (Real.log (1 - (β 1 ω : ℝ))), hC0]),
        (hg_bounds k ω).2.trans (by linarith [le_abs_self C, hlog_abs])⟩
    have hg_anti : ∀ {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hk : k₁ ≤ k₂) (ω : Ω), g k₁ ω ≤ g k₂ ω := by
      intro k₁ k₂ hk1 hk ω
      apply Real.log_le_log
        (div_pos (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
          (meanFitness_backwardSeq_pos (fun m ↦ β m ω) Q (diracLaw h) hQ0
            hdirac_ne (n := k₁) (j := 1) (fun m _ ↦ hβ_lt _ ω)))
      exact div_le_div_of_nonneg_left
        (mul_nonneg hh_pos.le (unitInterval.one_sub_nonneg _))
        (meanFitness_backwardSeq_pos (fun m ↦ β m ω) Q (diracLaw h) hQ0
          hdirac_ne (n := k₂) (j := 1) (fun m _ ↦ hβ_lt _ ω))
        (meanFitness_backwardSeq_antitone (fun m ↦ β m ω) Q h hQ0 hQh
          (fun m ↦ hβ_lt _ ω) (j := 1) hk1 hk)
    have hshift_bwd : ∀ (n l : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n) (ω : Ω) (j : ℕ),
        l ≤ j → j ≤ n →
        backwardSeq (fun r ↦ β r ω) Q (diracLaw h) n j =
          backwardSeq
            (fun r ↦ if hr : 1 ≤ r ∧ r ≤ n - l + 1 then
              β (l + (⟨r - 1, by omega⟩ : Fin (n - l + 1)).val) ω else 0)
            Q (diracLaw h) (n - l + 1) (j - l + 1) := by
      intro n l hl1 hln ω j hjl hjn
      let m := n - l + 1
      have hb_congr : ∀ r, l ≤ r → r ≤ n →
          β r ω = (if hr : 1 ≤ r - l + 1 ∧ r - l + 1 ≤ m then
            β (l + (⟨r - l + 1 - 1, by omega⟩ : Fin m).val) ω else 0) := by
        intro r hrl hrn
        rw [dite_eq_left ⟨by omega, by omega⟩]
        dsimp only; congr 1; omega
      induction hd : n - j generalizing j with
      | zero =>
        rw [backwardSeq_of_ge _ _ _ (by omega : n ≤ j),
          backwardSeq_of_ge _ _ _ (by omega : m ≤ j - l + 1)]
      | succ d ih =>
        have hlt : j < n := by omega
        rw [backwardSeq_of_lt _ _ _ hlt,
          backwardSeq_of_lt _ _ _ (by omega : j - l + 1 < m),
          hb_congr (j + 1) (by omega) hlt]
        have hidx : j - l + 1 + 1 = j + 1 - l + 1 := by omega
        rw [hidx, ih (j + 1) (by omega) hlt hb_congr (by omega)]
    have hshift_ident : ∀ (n l : ℕ), 1 ≤ l → l ≤ n →
        IdentDistrib
          (fun ω ↦ Real.log ((h : ℝ) * (1 - (β l ω : ℝ)) /
            meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l)))
          (g (n - l + 1)) μ μ := by
      intro n l hl1 hln
      let m := n - l + 1
      let ψ : (Fin m → Fitness) → ℝ := fun y ↦
        Real.log ((h : ℝ) * (1 - (y ⟨0, by omega⟩ : ℝ)) /
          meanFitness (backwardSeq
            (fun r ↦ if hr : 1 ≤ r ∧ r ≤ m then y ⟨r - 1, by omega⟩ else 0)
            Q (diracLaw h) m 1))
      have hψ_meas : Measurable ψ := by
        refine Real.measurable_log.comp
          ((measurable_const.mul (measurable_const.sub
            (measurable_coe_fitness.comp (measurable_pi_apply (⟨0, by omega⟩ : Fin m))))).div
            (measurable_meanFitness.comp ?_))
        exact (measurable_backwardSeq_in_b Q (diracLaw h) m 1).comp
          (Measurable.of_eval fun r ↦ by
            by_cases hr : 1 ≤ r ∧ r ≤ m
            · simp only [hr]
              exact measurable_pi_apply (⟨r - 1, by omega⟩ : Fin m)
            · simp only [hr]
              exact measurable_const)
      have hleft :
          (fun ω ↦ Real.log ((h : ℝ) * (1 - (β l ω : ℝ)) /
            meanFitness (backwardSeq (fun r ↦ β r ω) Q (diracLaw h) n l))) =
          ψ ∘ fun ω (i : Fin m) ↦ β (l + i.val) ω := by
        ext ω; dsimp only [ψ, Function.comp_def]
        have h0 : l + (⟨0, by omega⟩ : Fin m).val = l := by simp
        rw [h0]
        congr 3
        simpa using hshift_bwd n l hl1 hln ω l le_rfl hln
      have hright : g m = ψ ∘ fun ω (i : Fin m) ↦ β (1 + i.val) ω := by
        ext ω; dsimp only [g, ψ, Function.comp_def]
        have h0 : 1 + (⟨0, by omega⟩ : Fin m).val = 1 := by simp
        rw [h0]
        congr 3
        have hb1 := hshift_bwd m 1 le_rfl (by omega) ω 1 le_rfl (by omega)
        simpa [m] using hb1
      have hmap_idx : ∀ (a : ℕ),
          μ.map (fun ω (i : Fin m) ↦ β (a + i.val) ω) =
            Measure.infinitePi (fun _ : Fin m ↦ (ℒ : Measure Fitness)) := by
        intro a
        have hind : iIndepFun (fun i : Fin m ↦ β (a + i.val)) μ :=
          hβ_indep.precomp (g := fun i : Fin m ↦ a + i.val) fun _ _ hij ↦
            Fin.ext (by dsimp only at hij; omega)
        rw [hind.map_fun_eq_infinitePi_map (fun i : Fin m ↦ hβ_meas (a + i.val))]
        congr 1; ext i : 1; exact hβ_law (a + i.val)
      have hid_tuple : IdentDistrib (fun ω (i : Fin m) ↦ β (l + i.val) ω)
          (fun ω (i : Fin m) ↦ β (1 + i.val) ω) μ μ :=
        { aemeasurable_fst := (Measurable.of_eval fun i : Fin m ↦ hβ_meas (l + i.val)).aemeasurable
          aemeasurable_snd := (Measurable.of_eval fun i : Fin m ↦ hβ_meas (1 + i.val)).aemeasurable
          map_eq := by rw [hmap_idx l, hmap_idx 1] }
      rw [hleft, hright]
      exact hid_tuple.comp hψ_meas
    have hsum_le_zero : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, ∫ ω, g k ω ∂μ ≤ 0 := by
      intro n hn1
      let term : ℕ → Ω → ℝ := fun l ω ↦ Real.log ((h : ℝ) * (1 - (β l ω : ℝ)) /
        meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l))
      have hterm_meas : ∀ l, Measurable (term l) := fun l ↦
        Real.measurable_log.comp
          ((measurable_const.mul
            (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas l)))).div
            (measurable_meanFitness.comp
              ((measurable_backwardSeq_in_b Q (diracLaw h) n l).comp (Measurable.of_eval hβ_meas))))
      have hterm_int : ∀ l ∈ Finset.Icc 1 n, Integrable (term l) μ := by
        intro l hl
        have hl' := Finset.mem_Icc.mp hl
        have hid := hshift_ident n l hl'.1 hl'.2
        exact hid.integrable_iff.mpr (hg_int (n - l + 1))
      have hexp_le_one : ∀ ω, Real.exp (∑ l ∈ Finset.Icc 1 n, term l ω) ≤ 1 := by
        intro ω
        have hexp_n := congrArg (fun ν : Measure Fitness ↦ ν {h})
          (backwardSeq_expansion_dirac (fun m ↦ β m ω) Q h hQ0 hh_ne (fun m ↦ hβ_lt _ ω) n)
        simp only [add_apply, _root_.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton h), Set.mem_singleton_iff,
          Set.indicator_of_mem, Pi.one_apply, mul_one] at hexp_n
        have hP0n_le : (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n 0 : Measure Fitness) {h} ≤ 1 :=
          prob_le_one
        have hprod_le : (∏ l ∈ Finset.Icc 1 n,
            ENNReal.ofReal ((h : ℝ) * (1 - (β l ω : ℝ)) /
              meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l))) ≤ 1 := by
          rw [hexp_n] at hP0n_le
          exact le_add_right le_rfl |>.trans hP0n_le
        have hnonneg_l : ∀ l ∈ Finset.Icc 1 n, 0 ≤ (h : ℝ) * (1 - (β l ω : ℝ)) /
            meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l) := fun l _ ↦
          div_nonneg (mul_nonneg hh_pos.le (unitInterval.one_sub_nonneg _))
            (meanFitness_backwardSeq_pos (fun m ↦ β m ω) Q (diracLaw h) hQ0
              hdirac_ne (n := n) (j := l) (fun m _ ↦ hβ_lt _ ω)).le
        rw [← ENNReal.ofReal_prod_of_nonneg hnonneg_l, ENNReal.ofReal_le_one] at hprod_le
        have hprod_eq_exp : ∏ l ∈ Finset.Icc 1 n,
            (h : ℝ) * (1 - (β l ω : ℝ)) /
              meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n l) =
            Real.exp (∑ l ∈ Finset.Icc 1 n, term l ω) := by
          rw [Real.exp_sum]
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          exact (Real.exp_log (div_pos
            (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt l ω))))
            (meanFitness_backwardSeq_pos (fun m ↦ β m ω) Q (diracLaw h) hQ0
              hdirac_ne (n := n) (j := l) (fun m _ ↦ hβ_lt _ ω)))).symm
        rwa [← hprod_eq_exp]
      have hsum_int_s : ∀ s : Finset ℕ, (∀ l ∈ s, Integrable (term l) μ) →
          Integrable (fun ω ↦ ∑ l ∈ s, term l ω) μ ∧
            ∫ ω, (∑ l ∈ s, term l ω) ∂μ = ∑ l ∈ s, ∫ ω, term l ω ∂μ := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs
          have h1 := hs a (Finset.mem_insert_self a s)
          obtain ⟨h2_int, h2_eq⟩ := ih fun l hl ↦ hs l (Finset.mem_insert_of_mem hl)
          have hfn : (fun ω ↦ ∑ l ∈ insert a s, term l ω) =
              fun ω ↦ term a ω + ∑ l ∈ s, term l ω := by
            ext ω; exact Finset.sum_insert ha
          rw [hfn]
          exact ⟨h1.add h2_int, by rw [integral_add h1 h2_int, h2_eq, Finset.sum_insert ha]⟩
      obtain ⟨hsum_int, hint_sum_eq⟩ := hsum_int_s (Finset.Icc 1 n) hterm_int
      have hsum_meas : Measurable (fun ω ↦ ∑ l ∈ Finset.Icc 1 n, term l ω) := by
        induction (Finset.Icc 1 n) using Finset.induction_on with
        | empty => simp [measurable_const]
        | @insert a s ha ih =>
          have hfn : (fun ω ↦ ∑ l ∈ insert a s, term l ω) =
              fun ω ↦ term a ω + ∑ l ∈ s, term l ω := by
            ext ω; exact Finset.sum_insert ha
          rw [hfn]; exact (hterm_meas a).add ih
      have hexp_sum_int : Integrable (fun ω ↦ Real.exp (∑ l ∈ Finset.Icc 1 n, term l ω)) μ := by
        refine Integrable.mono' (integrable_const 1)
          (Real.measurable_exp.comp hsum_meas).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hexp_le_one ω
      have hjensen := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
        isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) hsum_int hexp_sum_int
      have hint_sum_le : ∫ ω, (∑ l ∈ Finset.Icc 1 n, term l ω) ∂μ ≤ 0 := by
        rw [← Real.exp_le_exp, Real.exp_zero]
        exact hjensen.trans ((integral_mono hexp_sum_int (integrable_const 1) hexp_le_one).trans
          (by simp))
      rw [hint_sum_eq] at hint_sum_le
      have hrew : ∑ l ∈ Finset.Icc 1 n, ∫ ω, term l ω ∂μ =
          ∑ k ∈ Finset.Icc 1 n, ∫ ω, g k ω ∂μ := by
        refine Finset.sum_bij (fun l _ ↦ n - l + 1)
          (fun l hl ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hl; omega,
            by have := Finset.mem_Icc.mp hl; omega⟩)
          (fun l₁ hl₁ l₂ hl₂ heq ↦ by
            have := Finset.mem_Icc.mp hl₁; have := Finset.mem_Icc.mp hl₂; omega)
          (fun k hk ↦ ⟨n - k + 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
            by have := Finset.mem_Icc.mp hk; omega⟩,
            by have := Finset.mem_Icc.mp hk; omega⟩)
          (fun l hl ↦
            (hshift_ident n l (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2).integral_eq)
      rwa [← hrew]
    have hg_tendsto : Tendsto (fun k ↦ ∫ ω, g k ω ∂μ) atTop (𝓝 (∫ ω, f₁ ω ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ |Real.log (1 - (β 1 ω : ℝ))| + |C|)
        (fun k ↦ (hg_meas k).aestronglyMeasurable)
        (hlog1m_int.norm.add (integrable_const |C|))
        (fun k ↦ Eventually.of_forall fun ω ↦ ?_)
        (Eventually.of_forall fun ω ↦ ?_)
      · rw [Real.norm_eq_abs, abs_le]
        have hlog_abs : (0 : ℝ) ≤ |Real.log (1 - (β 1 ω : ℝ))| := abs_nonneg _
        exact ⟨(by linarith [(hg_bounds k ω).1, neg_abs_le (Real.log (1 - (β 1 ω : ℝ))), hC0]),
          (hg_bounds k ω).2.trans (by linarith [le_abs_self C, hlog_abs])⟩
      · have htv : Tendsto
            (fun k ↦ tvDist (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) (k + 1) 1 : Measure Fitness)
              (randomQuenchedLimit β Q h 1 ω : Measure Fitness)) atTop (𝓝 0) := by
          have hlim := quenchedLimit_tendsto_tv (fun m ↦ β (m + 1) ω) Q h hQ0 hQh
            (fun m ↦ hβ_lt (m + 1 + 1) ω) 0
          refine (tendsto_congr' (Eventually.of_forall fun k ↦ ?_)).mpr hlim
          have hb_shift : ∀ j ≤ k,
              backwardSeq (fun m ↦ β m ω) Q (diracLaw h) (k + 1) (j + 1) =
                backwardSeq (fun m ↦ β (m + 1) ω) Q (diracLaw h) k j := by
            intro j hjk
            induction hd : k - j generalizing j with
            | zero =>
              rw [backwardSeq_of_ge _ _ _ (by omega : k + 1 ≤ j + 1),
                backwardSeq_of_ge _ _ _ (by omega : k ≤ j)]
            | succ d ih =>
              rw [backwardSeq_of_lt _ _ _ (by omega : j + 1 < k + 1),
                backwardSeq_of_lt _ _ _ (by omega : j < k),
                ih (j + 1) (by omega) (by omega)]
          have hql_shift : randomQuenchedLimit β Q h 1 ω =
              quenchedLimit (fun m ↦ β (m + 1) ω) Q h 0 := by
            rw [randomQuenchedLimit_def]
            exact quenchedLimit_shift (fun m ↦ β m ω) Q h 1
          rw [hb_shift 0 (Nat.zero_le k), hql_shift]
        have hmean_lim : Tendsto
            (fun k ↦ meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) (k + 1) 1))
            atTop (𝓝 (meanFitness (randomQuenchedLimit β Q h 1 ω))) :=
          tendsto_meanFitness_of_tendsto_tv htv
        have hquot_lim : Tendsto
            (fun k ↦ (h : ℝ) * (1 - (β 1 ω : ℝ)) /
              meanFitness (backwardSeq (fun m ↦ β m ω) Q (diracLaw h) (k + 1) 1))
            atTop (𝓝 ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
              meanFitness (randomQuenchedLimit β Q h 1 ω))) :=
          tendsto_const_nhds.div hmean_lim
            (meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt 1 ω).ne'
        have hlog_lim : Tendsto (fun k ↦ g (k + 1) ω) atTop (𝓝 (f₁ ω)) :=
          (Real.continuousAt_log (div_pos
            (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
            (meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt 1 ω)).ne').tendsto.comp
            hquot_lim
        exact (tendsto_add_atTop_iff_nat 1).mp hlog_lim
    have hg_int_nonpos : ∀ m : ℕ, 1 ≤ m → ∫ ω, g m ω ∂μ ≤ 0 := by
      intro m hm1
      have hbound_N : ∀ N : ℕ,
          (m - 1 : ℝ) * (∫ ω, g 1 ω ∂μ) + (N + 1 : ℝ) * (∫ ω, g m ω ∂μ) ≤ 0 := by
        intro N
        have hsum := hsum_le_zero (m + N) (by omega)
        have hunion : Finset.Icc 1 (m + N) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (m + N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (m + N)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          have := Finset.mem_Icc.mp hk1; have := Finset.mem_Icc.mp hk2; omega
        rw [hunion, Finset.sum_union hdisj] at hsum
        have h1 : (m - 1 : ℝ) * (∫ ω, g 1 ω ∂μ) ≤ ∑ k ∈ Finset.Icc 1 (m - 1), ∫ ω, g k ω ∂μ := by
          have hcard : ((Finset.Icc 1 (m - 1)).card : ℝ) = (m - 1 : ℝ) := by
            rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel, Nat.cast_sub hm1, Nat.cast_one]
          calc (m - 1 : ℝ) * (∫ ω, g 1 ω ∂μ)
              = ∑ _ ∈ Finset.Icc 1 (m - 1), ∫ ω, g 1 ω ∂μ := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard]
            _ ≤ ∑ k ∈ Finset.Icc 1 (m - 1), ∫ ω, g k ω ∂μ := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hk' := Finset.mem_Icc.mp hk
                exact integral_mono (hg_int 1) (hg_int k) fun ω ↦ hg_anti le_rfl hk'.1 ω
        have h2 : (N + 1 : ℝ) * (∫ ω, g m ω ∂μ) ≤ ∑ k ∈ Finset.Icc m (m + N), ∫ ω, g k ω ∂μ := by
          have hcard : ((Finset.Icc m (m + N)).card : ℝ) = (N + 1 : ℝ) := by
            rw [Nat.card_Icc]; have : m + N + 1 - m = N + 1 := by omega
            rw [this]; push_cast; ring
          calc (N + 1 : ℝ) * (∫ ω, g m ω ∂μ)
              = ∑ _ ∈ Finset.Icc m (m + N), ∫ ω, g m ω ∂μ := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard]
            _ ≤ ∑ k ∈ Finset.Icc m (m + N), ∫ ω, g k ω ∂μ := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hk' := Finset.mem_Icc.mp hk
                exact integral_mono (hg_int m) (hg_int k) fun ω ↦ hg_anti hm1 hk'.1 ω
        linarith
      have hdiv_N : ∀ N : ℕ, ∫ ω, g m ω ∂μ ≤ -((m - 1 : ℝ) * (∫ ω, g 1 ω ∂μ)) / (N + 1 : ℝ) := by
        intro N
        have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hN]
        linarith [hbound_N N]
      have hlim_zero : Tendsto (fun N : ℕ ↦ -((m - 1 : ℝ) * (∫ ω, g 1 ω ∂μ)) / ((N : ℝ) + 1))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_zero hdiv_N
    exact le_of_tendsto' ((tendsto_add_atTop_iff_nat 1).mpr hg_tendsto)
      fun m ↦ hg_int_nonpos (m + 1) (by omega)

/-- `Corollary 4` (part 3): if `Q({h}) = 0` and `\mathcal{I}(h) > 0` a.s., then
`\E[\ln(h(1 - \beta_1) / \int y \mathcal{I}(dy))] = 0`. -/
theorem expectation_scaledLog_eq_zero_of_condensation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hQ_atom : (Q : Measure Fitness) {h} = 0)
    (hcond : ∀ᵐ ω ∂μ, 0 < (randomQuenchedLimit β Q h 0 ω : Measure Fitness) {h}) :
    let C := Real.log ((h : ℝ) / meanFitness Q)
    let f := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
      meanFitness (randomQuenchedLimit β Q h 0 ω))
    upperBoundedExpectation μ C f = 0 := by
  intro C f
  refine le_antisymm
    (expectation_scaledLog_nonpos hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh hQ_atom) ?_
  rw [← upperBoundedExpectation_scaledLog_shift_eq hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh 1]
  obtain ⟨hmQ_pos, hh_ne, hh_pos⟩ := pos_params_of_supSupport_le hQ0 hQh
  let f₁ := fun ω ↦ Real.log ((h : ℝ) * (1 - (β 1 ω : ℝ)) /
    meanFitness (randomQuenchedLimit β Q h 1 ω))
  have hf₁_meas : Measurable f₁ := Real.measurable_log.comp
    ((measurable_const.mul (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas 1)))).div
      (measurable_meanFitness.comp (measurable_randomQuenchedLimit hβ_meas Q h 1)))
  have hf₁_le : ∀ ω, f₁ ω ≤ C := fun ω ↦ by
    apply Real.log_le_log
    · exact div_pos (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt 1 ω))))
        (meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt 1 ω)
    · exact div_le_div₀ hh_pos.le
        (mul_le_of_le_one_right hh_pos.le (by linarith [unitInterval.nonneg (β 1 ω)]))
        hmQ_pos (meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt 1 ω)
  refine zero_le_upperBoundedExpectation_of_trunc_nonneg hf₁_meas hf₁_le fun M hM ↦ ?_
  let X : ℕ → Ω → ℝ := fun k ω ↦ max (-M)
    (Real.log ((h : ℝ) * (1 - (β (k + 1) ω : ℝ)) /
      meanFitness (randomQuenchedLimit β Q h (k + 1) ω)))
  have hX0 : X 0 = fun ω ↦ max (-M) (f₁ ω) := by
    ext ω; simp [X, f₁]
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    measurable_const.max (Real.measurable_log.comp
      ((measurable_const.mul
        (measurable_const.sub (measurable_coe_fitness.comp (hβ_meas (k + 1))))).div
        (measurable_meanFitness.comp (measurable_randomQuenchedLimit hβ_meas Q h (k + 1)))))
  have hX_erg : IsErgodicProcess X μ := by
    have hshift_indep : iIndepFun (fun k : ℕ ↦ fun ω ↦ β (k + 1) ω) μ :=
      hβ_indep.precomp (g := fun k : ℕ ↦ k + 1) fun _ _ hkl ↦ Nat.succ_inj.mp hkl
    have hshift_ident : ∀ k, IdentDistrib (fun ω ↦ β (k + 1) ω) (fun ω ↦ β 1 ω) μ μ := fun k ↦
      { aemeasurable_fst := (hβ_meas (k + 1)).aemeasurable
        aemeasurable_snd := (hβ_meas 1).aemeasurable
        map_eq := by rw [hβ_law (k + 1), hβ_law 1] }
    have herg_β := isErgodicProcess_of_iIndepFun_identDistrib hshift_indep hshift_ident
    let Φ : (ℕ → Fitness) → ℝ := fun b ↦ max (-M)
      (Real.log ((h : ℝ) * (1 - (b 0 : ℝ)) / meanFitness (quenchedLimit b Q h 0)))
    have hΦ_meas : Measurable Φ := measurable_const.max (Real.measurable_log.comp
      ((measurable_const.mul
        (measurable_const.sub (measurable_coe_fitness.comp (measurable_pi_apply 0)))).div
        (measurable_meanFitness.comp (measurable_quenchedLimit Q h 0))))
    have hX_eq : X = ProbabilityTheory.slidingBlockFactor Φ (fun k ω ↦ β (k + 1) ω) := by
      ext k ω
      simp only [X, Φ, ProbabilityTheory.slidingBlockFactor_apply,
        TauCeti.Probability.processShift_apply]
      rw [randomQuenchedLimit_def, quenchedLimit_shift _ Q h (k + 1)]
      have hb_eq : (fun m ↦ β (m + (k + 1)) ω) =
          TauCeti.Probability.processShift (fun k ω ↦ β (k + 1) ω) k ω := by
        ext m; rw [TauCeti.Probability.processShift_apply]
        exact congrArg (fun r ↦ (β r ω : ℝ)) (show m + (k + 1) = k + m + 1 by omega)
      rw [hb_eq]
    rw [hX_eq]; exact herg_β.slidingBlockFactor hΦ_meas
  have hC0 : (0 : ℝ) ≤ |C| := abs_nonneg C
  have hX0_int : Integrable (X 0) μ := by
    rw [hX0]
    refine Integrable.mono' (integrable_const (M + |C|))
      (hX_meas 0).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left (-M) (f₁ ω), hC0],
      max_le (by linarith) ((hf₁_le ω).trans (by linarith [le_abs_self C]))⟩
  have hbirk := hX_erg.ae_tendsto_cesaro_integral (f := id) measurable_id hX0_int
  simp only [id_eq] at hbirk
  rw [hX0] at hbirk
  have hI0_pos : ∀ᵐ ω ∂μ, 0 < randomQuenchedMass β Q h 0 ω := by
    filter_upwards [hcond] with ω hω
    rw [randomQuenchedMass_eq_singleton β Q hQ0 hQh hβ_lt hQ_atom 0 ω, Measure.real,
      ENNReal.toReal_pos_iff]
    exact ⟨hω, measure_lt_top _ _⟩
  obtain ⟨ω, hI0, havg⟩ := (hI0_pos.and hbirk).exists
  have hprod_ge : ∀ n : ℕ, 1 ≤ n →
      Real.log (randomQuenchedMass β Q h 0 ω) ≤ ∑ k ∈ Finset.range n, X k ω := by
    intro n _
    have hmom := quenchedMomentProd_tendsto (fun m ↦ β m ω) Q h hQ0 hQh (fun m ↦ hβ_lt _ ω)
    have hanti := quenchedMomentProd_antitone (fun m ↦ β m ω) Q h hQ0 hQh (fun m ↦ hβ_lt _ ω)
    have hle_n : randomQuenchedMass β Q h 0 ω ≤
        (∫ y : Fitness, ((y : ℝ) / (h : ℝ)) ^ n
          ∂(randomQuenchedLimit β Q h n ω : Measure Fitness)) *
          ∏ l ∈ Finset.Icc 1 n,
            (h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω) :=
      hanti.le_of_tendsto hmom n
    have hint_le_one :
        ∫ y : Fitness, ((y : ℝ) / (h : ℝ)) ^ n
          ∂(randomQuenchedLimit β Q h n ω : Measure Fitness) ≤ 1 := by
      have hae_le : (fun y : Fitness ↦ ((y : ℝ) / (h : ℝ)) ^ n) =ᵐ[
          (randomQuenchedLimit β Q h n ω : Measure Fitness)]
          fun y : Fitness ↦ min 1 (((y : ℝ) / (h : ℝ)) ^ n) := by
        filter_upwards [ae_le_supSupport (randomQuenchedLimit β Q h n ω)] with y hy
        have hy_le_h := hy.trans (randomQuenchedLimit_supSupport_le β Q hQh n ω)
        exact (min_eq_right (pow_le_one₀ (div_nonneg y.2.1 hh_pos.le)
          ((div_le_one hh_pos).mpr hy_le_h))).symm
      rw [integral_congr_ae hae_le]
      calc ∫ y : Fitness, min 1 (((y : ℝ) / (h : ℝ)) ^ n)
              ∂(randomQuenchedLimit β Q h n ω : Measure Fitness)
          ≤ ∫ _ : Fitness, (1 : ℝ) ∂(randomQuenchedLimit β Q h n ω : Measure Fitness) :=
            integral_mono (Integrable.mono' (integrable_const 1)
              (measurable_const.min
                ((measurable_coe_fitness.div_const _).pow_const n)).aestronglyMeasurable
              (Eventually.of_forall fun y ↦ by
                rw [Real.norm_of_nonneg
                  (le_min zero_le_one (pow_nonneg (div_nonneg y.2.1 hh_pos.le) n))]
                exact min_le_left _ _))
              (integrable_const 1) fun _ ↦ min_le_left _ _
        _ = 1 := by simp
    have hprod_pos : 0 < ∏ l ∈ Finset.Icc 1 n,
        (h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω) :=
      Finset.prod_pos fun l _ ↦ div_pos
        (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt l ω))))
        (meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt l ω)
    have hI0_le_prod : randomQuenchedMass β Q h 0 ω ≤
        ∏ l ∈ Finset.Icc 1 n,
          (h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω) := by
      calc randomQuenchedMass β Q h 0 ω
          ≤ (∫ y : Fitness, ((y : ℝ) / (h : ℝ)) ^ n
              ∂(randomQuenchedLimit β Q h n ω : Measure Fitness)) *
              ∏ l ∈ Finset.Icc 1 n,
                (h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω) := hle_n
        _ ≤ 1 * ∏ l ∈ Finset.Icc 1 n,
              (h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω) :=
            mul_le_mul_of_nonneg_right hint_le_one hprod_pos.le
        _ = _ := one_mul _
    have hlog_prod := Real.log_le_log hI0 hI0_le_prod
    have hlog_eq : Real.log (∏ l ∈ Finset.Icc 1 n,
        (h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω)) =
        ∑ l ∈ Finset.Icc 1 n,
          Real.log ((h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω)) :=
      Real.log_prod fun l _ ↦ (div_pos
        (mul_pos hh_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hβ_lt l ω))))
        (meanFitness_randomQuenchedLimit_pos β Q hQ0 hQh hβ_lt l ω)).ne'
    rw [hlog_eq] at hlog_prod
    refine hlog_prod.trans ?_
    have hbij : ∑ l ∈ Finset.Icc 1 n,
          Real.log ((h : ℝ) * (1 - (β l ω : ℝ)) / meanFitness (randomQuenchedLimit β Q h l ω)) =
        ∑ k ∈ Finset.range n,
          Real.log ((h : ℝ) * (1 - (β (k + 1) ω : ℝ)) /
            meanFitness (randomQuenchedLimit β Q h (k + 1) ω)) := by
      refine Finset.sum_bij (fun l _ ↦ l - 1)
        (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega))
        (fun l₁ hl₁ l₂ hl₂ heq ↦ by
          have := Finset.mem_Icc.mp hl₁; have := Finset.mem_Icc.mp hl₂; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
          Nat.succ_sub_one k⟩)
        (fun l hl ↦ by
          have := Finset.mem_Icc.mp hl
          have hl1 : l - 1 + 1 = l := by omega
          rw [hl1])
    rw [hbij]
    exact Finset.sum_le_sum fun k _ ↦ le_max_right _ _
  have hlower : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (randomQuenchedMass β Q h 0 ω))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using h1.mul_const (Real.log (randomQuenchedMass β Q h 0 ω))
  refine le_of_tendsto_of_tendsto' hlower havg fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact mul_le_mul_of_nonneg_left (hprod_ge n hn) (by positivity)

end Papers.arxiv_2001_07033
