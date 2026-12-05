module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Zhou, Ness Shroff, Adam Wierman,
   "Asymptotically Optimal Load Balancing in Large-scale Heterogeneous Systems with Multiple
   Dispatchers", arXiv:2002.08908 (v1), https://arxiv.org/abs/2002.08908v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_08908.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Steady-State Lower Bound and Asymptotically Vanishing Unused Service

Formalization of Lemma 1 (, `model.tex:72-81`) and Lemma 6
(, `proof.tex:296-335`) from `arXiv:2002.08908v1` under standard Lean
axioms:

* `IsStationaryStep`: steady-state one-step coupling `(Q(t), A(t), S(t))` valid for any
  throughput-optimal policy with exogenous arrivals, independent offered services, stationary
  queues, and finite second moment.
* `ledStepPMF`, `ledStepKernel`, `ledStepMeasure`, and `isStationaryStep_ledStepMeasure`:
  construction of the stationary step law from any invariant probability measure `π` on
  `ReachableState sys pol` with finite second moments.
* `stationaryStep_unused_one_norm`, `stationaryStep_unused_sq_le`,
  `stationaryStep_queue_balance`, `stationaryStep_queue_mul_unused_le`.
* `lem_unused_service_general`, `lem_unused_service`, `lem_lower_bound_general`, and
  `lem_lower_bound`.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2002_08908

/-! ### 1. Bochner Cauchy–Schwarz and measurability helpers -/

section BochnerHelpers

private abbrev StepTriple (N : ℕ) : Type := (Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ)

private lemma cMeas {α β : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] {f : α → β} : Measurable f := measurable_of_countable f

private lemma cMeasSet {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (s : Set α) : MeasurableSet s := (Set.to_countable s).measurableSet

private lemma cASM {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {μ : Measure α} {f : α → ℝ} : AEStronglyMeasurable f μ := cMeas.aestronglyMeasurable

private lemma cAM {α β : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] {μ : Measure α} {f : α → β} : AEMeasurable f μ := cMeas.aemeasurable

private lemma cIntMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable α]
    [MeasurableSingletonClass α] [Countable β] [MeasurableSingletonClass β]
    {μ : Measure α} (f : α → β) (g : β → ℝ) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂(μ.map f) := (integral_map cAM cASM).symm

private lemma cIntegrableMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable α]
    [MeasurableSingletonClass α] [Countable β] [MeasurableSingletonClass β]
    {μ : Measure α} (f : α → β) (g : β → ℝ) :
    Integrable (fun x ↦ g (f x)) μ ↔ Integrable g (μ.map f) :=
  (integrable_map_measure cASM cAM).symm

private lemma int_nn {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} {f u : Ω → ℝ} (hu : Integrable u μ) (h0 : ∀ ω, 0 ≤ f ω)
    (hle : ∀ ω, f ω ≤ u ω) : Integrable f μ :=
  hu.mono' cASM (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hle ω)

private lemma iAdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma iSub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private lemma int_mul_of_sq {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  ((iAdd hf2 hg2).div_const 2).mono' cASM (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)])

private lemma int_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  have hfg := int_mul_of_sq hf2 hg2
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * (∫ ω, f ω ^ 2 ∂μ) - 2 * t * (∫ ω, f ω * g ω ∂μ) +
      (∫ ω, g ω ^ 2 ∂μ) := by
    have hrew : (fun ω ↦ (t * f ω - g ω) ^ 2) =
        fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2 := by
      ext ω; ring
    have hnn : 0 ≤ ∫ ω, (t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2) ∂μ :=
      hrew ▸ integral_nonneg fun ω ↦ sq_nonneg _
    rw [integral_add (iSub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))) hg2,
      integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le (integral_nonneg fun ω ↦ sq_nonneg (f ω)) with hA0 | hApos
  · have hB0 : (∫ ω, f ω * g ω ∂μ) = 0 := by
      by_contra hB
      let C := ∫ ω, g ω ^ 2 ∂μ
      let B := ∫ ω, f ω * g ω ∂μ
      have hBne : B ≠ 0 := hB
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
      linarith
    rw [hB0, ← hA0]; norm_num
  · let A := ∫ ω, f ω ^ 2 ∂μ; let B := ∫ ω, f ω * g ω ∂μ; let C := ∫ ω, g ω ^ 2 ∂μ
    have hq := hquad (B / A)
    have hid : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    have hle : B ^ 2 / A ≤ C := by linarith
    exact (div_le_iff₀ hApos).mp hle |>.trans_eq (mul_comm _ _)

private lemma abs_int_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    |∫ ω, f ω * g ω ∂μ| ≤ Real.sqrt ((∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ)) :=
  (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (int_mul_sq_le hf2 hg2))

private lemma memLp2_of_sq {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq cASM).mpr hf2

private lemma queueL1_sq_le {N : ℕ} (q : Fin N → ℕ) :
    queueL1 q ^ 2 ≤ (N : ℝ) * ‖queueVec q‖ ^ 2 := by
  rw [queueL1_def, norm_sq_eq_sum]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun n : Fin N ↦ (q n : ℝ))

private lemma prod_prod_snd_singleton {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (μ₁ : Measure α) (μ₂ : Measure β)
    (μ₃ : Measure γ) [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    (S : Set (α × β)) (hS : MeasurableSet S) (c : γ) :
    (μ₁.prod (μ₂.prod μ₃)) {e | (e.1, e.2.1) ∈ S ∧ e.2.2 = c} =
      (μ₁.prod (μ₂.prod μ₃)) {e | (e.1, e.2.1) ∈ S} * μ₃ {c} := by
  have hmS : Measurable fun e : α × β × γ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (e.1, e.2.1) :=
    (Measurable.indicator measurable_const hS).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))
  have hmc : Measurable fun e : α × β × γ ↦
      ({c} : Set γ).indicator (fun _ ↦ (1 : ℝ≥0∞)) e.2.2 :=
    (Measurable.indicator measurable_const (measurableSet_singleton c)).comp
      (measurable_snd.comp measurable_snd)
  have hmProd : Measurable fun e : α × β × γ ↦
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (e.1, e.2.1) *
        ({c} : Set γ).indicator (fun _ ↦ 1) e.2.2 := hmS.mul hmc
  have hT_meas : MeasurableSet {e : α × β × γ | (e.1, e.2.1) ∈ S ∧ e.2.2 = c} :=
    (hS.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      ((measurableSet_singleton c).preimage (measurable_snd.comp measurable_snd))
  have hS_meas : MeasurableSet {e : α × β × γ | (e.1, e.2.1) ∈ S} :=
    hS.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h1 : (μ₁.prod (μ₂.prod μ₃)) {e | (e.1, e.2.1) ∈ S ∧ e.2.2 = c} =
      ∫⁻ e, S.indicator (fun _ ↦ 1) (e.1, e.2.1) *
        ({c} : Set γ).indicator (fun _ ↦ 1) e.2.2 ∂(μ₁.prod (μ₂.prod μ₃)) := by
    rw [← (lintegral_indicator_const hT_meas (1 : ℝ≥0∞)).trans (one_mul _)]
    exact lintegral_congr fun ⟨a, b, s⟩ ↦ by
      by_cases hS' : (a, b) ∈ S <;> by_cases hs : s = c <;> simp [hS', hs]
  have h2 : (μ₁.prod (μ₂.prod μ₃)) {e | (e.1, e.2.1) ∈ S} =
      ∫⁻ e, S.indicator (fun _ ↦ 1) (e.1, e.2.1) ∂(μ₁.prod (μ₂.prod μ₃)) := by
    rw [← (lintegral_indicator_const hS_meas (1 : ℝ≥0∞)).trans (one_mul _)]
    exact lintegral_congr fun ⟨a, b, s⟩ ↦ by by_cases hS' : (a, b) ∈ S <;> simp [hS']
  rw [h1, h2, MeasureTheory.lintegral_prod _ hmProd.aemeasurable,
    MeasureTheory.lintegral_prod _ hmS.aemeasurable]
  have hR1 (a : α) : (∫⁻ ds : β × γ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, ds.1) *
        ({c} : Set γ).indicator (fun _ ↦ 1) ds.2 ∂(μ₂.prod μ₃)) =
      (∫⁻ b : β, S.indicator (fun _ ↦ 1) (a, b) ∂μ₂) * μ₃ {c} := by
    have hm1 : Measurable fun ds : β × γ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, ds.1) :=
      (Measurable.indicator measurable_const hS).comp (measurable_const.prodMk measurable_fst)
    have hm2 : Measurable fun ds : β × γ ↦ ({c} : Set γ).indicator (fun _ ↦ (1 : ℝ≥0∞)) ds.2 :=
      (Measurable.indicator measurable_const (measurableSet_singleton c)).comp measurable_snd
    have hm12 : Measurable fun ds : β × γ ↦
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, ds.1) * ({c} : Set γ).indicator (fun _ ↦ 1) ds.2 :=
      hm1.mul hm2
    rw [MeasureTheory.lintegral_prod _ hm12.aemeasurable]
    simp_rw [lintegral_const_mul _ (Measurable.indicator measurable_const
      (measurableSet_singleton c)), lintegral_indicator_const (measurableSet_singleton c), one_mul]
    exact lintegral_mul_const _ ((Measurable.indicator measurable_const hS).comp
      (measurable_const.prodMk measurable_id))
  have hR2 (a : α) : (∫⁻ ds : β × γ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, ds.1) ∂(μ₂.prod μ₃)) =
      ∫⁻ b : β, S.indicator (fun _ ↦ 1) (a, b) ∂μ₂ := by
    have hm1 : Measurable fun ds : β × γ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, ds.1) :=
      (Measurable.indicator measurable_const hS).comp (measurable_const.prodMk measurable_fst)
    rw [MeasureTheory.lintegral_prod _ hm1.aemeasurable]; simp
  simp_rw [hR1, hR2]
  exact lintegral_mul_const _ (Measurable.lintegral_prod_right'
    (Measurable.indicator measurable_const hS))

end BochnerHelpers

/-! ### 2. Stationary step law and LED realization -/

section StationaryStep

/-- Every `HeavyTrafficFamily M N` necessarily has at least one server (`NeZero N`) because
`0 < ε = (fam.sys ε).slack = μ_Σ - λ_Σ ≤ μ_Σ`. -/
theorem neZero_of_heavyTrafficFamily {M N : ℕ} (fam : HeavyTrafficFamily M N) : NeZero N := by
  refine ⟨fun hN0 ↦ ?_⟩
  subst hN0
  have hε : fam.ε₀ / 2 ∈ Set.Ioo 0 fam.ε₀ := ⟨half_pos fam.hε₀, half_lt_self fam.hε₀⟩
  have hsl := fam.hSlack (fam.ε₀ / 2) hε
  rw [LoadBalancingSystem.slack_def, LoadBalancingSystem.totalServiceMean_def, Finset.univ_eq_empty,
    Finset.sum_empty, zero_sub] at hsl
  linarith [hε.1, (fam.sys (fam.ε₀ / 2)).totalArrivalMean_nonneg]

/-- Steady-state one-step joint distribution `ν` of `(Q(t), A_routed(t), S(t))` under any
throughput-optimal load-balancing policy (`model.tex:72-81`, `proof.tex:305-335`). -/
def IsStationaryStep {M N : ℕ} (sys : LoadBalancingSystem M N)
    (ν : Measure ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ))) : Prop :=
  IsProbabilityMeasure ν ∧
  ν.map (fun x ↦ nextQueue x.1 x.2.1 x.2.2) = ν.map Prod.fst ∧
  ν.map (fun x ↦ (x.1, ∑ n : Fin N, x.2.1 n)) =
    (ν.map Prod.fst).prod (sys.arrLaw.toMeasure.map totalArrival) ∧
  ν.map (fun x ↦ ((x.1, x.2.1), x.2.2)) =
    (ν.map fun x ↦ (x.1, x.2.1)).prod (PMF.pi sys.servLaw).toMeasure ∧
  Integrable (fun x ↦ queueL1 x.1 ^ 2) ν

theorem isStationaryStep_iff {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ))} :
    IsStationaryStep sys ν ↔
      IsProbabilityMeasure ν ∧
      ν.map (fun x ↦ nextQueue x.1 x.2.1 x.2.2) = ν.map Prod.fst ∧
      ν.map (fun x ↦ (x.1, ∑ n : Fin N, x.2.1 n)) =
        (ν.map Prod.fst).prod (sys.arrLaw.toMeasure.map totalArrival) ∧
      ν.map (fun x ↦ ((x.1, x.2.1), x.2.2)) =
        (ν.map fun x ↦ (x.1, x.2.1)).prod (PMF.pi sys.servLaw).toMeasure ∧
      Integrable (fun x ↦ queueL1 x.1 ^ 2) ν := by rfl

/-- Single-slot triple `PMF` `(Q, A_routed, S)` from reachable state `z` under an LED policy. -/
noncomputable def ledStepPMF {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : ReachableState sys pol) : PMF ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ)) :=
  (slotSamplePMF sys pol z.1).map fun ω ↦ (z.1.1, routedArrivals ω.1 ω.2.1, ω.2.2.1)

lemma ledStepPMF_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : ReachableState sys pol) :
    ledStepPMF sys pol z = (slotSamplePMF sys pol z.1).map
      fun ω ↦ (z.1.1, routedArrivals ω.1 ω.2.1, ω.2.2.1) := by rfl

/-- Markov kernel lifting `z : ReachableState sys pol` to the one-step `(Q, A, S)` triple. -/
noncomputable def ledStepKernel {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    Kernel (ReachableState sys pol) ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ)) :=
  Kernel.ofPMF (ledStepPMF sys pol)

lemma ledStepKernel_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    ledStepKernel sys pol = Kernel.ofPMF (ledStepPMF sys pol) := by rfl

instance instIsMarkovKernelLedStepKernel {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) : IsMarkovKernel (ledStepKernel sys pol) := by
  rw [ledStepKernel_def]; infer_instance

/-- Steady-state one-step `(Q, A_routed, S)` distribution induced by a stationary measure `π`. -/
noncomputable def ledStepMeasure {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (π : Measure (ReachableState sys pol)) :
    Measure ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ)) :=
  π.bind (ledStepKernel sys pol)

lemma ledStepMeasure_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (π : Measure (ReachableState sys pol)) :
    ledStepMeasure sys pol π = π.bind (ledStepKernel sys pol) := by rfl

private lemma ledStepKernel_apply_eq {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : ReachableState sys pol) :
    ledStepKernel sys pol z = (slotSamplePMF sys pol z.1).toMeasure.map
      fun ω ↦ (z.1.1, routedArrivals ω.1 ω.2.1, ω.2.2.1) := by
  rw [ledStepKernel_def, Kernel.ofPMF_apply, ledStepPMF_def,
    PMF.toMeasure_map _ _ cMeas]

private lemma ledStepMeasure_map_apply {M N : ℕ} {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (π : Measure (ReachableState sys pol))
    (f : (Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → γ) (y : γ) :
    ((ledStepMeasure sys pol π).map f) {y} =
      ∫⁻ z, ((ledStepKernel sys pol z).map f) {y} ∂π := by
  rw [ledStepMeasure_def, Measure.map_apply cMeas (measurableSet_singleton y),
    Measure.bind_apply ((measurableSet_singleton y).preimage cMeas) cAM]
  exact lintegral_congr fun z ↦ by
    rw [Measure.map_apply cMeas (measurableSet_singleton y)]

theorem isProbabilityMeasure_ledStepMeasure {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (π : Measure (ReachableState sys pol)) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (ledStepMeasure sys pol π) :=
  ⟨by rw [ledStepMeasure_def, Measure.bind_apply MeasurableSet.univ cAM]; simp⟩

theorem ledStepMeasure_map_fst {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (π : Measure (ReachableState sys pol)) :
    (ledStepMeasure sys pol π).map Prod.fst = π.map fun z ↦ z.1.1 := by
  refine Measure.ext_of_singleton fun q ↦ ?_
  rw [ledStepMeasure_map_apply, Measure.map_apply cMeas (measurableSet_singleton q)]
  have hm (z : ReachableState sys pol) :
      ((ledStepKernel sys pol z).map Prod.fst) {q} =
        ({q} : Set (Fin N → ℕ)).indicator (fun _ ↦ 1) z.1.1 := by
    rw [ledStepKernel_apply_eq, Measure.map_map measurable_fst cMeas]
    change ((slotSamplePMF sys pol z.1).toMeasure.map (fun _ ↦ z.1.1)) {q} = _
    rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _
      (measurableSet_singleton q)]; rfl
  simp_rw [hm]
  rw [← (lintegral_indicator_const ((measurableSet_singleton q).preimage cMeas)
    (1 : ℝ≥0∞)).trans (one_mul _)]
  rfl

theorem integral_ledStepMeasure_fst {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (π : Measure (ReachableState sys pol)) [IsProbabilityMeasure π] (f : (Fin N → ℕ) → ℝ) :
    (∫ x, f x.1 ∂(ledStepMeasure sys pol π)) = ∫ z, f z.1.1 ∂π := by
  have := isProbabilityMeasure_ledStepMeasure sys pol π
  rw [cIntMap (Prod.fst : StepTriple N → Fin N → ℕ) f, ledStepMeasure_map_fst,
    ← cIntMap (fun z : ReachableState sys pol ↦ z.1.1) f]

theorem isStationaryStep_ledStepMeasure {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) {π : Measure (ReachableState sys pol)}
    (hprob : IsProbabilityMeasure π) (hinv : (restrictedKernel sys pol).Invariant π)
    (hint2 : Integrable (fun z : ReachableState sys pol ↦ ‖queueVec z.1.1‖ ^ 2) π) :
    IsStationaryStep sys (ledStepMeasure sys pol π) := by
  have : IsProbabilityMeasure π := hprob
  have : IsProbabilityMeasure (ledStepMeasure sys pol π) :=
    isProbabilityMeasure_ledStepMeasure sys pol π
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · refine Measure.ext_of_singleton fun q ↦ ?_
    rw [ledStepMeasure_map_apply, ledStepMeasure_map_fst]
    have hpt (z : ReachableState sys pol) :
        ((ledStepKernel sys pol z).map fun x : StepTriple N ↦ nextQueue x.1 x.2.1 x.2.2) {q} =
          ((restrictedKernel sys pol z).map fun z' : ReachableState sys pol ↦ z'.1.1) {q} := by
      have hmap : ((restrictedKernel sys pol z).map Subtype.val) = ledKernel sys pol z.1 := by
        have h := congrArg (fun k : Kernel (ReachableState sys pol) (LEDState M N) ↦ k z)
          (Kernel.map_subtype (ledKernel sys pol) (measurableSet_reachableSet sys pol)
            (isClosedSet_reachableSet sys pol))
        simpa [restrictedKernel_def, Kernel.map_apply _ measurable_subtype_coe,
          Kernel.comap_apply] using h
      have hL : ((ledStepKernel sys pol z).map fun x : StepTriple N ↦
            nextQueue x.1 x.2.1 x.2.2) =
          (slotSamplePMF sys pol z.1).toMeasure.map
            fun ω ↦ nextQueue z.1.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 := by
        rw [ledStepKernel_apply_eq, Measure.map_map cMeas cMeas]; rfl
      have hR : ((restrictedKernel sys pol z).map fun z' : ReachableState sys pol ↦ z'.1.1) =
          (slotSamplePMF sys pol z.1).toMeasure.map
            fun ω ↦ nextQueue z.1.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 := by
        have h1 : (fun z' : ReachableState sys pol ↦ z'.1.1) = Prod.fst ∘ Subtype.val := rfl
        rw [h1, ← Measure.map_map measurable_fst measurable_subtype_coe, hmap, ledKernel_apply,
          Measure.map_map measurable_fst cMeas]
        congr 1; ext ω; simp [slotNextState_def]
      rw [hL, hR]
    simp_rw [hpt]
    have hbind : (∫⁻ z, ((restrictedKernel sys pol z).map fun z' : ReachableState sys pol ↦
        z'.1.1) {q} ∂π) = ((π.bind (restrictedKernel sys pol)).map
        fun z' : ReachableState sys pol ↦ z'.1.1) {q} := by
      rw [Measure.map_apply cMeas (measurableSet_singleton q),
        Measure.bind_apply ((measurableSet_singleton q).preimage cMeas) cAM]
      exact lintegral_congr fun z ↦ by
        rw [Measure.map_apply cMeas (measurableSet_singleton q)]
    rw [hbind, hinv.def]
  · refine Measure.ext_of_singleton fun ⟨q₀, a₀⟩ ↦ ?_
    rw [ledStepMeasure_map_apply, show ({(q₀, a₀)} : Set _) = {q₀} ×ˢ {a₀} from by ext; simp,
      Measure.prod_prod]
    have hpt (z : ReachableState sys pol) :
        ((ledStepKernel sys pol z).map fun x : StepTriple N ↦ (x.1, ∑ n : Fin N, x.2.1 n))
            ({q₀} ×ˢ {a₀}) =
          (ledStepKernel sys pol z).map Prod.fst {q₀} *
            (sys.arrLaw.toMeasure.map totalArrival) {a₀} := by
      have hcomp : ((ledStepKernel sys pol z).map fun x : StepTriple N ↦
            (x.1, ∑ n : Fin N, x.2.1 n)) =
          (slotSamplePMF sys pol z.1).toMeasure.map fun ω ↦ (z.1.1, totalArrival ω.1) := by
        rw [ledStepKernel_apply_eq, Measure.map_map cMeas cMeas]
        congr 1; ext ω <;> simp [sum_routedArrivals]
      rw [hcomp, Measure.map_apply cMeas (MeasurableSet.prod (measurableSet_singleton q₀)
        (measurableSet_singleton a₀))]
      by_cases hq : z.1.1 = q₀
      · subst hq
        have hpre : (fun ω : SlotSample M N ↦ (z.1.1, totalArrival ω.1)) ⁻¹' ({z.1.1} ×ˢ {a₀}) =
            (fun ω : SlotSample M N ↦ ω.1) ⁻¹' (totalArrival ⁻¹' {a₀}) := by ext; simp
        have hf1 : ((ledStepKernel sys pol z).map Prod.fst) {z.1.1} = 1 := by
          rw [ledStepKernel_apply_eq, Measure.map_map measurable_fst cMeas]
          change ((slotSamplePMF sys pol z.1).toMeasure.map (fun _ ↦ z.1.1)) {z.1.1} = 1
          rw [Measure.map_const, measure_univ, one_smul,
            Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
        have harr_eq : (slotSamplePMF sys pol z.1).toMeasure
            ((fun ω : SlotSample M N ↦ ω.1) ⁻¹' (totalArrival ⁻¹' {a₀})) =
            (sys.arrLaw.toMeasure.map totalArrival) {a₀} := by
          rw [← Measure.map_apply cMeas ((measurableSet_singleton a₀).preimage cMeas),
            (measurePreserving_arr_slotSample sys pol z.1).map_eq,
            ← Measure.map_apply cMeas (measurableSet_singleton a₀)]
        rw [hpre, hf1, one_mul, harr_eq]
      · have hemp : (fun ω : SlotSample M N ↦ (z.1.1, totalArrival ω.1)) ⁻¹' ({q₀} ×ˢ {a₀}) =
            ∅ := by ext; simp [hq]
        have hf0 : ((ledStepKernel sys pol z).map Prod.fst) {q₀} = 0 := by
          rw [ledStepKernel_apply_eq, Measure.map_map measurable_fst cMeas]
          change ((slotSamplePMF sys pol z.1).toMeasure.map (fun _ ↦ z.1.1)) {q₀} = 0
          rw [Measure.map_const, measure_univ, one_smul,
            Measure.dirac_apply' _ (measurableSet_singleton q₀)]
          simp [hq]
        rw [hemp, measure_empty, hf0, zero_mul]
    simp_rw [hpt, lintegral_mul_const _ cMeas]
    congr 1
    rw [← ledStepMeasure_map_apply]
  · refine Measure.ext_of_singleton fun ⟨⟨q₀, a₀⟩, s₀⟩ ↦ ?_
    rw [ledStepMeasure_map_apply, show ({((q₀, a₀), s₀)} : Set _) = {(q₀, a₀)} ×ˢ {s₀} from by
        ext; simp [Prod.ext_iff], Measure.prod_prod]
    have hpt (z : ReachableState sys pol) :
        ((ledStepKernel sys pol z).map fun x : StepTriple N ↦ ((x.1, x.2.1), x.2.2))
            ({(q₀, a₀)} ×ˢ {s₀}) =
          ((ledStepKernel sys pol z).map fun x : StepTriple N ↦ (x.1, x.2.1)) {(q₀, a₀)} *
            (PMF.pi sys.servLaw).toMeasure {s₀} := by
      have hmp := measurePreserving_exog_slotSample sys pol z.1
      have hL : ((ledStepKernel sys pol z).map fun x : StepTriple N ↦ ((x.1, x.2.1), x.2.2)) =
          (slotExogPMF sys pol z.1).toMeasure.map
            fun e ↦ ((z.1.1, routedArrivals e.1 e.2.1), e.2.2) := by
        rw [ledStepKernel_apply_eq, Measure.map_map cMeas cMeas, ← hmp.map_eq,
          Measure.map_map cMeas cMeas]; rfl
      have hR : ((ledStepKernel sys pol z).map fun x : StepTriple N ↦ (x.1, x.2.1)) =
          (slotExogPMF sys pol z.1).toMeasure.map fun e ↦ (z.1.1, routedArrivals e.1 e.2.1) := by
        rw [ledStepKernel_apply_eq, Measure.map_map cMeas cMeas, ← hmp.map_eq,
          Measure.map_map cMeas cMeas]; rfl
      rw [hL, hR, Measure.map_apply cMeas (MeasurableSet.prod
        (measurableSet_singleton _) (measurableSet_singleton _)),
        Measure.map_apply cMeas (measurableSet_singleton _),
        slotExogPMF_toMeasure]
      let S : Set ((Fin M → ℕ) × (Fin M → Fin N)) :=
        {ad | (z.1.1, routedArrivals ad.1 ad.2) = (q₀, a₀)}
      have hpre1 : (fun e : (Fin M → ℕ) × (Fin M → Fin N) × (Fin N → ℕ) ↦
            ((z.1.1, routedArrivals e.1 e.2.1), e.2.2)) ⁻¹' ({(q₀, a₀)} ×ˢ {s₀}) =
          {e | (e.1, e.2.1) ∈ S ∧ e.2.2 = s₀} := by
        ext ⟨a, d, s⟩; simp [S, Prod.ext_iff]
      have hpre2 : (fun e : (Fin M → ℕ) × (Fin M → Fin N) × (Fin N → ℕ) ↦
            (z.1.1, routedArrivals e.1 e.2.1)) ⁻¹' {(q₀, a₀)} =
          {e | (e.1, e.2.1) ∈ S} := by
        ext ⟨a, d, s⟩; simp [S]
      rw [hpre1, hpre2]
      exact prod_prod_snd_singleton _ _ _ S (cMeasSet S) s₀
    simp_rw [hpt, lintegral_mul_const _ cMeas]
    congr 1
    rw [← ledStepMeasure_map_apply]
  · have hqL1 : Integrable (fun z : ReachableState sys pol ↦ queueL1 z.1.1 ^ 2) π :=
      (hint2.const_mul (N : ℝ)).mono' cASM (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact queueL1_sq_le z.1.1)
    have hmap : Integrable (fun q : Fin N → ℕ ↦ queueL1 q ^ 2) (π.map fun z ↦ z.1.1) :=
      (cIntegrableMap (fun z : ReachableState sys pol ↦ z.1.1) (fun q ↦ queueL1 q ^ 2)).mp hqL1
    rw [← ledStepMeasure_map_fst] at hmap
    exact (cIntegrableMap (Prod.fst : StepTriple N → Fin N → ℕ)
      (fun q : Fin N → ℕ ↦ queueL1 q ^ 2)).mpr hmap

end StationaryStep

/-! ### 3. Stationary balance identities, unused service, and Lemma 1 / Lemma 6 -/

section UnusedAndLowerBound

private lemma map_arrSum_eq {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure (StepTriple N)} (hν : IsStationaryStep sys ν) :
    ν.map (fun x : StepTriple N ↦ ∑ n : Fin N, x.2.1 n) =
      sys.arrLaw.toMeasure.map totalArrival := by
  have := hν.1
  have hm := congrArg (Measure.map Prod.snd) hν.2.2.1
  rw [Measure.map_map measurable_snd cMeas, Measure.map_snd_prod] at hm
  have h1 : (ν.map Prod.fst) Set.univ = 1 := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp
  simpa [Function.comp_def, h1] using hm

private lemma map_serv_eq {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure (StepTriple N)} (hν : IsStationaryStep sys ν) :
    ν.map (fun x : StepTriple N ↦ x.2.2) = (PMF.pi sys.servLaw).toMeasure := by
  have := hν.1
  have hm := congrArg (Measure.map Prod.snd) hν.2.2.2.1
  rw [Measure.map_map measurable_snd cMeas, Measure.map_snd_prod] at hm
  have h1 : (ν.map fun x : StepTriple N ↦ (x.1, x.2.1)) Set.univ = 1 := by
    rw [Measure.map_apply cMeas MeasurableSet.univ]; simp
  simpa [Function.comp_def, h1] using hm

private lemma stationaryStep_int_q1 {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure (StepTriple N)} (hν : IsStationaryStep sys ν) :
    Integrable (fun x : StepTriple N ↦ queueL1 x.1) ν := by
  have := hν.1
  exact ((integrable_const 1).add hν.2.2.2.2).mono' cASM (ae_of_all _ fun x ↦ by
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (queueL1_nonneg _)]
    nlinarith [sq_nonneg (queueL1 x.1 - 1)])

private lemma stationaryStep_int_qnext {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure (StepTriple N)} (hν : IsStationaryStep sys ν) :
    Integrable (fun x : StepTriple N ↦ queueL1 (nextQueue x.1 x.2.1 x.2.2)) ν ∧
      Integrable (fun x : StepTriple N ↦ queueL1 (nextQueue x.1 x.2.1 x.2.2) ^ 2) ν := by
  have hq : Integrable queueL1 (ν.map Prod.fst) :=
    (cIntegrableMap (Prod.fst : StepTriple N → Fin N → ℕ) queueL1).mp
      (stationaryStep_int_q1 hν)
  have hq2 : Integrable (fun q : Fin N → ℕ ↦ queueL1 q ^ 2) (ν.map Prod.fst) :=
    (cIntegrableMap (Prod.fst : StepTriple N → Fin N → ℕ) (fun q ↦ queueL1 q ^ 2)).mp
      hν.2.2.2.2
  rw [← hν.2.1] at hq hq2
  exact ⟨(cIntegrableMap (fun x : StepTriple N ↦ nextQueue x.1 x.2.1 x.2.2) queueL1).mpr hq,
    (cIntegrableMap (fun x : StepTriple N ↦ nextQueue x.1 x.2.1 x.2.2)
      (fun q ↦ queueL1 q ^ 2)).mpr hq2⟩

private lemma stationaryStep_int_arr {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure (StepTriple N)} (hν : IsStationaryStep sys ν) :
    Integrable (fun x : StepTriple N ↦ (∑ n : Fin N, (x.2.1 n : ℝ))) ν ∧
      Integrable (fun x : StepTriple N ↦ (∑ n : Fin N, (x.2.1 n : ℝ)) ^ 2) ν := by
  have ha1 : Integrable (fun a : ℕ ↦ (a : ℝ)) (sys.arrLaw.toMeasure.map totalArrival) :=
    (cIntegrableMap totalArrival (fun a : ℕ ↦ (a : ℝ))).mp sys.integrable_totalArrival
  have ha2 : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) (sys.arrLaw.toMeasure.map totalArrival) :=
    (cIntegrableMap totalArrival (fun a : ℕ ↦ (a : ℝ) ^ 2)).mp (sys.integrable_pow_totalArrival 2).1
  rw [← map_arrSum_eq hν] at ha1 ha2
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_sum] using
      (cIntegrableMap (fun x : StepTriple N ↦ ∑ n : Fin N, x.2.1 n) (fun a : ℕ ↦ (a : ℝ))).mpr ha1
  · simpa only [Nat.cast_sum] using
      (cIntegrableMap (fun x : StepTriple N ↦ ∑ n : Fin N, x.2.1 n)
        (fun a : ℕ ↦ (a : ℝ) ^ 2)).mpr ha2

private lemma stationaryStep_int_serv {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure (StepTriple N)} (hν : IsStationaryStep sys ν) :
    (∀ (n : Fin N) (r : ℕ), Integrable (fun x : StepTriple N ↦ (x.2.2 n : ℝ) ^ r) ν) ∧
      Integrable (fun x : StepTriple N ↦ ∑ n : Fin N, (x.2.2 n : ℝ)) ν ∧
      Integrable (fun x : StepTriple N ↦ (∑ n : Fin N, (x.2.2 n : ℝ)) ^ 2) ν := by
  have h1 (n : Fin N) (r : ℕ) : Integrable (fun x : StepTriple N ↦ (x.2.2 n : ℝ) ^ r) ν := by
    have hs : Integrable (fun s : Fin N → ℕ ↦ (s n : ℝ) ^ r) (PMF.pi sys.servLaw).toMeasure :=
      (measurePreserving_eval_pmfPi sys.servLaw n).integrable_comp_of_integrable
        (sys.integrable_pow_serv n r).1
    rw [← map_serv_eq hν] at hs
    exact (cIntegrableMap (fun x : StepTriple N ↦ x.2.2)
      (fun s : Fin N → ℕ ↦ (s n : ℝ) ^ r)).mpr hs
  have hs1 : Integrable (fun x : StepTriple N ↦ ∑ n : Fin N, (x.2.2 n : ℝ)) ν :=
    integrable_finsetSum (Finset.univ : Finset (Fin N)) fun n _ ↦ by simpa using h1 n 1
  have hs2 : Integrable (fun x : StepTriple N ↦ (∑ n : Fin N, (x.2.2 n : ℝ)) ^ 2) ν := by
    have hbd : Integrable (fun x : StepTriple N ↦ (N : ℝ) * ∑ n : Fin N, (x.2.2 n : ℝ) ^ 2) ν :=
      (integrable_finsetSum (Finset.univ : Finset (Fin N)) fun n _ ↦ h1 n 2).const_mul (N : ℝ)
    exact int_nn hbd (fun _ ↦ sq_nonneg _) fun x ↦ by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun n : Fin N ↦ (x.2.2 n : ℝ))
  exact ⟨h1, hs1, hs2⟩

private lemma stationaryStep_int_unused {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure (StepTriple N)} (hν : IsStationaryStep sys ν) :
    Integrable (fun x : StepTriple N ↦ queueL1 (unusedService x.1 x.2.1 x.2.2)) ν ∧
      Integrable (fun x : StepTriple N ↦ queueL1 (unusedService x.1 x.2.1 x.2.2) ^ 2) ν ∧
      Integrable (fun x : StepTriple N ↦ ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2) ν := by
  have ⟨_, hs1, hs2⟩ := stationaryStep_int_serv hν
  have hu1 : Integrable (fun x : StepTriple N ↦ queueL1 (unusedService x.1 x.2.1 x.2.2)) ν :=
    int_nn hs1 (fun _ ↦ queueL1_nonneg _) fun x ↦ by
      rw [queueL1_def]
      exact Finset.sum_le_sum fun n _ ↦ Nat.cast_le.mpr (unusedService_le_service _ _ _ n)
  have hu2 : Integrable (fun x : StepTriple N ↦ queueL1 (unusedService x.1 x.2.1 x.2.2) ^ 2) ν :=
    int_nn hs2 (fun _ ↦ sq_nonneg _) fun x ↦ by
      rw [queueL1_def]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.sum_le_sum fun n _ ↦ Nat.cast_le.mpr (unusedService_le_service _ _ _ n)) 2
  have huv : Integrable (fun x : StepTriple N ↦ ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2) ν :=
    int_nn hu2 (fun _ ↦ sq_nonneg _) fun x ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_queueVec_le_queueL1 _) 2
  exact ⟨hu1, hu2, huv⟩

private lemma stationaryStep_nextQueue_integrals {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure (StepTriple N)} (hν : IsStationaryStep sys ν) :
    (∫ x : StepTriple N, queueL1 (nextQueue x.1 x.2.1 x.2.2) ∂ν) =
        (∫ x : StepTriple N, queueL1 x.1 ∂ν) ∧
      (∫ x : StepTriple N, queueL1 (nextQueue x.1 x.2.1 x.2.2) ^ 2 ∂ν) =
        (∫ x : StepTriple N, queueL1 x.1 ^ 2 ∂ν) := by
  constructor
  · rw [cIntMap (fun x : StepTriple N ↦ nextQueue x.1 x.2.1 x.2.2) queueL1, hν.2.1,
      ← cIntMap (Prod.fst : StepTriple N → Fin N → ℕ) queueL1]
  · rw [cIntMap (fun x : StepTriple N ↦ nextQueue x.1 x.2.1 x.2.2) (fun q ↦ queueL1 q ^ 2), hν.2.1,
      ← cIntMap (Prod.fst : StepTriple N → Fin N → ℕ) (fun q ↦ queueL1 q ^ 2)]

private lemma stationaryStep_arr_integrals {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure (StepTriple N)} (hν : IsStationaryStep sys ν) :
    (∫ x : StepTriple N, ∑ n : Fin N, (x.2.1 n : ℝ) ∂ν) = sys.totalArrivalMean ∧
      (∫ x : StepTriple N, (∑ n : Fin N, (x.2.1 n : ℝ)) ^ 2 ∂ν) =
        sys.totalArrivalVar + sys.totalArrivalMean ^ 2 := by
  have := hν.1
  have h1 : (∫ x : StepTriple N, ∑ n : Fin N, (x.2.1 n : ℝ) ∂ν) = sys.totalArrivalMean := by
    have hmap : (∫ x : StepTriple N, ((∑ n : Fin N, x.2.1 n : ℕ) : ℝ) ∂ν) =
        ∫ a : ℕ, (a : ℝ) ∂(ν.map fun x : StepTriple N ↦ ∑ n : Fin N, x.2.1 n) :=
      cIntMap (fun x : StepTriple N ↦ ∑ n : Fin N, x.2.1 n) (fun a : ℕ ↦ (a : ℝ))
    rw [map_arrSum_eq hν, ← cIntMap totalArrival (fun a : ℕ ↦ (a : ℝ)),
      ← sys.totalArrivalMean_def] at hmap
    simpa only [Nat.cast_sum] using hmap
  have h2 : (∫ x : StepTriple N, (∑ n : Fin N, (x.2.1 n : ℝ)) ^ 2 ∂ν) =
      sys.totalArrivalVar + sys.totalArrivalMean ^ 2 := by
    have hv := ProbabilityTheory.variance_eq_sub sys.memLp_totalArrival_two
    rw [← sys.totalArrivalVar_def, ← sys.totalArrivalMean_def] at hv
    have hmap : (∫ x : StepTriple N, ((∑ n : Fin N, x.2.1 n : ℕ) : ℝ) ^ 2 ∂ν) =
        ∫ a : ℕ, (a : ℝ) ^ 2 ∂(ν.map fun x : StepTriple N ↦ ∑ n : Fin N, x.2.1 n) :=
      cIntMap (fun x : StepTriple N ↦ ∑ n : Fin N, x.2.1 n) (fun a : ℕ ↦ (a : ℝ) ^ 2)
    rw [map_arrSum_eq hν, ← cIntMap totalArrival (fun a : ℕ ↦ (a : ℝ) ^ 2)] at hmap
    simp only [Nat.cast_sum] at hmap; rw [hmap]; dsimp [Pi.pow_apply] at hv; linarith
  exact ⟨h1, h2⟩

private lemma stationaryStep_serv_integrals {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure (StepTriple N)} (hν : IsStationaryStep sys ν) :
    (∫ x : StepTriple N, ∑ n : Fin N, (x.2.2 n : ℝ) ∂ν) = sys.totalServiceMean ∧
      (∫ x : StepTriple N, (∑ n : Fin N, (x.2.2 n : ℝ)) ^ 2 ∂ν) =
        sys.totalServiceVar + sys.totalServiceMean ^ 2 := by
  have := hν.1
  have h1 : (∫ x : StepTriple N, ∑ n : Fin N, (x.2.2 n : ℝ) ∂ν) = sys.totalServiceMean := by
    rw [integral_finsetSum (Finset.univ : Finset (Fin N)) fun n _ ↦ by
        simpa using (stationaryStep_int_serv hν).1 n 1, sys.totalServiceMean_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [cIntMap (fun x : StepTriple N ↦ x.2.2) (fun s : Fin N → ℕ ↦ (s n : ℝ)), map_serv_eq hν,
      sys.serviceMean_def, ← (measurePreserving_eval_pmfPi sys.servLaw n).map_eq,
      ← cIntMap (Function.eval n : (Fin N → ℕ) → ℕ) (fun s : ℕ ↦ (s : ℝ))]
  have h2 : (∫ x : StepTriple N, (∑ n : Fin N, (x.2.2 n : ℝ)) ^ 2 ∂ν) =
      sys.totalServiceVar + sys.totalServiceMean ^ 2 := by
    have hserv_sq : Integrable (fun s : Fin N → ℕ ↦ (∑ n : Fin N, (s n : ℝ)) ^ 2)
        (PMF.pi sys.servLaw).toMeasure := by
      have hm := (stationaryStep_int_serv hν).2.2
      rw [← map_serv_eq hν]
      exact (cIntegrableMap (fun x : StepTriple N ↦ x.2.2)
        (fun s : Fin N → ℕ ↦ (∑ n, (s n : ℝ)) ^ 2)).mp hm
    have hv := ProbabilityTheory.variance_eq_sub (memLp2_of_sq hserv_sq)
    rw [sys.variance_sum_servLaw_eq] at hv
    have hm1 : (∫ s : Fin N → ℕ, ∑ n : Fin N, (s n : ℝ) ∂(PMF.pi sys.servLaw).toMeasure) =
        sys.totalServiceMean := by
      rw [← map_serv_eq hν,
        ← cIntMap (fun x : StepTriple N ↦ x.2.2) (fun s : Fin N → ℕ ↦ ∑ n, (s n : ℝ))]
      exact h1
    rw [cIntMap (fun x : StepTriple N ↦ x.2.2) (fun s : Fin N → ℕ ↦ (∑ n, (s n : ℝ)) ^ 2),
      map_serv_eq hν]
    dsimp [Pi.pow_apply] at hv; rw [hm1] at hv; linarith
  exact ⟨h1, h2⟩

private lemma stationaryStep_cross_integrals {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure (StepTriple N)} (hν : IsStationaryStep sys ν) :
    (∫ x : StepTriple N, queueL1 x.1 * ∑ n : Fin N, (x.2.1 n : ℝ) ∂ν) =
        (∫ x : StepTriple N, queueL1 x.1 ∂ν) * sys.totalArrivalMean ∧
      (∫ x : StepTriple N, queueL1 x.1 * ∑ n : Fin N, (x.2.2 n : ℝ) ∂ν) =
        (∫ x : StepTriple N, queueL1 x.1 ∂ν) * sys.totalServiceMean ∧
      (∫ x : StepTriple N, (∑ n : Fin N, (x.2.1 n : ℝ)) * ∑ n : Fin N, (x.2.2 n : ℝ) ∂ν) =
        sys.totalArrivalMean * sys.totalServiceMean := by
  have := hν.1
  have hqa : (∫ x : StepTriple N, queueL1 x.1 * ∑ n : Fin N, (x.2.1 n : ℝ) ∂ν) =
      (∫ x : StepTriple N, queueL1 x.1 ∂ν) * sys.totalArrivalMean := by
    have hm : (∫ x : StepTriple N, queueL1 x.1 * ((∑ n : Fin N, x.2.1 n : ℕ) : ℝ) ∂ν) =
        ∫ y : (Fin N → ℕ) × ℕ, queueL1 y.1 * (y.2 : ℝ)
          ∂(ν.map fun x : StepTriple N ↦ (x.1, ∑ n : Fin N, x.2.1 n)) :=
      cIntMap (fun x : StepTriple N ↦ (x.1, ∑ n : Fin N, x.2.1 n))
        (fun y : (Fin N → ℕ) × ℕ ↦ queueL1 y.1 * (y.2 : ℝ))
    rw [hν.2.2.1, MeasureTheory.integral_prod_mul queueL1 (fun a : ℕ ↦ (a : ℝ)),
      ← cIntMap (Prod.fst : StepTriple N → Fin N → ℕ) queueL1,
      ← cIntMap totalArrival (fun a : ℕ ↦ (a : ℝ)), ← sys.totalArrivalMean_def] at hm
    simpa only [Nat.cast_sum] using hm
  have hqs : (∫ x : StepTriple N, queueL1 x.1 * ∑ n : Fin N, (x.2.2 n : ℝ) ∂ν) =
      (∫ x : StepTriple N, queueL1 x.1 ∂ν) * sys.totalServiceMean := by
    have hm : (∫ x : StepTriple N, queueL1 x.1 * ∑ n : Fin N, (x.2.2 n : ℝ) ∂ν) =
        ∫ y : ((Fin N → ℕ) × (Fin N → ℕ)) × (Fin N → ℕ),
          queueL1 y.1.1 * ∑ n : Fin N, (y.2 n : ℝ)
            ∂(ν.map fun x : StepTriple N ↦ ((x.1, x.2.1), x.2.2)) :=
      cIntMap (fun x : StepTriple N ↦ ((x.1, x.2.1), x.2.2))
        (fun y : ((Fin N → ℕ) × (Fin N → ℕ)) × (Fin N → ℕ) ↦
          queueL1 y.1.1 * ∑ n : Fin N, (y.2 n : ℝ))
    rw [hν.2.2.2.1, MeasureTheory.integral_prod_mul (fun qa : (Fin N → ℕ) × (Fin N → ℕ) ↦
        queueL1 qa.1) (fun s : Fin N → ℕ ↦ ∑ n : Fin N, (s n : ℝ)),
      ← cIntMap (fun x : StepTriple N ↦ (x.1, x.2.1))
        (fun qa : (Fin N → ℕ) × (Fin N → ℕ) ↦ queueL1 qa.1),
      ← map_serv_eq hν,
      ← cIntMap (fun x : StepTriple N ↦ x.2.2) (fun s : Fin N → ℕ ↦ ∑ n : Fin N, (s n : ℝ))] at hm
    rwa [(stationaryStep_serv_integrals hν).1] at hm
  have has : (∫ x : StepTriple N, (∑ n : Fin N, (x.2.1 n : ℝ)) * ∑ n : Fin N, (x.2.2 n : ℝ) ∂ν) =
      sys.totalArrivalMean * sys.totalServiceMean := by
    have hm : (∫ x : StepTriple N, (∑ n : Fin N, (x.2.1 n : ℝ)) * ∑ n : Fin N, (x.2.2 n : ℝ) ∂ν) =
        ∫ y : ((Fin N → ℕ) × (Fin N → ℕ)) × (Fin N → ℕ),
          (∑ n : Fin N, (y.1.2 n : ℝ)) * ∑ n : Fin N, (y.2 n : ℝ)
            ∂(ν.map fun x : StepTriple N ↦ ((x.1, x.2.1), x.2.2)) :=
      cIntMap (fun x : StepTriple N ↦ ((x.1, x.2.1), x.2.2))
        (fun y : ((Fin N → ℕ) × (Fin N → ℕ)) × (Fin N → ℕ) ↦
          (∑ n : Fin N, (y.1.2 n : ℝ)) * ∑ n : Fin N, (y.2 n : ℝ))
    rw [hν.2.2.2.1, MeasureTheory.integral_prod_mul (fun qa : (Fin N → ℕ) × (Fin N → ℕ) ↦
        ∑ n : Fin N, (qa.2 n : ℝ)) (fun s : Fin N → ℕ ↦ ∑ n : Fin N, (s n : ℝ)),
      ← cIntMap (fun x : StepTriple N ↦ (x.1, x.2.1))
        (fun qa : (Fin N → ℕ) × (Fin N → ℕ) ↦ ∑ n : Fin N, (qa.2 n : ℝ)),
      ← map_serv_eq hν,
      ← cIntMap (fun x : StepTriple N ↦ x.2.2) (fun s : Fin N → ℕ ↦ ∑ n : Fin N, (s n : ℝ))] at hm
    rwa [(stationaryStep_arr_integrals hν).1, (stationaryStep_serv_integrals hν).1] at hm
  exact ⟨hqa, hqs, has⟩

/-- **First-moment unused-service identity (, `proof.tex:308`):**
`E[‖Ū‖₁] = ε` under any stationary step law `ν`. -/
theorem stationaryStep_unused_one_norm {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ))} (hν : IsStationaryStep sys ν) :
    (∫ x, queueL1 (unusedService x.1 x.2.1 x.2.2) ∂ν) = sys.slack := by
  have hq := stationaryStep_int_q1 hν
  have hqn := (stationaryStep_int_qnext hν).1
  have ha := (stationaryStep_int_arr hν).1
  have hs := (stationaryStep_int_serv hν).2.1
  have hpt (x : StepTriple N) :
      queueL1 (unusedService x.1 x.2.1 x.2.2) =
        queueL1 (nextQueue x.1 x.2.1 x.2.2) - queueL1 x.1 -
          ∑ n : Fin N, (x.2.1 n : ℝ) + ∑ n : Fin N, (x.2.2 n : ℝ) := by
    have hb := queueL1_nextQueue_eq x.1 x.2.1 x.2.2
    simp only [queueL1_def] at hb ⊢; linarith
  simp_rw [hpt]
  rw [integral_add (iSub (iSub hqn hq) ha) hs, integral_sub (iSub hqn hq) ha,
    integral_sub hqn hq, (stationaryStep_nextQueue_integrals hν).1,
    (stationaryStep_arr_integrals hν).1, (stationaryStep_serv_integrals hν).1, sys.slack_def]
  ring

/-- Pointwise unused-service square bound in terms of `U` and `S^3 / S'`. -/
theorem stationaryStep_unused_sq_le {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ))} (hν : IsStationaryStep sys ν)
    {S' : ℝ} (hS' : 0 < S') :
    (∫ x, ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2 ∂ν) ≤
      S' * sys.slack + (N : ℝ) * (6 / sys.θ₂ ^ 3 * sys.D₂) / S' := by
  have ⟨hs3, _, _⟩ := stationaryStep_int_serv hν
  have hu := (stationaryStep_int_unused hν).1
  have hpt_u (u s : ℕ) (hus : u ≤ s) :
      (u : ℝ) ^ 2 ≤ S' * (u : ℝ) + (s : ℝ) ^ 3 / S' := by
    by_cases h : (s : ℝ) ≤ S'
    · have hu_le : (u : ℝ) ≤ S' := (Nat.cast_le.mpr hus).trans h
      have hsq : (u : ℝ) ^ 2 ≤ S' * (u : ℝ) := by nlinarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
      have hpos : 0 ≤ (s : ℝ) ^ 3 / S' := div_nonneg (pow_nonneg (Nat.cast_nonneg s) 3) hS'.le
      linarith
    · push Not at h
      have hle : (u : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr hus) 2
      have hcube : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 / S' := by
        rw [le_div_iff₀ hS']; nlinarith [sq_nonneg (s : ℝ)]
      linarith [mul_nonneg hS'.le (Nat.cast_nonneg u)]
  have hpt (x : StepTriple N) :
      ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2 ≤
        S' * queueL1 (unusedService x.1 x.2.1 x.2.2) +
          ∑ n : Fin N, (x.2.2 n : ℝ) ^ 3 / S' := by
    rw [norm_sq_eq_sum, queueL1_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ ↦ by
      simpa only [queueVec_apply] using hpt_u _ _ (unusedService_le_service _ _ _ n)
  have hsum3 : Integrable (fun x : StepTriple N ↦ ∑ n : Fin N, (x.2.2 n : ℝ) ^ 3 / S') ν :=
    integrable_finsetSum (Finset.univ : Finset (Fin N)) fun n _ ↦ (hs3 n 3).div_const S'
  have hmono := integral_mono (stationaryStep_int_unused hν).2.2 (iAdd (hu.const_mul S') hsum3) hpt
  rw [integral_add (hu.const_mul S') hsum3, integral_const_mul,
    stationaryStep_unused_one_norm hν,
    integral_finsetSum (Finset.univ : Finset (Fin N)) fun n _ ↦ (hs3 n 3).div_const S'] at hmono
  have hserv3 (n : Fin N) :
      (∫ x : StepTriple N, (x.2.2 n : ℝ) ^ 3 / S' ∂ν) ≤ (6 / sys.θ₂ ^ 3 * sys.D₂) / S' := by
    rw [integral_div]
    refine div_le_div_of_nonneg_right ?_ hS'.le
    rw [cIntMap (fun x : StepTriple N ↦ x.2.2) (fun s : Fin N → ℕ ↦ (s n : ℝ) ^ 3),
      map_serv_eq hν, cIntMap (Function.eval n : (Fin N → ℕ) → ℕ) (fun s : ℕ ↦ (s : ℝ) ^ 3),
      (measurePreserving_eval_pmfPi sys.servLaw n).map_eq]
    simpa [Nat.factorial] using (sys.integrable_pow_serv n 3).2
  have hsum_bd : (∑ n : Fin N, ∫ x : StepTriple N, (x.2.2 n : ℝ) ^ 3 / S' ∂ν) ≤
      (N : ℝ) * (6 / sys.θ₂ ^ 3 * sys.D₂) / S' :=
    (Finset.sum_le_sum fun n _ ↦ hserv3 n).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  linarith

/-- Stationary `L¹`-squared unused service bound `E[‖Ū‖₁²] ≤ N E[‖Ū‖²]`. -/
theorem stationaryStep_unused_L1_sq_le {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ))} (hν : IsStationaryStep sys ν) :
    (∫ x, queueL1 (unusedService x.1 x.2.1 x.2.2) ^ 2 ∂ν) ≤
      (N : ℝ) * ∫ x, ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2 ∂ν := by
  have ⟨_, hu2, huv⟩ := stationaryStep_int_unused hν
  exact (integral_mono hu2 (huv.const_mul (N : ℝ)) fun x ↦
    queueL1_sq_le (unusedService x.1 x.2.1 x.2.2)).trans_eq (integral_const_mul _ _)

/-- Exact steady-state queue-length balance identity under any stationary step law `ν`:
`2 ε E[‖Q̄‖₁] = σ_Σ² + ν_Σ² + ε² + 2 E[‖Q̄(t+1)‖₁ ‖Ū(t)‖₁] - E[‖Ū(t)‖₁²]`. -/
theorem stationaryStep_queue_balance {M N : ℕ} {sys : LoadBalancingSystem M N}
    {ν : Measure ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ))} (hν : IsStationaryStep sys ν) :
    2 * sys.slack * (∫ x, queueL1 x.1 ∂ν) =
      sys.totalArrivalVar + sys.totalServiceVar + sys.slack ^ 2 +
        2 * (∫ x, queueL1 (nextQueue x.1 x.2.1 x.2.2) *
          queueL1 (unusedService x.1 x.2.1 x.2.2) ∂ν) -
        ∫ x, queueL1 (unusedService x.1 x.2.1 x.2.2) ^ 2 ∂ν := by
  have hq1 := stationaryStep_int_q1 hν; have hq2 := hν.2.2.2.2
  have ⟨hqn1, hqn2⟩ := stationaryStep_int_qnext hν
  have ⟨ha1, ha2⟩ := stationaryStep_int_arr hν
  have ⟨_, hs1, hs2⟩ := stationaryStep_int_serv hν
  have ⟨hu1, hu2, _⟩ := stationaryStep_int_unused hν
  have hqu := int_mul_of_sq hqn2 hu2
  have hqa := int_mul_of_sq hq2 ha2
  have hqs := int_mul_of_sq hq2 hs2
  have has := int_mul_of_sq ha2 hs2
  have hpt (x : StepTriple N) :
      queueL1 (nextQueue x.1 x.2.1 x.2.2) ^ 2 -
          2 * (queueL1 (nextQueue x.1 x.2.1 x.2.2) * queueL1 (unusedService x.1 x.2.1 x.2.2)) +
          queueL1 (unusedService x.1 x.2.1 x.2.2) ^ 2 =
        queueL1 x.1 ^ 2 + 2 * (queueL1 x.1 * ∑ n : Fin N, (x.2.1 n : ℝ)) -
          2 * (queueL1 x.1 * ∑ n : Fin N, (x.2.2 n : ℝ)) +
          (∑ n : Fin N, (x.2.1 n : ℝ)) ^ 2 -
          2 * ((∑ n : Fin N, (x.2.1 n : ℝ)) * ∑ n : Fin N, (x.2.2 n : ℝ)) +
          (∑ n : Fin N, (x.2.2 n : ℝ)) ^ 2 := by
    have hdiff : queueL1 (nextQueue x.1 x.2.1 x.2.2) - queueL1 (unusedService x.1 x.2.1 x.2.2) =
        queueL1 x.1 + (∑ n : Fin N, (x.2.1 n : ℝ) - ∑ n : Fin N, (x.2.2 n : ℝ)) := by
      have hb := queueL1_nextQueue_eq x.1 x.2.1 x.2.2
      simp only [queueL1_def] at hb ⊢; linarith
    have hsq := congrArg (· ^ 2) hdiff
    linarith [hsq]
  have heq := integral_congr_ae (ae_of_all ν hpt)
  rw [integral_add (iSub hqn2 (hqu.const_mul 2)) hu2, integral_sub hqn2 (hqu.const_mul 2),
    integral_const_mul,
    integral_add (iSub (iAdd (iSub (iAdd hq2 (hqa.const_mul 2)) (hqs.const_mul 2)) ha2)
      (has.const_mul 2)) hs2,
    integral_sub (iAdd (iSub (iAdd hq2 (hqa.const_mul 2)) (hqs.const_mul 2)) ha2)
      (has.const_mul 2),
    integral_add (iSub (iAdd hq2 (hqa.const_mul 2)) (hqs.const_mul 2)) ha2,
    integral_sub (iAdd hq2 (hqa.const_mul 2)) (hqs.const_mul 2),
    integral_add hq2 (hqa.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul] at heq
  have hqn_eq := (stationaryStep_nextQueue_integrals hν).2
  have ha_eq := (stationaryStep_arr_integrals hν).2
  have hs_eq := (stationaryStep_serv_integrals hν).2
  have ⟨hc1, hc2, hc3⟩ := stationaryStep_cross_integrals hν
  rw [hqn_eq, ha_eq, hs_eq, hc1, hc2, hc3] at heq
  have hmu2 : (sys.totalServiceMean - sys.totalArrivalMean) ^ 2 = sys.slack ^ 2 := by
    rw [sys.slack_def]
  have hlin : 2 * (sys.totalServiceMean - sys.totalArrivalMean) *
        (∫ x : StepTriple N, queueL1 x.1 ∂ν) =
      2 * sys.slack * (∫ x : StepTriple N, queueL1 x.1 ∂ν) := by rw [sys.slack_def]
  linarith

/-- Cauchy–Schwarz cross-term bound (`proof.tex:345-348`):
`E[‖Q̄(t+1)‖₁ ‖Ū(t)‖₁] ≤ N √(E[‖Ū‖²] E[‖Q̄_⊥‖²])`. -/
theorem stationaryStep_queue_mul_unused_le {M N : ℕ} [NeZero N] {sys : LoadBalancingSystem M N}
    {ν : Measure ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ))} (hν : IsStationaryStep sys ν) :
    (∫ x, queueL1 (nextQueue x.1 x.2.1 x.2.2) * queueL1 (unusedService x.1 x.2.1 x.2.2) ∂ν) ≤
      (N : ℝ) * Real.sqrt ((∫ x, ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2 ∂ν) *
        (∫ x, ‖queuePerp x.1‖ ^ 2 ∂ν)) := by
  have ⟨_, hqn2⟩ := stationaryStep_int_qnext hν
  have ⟨_, hu2, huv⟩ := stationaryStep_int_unused hν
  have hqp : Integrable (fun x : StepTriple N ↦ ‖queuePerp (nextQueue x.1 x.2.1 x.2.2)‖ ^ 2) ν :=
    int_nn hqn2 (fun _ ↦ sq_nonneg _) fun x ↦ pow_le_pow_left₀ (norm_nonneg _)
      ((norm_queuePerp_le_norm_queueVec _).trans (norm_queueVec_le_queueL1 _)) 2
  have hcs_pt (x : StepTriple N) :
      queueL1 (nextQueue x.1 x.2.1 x.2.2) * queueL1 (unusedService x.1 x.2.1 x.2.2) ≤
        (N : ℝ) * (‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ *
          ‖queuePerp (nextQueue x.1 x.2.1 x.2.2)‖) := by
    rw [queueL1_nextQueue_mul_unusedService]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    simpa only [norm_neg] using real_inner_le_norm
      (queueVec (unusedService x.1 x.2.1 x.2.2)) (-queuePerp (nextQueue x.1 x.2.1 x.2.2))
  have hmono := (integral_mono (int_mul_of_sq hqn2 hu2) ((int_mul_of_sq huv hqp).const_mul (N : ℝ))
    hcs_pt).trans_eq (integral_const_mul _ _)
  have hcs := (le_abs_self _).trans (abs_int_mul_le_sqrt huv hqp)
  have hperp_eq : (∫ x : StepTriple N, ‖queuePerp (nextQueue x.1 x.2.1 x.2.2)‖ ^ 2 ∂ν) =
      ∫ x : StepTriple N, ‖queuePerp x.1‖ ^ 2 ∂ν := by
    rw [cIntMap (fun x : StepTriple N ↦ nextQueue x.1 x.2.1 x.2.2) (fun q ↦ ‖queuePerp q‖ ^ 2),
      hν.2.1, ← cIntMap (Prod.fst : StepTriple N → Fin N → ℕ) (fun q ↦ ‖queuePerp q‖ ^ 2)]
  rw [hperp_eq] at hcs
  exact hmono.trans (mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg N))

/-- **Lemma 6 (general stationary step law, `proof.tex:296-335`):** under any heavy-traffic
family `fam`, steady-state squared unused service vanishes as `ε ↓ 0`. -/
theorem lem_unused_service_general {M N : ℕ} (fam : HeavyTrafficFamily M N)
    (ν : ℝ → Measure ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ)))
    (hν : ∀ ε ∈ Set.Ioo 0 fam.ε₀, IsStationaryStep (fam.sys ε) (ν ε)) :
    Tendsto (fun ε ↦ ∫ x, ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2 ∂(ν ε))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ ∫ x, queueL1 (unusedService x.1 x.2.1 x.2.2) ^ 2 ∂(ν ε))
        (𝓝[>] 0) (𝓝 0) := by
  have := neZero_of_heavyTrafficFamily fam
  have hε_half : fam.ε₀ / 2 ∈ Set.Ioo 0 fam.ε₀ := ⟨half_pos fam.hε₀, half_lt_self fam.hε₀⟩
  have hθ₂ : 0 < fam.θ₂ :=
    (fam.hUniformLight (fam.ε₀ / 2) hε_half).2.1 ▸ (fam.sys (fam.ε₀ / 2)).hθ₂
  have hD₂ : 0 ≤ fam.D₂ := (fam.hUniformLight (fam.ε₀ / 2) hε_half).2.2.2 ▸
    zero_le_one.trans (fam.sys (fam.ε₀ / 2)).one_le_D₂
  let C_U : ℝ := (N : ℝ) * (6 / fam.θ₂ ^ 3 * fam.D₂)
  have hCU : 0 ≤ C_U := by positivity
  have h1 : Tendsto (fun ε ↦ ∫ x, ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2 ∂(ν ε))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro β hβ
    let S' : ℝ := (C_U + 1) / (β / 2)
    have hS' : 0 < S' := div_pos (by linarith) (half_pos hβ)
    let δ := min fam.ε₀ ((β / 2) / S')
    refine ⟨δ, lt_min fam.hε₀ (div_pos (half_pos hβ) hS'), fun {ε} hε0 hdist ↦ ?_⟩
    have hε_pos : 0 < ε := hε0
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hdist
    have hε_mem : ε ∈ Set.Ioo 0 fam.ε₀ := ⟨hε_pos, hdist.trans_le (min_le_left _ _)⟩
    have hbd := stationaryStep_unused_sq_le (hν ε hε_mem) hS'
    have hhl := fam.hUniformLight ε hε_mem
    rw [fam.hSlack ε hε_mem, hhl.2.1, hhl.2.2.2] at hbd
    have hterm1 : S' * ε < β / 2 := (mul_lt_mul_of_pos_left
      (hdist.trans_le (min_le_right _ _)) hS').trans_eq (by field_simp [hS'.ne'])
    have hterm2 : C_U / S' < β / 2 := by
      have : C_U < C_U + 1 := by linarith
      have : C_U / S' < (C_U + 1) / S' := div_lt_div_of_pos_right this hS'
      have heq : (C_U + 1) / S' = β / 2 := by dsimp [S']; field_simp [hβ.ne']
      linarith
    have hnn : 0 ≤ ∫ x, ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2 ∂(ν ε) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    change _ < β; linarith
  have h2 : Tendsto (fun ε ↦ ∫ x, queueL1 (unusedService x.1 x.2.1 x.2.2) ^ 2 ∂(ν ε))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h1.const_mul (N : ℝ))
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT fam.hε₀) fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT fam.hε₀) fun ε hε ↦
        stationaryStep_unused_L1_sq_le (hν ε hε))
  exact ⟨h1, h2⟩

/-- **Lemma 6 (, `proof.tex:296-335`):** under any throughput-optimal
LED policy on `fam`, steady-state squared unused service converges to `0` as `ε ↓ 0`. -/
theorem lem_unused_service {M N : ℕ} (fam : HeavyTrafficFamily M N) (pol : ℝ → LEDPolicy M N)
    (hopt : IsThroughputOptimalOn fam pol)
    (π : ∀ ε : ℝ, Measure (ReachableState (fam.sys ε) (pol ε)))
    (hπ : ∀ ε ∈ Set.Ioo 0 fam.ε₀,
      IsProbabilityMeasure (π ε) ∧ (restrictedKernel (fam.sys ε) (pol ε)).Invariant (π ε)) :
    Tendsto (fun ε ↦ ∫ x, ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2
        ∂(ledStepMeasure (fam.sys ε) (pol ε) (π ε))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ ∫ x, queueL1 (unusedService x.1 x.2.1 x.2.2) ^ 2
        ∂(ledStepMeasure (fam.sys ε) (pol ε) (π ε))) (𝓝[>] 0) (𝓝 0) :=
  lem_unused_service_general fam (fun ε ↦ ledStepMeasure (fam.sys ε) (pol ε) (π ε))
    fun ε hε ↦ isStationaryStep_ledStepMeasure (fam.sys ε) (pol ε) (hπ ε hε).1 (hπ ε hε).2
      ((isStableWithFiniteMoments_iff.mp (isThroughputOptimalOn_iff.mp hopt ε hε)).2.2
        (π ε) (hπ ε hε).1 (hπ ε hε).2 2)

/-- **Lemma 1 (general policy version, , `model.tex:72-81`):**
for any throughput-optimal load-balancing policy represented by stationary step laws `ν ε`,
`liminf_{ε ↓ 0} ε E[∑ n, Q̄_n^(ε)] ≥ ζ / 2`. -/
theorem lem_lower_bound_general {M N : ℕ} (fam : HeavyTrafficFamily M N)
    (ν : ℝ → Measure ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ)))
    (hν : ∀ ε ∈ Set.Ioo 0 fam.ε₀, IsStationaryStep (fam.sys ε) (ν ε)) :
    ((fam.zeta / 2 : ℝ) : EReal) ≤
      Filter.liminf (fun ε : ℝ ↦ ((ε * ∫ x, queueL1 x.1 ∂(ν ε) : ℝ) : EReal)) (𝓝[>] 0) := by
  let servVar : ℝ := ∑ n : Fin N, variance (fun s : ℕ ↦ (s : ℝ)) (fam.servLaw n).toMeasure
  let g : ℝ → ℝ := fun ε ↦ ((fam.sys ε).totalArrivalVar + servVar + ε ^ 2 -
    ∫ x, queueL1 (unusedService x.1 x.2.1 x.2.2) ^ 2 ∂(ν ε)) / 2
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 (fam.zeta / 2)) := by
    have hε_tend : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hu := (lem_unused_service_general fam ν hν).2
    have hnum := ((fam.hVarTendsto.add (tendsto_const_nhds (x := servVar))).add hε_tend).sub hu
    simpa only [g, fam.zeta_def, servVar, add_zero, sub_zero] using hnum.div_const 2
  have hg_ereal : Filter.liminf (fun ε ↦ (g ε : EReal)) (𝓝[>] 0) =
      ((fam.zeta / 2 : ℝ) : EReal) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hg_tend).liminf_eq
  rw [← hg_ereal]
  refine Filter.liminf_le_liminf
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT fam.hε₀) fun ε hε ↦ ?_)
  rw [EReal.coe_le_coe_iff]
  have hbal := stationaryStep_queue_balance (hν ε hε)
  have hserv_var : (fam.sys ε).totalServiceVar = servVar := by
    simp only [servVar, LoadBalancingSystem.totalServiceVar_def, LoadBalancingSystem.serviceVar_def,
      fam.hServ ε hε]
  have hnn : 0 ≤ ∫ x, queueL1 (nextQueue x.1 x.2.1 x.2.2) *
      queueL1 (unusedService x.1 x.2.1 x.2.2) ∂(ν ε) :=
    integral_nonneg fun _ ↦ mul_nonneg (queueL1_nonneg _) (queueL1_nonneg _)
  rw [fam.hSlack ε hε, hserv_var] at hbal
  dsimp only [g]; linarith

/-- **Lemma 1 (LED specialization, , `model.tex:72-81`):**
any throughput-optimal LED policy satisfies `liminf_{ε ↓ 0} ε E[∑ n, Q̄_n^(ε)] ≥ ζ / 2`. -/
theorem lem_lower_bound {M N : ℕ} (fam : HeavyTrafficFamily M N) (pol : ℝ → LEDPolicy M N)
    (hopt : IsThroughputOptimalOn fam pol)
    (π : ∀ ε : ℝ, Measure (ReachableState (fam.sys ε) (pol ε)))
    (hπ : ∀ ε ∈ Set.Ioo 0 fam.ε₀,
      IsProbabilityMeasure (π ε) ∧ (restrictedKernel (fam.sys ε) (pol ε)).Invariant (π ε)) :
    ((fam.zeta / 2 : ℝ) : EReal) ≤
      Filter.liminf (fun ε : ℝ ↦ ((ε * ∫ z, queueL1 z.1.1 ∂(π ε) : ℝ) : EReal)) (𝓝[>] 0) := by
  have hgen := lem_lower_bound_general fam (fun ε ↦ ledStepMeasure (fam.sys ε) (pol ε) (π ε))
    fun ε hε ↦ isStationaryStep_ledStepMeasure (fam.sys ε) (pol ε) (hπ ε hε).1 (hπ ε hε).2
      ((isStableWithFiniteMoments_iff.mp (isThroughputOptimalOn_iff.mp hopt ε hε)).2.2
        (π ε) (hπ ε hε).1 (hπ ε hε).2 2)
  refine hgen.trans_eq (Filter.liminf_congr (Filter.eventually_of_mem (Ioo_mem_nhdsGT fam.hε₀)
    fun ε hε ↦ ?_))
  have := (hπ ε hε).1
  rw [integral_ledStepMeasure_fst (fam.sys ε) (pol ε) (π ε) queueL1]

end UnusedAndLowerBound

end Papers.arxiv_2002_08908
