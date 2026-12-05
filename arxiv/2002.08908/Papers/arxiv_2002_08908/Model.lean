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

public import Papers.arxiv_2002_08908.SystemModel
public import Mathlib.Order.LiminfLimsup
public import TauCeti.MeasureTheory.Integral.Bind
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.Process.MarkovChain
public import PaperLib.Probability.MarkovChain.PositiveRecurrence

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# LED Markov Chain, Ergodicity, and Throughput / Delay Optimality Criteria

Local-Estimation-Driven (LED) Markov chain, single-slot conditional expectations and MGF bounds,
reachability/ergodicity structure, and throughput / heavy-traffic delay optimality definitions for
`arXiv:2002.08908v1` (Sections 2.2 and 3.1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2002_08908.routedArrivals`, `LEDState`, `initLEDState`, `estError`,
  `UpdateStrategy`, `LEDPolicy`, `SlotSample`, `slotExogPMF`, `slotSamplePMF`, `slotNextState`,
  `ledKernel`, `slotSecondMomentBound`, `integral_routedArrivals_slotSample`,
  `integral_exp_step_norm_le`.
* `Papers.arxiv_2002_08908.updateProb`, `HasUniformUpdateProb`, `HasZeroQueueUpdateStep`,
  `ReachableSet`, `ReachableState`, `restrictedKernel`, `isIrreducible_restrictedKernel`,
  `isAperiodic_restrictedKernel`.
* `Papers.arxiv_2002_08908.IsStableWithFiniteMoments`, `HeavyTrafficFamily`,
  `IsThroughputOptimalOn`, `IsHeavyTrafficDelayOptimal`.

## Source correspondence

* `model.tex:38-62` (Definitions 1–2): `UpdateStrategy`, `LEDPolicy`, `ledKernel`,
  `IsStableWithFiniteMoments`, `IsThroughputOptimalOn`.
* `model.tex:72-91` (Lemma 1 setup & Definition 3): `HeavyTrafficFamily`,
  `IsHeavyTrafficDelayOptimal`.
* `main.tex:12-24`, `proof.tex:31`: `updateProb`, `HasUniformUpdateProb`,
  `HasZeroQueueUpdateStep`, `ReachableState`, `isIrreducible_restrictedKernel`,
  `isAperiodic_restrictedKernel`.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2002_08908

/-! ### 1. LED policies, Markov transition kernel, and slot expectations -/

section LEDChain

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hf : MeasurePreserving f μ ν) (g : β → ℝ) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq,
    integral_map hf.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

private lemma integrable_fintype_prod_of_nonneg {N : ℕ} {μ : Fin N → Measure ℕ}
    [∀ n, IsProbabilityMeasure (μ n)] {f : Fin N → ℕ → ℝ} (hf0 : ∀ n s, 0 ≤ f n s)
    (hf : ∀ n, Integrable (f n) (μ n)) :
    Integrable (fun s : Fin N → ℕ ↦ ∏ n : Fin N, f n (s n)) (Measure.pi μ) := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦ Finset.prod_nonneg fun n _ ↦ hf0 n (s n))]
  have hprod : (fun s : Fin N → ℕ ↦ ENNReal.ofReal (∏ n : Fin N, f n (s n))) =
      fun s ↦ ∏ n : Fin N, ENNReal.ofReal (f n (s n)) := by
    ext s; exact ENNReal.ofReal_prod_of_nonneg fun n _ ↦ hf0 n (s n)
  have hlint : ∫⁻ s : Fin N → ℕ, (∏ n : Fin N, ENNReal.ofReal (f n (s n))) ∂Measure.pi μ =
      ∏ n : Fin N, ∫⁻ s : ℕ, ENNReal.ofReal (f n s) ∂μ n :=
    TauCeti.lintegral_fintype_prod_eq_prod μ (f := fun n s ↦ ENNReal.ofReal (f n s))
      fun _ ↦ Measurable.of_discrete
  rw [hprod, hlint]
  exact ENNReal.prod_lt_top fun n _ ↦
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦ hf0 n s)).mp (hf n).2

/-- Routed arrivals `A_n = ∑_{m : dest m = n} A^m` at server `n` (`model.tex:13`). -/
def routedArrivals {M N : ℕ} (arr : Fin M → ℕ) (dest : Fin M → Fin N) (n : Fin N) : ℕ :=
  ∑ m : Fin M, if dest m = n then arr m else 0
lemma routedArrivals_def {M N : ℕ} (arr : Fin M → ℕ) (dest : Fin M → Fin N) (n : Fin N) :
    routedArrivals arr dest n = ∑ m : Fin M, if dest m = n then arr m else 0 := by rfl

@[simp, grind =] lemma routedArrivals_zero {M N : ℕ} (dest : Fin M → Fin N) :
    routedArrivals (0 : Fin M → ℕ) dest = 0 := by ext n; simp [routedArrivals_def]

theorem sum_routedArrivals {M N : ℕ} (arr : Fin M → ℕ) (dest : Fin M → Fin N) :
    (∑ n : Fin N, routedArrivals arr dest n) = totalArrival arr := by
  simp_rw [routedArrivals_def, totalArrival_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ by simp
theorem queueL1_routedArrivals {M N : ℕ} (arr : Fin M → ℕ) (dest : Fin M → Fin N) :
    queueL1 (routedArrivals arr dest) = (totalArrival arr : ℝ) := by
  rw [queueL1_def, ← Nat.cast_sum, sum_routedArrivals]
theorem norm_routedArrivals_le_totalArrival {M N : ℕ} (arr : Fin M → ℕ) (dest : Fin M → Fin N) :
    ‖queueVec (routedArrivals arr dest)‖ ≤ (totalArrival arr : ℝ) :=
  (norm_queueVec_le_queueL1 _).trans_eq (queueL1_routedArrivals arr dest)
/-- State `Z = (Q, m)` of the LED Markov chain (`model.tex:53`): actual queue lengths
`Fin N → ℕ` paired with per-dispatcher local estimates `Fin M → Fin N → ℕ`. -/
abbrev LEDState (M N : ℕ) : Type := (Fin N → ℕ) × (Fin M → Fin N → ℕ)
/-- Canonical all-zero initial state `Z(0) = (0, 0)` (`proof.tex:31`). -/
def initLEDState (M N : ℕ) : LEDState M N := (0, 0)
lemma initLEDState_def (M N : ℕ) : initLEDState M N = (0, 0) := by rfl
/-- Local estimation error `X_n^m = |Q_n - Q̃_n^m|` (`proof.tex:33`). -/
def estError {M N : ℕ} (z : LEDState M N) (m : Fin M) (n : Fin N) : ℝ :=
  |(z.1 n : ℝ) - (z.2 m n : ℝ)|
lemma estError_def {M N : ℕ} (z : LEDState M N) (m : Fin M) (n : Fin N) :
    estError z m n = |(z.1 n : ℝ) - (z.2 m n : ℝ)| := by rfl
theorem estError_nonneg {M N : ℕ} (z : LEDState M N) (m : Fin M) (n : Fin N) :
    0 ≤ estError z m n := abs_nonneg _
@[simp] lemma estError_initLEDState {M N : ℕ} (m : Fin M) (n : Fin N) :
    estError (initLEDState M N) m n = 0 := by simp [estError_def, initLEDState_def]
/-- End-of-slot memory update strategy (`model.tex:45`, `main.tex:12,77-89`). -/
structure UpdateStrategy (M N : ℕ) where
  /-- Probability mass function selecting which `(m, n)` local estimates update at slot end. -/
  updPMF : LEDState M N → (Fin M → ℕ) → (Fin M → Fin N) → (Fin N → ℕ) →
    PMF (Fin M → Fin N → Bool)
/-- A **Local-Estimation-Driven (LED)** load-balancing policy (`model.tex:41-47`). -/
structure LEDPolicy (M N : ℕ) where
  /-- Dispatcher routing rule mapping local queue estimates to server probabilities. -/
  dispatch : DispatchStrategy M N
  /-- End-of-slot memory update rule controlling when local estimates synchronize. -/
  update : UpdateStrategy M N
/-- Per-slot sample `(arr, dest, serv, upd)` driving one transition of the LED system. -/
abbrev SlotSample (M N : ℕ) : Type :=
  (Fin M → ℕ) × (Fin M → Fin N) × (Fin N → ℕ) × (Fin M → Fin N → Bool)
/-- Exogenous + routing triple `(arr, dest, serv)` sampled independently given `z`. -/
noncomputable def slotExogPMF {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) : PMF ((Fin M → ℕ) × (Fin M → Fin N) × (Fin N → ℕ)) :=
  sys.arrLaw.bind fun arr ↦
    (PMF.pi fun m ↦ pol.dispatch.routePMF m (z.2 m)).bind fun dest ↦
      (PMF.pi sys.servLaw).map fun serv ↦ (arr, dest, serv)
lemma slotExogPMF_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) :
    slotExogPMF sys pol z = sys.arrLaw.bind fun arr ↦
      (PMF.pi fun m ↦ pol.dispatch.routePMF m (z.2 m)).bind fun dest ↦
        (PMF.pi sys.servLaw).map fun serv ↦ (arr, dest, serv) := by rfl
/-- Full single-slot law `slotSamplePMF` combining `slotExogPMF` with `pol.update.updPMF`. -/
noncomputable def slotSamplePMF {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) : PMF (SlotSample M N) :=
  (slotExogPMF sys pol z).bind fun e ↦
    (pol.update.updPMF z e.1 e.2.1 e.2.2).map fun u ↦ (e.1, e.2.1, e.2.2, u)
lemma slotSamplePMF_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) :
    slotSamplePMF sys pol z = (slotExogPMF sys pol z).bind fun e ↦
      (pol.update.updPMF z e.1 e.2.1 e.2.2).map fun u ↦ (e.1, e.2.1, e.2.2, u) := by rfl
/-- Post-slot state `Z(t+1)` induced by `z` and sample `ω = (arr, dest, serv, upd)`. -/
def slotNextState {M N : ℕ} (z : LEDState M N) (ω : SlotSample M N) : LEDState M N :=
  let q' := nextQueue z.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1
  (q', fun m n ↦ if ω.2.2.2 m n then q' n else z.2 m n)
lemma slotNextState_def {M N : ℕ} (z : LEDState M N) (ω : SlotSample M N) :
    slotNextState z ω =
      (nextQueue z.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1,
        fun m n ↦ if ω.2.2.2 m n then nextQueue z.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 n
          else z.2 m n) := by rfl
/-- One-step state transition `PMF` on `LEDState M N`. -/
noncomputable def slotStepPMF {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) : PMF (LEDState M N) := (slotSamplePMF sys pol z).map (slotNextState z)
lemma slotStepPMF_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) :
    slotStepPMF sys pol z = (slotSamplePMF sys pol z).map (slotNextState z) := by rfl
/-- One-step Markov transition kernel of the LED system on `LEDState M N`. -/
noncomputable def ledKernel {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    Kernel (LEDState M N) (LEDState M N) := Kernel.ofPMF (slotStepPMF sys pol)
lemma ledKernel_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    ledKernel sys pol = Kernel.ofPMF (slotStepPMF sys pol) := by rfl
instance instIsMarkovKernelLedKernel {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) : IsMarkovKernel (ledKernel sys pol) := by
  rw [ledKernel_def]; infer_instance
theorem ledKernel_apply {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) :
    ledKernel sys pol z = (slotSamplePMF sys pol z).toMeasure.map (slotNextState z) := by
  rw [ledKernel_def, Kernel.ofPMF_apply, slotStepPMF, PMF.toMeasure_map _ _ Measurable.of_discrete]

/-- Product-measure characterization of `slotExogPMF`. -/
theorem slotExogPMF_toMeasure {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) :
    (slotExogPMF sys pol z).toMeasure = sys.arrLaw.toMeasure.prod
      ((PMF.pi fun m ↦ pol.dispatch.routePMF m (z.2 m)).toMeasure.prod
        (PMF.pi sys.servLaw).toMeasure) := by
  classical
  refine Measure.ext_of_singleton fun ⟨arr, dest, serv⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    show ({(arr, dest, serv)} : Set _) = {arr} ×ˢ ({dest} ×ˢ {serv}) by ext x; simp [Prod.ext_iff],
    Measure.prod_prod, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [slotExogPMF, PMF.bind_apply, PMF.map_apply]
  have hserv (a : Fin M → ℕ) (d : Fin M → Fin N) :
      (∑' s : Fin N → ℕ, @ite ℝ≥0∞ ((arr, dest, serv) = (a, d, s)) (Classical.propDecidable _)
          (PMF.pi sys.servLaw s) 0) =
        if arr = a ∧ dest = d then PMF.pi sys.servLaw serv else 0 := by
    split_ifs with had
    · rcases had with ⟨rfl, rfl⟩
      have hc : (fun s : Fin N → ℕ ↦ @ite ℝ≥0∞ ((arr, dest, serv) = (arr, dest, s))
            (Classical.propDecidable _) (PMF.pi sys.servLaw s) 0) =
          fun s ↦ if s = serv then PMF.pi sys.servLaw s else 0 := by
        ext s; simp only [Prod.mk.injEq, true_and, eq_comm]
      rw [hc, tsum_ite_eq]
    · have hne (s : Fin N → ℕ) : (arr, dest, serv) ≠ (a, d, s) := fun h ↦
        had ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩
      simp only [hne, reduceIte, tsum_zero]
  simp_rw [hserv]
  have hdest (a : Fin M → ℕ) :
      (∑' d : Fin M → Fin N, PMF.pi (fun m ↦ pol.dispatch.routePMF m (z.2 m)) d *
          if arr = a ∧ dest = d then PMF.pi sys.servLaw serv else 0) =
        if arr = a then PMF.pi (fun m ↦ pol.dispatch.routePMF m (z.2 m)) dest *
          PMF.pi sys.servLaw serv else 0 := by
    split_ifs with ha
    · subst ha; simp only [true_and, mul_ite, mul_zero]
      have hc : (fun d : Fin M → Fin N ↦
          if dest = d then PMF.pi (fun m ↦ pol.dispatch.routePMF m (z.2 m)) d *
            PMF.pi sys.servLaw serv else 0) =
          fun d ↦ if d = dest then PMF.pi (fun m ↦ pol.dispatch.routePMF m (z.2 m)) d *
            PMF.pi sys.servLaw serv else 0 := by ext d; simp only [eq_comm]
      rw [hc, tsum_ite_eq]
    · simp [ha]
  simp_rw [hdest]
  have hcomm : (fun a : Fin M → ℕ ↦ sys.arrLaw a * if arr = a then
        PMF.pi (fun m ↦ pol.dispatch.routePMF m (z.2 m)) dest *
          PMF.pi sys.servLaw serv else 0) =
      fun a ↦ if a = arr then sys.arrLaw a *
        (PMF.pi (fun m ↦ pol.dispatch.routePMF m (z.2 m)) dest *
          PMF.pi sys.servLaw serv) else 0 := by
    ext a; by_cases h : arr = a <;> simp [h, eq_comm]
  rw [hcomm, tsum_ite_eq]

/-- Projecting `slotSamplePMF` onto `(arr, dest, serv)` recovers `slotExogPMF`. -/
@[simp] theorem slotSamplePMF_map_exog {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) :
    (slotSamplePMF sys pol z).map (fun ω ↦ (ω.1, ω.2.1, ω.2.2.1)) = slotExogPMF sys pol z := by
  simp only [slotSamplePMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst : (fun e : (Fin M → ℕ) × (Fin M → Fin N) × (Fin N → ℕ) ↦
        (pol.update.updPMF z e.1 e.2.1 e.2.2).map (fun _ ↦ (e.1, e.2.1, e.2.2))) = PMF.pure := by
    classical
    ext e x; rw [PMF.map_apply, PMF.pure_apply, Prod.mk.eta]
    split_ifs with hx
    · subst hx; exact (pol.update.updPMF z x.1 x.2.1 x.2.2).tsum_coe
    · simp only [tsum_zero]
  rw [hconst, PMF.bind_pure]

theorem measurePreserving_exog_slotSample {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) :
    MeasurePreserving (fun ω : SlotSample M N ↦ (ω.1, ω.2.1, ω.2.2.1))
      (slotSamplePMF sys pol z).toMeasure (slotExogPMF sys pol z).toMeasure :=
  ⟨Measurable.of_discrete, by
    rw [PMF.toMeasure_map (f := fun ω : SlotSample M N ↦ (ω.1, ω.2.1, ω.2.2.1))
      (slotSamplePMF sys pol z) Measurable.of_discrete, slotSamplePMF_map_exog]⟩

theorem measurePreserving_arr_slotSample {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) :
    MeasurePreserving (fun ω : SlotSample M N ↦ ω.1)
      (slotSamplePMF sys pol z).toMeasure sys.arrLaw.toMeasure := by
  have h1 : MeasurePreserving Prod.fst (slotExogPMF sys pol z).toMeasure sys.arrLaw.toMeasure := by
    rw [slotExogPMF_toMeasure]; exact MeasureTheory.measurePreserving_fst
  simpa [Function.comp_def] using h1.comp (measurePreserving_exog_slotSample sys pol z)

theorem measurePreserving_dest_slotSample {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) :
    MeasurePreserving (fun ω : SlotSample M N ↦ ω.2.1) (slotSamplePMF sys pol z).toMeasure
      (PMF.pi fun m ↦ pol.dispatch.routePMF m (z.2 m)).toMeasure := by
  have h1 : MeasurePreserving (fun e : (Fin M → ℕ) × (Fin M → Fin N) × (Fin N → ℕ) ↦ e.2.1)
      (slotExogPMF sys pol z).toMeasure
      (PMF.pi fun m ↦ pol.dispatch.routePMF m (z.2 m)).toMeasure := by
    rw [slotExogPMF_toMeasure]
    exact MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd
  simpa [Function.comp_def] using h1.comp (measurePreserving_exog_slotSample sys pol z)

theorem measurePreserving_serv_slotSample {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) :
    MeasurePreserving (fun ω : SlotSample M N ↦ ω.2.2.1)
      (slotSamplePMF sys pol z).toMeasure (PMF.pi sys.servLaw).toMeasure := by
  have h1 : MeasurePreserving (fun e : (Fin M → ℕ) × (Fin M → Fin N) × (Fin N → ℕ) ↦ e.2.2)
      (slotExogPMF sys pol z).toMeasure (PMF.pi sys.servLaw).toMeasure := by
    rw [slotExogPMF_toMeasure]
    exact MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd
  simpa [Function.comp_def] using h1.comp (measurePreserving_exog_slotSample sys pol z)

/-- Expected offered service `E[S_n(t) | Z(t) = z] = μ_n`. -/
theorem integral_serv_slotSample {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) (n : Fin N) :
    Integrable (fun ω : SlotSample M N ↦ (ω.2.2.1 n : ℝ))
      (slotSamplePMF sys pol z).toMeasure ∧
    (∫ ω, (ω.2.2.1 n : ℝ) ∂(slotSamplePMF sys pol z).toMeasure) = sys.serviceMean n := by
  have hmp : MeasurePreserving (fun ω : SlotSample M N ↦ ω.2.2.1 n)
      (slotSamplePMF sys pol z).toMeasure (sys.servLaw n).toMeasure := by
    simpa [Function.comp_def] using
      (measurePreserving_eval_pmfPi sys.servLaw n).comp
        (measurePreserving_serv_slotSample sys pol z)
  refine ⟨hmp.integrable_comp_of_integrable (g := fun s : ℕ ↦ (s : ℝ)) (sys.integrable_serv n), ?_⟩
  rw [integral_comp_measurePreserving hmp (fun s : ℕ ↦ (s : ℝ)), sys.serviceMean_def]

/-- Expected routed arrivals `E[A_n(t) | Z(t) = z] = ∑ m, P_n^m(z) * λ_m` (`proof.tex:82`). -/
theorem integral_routedArrivals_slotSample {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) (n : Fin N) :
    Integrable (fun ω : SlotSample M N ↦ (routedArrivals ω.1 ω.2.1 n : ℝ))
      (slotSamplePMF sys pol z).toMeasure ∧
    (∫ ω, (routedArrivals ω.1 ω.2.1 n : ℝ) ∂(slotSamplePMF sys pol z).toMeasure) =
      ∑ m : Fin M, pol.dispatch.routeProb m (z.2 m) n * sys.arrivalMean m := by
  have hmp_exog := measurePreserving_exog_slotSample sys pol z
  have hint_tot : Integrable (fun ω : SlotSample M N ↦ (totalArrival ω.1 : ℝ))
      (slotSamplePMF sys pol z).toMeasure :=
    (measurePreserving_arr_slotSample sys pol z).integrable_comp_of_integrable
      (g := fun a ↦ (totalArrival a : ℝ)) sys.integrable_totalArrival
  have hint : Integrable (fun ω : SlotSample M N ↦ (routedArrivals ω.1 ω.2.1 n : ℝ))
      (slotSamplePMF sys pol z).toMeasure :=
    hint_tot.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hle : routedArrivals ω.1 ω.2.1 n ≤ totalArrival ω.1 :=
        sum_routedArrivals ω.1 ω.2.1 ▸
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ n)
      exact Nat.cast_le.mpr hle)
  refine ⟨hint, ?_⟩
  have hterm (m : Fin M) :
      (∫ ω : SlotSample M N, (if ω.2.1 m = n then (ω.1 m : ℝ) else 0)
        ∂(slotSamplePMF sys pol z).toMeasure) =
        pol.dispatch.routeProb m (z.2 m) n * sys.arrivalMean m := by
    let g : ((Fin M → ℕ) × (Fin M → Fin N) × (Fin N → ℕ)) → ℝ :=
      fun e ↦ (e.1 m : ℝ) * (if e.2.1 m = n then (1 : ℝ) else 0)
    have hrew : (fun ω : SlotSample M N ↦ if ω.2.1 m = n then (ω.1 m : ℝ) else 0) =
        fun ω ↦ g (ω.1, ω.2.1, ω.2.2.1) := by ext ω; dsimp [g]; split_ifs <;> ring
    rw [hrew, integral_comp_measurePreserving hmp_exog g, slotExogPMF_toMeasure]
    have hprod := MeasureTheory.integral_prod_mul (μ := sys.arrLaw.toMeasure)
      (ν := (PMF.pi fun m ↦ pol.dispatch.routePMF m (z.2 m)).toMeasure.prod
        (PMF.pi sys.servLaw).toMeasure)
      (fun a : Fin M → ℕ ↦ (a m : ℝ))
      (fun ds : (Fin M → Fin N) × (Fin N → ℕ) ↦ if ds.1 m = n then (1 : ℝ) else 0)
    dsimp [g]; rw [hprod, ← sys.arrivalMean_def m, mul_comm]
    congr 1
    have hmp_d : MeasurePreserving (fun ds : (Fin M → Fin N) × (Fin N → ℕ) ↦ ds.1 m)
        ((PMF.pi fun m ↦ pol.dispatch.routePMF m (z.2 m)).toMeasure.prod
          (PMF.pi sys.servLaw).toMeasure)
        (pol.dispatch.routePMF m (z.2 m)).toMeasure := by
      simpa [Function.comp_def] using
        (measurePreserving_eval_pmfPi (fun m ↦ pol.dispatch.routePMF m (z.2 m)) m).comp
          MeasureTheory.measurePreserving_fst
    rw [integral_comp_measurePreserving hmp_d (fun j : Fin N ↦ if j = n then (1 : ℝ) else 0)]
    have hind : (fun j : Fin N ↦ if j = n then (1 : ℝ) else 0) =
        ({n} : Set (Fin N)).indicator (fun _ ↦ (1 : ℝ)) := by ext j; simp [Set.indicator_apply]
    rw [hind, integral_indicator_const _ (measurableSet_singleton n), smul_eq_mul, mul_one,
      Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
      DispatchStrategy.routeProb_def]
  have hcast (ω : SlotSample M N) : (routedArrivals ω.1 ω.2.1 n : ℝ) =
      ∑ m : Fin M, if ω.2.1 m = n then (ω.1 m : ℝ) else 0 := by simp [routedArrivals_def]
  simp_rw [hcast]
  rw [integral_finsetSum _ fun m _ ↦ ?_]
  · exact Finset.sum_congr rfl fun m _ ↦ hterm m
  · exact hint_tot.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      split_ifs
      · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (le_totalArrival ω.1 m)
      · simp)

/-- Explicit second-moment bound `K` for `‖A(t) - S(t)‖^2` (`proof.tex:67-69`), depending only on
`(N, θ₁, D₁, θ₂, D₂)` and completely independent of `z`, `pol`, and `ε`. -/
noncomputable def slotSecondMomentBound (N : ℕ) (θ₁ D₁ θ₂ D₂ : ℝ) : ℝ :=
  2 * (2 / θ₁ ^ 2 * D₁ + (N : ℝ) ^ 2 * (2 / θ₂ ^ 2 * D₂))
lemma slotSecondMomentBound_def (N : ℕ) (θ₁ D₁ θ₂ D₂ : ℝ) :
    slotSecondMomentBound N θ₁ D₁ θ₂ D₂ =
      2 * (2 / θ₁ ^ 2 * D₁ + (N : ℝ) ^ 2 * (2 / θ₂ ^ 2 * D₂)) := by rfl

theorem integral_norm_arr_sub_serv_sq_le {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) :
    Integrable (fun ω : SlotSample M N ↦
      ‖queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1‖ ^ 2)
      (slotSamplePMF sys pol z).toMeasure ∧
    (∫ ω, ‖queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1‖ ^ 2
      ∂(slotSamplePMF sys pol z).toMeasure) ≤
      slotSecondMomentBound N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  have hpt (ω : SlotSample M N) :
      ‖queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1‖ ^ 2 ≤
        2 * (totalArrival ω.1 : ℝ) ^ 2 + 2 * (N : ℝ) * ∑ n : Fin N, (ω.2.2.1 n : ℝ) ^ 2 := by
    have htri : ‖queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1‖ ≤
        (totalArrival ω.1 : ℝ) + ‖queueVec ω.2.2.1‖ := by
      linarith [norm_sub_le (queueVec (routedArrivals ω.1 ω.2.1)) (queueVec ω.2.2.1),
        norm_routedArrivals_le_totalArrival ω.1 ω.2.1]
    have h1 : ‖queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1‖ ^ 2 ≤
        ((totalArrival ω.1 : ℝ) + ‖queueVec ω.2.2.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : ((totalArrival ω.1 : ℝ) + ‖queueVec ω.2.2.1‖) ^ 2 ≤
        2 * (totalArrival ω.1 : ℝ) ^ 2 + 2 * ‖queueVec ω.2.2.1‖ ^ 2 := by
      nlinarith [sq_nonneg ((totalArrival ω.1 : ℝ) - ‖queueVec ω.2.2.1‖)]
    rw [norm_sq_eq_sum] at h2
    have hN1 : (∑ n : Fin N, (queueVec ω.2.2.1 n) ^ 2) ≤
        (N : ℝ) * ∑ n : Fin N, (ω.2.2.1 n : ℝ) ^ 2 := by
      rcases eq_or_ne N 0 with rfl | hN0
      · simp
      · have h1le : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
        simpa [one_mul] using mul_le_mul_of_nonneg_right h1le
          (Finset.sum_nonneg fun n _ ↦ sq_nonneg (ω.2.2.1 n : ℝ))
    linarith
  have harr2 : Integrable (fun ω : SlotSample M N ↦ (totalArrival ω.1 : ℝ) ^ 2)
      (slotSamplePMF sys pol z).toMeasure ∧
      (∫ ω, (totalArrival ω.1 : ℝ) ^ 2 ∂(slotSamplePMF sys pol z).toMeasure) ≤
        2 / sys.θ₁ ^ 2 * sys.D₁ := by
    have hmp := measurePreserving_arr_slotSample sys pol z
    have hb := sys.integrable_pow_totalArrival 2
    refine ⟨hmp.integrable_comp_of_integrable (g := fun a ↦ (totalArrival a : ℝ) ^ 2) hb.1, ?_⟩
    rw [integral_comp_measurePreserving hmp (fun a ↦ (totalArrival a : ℝ) ^ 2)]
    simpa [Nat.factorial] using hb.2
  have hserv2 (n : Fin N) : Integrable (fun ω : SlotSample M N ↦ (ω.2.2.1 n : ℝ) ^ 2)
      (slotSamplePMF sys pol z).toMeasure ∧
      (∫ ω, (ω.2.2.1 n : ℝ) ^ 2 ∂(slotSamplePMF sys pol z).toMeasure) ≤
        2 / sys.θ₂ ^ 2 * sys.D₂ := by
    have hmp : MeasurePreserving (fun ω : SlotSample M N ↦ ω.2.2.1 n)
        (slotSamplePMF sys pol z).toMeasure (sys.servLaw n).toMeasure := by
      simpa [Function.comp_def] using
        (measurePreserving_eval_pmfPi sys.servLaw n).comp
          (measurePreserving_serv_slotSample sys pol z)
    have hb := sys.integrable_pow_serv n 2
    refine ⟨hmp.integrable_comp_of_integrable (g := fun s : ℕ ↦ (s : ℝ) ^ 2) hb.1, ?_⟩
    rw [integral_comp_measurePreserving hmp (fun s : ℕ ↦ (s : ℝ) ^ 2)]
    simpa [Nat.factorial] using hb.2
  have hdom : Integrable (fun ω : SlotSample M N ↦
      2 * (totalArrival ω.1 : ℝ) ^ 2 + 2 * (N : ℝ) * ∑ n : Fin N, (ω.2.2.1 n : ℝ) ^ 2)
      (slotSamplePMF sys pol z).toMeasure :=
    (harr2.1.const_mul 2).add
      ((integrable_finsetSum _ fun n _ ↦ (hserv2 n).1).const_mul (2 * (N : ℝ)))
  have hint : Integrable (fun ω : SlotSample M N ↦
      ‖queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1‖ ^ 2)
      (slotSamplePMF sys pol z).toMeasure :=
    hdom.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hint, ?_⟩
  calc (∫ ω, ‖queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1‖ ^ 2
        ∂(slotSamplePMF sys pol z).toMeasure)
      ≤ ∫ ω, (2 * (totalArrival ω.1 : ℝ) ^ 2 + 2 * (N : ℝ) * ∑ n : Fin N, (ω.2.2.1 n : ℝ) ^ 2)
          ∂(slotSamplePMF sys pol z).toMeasure :=
        integral_mono hint hdom hpt
    _ = 2 * (∫ ω, (totalArrival ω.1 : ℝ) ^ 2 ∂(slotSamplePMF sys pol z).toMeasure) +
          2 * (N : ℝ) * ∑ n : Fin N,
            (∫ ω, (ω.2.2.1 n : ℝ) ^ 2 ∂(slotSamplePMF sys pol z).toMeasure) := by
        rw [integral_add (harr2.1.const_mul 2)
          ((integrable_finsetSum _ fun n _ ↦ (hserv2 n).1).const_mul (2 * (N : ℝ))),
          integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun n _ ↦ (hserv2 n).1]
    _ ≤ 2 * (2 / sys.θ₁ ^ 2 * sys.D₁) +
          2 * (N : ℝ) * ∑ _n : Fin N, (2 / sys.θ₂ ^ 2 * sys.D₂) :=
        add_le_add (mul_le_mul_of_nonneg_left harr2.2 (by positivity))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ (hserv2 n).2) (by positivity))
    _ = slotSecondMomentBound N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
        simp [slotSecondMomentBound]; ring

/-- One-step exponential MGF bound for `c * (‖A(t)‖ + 2 ‖S(t)‖)` with `0 < c`: choosing
`θ := min (θ₁ / c) (θ₂ / (2 * c))` gives uniform bound `D₁ * D₂ ^ N`. -/
theorem integral_exp_step_norm_le {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (hθ₁ : c * θ ≤ sys.θ₁) (hθ₂ : 2 * c * θ ≤ sys.θ₂) :
    Integrable (fun ω : SlotSample M N ↦
      Real.exp (θ * (c * (‖queueVec (routedArrivals ω.1 ω.2.1)‖ + 2 * ‖queueVec ω.2.2.1‖))))
      (slotSamplePMF sys pol z).toMeasure ∧
    (∫ ω, Real.exp (θ * (c * (‖queueVec (routedArrivals ω.1 ω.2.1)‖ + 2 * ‖queueVec ω.2.2.1‖)))
      ∂(slotSamplePMF sys pol z).toMeasure) ≤ sys.D₁ * sys.D₂ ^ N := by
  have hpt (ω : SlotSample M N) :
      Real.exp (θ * (c * (‖queueVec (routedArrivals ω.1 ω.2.1)‖ + 2 * ‖queueVec ω.2.2.1‖))) ≤
        Real.exp (sys.θ₁ * (totalArrival ω.1 : ℝ)) *
          ∏ n : Fin N, Real.exp (sys.θ₂ * (ω.2.2.1 n : ℝ)) := by
    rw [← Real.exp_sum, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have ha : ‖queueVec (routedArrivals ω.1 ω.2.1)‖ ≤ (totalArrival ω.1 : ℝ) :=
      norm_routedArrivals_le_totalArrival ω.1 ω.2.1
    have hs : ‖queueVec ω.2.2.1‖ ≤ ∑ n : Fin N, (ω.2.2.1 n : ℝ) := by
      rw [← queueL1_def]; exact norm_queueVec_le_queueL1 ω.2.2.1
    have h1 : c * θ * ‖queueVec (routedArrivals ω.1 ω.2.1)‖ ≤
        sys.θ₁ * (totalArrival ω.1 : ℝ) :=
      (mul_le_mul_of_nonneg_left ha (mul_pos hc hθ).le).trans
        (mul_le_mul_of_nonneg_right hθ₁ (Nat.cast_nonneg _))
    have h2 : 2 * c * θ * ‖queueVec ω.2.2.1‖ ≤ ∑ n : Fin N, sys.θ₂ * (ω.2.2.1 n : ℝ) := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans
        (mul_le_mul_of_nonneg_right hθ₂ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
    linarith
  let gExog : ((Fin M → ℕ) × (Fin M → Fin N) × (Fin N → ℕ)) → ℝ :=
    fun e ↦ Real.exp (sys.θ₁ * (totalArrival e.1 : ℝ)) *
      ∏ n : Fin N, Real.exp (sys.θ₂ * (e.2.2 n : ℝ))
  have hint_serv_prod : Integrable (fun s : Fin N → ℕ ↦ ∏ n : Fin N, Real.exp (sys.θ₂ * (s n : ℝ)))
      (PMF.pi sys.servLaw).toMeasure := by
    rw [pmfPi_toMeasure]
    exact integrable_fintype_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)
      fun n ↦ (sys.hLightServ n).1
  have hint_exog : Integrable gExog (slotExogPMF sys pol z).toMeasure := by
    rw [slotExogPMF_toMeasure]
    exact sys.hLightArr.1.mul_prod
      (MeasureTheory.measurePreserving_snd.integrable_comp_of_integrable
        (g := fun s : Fin N → ℕ ↦ ∏ n : Fin N, Real.exp (sys.θ₂ * (s n : ℝ))) hint_serv_prod)
  have hmp := measurePreserving_exog_slotSample sys pol z
  have hdom : Integrable (fun ω : SlotSample M N ↦ gExog (ω.1, ω.2.1, ω.2.2.1))
      (slotSamplePMF sys pol z).toMeasure :=
    hmp.integrable_comp_of_integrable (g := gExog) hint_exog
  have hint : Integrable (fun ω : SlotSample M N ↦
      Real.exp (θ * (c * (‖queueVec (routedArrivals ω.1 ω.2.1)‖ + 2 * ‖queueVec ω.2.2.1‖))))
      (slotSamplePMF sys pol z).toMeasure :=
    hdom.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
  refine ⟨hint, ?_⟩
  calc (∫ ω, Real.exp (θ * (c * (‖queueVec (routedArrivals ω.1 ω.2.1)‖ + 2 * ‖queueVec ω.2.2.1‖)))
        ∂(slotSamplePMF sys pol z).toMeasure)
      ≤ ∫ ω, gExog (ω.1, ω.2.1, ω.2.2.1) ∂(slotSamplePMF sys pol z).toMeasure :=
        integral_mono hint hdom hpt
    _ = ∫ e, gExog e ∂(slotExogPMF sys pol z).toMeasure := integral_comp_measurePreserving hmp gExog
    _ = (∫ a, Real.exp (sys.θ₁ * (totalArrival a : ℝ)) ∂sys.arrLaw.toMeasure) *
          ∏ n : Fin N, ∫ s : ℕ, Real.exp (sys.θ₂ * (s : ℝ)) ∂(sys.servLaw n).toMeasure := by
        dsimp [gExog]
        rw [slotExogPMF_toMeasure,
          MeasureTheory.integral_prod_mul (fun a ↦ Real.exp (sys.θ₁ * (totalArrival a : ℝ)))
            (fun ds : (Fin M → Fin N) × (Fin N → ℕ) ↦
              ∏ n : Fin N, Real.exp (sys.θ₂ * (ds.2 n : ℝ))),
          integral_comp_measurePreserving MeasureTheory.measurePreserving_snd
            (fun s : Fin N → ℕ ↦ ∏ n : Fin N, Real.exp (sys.θ₂ * (s n : ℝ))),
          pmfPi_toMeasure]
        congr 1
        exact MeasureTheory.integral_fintype_prod_eq_prod
          (E := fun _ : Fin N ↦ ℕ) (fun n s ↦ Real.exp (sys.θ₂ * (s : ℝ)))
          (μ := fun n ↦ (sys.servLaw n).toMeasure)
    _ ≤ sys.D₁ * ∏ _n : Fin N, sys.D₂ := by
        refine mul_le_mul sys.hLightArr.2 ?_
          (Finset.prod_nonneg fun n _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (le_trans zero_le_one sys.one_le_D₁)
        exact Finset.prod_le_prod₀
          (fun n _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (fun n _ ↦ (sys.hLightServ n).2)
    _ = sys.D₁ * sys.D₂ ^ N := by simp

end LEDChain

/-! ### 2. Update conditions, reachable state space, irreducibility, and aperiodicity -/

section ErgodicStructure

/-- Conditional update probability `E[I_n^m(t) | Z(t) = z]` (`main.tex:19`, Eq. (5)). -/
noncomputable def updateProb {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) (m : Fin M) (n : Fin N) : ℝ :=
  (slotSamplePMF sys pol z).toMeasure.real {ω | ω.2.2.2 m n = true}
lemma updateProb_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) (m : Fin M) (n : Fin N) :
    updateProb sys pol z m n =
      (slotSamplePMF sys pol z).toMeasure.real {ω | ω.2.2.2 m n = true} := by rfl
theorem updateProb_nonneg {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) (m : Fin M) (n : Fin N) : 0 ≤ updateProb sys pol z m n := measureReal_nonneg
theorem updateProb_le_one {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) (m : Fin M) (n : Fin N) : updateProb sys pol z m n ≤ 1 := measureReal_le_one
/-- Uniform positive update-probability condition `E[I_n^m(t) | Z(t) = z] ≥ p > 0`. -/
def HasUniformUpdateProb {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (p : ℝ) : Prop :=
  0 < p ∧ ∀ (z : LEDState M N) (m : Fin M) (n : Fin N), p ≤ updateProb sys pol z m n
theorem hasUniformUpdateProb_iff {M N : ℕ} {sys : LoadBalancingSystem M N} {pol : LEDPolicy M N}
    {p : ℝ} :
    HasUniformUpdateProb sys pol p ↔
      0 < p ∧ ∀ (z : LEDState M N) (m : Fin M) (n : Fin N), p ≤ updateProb sys pol z m n := by
  rfl
theorem HasUniformUpdateProb.le_one {M N : ℕ} [NeZero M] [NeZero N]
    {sys : LoadBalancingSystem M N} {pol : LEDPolicy M N} {p : ℝ}
    (hp : HasUniformUpdateProb sys pol p) : p ≤ 1 :=
  (hp.2 (initLEDState M N) ⟨0, NeZero.pos M⟩ ⟨0, NeZero.pos N⟩).trans
    (updateProb_le_one sys pol _ _ _)
/-- Primitive single-slot idle-synchronization condition (`proof.tex:31`,
`README.md#formalization-notes` Item 3). -/
def HasZeroQueueUpdateStep {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    Prop :=
  ∀ (est : Fin M → Fin N → ℕ) (m : Fin M) (n : Fin N),
    ∃ ω : SlotSample M N, 0 < slotSamplePMF sys pol (0, est) ω ∧
      nextQueue 0 (routedArrivals ω.1 ω.2.1) ω.2.2.1 = 0 ∧ ω.2.2.2 m n = true
theorem hasZeroQueueUpdateStep_iff {M N : ℕ} {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} :
    HasZeroQueueUpdateStep sys pol ↔
      ∀ (est : Fin M → Fin N → ℕ) (m : Fin M) (n : Fin N),
        ∃ ω : SlotSample M N, 0 < slotSamplePMF sys pol (0, est) ω ∧
          nextQueue 0 (routedArrivals ω.1 ω.2.1) ω.2.2.1 = 0 ∧ ω.2.2.2 m n = true := by rfl
/-- Set of states reachable from `initLEDState M N = (0, 0)` (`proof.tex:31`). -/
def ReachableSet {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    Set (LEDState M N) := {z | (ledKernel sys pol).Reaches (initLEDState M N) z}
lemma reachableSet_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    ReachableSet sys pol = {z | (ledKernel sys pol).Reaches (initLEDState M N) z} := by rfl
@[simp, grind =] theorem mem_reachableSet_iff {M N : ℕ} {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} {z : LEDState M N} :
    z ∈ ReachableSet sys pol ↔ (ledKernel sys pol).Reaches (initLEDState M N) z := by rfl
/-- Subtype of reachable states `Z ∈ Z` (`proof.tex:31`). -/
abbrev ReachableState {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) : Type :=
  ↥(ReachableSet sys pol)
theorem init_mem_reachableSet {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    initLEDState M N ∈ ReachableSet sys pol := Kernel.Reaches.refl _
/-- Canonical initial state in `ReachableState sys pol`. -/
def initReachableState {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    ReachableState sys pol := ⟨initLEDState M N, init_mem_reachableSet sys pol⟩
@[simp] theorem coe_initReachableState {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) : (initReachableState sys pol).1 = initLEDState M N := by rfl
theorem measurableSet_reachableSet {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) : MeasurableSet (ReachableSet sys pol) := MeasurableSet.of_discrete
theorem isClosedSet_reachableSet {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    (ledKernel sys pol).IsClosedSet (ReachableSet sys pol) :=
  Kernel.isClosedSet_iff_forall_reaches_mem.mpr fun _ hx _ hxy ↦ hx.trans hxy

/-- LED Markov transition kernel restricted to `ReachableState sys pol`. -/
noncomputable def restrictedKernel {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) : Kernel (ReachableState sys pol) (ReachableState sys pol) :=
  (ledKernel sys pol).subtype (measurableSet_reachableSet sys pol)
lemma restrictedKernel_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    restrictedKernel sys pol =
      (ledKernel sys pol).subtype (measurableSet_reachableSet sys pol) := by rfl
instance instIsMarkovKernelRestrictedKernel {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) : IsMarkovKernel (restrictedKernel sys pol) :=
  (Kernel.isMarkovKernel_subtype_iff_isClosedSet (measurableSet_reachableSet sys pol)).mpr
    (isClosedSet_reachableSet sys pol)

private lemma slotSamplePMF_pos_of_parts {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) {arr : Fin M → ℕ} {dest : Fin M → Fin N}
    {serv : Fin N → ℕ} {upd : Fin M → Fin N → Bool} (harr : sys.arrLaw arr ≠ 0)
    (hdest : PMF.pi (fun m ↦ pol.dispatch.routePMF m (z.2 m)) dest ≠ 0)
    (hserv : PMF.pi sys.servLaw serv ≠ 0)
    (hupd : pol.update.updPMF z arr dest serv upd ≠ 0) :
    0 < slotSamplePMF sys pol z (arr, dest, serv, upd) := by
  have hexog : slotExogPMF sys pol z (arr, dest, serv) ≠ 0 := by
    have h1 := PMF.toMeasure_apply_singleton (slotExogPMF sys pol z) (arr, dest, serv)
      (measurableSet_singleton _)
    have hset : ({(arr, dest, serv)} : Set _) = {arr} ×ˢ ({dest} ×ˢ {serv}) := by
      ext x; simp [Prod.ext_iff]
    rw [slotExogPMF_toMeasure, hset, Measure.prod_prod, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h1
    rw [← h1]; exact mul_ne_zero harr (mul_ne_zero hdest hserv)
  simp only [slotSamplePMF, PMF.bind_apply, PMF.map_apply]
  refine lt_of_lt_of_le ?_ (le_tsum _ (arr, dest, serv))
  have hu : 0 < ∑' u : Fin M → Fin N → Bool,
      @ite ℝ≥0∞ ((arr, dest, serv, upd) = ((arr, dest, serv).1, (arr, dest, serv).2.1,
          (arr, dest, serv).2.2, u)) (Classical.propDecidable _)
        (pol.update.updPMF z (arr, dest, serv).1 (arr, dest, serv).2.1
          (arr, dest, serv).2.2 u) 0 :=
    lt_of_lt_of_le (by simpa using pos_iff_ne_zero.mpr hupd) (le_tsum _ upd)
  exact pos_iff_ne_zero.mpr (mul_ne_zero hexog hu.ne')

private lemma ledKernel_pos_of_slotSample_pos {M N : ℕ} {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} {z z' : LEDState M N} {ω : SlotSample M N}
    (hω : 0 < slotSamplePMF sys pol z ω) (hz' : slotNextState z ω = z') :
    0 < ledKernel sys pol z {z'} := by
  rw [ledKernel_def, Kernel.ofPMF_apply_singleton, slotStepPMF, PMF.map_apply]
  exact lt_of_lt_of_le (by simpa [hz'] using hω) (le_tsum _ ω)

/-- Positive self-transition probability at `initLEDState M N = (0, 0)` (`proof.tex:31`). -/
theorem pos_ledKernel_init_self {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) :
    0 < ledKernel sys pol (initLEDState M N) {initLEDState M N} := by
  obtain ⟨dest, hdest⟩ := (PMF.pi fun m ↦ pol.dispatch.routePMF m 0).support_nonempty
  obtain ⟨serv, hserv⟩ := (PMF.pi sys.servLaw).support_nonempty
  obtain ⟨upd, hupd⟩ := (pol.update.updPMF (initLEDState M N) 0 dest serv).support_nonempty
  rw [PMF.mem_support_iff] at hdest hserv hupd
  refine ledKernel_pos_of_slotSample_pos
    (slotSamplePMF_pos_of_parts sys pol (initLEDState M N) sys.hZeroArr.ne' hdest hserv hupd) ?_
  ext n <;> simp [slotNextState_def, initLEDState_def]

private lemma reaches_zero_queue_of_drain {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) :
    ∀ (k : ℕ) (z : LEDState M N), (∀ n : Fin N, z.1 n ≤ k) →
      ∃ est : Fin M → Fin N → ℕ, (ledKernel sys pol).Reaches z (0, est)
  | 0, z, hz => ⟨z.2, by
      have hq : z.1 = 0 := funext fun n ↦ Nat.eq_zero_of_le_zero (hz n)
      cases z; subst hq; exact Kernel.Reaches.refl _⟩
  | k + 1, z, hz => by
      choose serv hserv1 hserv_pos using sys.exists_pos_servLaw
      obtain ⟨dest, hdest⟩ := (PMF.pi fun m ↦ pol.dispatch.routePMF m (z.2 m)).support_nonempty
      obtain ⟨upd, hupd⟩ := (pol.update.updPMF z 0 dest serv).support_nonempty
      rw [PMF.mem_support_iff] at hdest hupd
      let ω : SlotSample M N := (0, dest, serv, upd)
      let z1 : LEDState M N := slotNextState z ω
      have hserv_ne : PMF.pi sys.servLaw serv ≠ 0 :=
        (PMF.pi_apply sys.servLaw serv).symm ▸
          Finset.prod_ne_zero_iff.mpr fun n _ ↦ (hserv_pos n).ne'
      have hz1_pos : 0 < ledKernel sys pol z {z1} := ledKernel_pos_of_slotSample_pos
        (slotSamplePMF_pos_of_parts sys pol z sys.hZeroArr.ne' hdest hserv_ne hupd) rfl
      have hz1_le (n : Fin N) : z1.1 n ≤ k := by
        simp only [z1, ω, slotNextState_def, routedArrivals_zero, nextQueue_apply, Pi.zero_apply]
        have := hz n; have := hserv1 n; omega
      obtain ⟨est', hreach⟩ := reaches_zero_queue_of_drain sys pol k z1 hz1_le
      exact ⟨est', (Kernel.reaches_of_pos hz1_pos).trans hreach⟩

private lemma reaches_init_of_zero_queue {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (hidle : HasZeroQueueUpdateStep sys pol) :
    ∀ (k : ℕ) (est : Fin M → Fin N → ℕ),
      (Finset.univ.filter fun p : Fin M × Fin N ↦ est p.1 p.2 ≠ 0).card ≤ k →
      (ledKernel sys pol).Reaches (0, est) (initLEDState M N)
  | 0, est, hcard => by
      have hest : est = 0 := by
        ext m n; by_contra hne
        simp only [Pi.zero_apply] at hne
        have hmem : (m, n) ∈ Finset.univ.filter fun p : Fin M × Fin N ↦ est p.1 p.2 ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hpos := Finset.card_pos.mpr ⟨(m, n), hmem⟩
        omega
      subst hest; exact Kernel.Reaches.refl _
  | k + 1, est, hcard => by
      let S := Finset.univ.filter fun p : Fin M × Fin N ↦ est p.1 p.2 ≠ 0
      by_cases hne : S.Nonempty
      · obtain ⟨⟨m, n⟩, hmn⟩ := hne
        obtain ⟨ω, hω_pos, hq0, hupd_mn⟩ := hidle est m n
        let est' : Fin M → Fin N → ℕ := fun m' n' ↦ if ω.2.2.2 m' n' then 0 else est m' n'
        have hz1_pos : 0 < ledKernel sys pol (0, est) {(0, est')} :=
          ledKernel_pos_of_slotSample_pos hω_pos (by simp only [slotNextState_def, hq0, est']; rfl)
        let S' := Finset.univ.filter fun p : Fin M × Fin N ↦ est' p.1 p.2 ≠ 0
        have hssub : S' ⊂ S := by
          refine Finset.ssubset_iff_of_subset (fun p hp ↦ ?_) |>.mpr
            ⟨(m, n), hmn, by simp [S', est', hupd_mn]⟩
          have hp' := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [est'] at hp'
          by_cases hu : ω.2.2.2 p.1 p.2 = true
          · simp [hu] at hp'
          · simpa [hu] using hp'
        have hcard' : S'.card ≤ k := Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hcard)
        exact (Kernel.reaches_of_pos hz1_pos).trans
          (reaches_init_of_zero_queue sys pol hidle k est' hcard')
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact reaches_init_of_zero_queue sys pol hidle 0 est (by simp [S, hne])

/-- Every state `z : LEDState M N` can reach `initLEDState M N` under `HasZeroQueueUpdateStep`. -/
theorem reaches_initLEDState {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (hidle : HasZeroQueueUpdateStep sys pol) (z : LEDState M N) :
    (ledKernel sys pol).Reaches z (initLEDState M N) := by
  obtain ⟨est, hdrain⟩ := reaches_zero_queue_of_drain sys pol (Finset.univ.sup z.1) z
    fun n ↦ Finset.le_sup (f := z.1) (Finset.mem_univ n)
  exact hdrain.trans (reaches_init_of_zero_queue sys pol hidle _ est le_rfl)

/-- **Irreducibility on `ReachableState` (`proof.tex:31`):** under `HasZeroQueueUpdateStep`,
`restrictedKernel sys pol` is irreducible with respect to counting measure. -/
theorem isIrreducible_restrictedKernel {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (hidle : HasZeroQueueUpdateStep sys pol) :
    (restrictedKernel sys pol).IsIrreducible Measure.count := by
  rw [restrictedKernel_def, Kernel.isIrreducible_subtype_iff (measurableSet_reachableSet sys pol)
    (isClosedSet_reachableSet sys pol)]
  exact fun x hx y hy ↦ (Kernel.communicates_def x y).mpr
    ⟨(reaches_initLEDState sys pol hidle x).trans hy,
      (reaches_initLEDState sys pol hidle y).trans hx⟩

/-- **Aperiodicity on `ReachableState` (`proof.tex:31`):** under `HasZeroQueueUpdateStep`,
`restrictedKernel sys pol` is aperiodic. -/
theorem isAperiodic_restrictedKernel {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (hidle : HasZeroQueueUpdateStep sys pol) :
    (restrictedKernel sys pol).IsAperiodic := by
  have : (restrictedKernel sys pol).IsIrreducible Measure.count :=
    isIrreducible_restrictedKernel sys pol hidle
  rw [Kernel.isAperiodic_iff_period_eq_one (initReachableState sys pol), restrictedKernel_def,
    Kernel.period_subtype (measurableSet_reachableSet sys pol) (isClosedSet_reachableSet sys pol)]
  exact Kernel.period_eq_one_of_pos_apply (pos_ledKernel_init_self sys pol)

end ErgodicStructure
/-! ### 3. Throughput optimality and heavy-traffic delay optimality (`model.tex:55-91`) -/
section OptimalityCriteria
/-- System stability with all steady-state queue moments finite (`model.tex:57-59`, Definition 2):
`restrictedKernel sys pol` is positive recurrent on `ReachableState sys pol`, admits a unique
stationary probability measure `π`, and `‖Q̄‖^r` is `π`-integrable for every `r : ℕ`. -/
def IsStableWithFiniteMoments {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) : Prop :=
  (∀ z : ReachableState sys pol, (restrictedKernel sys pol).IsPositiveRecurrent z) ∧
    (∃! π : Measure (ReachableState sys pol),
      IsProbabilityMeasure π ∧ (restrictedKernel sys pol).Invariant π) ∧
    ∀ π : Measure (ReachableState sys pol),
      IsProbabilityMeasure π → (restrictedKernel sys pol).Invariant π →
        ∀ r : ℕ, Integrable (fun z : ReachableState sys pol ↦ ‖queueVec z.1.1‖ ^ r) π
theorem isStableWithFiniteMoments_iff {M N : ℕ} {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} :
    IsStableWithFiniteMoments sys pol ↔
      (∀ z : ReachableState sys pol, (restrictedKernel sys pol).IsPositiveRecurrent z) ∧
        (∃! π : Measure (ReachableState sys pol),
          IsProbabilityMeasure π ∧ (restrictedKernel sys pol).Invariant π) ∧
        ∀ π : Measure (ReachableState sys pol),
          IsProbabilityMeasure π → (restrictedKernel sys pol).Invariant π →
            ∀ r : ℕ, Integrable (fun z : ReachableState sys pol ↦ ‖queueVec z.1.1‖ ^ r) π := by
  rfl
/-- Heavy-traffic family `{Z^(ε)(t)}_{ε ∈ (0, ε₀)}` (`model.tex:31-37, 53, 72-80`). -/
structure HeavyTrafficFamily (M N : ℕ) where
  /-- Upper endpoint `ε₀ > 0` of `(0, ε₀)`. -/
  ε₀ : ℝ
  hε₀ : 0 < ε₀
  /-- Fixed per-server service laws `servLaw` across the family. -/
  servLaw : Fin N → PMF ℕ
  /-- Indexed family of load-balancing systems parameterized by heavy-traffic slack `ε`. -/
  sys : ℝ → LoadBalancingSystem M N
  hServ : ∀ ε ∈ Set.Ioo 0 ε₀, (sys ε).servLaw = servLaw
  hSlack : ∀ ε ∈ Set.Ioo 0 ε₀, (sys ε).slack = ε
  /-- Uniform `ε`-independent arrival MGF decay exponent `θ₁ > 0`. -/
  θ₁ : ℝ
  /-- Uniform `ε`-independent service MGF decay exponent `θ₂ > 0`. -/
  θ₂ : ℝ
  /-- Uniform `ε`-independent arrival MGF bound `D₁`. -/
  D₁ : ℝ
  /-- Uniform `ε`-independent service MGF bound `D₂`. -/
  D₂ : ℝ
  hUniformLight : ∀ ε ∈ Set.Ioo 0 ε₀,
    (sys ε).θ₁ = θ₁ ∧ (sys ε).θ₂ = θ₂ ∧ (sys ε).D₁ = D₁ ∧ (sys ε).D₂ = D₂
  /-- Limiting arrival variance `σ_Σ^2 = lim_{ε ↓ 0} (σ_Σ^(ε))^2` (`model.tex:74`). -/
  σSq : ℝ
  hVarTendsto : Tendsto (fun ε ↦ (sys ε).totalArrivalVar) (𝓝[>] 0) (𝓝 σSq)
/-- Heavy-traffic variance constant `ζ = σ_Σ^2 + ν_Σ^2` (`model.tex:80`). -/
noncomputable def HeavyTrafficFamily.zeta {M N : ℕ} (fam : HeavyTrafficFamily M N) : ℝ :=
  fam.σSq + ∑ n : Fin N, variance (fun s : ℕ ↦ (s : ℝ)) (fam.servLaw n).toMeasure
lemma HeavyTrafficFamily.zeta_def {M N : ℕ} (fam : HeavyTrafficFamily M N) :
    fam.zeta = fam.σSq + ∑ n : Fin N, variance (fun s : ℕ ↦ (s : ℝ)) (fam.servLaw n).toMeasure := by
  rfl
/-- **Throughput optimality** across a family `fam` (`model.tex:57-59`, Definition 2). -/
def IsThroughputOptimalOn {M N : ℕ} (fam : HeavyTrafficFamily M N)
    (pol : ℝ → LEDPolicy M N) : Prop :=
  ∀ ε ∈ Set.Ioo 0 fam.ε₀, IsStableWithFiniteMoments (fam.sys ε) (pol ε)
theorem isThroughputOptimalOn_iff {M N : ℕ} {fam : HeavyTrafficFamily M N}
    {pol : ℝ → LEDPolicy M N} :
    IsThroughputOptimalOn fam pol ↔
      ∀ ε ∈ Set.Ioo 0 fam.ε₀, IsStableWithFiniteMoments (fam.sys ε) (pol ε) := by rfl
/-- **Heavy-traffic delay optimality in steady state** (`model.tex:85-91`, Definition 3):
throughput optimality on `(0, ε₀)` together with `limsup_{ε ↓ 0} ε E[∑_n Q̄_n^(ε)] ≤ ζ / 2`. -/
def IsHeavyTrafficDelayOptimal {M N : ℕ} (fam : HeavyTrafficFamily M N)
    (pol : ℝ → LEDPolicy M N) : Prop :=
  IsThroughputOptimalOn fam pol ∧
    ∀ π : ∀ ε : ℝ, Measure (ReachableState (fam.sys ε) (pol ε)),
      (∀ ε ∈ Set.Ioo 0 fam.ε₀,
        IsProbabilityMeasure (π ε) ∧ (restrictedKernel (fam.sys ε) (pol ε)).Invariant (π ε)) →
      Filter.limsup (fun ε : ℝ ↦ ((ε * ∫ z, queueL1 z.1.1 ∂(π ε) : ℝ) : EReal)) (𝓝[>] 0) ≤
        ((fam.zeta / 2 : ℝ) : EReal)
theorem isHeavyTrafficDelayOptimal_iff {M N : ℕ} {fam : HeavyTrafficFamily M N}
    {pol : ℝ → LEDPolicy M N} :
    IsHeavyTrafficDelayOptimal fam pol ↔
      IsThroughputOptimalOn fam pol ∧
        ∀ π : ∀ ε : ℝ, Measure (ReachableState (fam.sys ε) (pol ε)),
          (∀ ε ∈ Set.Ioo 0 fam.ε₀,
            IsProbabilityMeasure (π ε) ∧ (restrictedKernel (fam.sys ε) (pol ε)).Invariant (π ε)) →
          Filter.limsup (fun ε : ℝ ↦ ((ε * ∫ z, queueL1 z.1.1 ∂(π ε) : ℝ) : EReal)) (𝓝[>] 0) ≤
            ((fam.zeta / 2 : ℝ) : EReal) := by rfl
end OptimalityCriteria
end Papers.arxiv_2002_08908
