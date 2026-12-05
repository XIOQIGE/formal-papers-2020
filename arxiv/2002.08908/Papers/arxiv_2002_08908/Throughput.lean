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
public import PaperLib.Probability.MarkovChain.FosterDrift
public import PaperLib.Probability.MarkovChain.HajekDrift

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Estimation-Error Drift, Positive Recurrence, and Throughput Optimality

Proof of Theorem 1 (`arXiv:2002.08908v1`) and batch-2 Push-Update counterexample
(`README.md#formalization-notes`
Item 3): `lem_boundness`, `positiveRecurrent_of_tilted`, `integral_exp_abs_sub_pow_le`,
`thm_throughput`, `isThroughputOptimalOn_of_tilted`, and
`exists_reachable_not_reaches_init_sysBatch2`.
-/

public section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Papers.arxiv_2002_08908

/-! ### 1. Estimation-error drift and Lemma 3 (`lem:boundness`) -/
section EstErrorDrift
private noncomputable abbrev slotM {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) : Measure (SlotSample M N) :=
  (slotSamplePMF sys pol z).toMeasure
private lemma dASM {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} : AEStronglyMeasurable f μ := Measurable.of_discrete.aestronglyMeasurable
private lemma dAM {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {f : α → β} : AEMeasurable f μ :=
  Measurable.of_discrete.aemeasurable
private lemma int_nn {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    {f u : Ω → ℝ} (hu : Integrable u μ) (h0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ u ω) :
    Integrable f μ :=
  hu.mono' dASM (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hle ω)
private lemma led_int {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) {f : LEDState M N → ℝ}
    (hf : Integrable (fun ω ↦ f (slotNextState z ω)) (slotM sys pol z)) :
    Integrable f (ledKernel sys pol z) :=
  ledKernel_apply sys pol z ▸ (integrable_map_measure dASM dAM).mpr hf
private lemma led_eq_slot {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) (f : LEDState M N → ℝ) :
    (∫ z', f z' ∂(ledKernel sys pol z)) = ∫ ω, f (slotNextState z ω) ∂(slotM sys pol z) :=
  ledKernel_apply sys pol z ▸ integral_map dAM dASM
private lemma led_le_slot {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) {f : LEDState M N → ℝ} {u : SlotSample M N → ℝ} (hf0 : ∀ w, 0 ≤ f w)
    (hu : Integrable u (slotM sys pol z)) (hle : ∀ ω, f (slotNextState z ω) ≤ u ω) :
    Integrable f (ledKernel sys pol z) ∧
      (∫ z', f z' ∂(ledKernel sys pol z)) ≤ ∫ ω, u ω ∂(slotM sys pol z) :=
  let h := int_nn hu (fun _ ↦ hf0 _) hle
  ⟨led_int sys pol z h, (led_eq_slot sys pol z f).trans_le (integral_mono h hu hle)⟩
private lemma int_arr_slot {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) : Integrable (fun ω : SlotSample M N ↦ (totalArrival ω.1 : ℝ))
      (slotM sys pol z) ∧ (∫ ω : SlotSample M N, (totalArrival ω.1 : ℝ) ∂(slotM sys pol z)) =
      sys.totalArrivalMean :=
  let h := measurePreserving_arr_slotSample sys pol z
  ⟨h.integrable_comp_of_integrable sys.integrable_totalArrival,
    by rw [sys.totalArrivalMean_def, ← h.map_eq, integral_map h.measurable.aemeasurable dASM]⟩
private lemma int_pow0 {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : Kernel S S) (g : S → ℝ) (z : S) : (∫ w, g w ∂((κ ^ 0) z)) = g z := by
  simp [pow_zero, Kernel.one_def, Kernel.id_apply, integral_dirac]
private lemma int_add_c {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (c : ℝ) : (∫ ω, (f ω + c) ∂μ) = (∫ ω, f ω ∂μ) + c := by
  rw [integral_add hf (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]
private lemma int_sub_c {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (c : ℝ) : (∫ ω, (f ω - c) ∂μ) = (∫ ω, f ω ∂μ) - c := by
  rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]
private lemma int_pow_aff_le {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (g : S → ℝ) (a c : ℝ) (z₀ : S) (t : ℕ) (ht : Integrable g ((κ ^ t) z₀))
    (ht1 : Integrable g ((κ ^ (t + 1)) z₀)) (h1 : ∀ w, (∫ z', g z' ∂(κ w)) ≤ a * g w + c) :
    (∫ z', g z' ∂((κ ^ (t + 1)) z₀)) ≤ a * (∫ z', g z' ∂((κ ^ t) z₀)) + c := by
  have hp : κ ^ (t + 1) = κ ∘ₖ (κ ^ t) := by rw [pow_succ']; rfl
  have hi : Integrable g ((κ ∘ₖ (κ ^ t)) z₀) := hp ▸ ht1
  have h := (integral_mono hi.integral_comp ((ht.const_mul a).add (integrable_const c))
    h1).trans_eq (int_add_c (ht.const_mul a) c)
  rw [integral_const_mul] at h; rwa [hp, Kernel.integral_comp hi]
private lemma int_pow_succ_nn {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) {f u : S → ℝ} (z : S) (T : ℕ) (hf0 : ∀ w, 0 ≤ f w)
    (hf_w : ∀ w, Integrable f ((κ ^ T) w)) (hu : Integrable u (κ z))
    (hle : ∀ w, (∫ z', f z' ∂((κ ^ T) w)) ≤ u w) :
    Integrable f ((κ ^ (T + 1)) z) ∧ (∫ z', f z' ∂((κ ^ (T + 1)) z)) ≤ ∫ w, u w ∂(κ z) := by
  have hp : κ ^ (T + 1) = (κ ^ T) ∘ₖ κ := by rw [pow_succ]; rfl
  have hc : Integrable f (((κ ^ T) ∘ₖ κ) z) := (integrable_comp_iff dASM).mpr ⟨ae_of_all _ hf_w,
    hu.mono' dASM (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simpa only [Real.norm_of_nonneg (hf0 _)] using hle w)⟩
  rw [hp]; exact ⟨hc, (Kernel.integral_comp hc).trans_le (integral_mono hc.integral_comp hu hle)⟩
private lemma integrable_sum2 {M N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Fin M → Fin N → Ω → ℝ} (hf : ∀ m n, Integrable (f m n) μ) :
    Integrable (fun ω ↦ ∑ m, ∑ n, f m n ω) μ :=
  integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hf m n
private lemma integral_sum2 {M N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Fin M → Fin N → Ω → ℝ} (hf : ∀ m n, Integrable (f m n) μ) :
    (∫ ω, (∑ m, ∑ n, f m n ω) ∂μ) = ∑ m, ∑ n, ∫ ω, f m n ω ∂μ := by
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hf m n]
  exact sum_congr rfl fun m _ ↦ integral_finsetSum _ fun n _ ↦ hf m n
private lemma sum_estError_nn {M N : ℕ} (z : LEDState M N) :
    0 ≤ ∑ m : Fin M, ∑ n : Fin N, estError z m n :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ estError_nonneg _ _ _
private lemma estError_le_sum {M N : ℕ} (z : LEDState M N) (m : Fin M) (n : Fin N) :
    estError z m n ≤ ∑ m' : Fin M, ∑ n' : Fin N, estError z m' n' :=
  (single_le_sum (f := fun n' ↦ estError z m n') (fun _ _ ↦ estError_nonneg z m _)
    (mem_univ n)).trans (single_le_sum (f := fun m' ↦ ∑ n', estError z m' n')
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ estError_nonneg _ _ _) (mem_univ m))

/-- Pointwise one-step estimation-error bound (`proof.tex:45-46`). -/
theorem estError_slotNextState_le {M N : ℕ} (z : LEDState M N) (ω : SlotSample M N)
    (m : Fin M) (n : Fin N) : estError (slotNextState z ω) m n ≤
      (if ω.2.2.2 m n then 0 else 1) * estError z m n + (totalArrival ω.1 : ℝ) +
        (ω.2.2.1 n : ℝ) := by
  by_cases hupd : ω.2.2.2 m n = true
  · simp only [estError_def, slotNextState_def, hupd, reduceIte, sub_self, abs_zero]; positivity
  · let a := routedArrivals ω.1 ω.2.1 n; let s := ω.2.2.1 n
    have hu : (unusedService z.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 n : ℝ) ≤ s :=
      Nat.cast_le.mpr (unusedService_le_service _ _ _ _)
    have ha : (a : ℝ) ≤ totalArrival ω.1 := Nat.cast_le.mpr
      (sum_routedArrivals ω.1 ω.2.1 ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ n))
    have hq : |(nextQueue z.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 n : ℝ) - z.1 n| ≤ a + s := by
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg _; have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ unusedService z.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 n := Nat.cast_nonneg _
      rw [nextQueue_cast_eq, abs_le]; constructor <;> linarith
    simp only [estError_def, slotNextState_def, hupd, Bool.false_eq_true, reduceIte, one_mul]
    linarith [abs_sub_le (nextQueue z.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 n : ℝ)
      (z.1 n) (z.2 m n)]

/-- Pointwise one-step capped estimation-error bound for any `0 ≤ B`. -/
theorem min_estError_slotNextState_le {M N : ℕ} (z : LEDState M N) (ω : SlotSample M N)
    (m : Fin M) (n : Fin N) {B : ℝ} (hB : 0 ≤ B) : min (estError (slotNextState z ω) m n) B ≤
      (if ω.2.2.2 m n then 0 else 1) * min (estError z m n) B + (totalArrival ω.1 : ℝ) +
        (ω.2.2.1 n : ℝ) := by
  by_cases hupd : ω.2.2.2 m n = true
  · simp only [estError_def, slotNextState_def, hupd, reduceIte, sub_self, abs_zero,
      min_eq_left hB, zero_mul, zero_add]; positivity
  · have hpt := estError_slotNextState_le z ω m n
    simp only [hupd, Bool.false_eq_true, reduceIte, one_mul] at hpt ⊢
    rcases le_total (estError z m n) B with h | h
    · exact (min_le_left _ _).trans (by rw [min_eq_left h]; exact hpt)
    · have : (0 : ℝ) ≤ totalArrival ω.1 := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ ω.2.2.1 n := Nat.cast_nonneg _
      exact (min_le_right _ _).trans (by rw [min_eq_right h]; linarith)

private lemma int_estErr_step {M N : ℕ} {sys : LoadBalancingSystem M N} {pol : LEDPolicy M N}
    {p : ℝ} (hp : HasUniformUpdateProb sys pol p) (z : LEDState M N) (m : Fin M) (n : Fin N)
    (g : LEDState M N → ℝ) (hg0 : ∀ w, 0 ≤ g w) (hstep : ∀ ω : SlotSample M N,
      g (slotNextState z ω) ≤ (if ω.2.2.2 m n then 0 else 1) * g z +
        (totalArrival ω.1 : ℝ) + (ω.2.2.1 n : ℝ)) :
    Integrable g (ledKernel sys pol z) ∧ (∫ z', g z' ∂(ledKernel sys pol z)) ≤
      (1 - p) * g z + sys.totalArrivalMean + sys.serviceMean n := by
  rw [hasUniformUpdateProb_iff] at hp; let μ := slotM sys pol z
  have hu : Integrable (fun ω : SlotSample M N ↦ (if ω.2.2.2 m n then (0 : ℝ) else 1) * g z) μ :=
    int_nn (integrable_const (g z)) (fun ω ↦ mul_nonneg (by split_ifs <;> norm_num) (hg0 z))
      (fun ω ↦ by split_ifs <;> linarith [hg0 z])
  have ha := int_arr_slot sys pol z; have hs := integral_serv_slotSample sys pol z n
  have hua : Integrable (fun ω : SlotSample M N ↦
      (if ω.2.2.2 m n then (0 : ℝ) else 1) * g z + (totalArrival ω.1 : ℝ)) μ := hu.add ha.1
  obtain ⟨hint, hle⟩ := led_le_slot sys pol z hg0 (hua.add hs.1) hstep
  have hnot : (∫ ω : SlotSample M N, (if ω.2.2.2 m n then (0 : ℝ) else 1) ∂μ) =
      1 - updateProb sys pol z m n := by
    rw [show (fun ω : SlotSample M N ↦ if ω.2.2.2 m n then (0 : ℝ) else 1) = fun ω ↦ (1 : ℝ) -
        {ω : SlotSample M N | ω.2.2.2 m n = true}.indicator (fun _ ↦ 1) ω from
        funext fun ω ↦ by by_cases h : ω.2.2.2 m n <;> simp [h],
      integral_sub (integrable_const 1) ((integrable_const 1).indicator MeasurableSet.of_discrete),
      integral_const, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul,
      smul_eq_mul, probReal_univ, one_mul, mul_one, updateProb_def]
  dsimp only [Pi.add_apply] at hle
  rw [integral_add hua hs.1, integral_add hu ha.1, integral_mul_const, hnot, ha.2, hs.2] at hle
  have := mul_le_mul_of_nonneg_right (sub_le_sub_left (hp.2 z m n) 1) (hg0 z)
  exact ⟨hint, by linarith⟩

/-- One-step integrability of `estError · m n` under `ledKernel sys pol z`. -/
theorem integrable_estError_ledKernel {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) (m : Fin M) (n : Fin N) :
    Integrable (fun z' ↦ estError z' m n) (ledKernel sys pol z) :=
  (led_le_slot sys pol z (fun _ ↦ estError_nonneg _ _ _) (((integrable_const (estError z m n)).add
    (int_arr_slot sys pol z).1).add (integral_serv_slotSample sys pol z n).1) fun ω ↦ by
      dsimp only [Pi.add_apply]; have hpt := estError_slotNextState_le z ω m n
      by_cases h : ω.2.2.2 m n <;> simp [h] at hpt <;> linarith [estError_nonneg z m n]).1

/-- One-step estimation-error drift bound (`proof.tex:45-48`, Eq. (8)). -/
theorem integral_estError_ledKernel_le {M N : ℕ} {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} {p : ℝ} (hp : HasUniformUpdateProb sys pol p) (z : LEDState M N)
    (m : Fin M) (n : Fin N) : Integrable (fun z' ↦ estError z' m n) (ledKernel sys pol z) ∧
      (∫ z', estError z' m n ∂(ledKernel sys pol z)) ≤
        (1 - p) * estError z m n + sys.totalArrivalMean + sys.serviceMean n :=
  int_estErr_step hp z m n (fun w ↦ estError w m n) (fun w ↦ estError_nonneg w m n)
    (fun ω ↦ estError_slotNextState_le z ω m n)

/-- One-step estimation-error drift bound in terms of `maxServiceMean` (Eq. (8)). -/
theorem integral_estError_ledKernel_le_max {M N : ℕ} [NeZero N] {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} {p : ℝ} (hp : HasUniformUpdateProb sys pol p) (z : LEDState M N)
    (m : Fin M) (n : Fin N) : (∫ z', estError z' m n ∂(ledKernel sys pol z)) ≤
      (1 - p) * estError z m n + sys.totalArrivalMean + sys.maxServiceMean :=
  (integral_estError_ledKernel_le hp z m n).2.trans (by linarith [sys.le_maxServiceMean n])

private lemma sum_arr_serv_le {M N : ℕ} {sys : LoadBalancingSystem M N} (hsl : 0 ≤ sys.slack)
    (n : Fin N) : sys.totalArrivalMean + sys.serviceMean n ≤ 2 * sys.totalServiceMean := by
  have := sys.totalServiceMean_def.symm ▸ single_le_sum (fun j _ ↦ (sys.serviceMean_pos j).le)
    (mem_univ n); linarith [sys.slack_def]

/-- Uniform `t`-step geometric decay bound for capped estimation error (`0 ≤ B`). -/
theorem integral_min_estError_pow_le {M N : ℕ} {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} (hsl : 0 ≤ sys.slack) {p : ℝ} (hp : HasUniformUpdateProb sys pol p)
    (z : LEDState M N) (m : Fin M) (n : Fin N) {B : ℝ} (hB : 0 ≤ B) :
    ∀ t : ℕ, (∫ z', min (estError z' m n) B ∂(((ledKernel sys pol) ^ t) z)) ≤
      (1 - p) ^ t * B + 2 * sys.totalServiceMean / p := by
  have hpu := hasUniformUpdateProb_iff.mp hp; have hp0 : p ≠ 0 := hpu.1.ne'
  have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr ((hpu.2 z m n).trans (updateProb_le_one sys pol z m n))
  have h2mu := sum_arr_serv_le hsl n; intro t; induction t with
  | zero =>
    have := sys.totalArrivalMean_nonneg; have := (sys.serviceMean_pos n).le
    have : 0 ≤ 2 * sys.totalServiceMean / p := div_nonneg (by linarith) hpu.1.le
    rw [int_pow0]; exact (min_le_right _ B).trans (by linarith)
  | succ t ih =>
    let f : LEDState M N → ℝ := fun z' ↦ min (estError z' m n) B
    have hfi (k : ℕ) : Integrable f (((ledKernel sys pol) ^ k) z) := Integrable.of_bound dASM B
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min (estError_nonneg _ _ _) hB)]; exact min_le_right _ _)
    have hs := int_pow_aff_le (ledKernel sys pol) f (1 - p) (2 * sys.totalServiceMean) z t (hfi t)
      (hfi (t + 1)) fun w ↦ (int_estErr_step hp w m n f
        (fun z' ↦ le_min (estError_nonneg z' m n) hB)
        (fun ω ↦ min_estError_slotNextState_le w ω m n hB)).2.trans (by linarith)
    have := mul_le_mul_of_nonneg_left ih h1mp
    have : (1 - p) * ((1 - p) ^ t * B + 2 * sys.totalServiceMean / p) +
        2 * sys.totalServiceMean = (1 - p) ^ (t + 1) * B + 2 * sys.totalServiceMean / p := by
      field_simp; ring
    linarith

private lemma int_estErr_pow {M N : ℕ} {sys : LoadBalancingSystem M N} {pol : LEDPolicy M N}
    {p : ℝ} (hp : HasUniformUpdateProb sys pol p) (m : Fin M) (n : Fin N) :
    ∀ (t : ℕ) (z : LEDState M N),
      Integrable (fun z' ↦ estError z' m n) (((ledKernel sys pol) ^ t) z) ∧
      (∫ z', estError z' m n ∂(((ledKernel sys pol) ^ t) z)) ≤
        estError z m n + (t : ℝ) * (sys.totalArrivalMean + sys.serviceMean n)
  | 0, z => ⟨pow_zero (ledKernel sys pol) ▸
      integrable_dirac' Measurable.of_discrete.stronglyMeasurable (by simp), by rw [int_pow0]; simp⟩
  | t + 1, z => by
      have hp0 := (hasUniformUpdateProb_iff.mp hp).1
      let c := sys.totalArrivalMean + sys.serviceMean n
      have h1 := integral_estError_ledKernel_le hp z m n
      obtain ⟨hint, hle⟩ := int_pow_succ_nn (ledKernel sys pol) z t (fun _ ↦ estError_nonneg _ _ _)
        (fun w ↦ (int_estErr_pow hp m n t w).1) (h1.1.add (integrable_const ((t : ℝ) * c)))
        fun w ↦ (int_estErr_pow hp m n t w).2
      dsimp only [Pi.add_apply] at hle; rw [int_add_c h1.1 ((t : ℝ) * c)] at hle
      have hle1 : (1 - p) * estError z m n ≤ estError z m n :=
        mul_le_of_le_one_left (estError_nonneg z m n) (by linarith)
      refine ⟨hint, ?_⟩; push_cast; linarith [h1.2]

/-- Finite-horizon sum bound for expected estimation error via geometric telescoping. -/
theorem sum_pow_integral_estError_le {M N : ℕ} {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} (hsl : 0 ≤ sys.slack) {p : ℝ} (hp : HasUniformUpdateProb sys pol p)
    (T : ℕ) (z : LEDState M N) (m : Fin M) (n : Fin N) :
    (∑ t ∈ range T, ∫ z', estError z' m n ∂(((ledKernel sys pol) ^ t) z)) ≤
      estError z m n / p + (2 * sys.totalServiceMean / p) * (T : ℝ) := by
  have hp0 := (hasUniformUpdateProb_iff.mp hp).1; have h2mu := sum_arr_serv_le hsl n
  let v : ℕ → ℝ := fun t ↦ ∫ z', estError z' m n ∂(((ledKernel sys pol) ^ t) z)
  have hstep (t : ℕ) : p * v t ≤ v t - v (t + 1) + 2 * sys.totalServiceMean := by
    have hv := int_pow_aff_le (ledKernel sys pol) (fun w ↦ estError w m n) (1 - p)
      (2 * sys.totalServiceMean) z t (int_estErr_pow hp m n t z).1
      (int_estErr_pow hp m n (t + 1) z).1 fun w ↦ by
        linarith [(integral_estError_ledKernel_le hp w m n).2]
    change v (t + 1) ≤ (1 - p) * v t + 2 * sys.totalServiceMean at hv; linarith
  have hsum : p * (∑ t ∈ range T, v t) ≤ estError z m n + 2 * sys.totalServiceMean * (T : ℝ) := by
    rw [mul_sum]; refine (sum_le_sum fun t _ ↦ hstep t).trans ?_
    rw [sum_add_distrib, sum_range_sub' v T, sum_const, card_range, nsmul_eq_mul, mul_comm,
      show v 0 = estError z m n from int_pow0 _ _ _]
    linarith [(integral_nonneg fun _ ↦ estError_nonneg _ _ _ : 0 ≤ v T)]
  rw [← le_div_iff₀' hp0] at hsum; exact hsum.trans_eq (by ring)

/-- **Lemma 3 (`lem:boundness`, `proof.tex:106-113`, `appendix.tex:1-25`):** with
`L = 4 * μ_Σ / p` (independent of `ε`), for every initial state `z`, there exists `T₁ ≥ 1`
(independent of `ε`) such that for all `T ≥ T₁` and all `(m, n)`, the cumulative expected
estimation error over `T` steps is at most `L * T`. -/
theorem lem_boundness {M N : ℕ} [NeZero N] {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} (hsl : 0 ≤ sys.slack) {p : ℝ} (hp : HasUniformUpdateProb sys pol p)
    (z : LEDState M N) : let L : ℝ := 4 * sys.totalServiceMean / p
    ∃ T₁ : ℕ, 1 ≤ T₁ ∧ ∀ T : ℕ, T₁ ≤ T → ∀ (m : Fin M) (n : Fin N),
      (∑ t ∈ range T, ∫ z', estError z' m n ∂(((ledKernel sys pol) ^ t) z)) ≤ L * (T : ℝ) := by
  dsimp only; have hp0 := (hasUniformUpdateProb_iff.mp hp).1; have := sys.totalServiceMean_pos
  let E : ℝ := ∑ m : Fin M, ∑ n : Fin N, estError z m n
  refine ⟨max 1 ⌈E / (2 * sys.totalServiceMean)⌉₊, le_max_left _ _, fun T hT m n ↦ ?_⟩
  have hceil : E / (2 * sys.totalServiceMean) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hT)
  have hdiv : estError z m n / p ≤ (2 * sys.totalServiceMean / p) * (T : ℝ) :=
    (div_le_div_of_nonneg_right ((estError_le_sum z m n).trans
      ((div_le_iff₀' (by positivity)).mp hceil)) hp0.le).trans_eq (by ring)
  exact ((sum_pow_integral_estError_le hsl hp T z m n).trans
    (add_le_add hdiv le_rfl)).trans_eq (by ring)

/-- Sharpness of `lem_boundness`: no state-independent horizon `T₁` works uniformly over all
`z : LEDState M N` when `M, N ≥ 1`. -/
theorem not_exists_uniform_boundness_horizon {M N : ℕ} [NeZero M] [NeZero N]
    (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) (L : ℝ) :
    ¬ ∃ T₁ : ℕ, ∀ (z : LEDState M N) (T : ℕ), T₁ ≤ T → ∀ (m : Fin M) (n : Fin N),
      (∑ t ∈ range T, ∫ z', estError z' m n ∂(((ledKernel sys pol) ^ t) z)) ≤ L * (T : ℝ) := by
  rintro ⟨T₁, hT₁⟩; let T := max 1 T₁; let K := ⌈max L 0 * (T : ℝ)⌉₊ + 1
  let z : LEDState M N := (fun _ ↦ K, 0); let m0 : Fin M := ⟨0, NeZero.pos M⟩
  let n0 : Fin N := ⟨0, NeZero.pos N⟩; have hle := hT₁ z T (le_max_right 1 T₁) m0 n0
  have ht0 : estError z m0 n0 ≤
      ∑ t ∈ range T, ∫ z', estError z' m0 n0 ∂(((ledKernel sys pol) ^ t) z) :=
    (int_pow0 (ledKernel sys pol) (fun z' ↦ estError z' m0 n0) z).symm ▸ single_le_sum
      (f := fun t ↦ ∫ z', estError z' m0 n0 ∂(((ledKernel sys pol) ^ t) z))
      (fun _ _ ↦ integral_nonneg fun _ ↦ estError_nonneg _ _ _)
      (mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 T₁)))
  have := mul_le_mul_of_nonneg_right (le_max_left L 0) (Nat.cast_nonneg T)
  have := Nat.le_ceil (max L 0 * (T : ℝ))
  have : (⌈max L 0 * (T : ℝ)⌉₊ : ℝ) < (K : ℝ) := by dsimp [K]; push_cast; linarith
  have hK : estError z m0 n0 = (K : ℝ) := by simp [estError_def, z]
  linarith
end EstErrorDrift

/-! ### 2. Foster–Lyapunov positive recurrence (`proof.tex:59-160`) -/
section FosterLyapunov
private lemma map_rk_pow {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) (t : ℕ)
    (z : ReachableState sys pol) :
    (((restrictedKernel sys pol) ^ t) z).map Subtype.val = ((ledKernel sys pol) ^ t) z.1 := by
  have h := congrArg (fun η : Kernel (ReachableState sys pol) (LEDState M N) ↦ η z)
    (Kernel.map_subtype_pow (ledKernel sys pol) (measurableSet_reachableSet sys pol)
      (isClosedSet_reachableSet sys pol) t)
  rwa [← restrictedKernel_def, Kernel.map_apply _ measurable_subtype_coe, Kernel.comap_apply] at h
private lemma int_rk_pow_iff {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (t : ℕ) (z : ReachableState sys pol) (g : LEDState M N → ℝ) :
    Integrable (fun z' : ReachableState sys pol ↦ g z'.1) (((restrictedKernel sys pol) ^ t) z) ↔
      Integrable g (((ledKernel sys pol) ^ t) z.1) :=
  map_rk_pow sys pol t z ▸ (integrable_map_measure dASM dAM).symm
private lemma integral_rk_pow {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (t : ℕ) (z : ReachableState sys pol) (g : LEDState M N → ℝ) :
    (∫ z' : ReachableState sys pol, g z'.1 ∂(((restrictedKernel sys pol) ^ t) z)) =
      ∫ w, g w ∂(((ledKernel sys pol) ^ t) z.1) :=
  map_rk_pow sys pol t z ▸ (integral_map dAM dASM).symm
private lemma sum_tsum_eq {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (μ : Measure S) {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hV : Integrable V μ) :
    Summable (fun y ↦ μ.real {y} * V y) ∧ (∑' y, μ.real {y} * V y) = ∫ y, V y ∂μ := by
  have hμ : μ = Measure.sum fun y : S ↦ μ {y} • Measure.dirac y := by
    ext s hs; rw [Measure.sum_apply _ hs, ← Measure.tsum_indicator_apply_singleton μ s hs]
    exact tsum_congr fun y ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]; by_cases hy : y ∈ s <;> simp [hy]
  exact ⟨((hμ ▸ hV).summable_of_dirac).congr fun y ↦ by
    rw [Measure.real_def, Real.norm_of_nonneg (hV0 y)], by rw [integral_countable hV]; rfl⟩
private lemma sum_queue_beta_cap {M N : ℕ} {μ : Fin N → ℝ} (hμ : ∀ j, 0 < μ j)
    (hμ_sum : ∑ j : Fin N, μ j ≠ 0) {d : DispatchStrategy M N} {m : Fin M}
    (htilt : d.IsTiltedAt μ m) (z : LEDState M N) {B : ℝ} (hB : 0 ≤ B) :
    (∑ n : Fin N, (z.1 n : ℝ) * dispatchBeta μ d m (z.2 m) n) ≤
      (∑ n : Fin N, min (estError z m n) B) + (N : ℝ) * max (queueL1 z.1 - B) 0 := by
  obtain ⟨σ, hσ, k, -, hpos, hneg⟩ := (DispatchStrategy.isTiltedAt_iff.mp htilt) (z.2 m)
  let P : Fin N → ℝ := fun n ↦ min (z.2 m n : ℝ) B
  have hPn : (∑ n, P n * dispatchBeta μ d m (z.2 m) n) ≤ 0 := by
    rw [← Equiv.sum_comp σ (fun n ↦ P n * dispatchBeta μ d m (z.2 m) n)]
    simp_rw [← dispatchPref_def]
    rw [show (∑ n, P (σ n) * dispatchPref μ d m (z.2 m) σ n) =
        ∑ n, (P (σ n) - P (σ k)) * dispatchPref μ d m (z.2 m) σ n by
      simp_rw [sub_mul]; rw [sum_sub_distrib, ← mul_sum, sum_dispatchPref hμ_sum d m (z.2 m) σ,
        mul_zero, sub_zero]]
    exact sum_nonpos fun n _ ↦ if hnk : n < k then mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (min_le_min_right B (Nat.cast_le.mpr ((isEstSortingPerm_iff.mp hσ) hnk.le)))) (hpos n hnk)
    else mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (min_le_min_right B
      (Nat.cast_le.mpr ((isEstSortingPerm_iff.mp hσ) (not_lt.mp hnk))))) (hneg n (not_lt.mp hnk))
  have hdec : (∑ n, (z.1 n : ℝ) * dispatchBeta μ d m (z.2 m) n) = (∑ n, ((z.1 n : ℝ) - P n) *
      dispatchBeta μ d m (z.2 m) n) + ∑ n, P n * dispatchBeta μ d m (z.2 m) n := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun n _ ↦ by ring
  have hbd : (∑ n, ((z.1 n : ℝ) - P n) * dispatchBeta μ d m (z.2 m) n) ≤
      ∑ n, (min (estError z m n) B + max (queueL1 z.1 - B) 0) := sum_le_sum fun n _ ↦ by
    have hqQ : (z.1 n : ℝ) ≤ queueL1 z.1 :=
      queueL1_def _ ▸ single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ n)
    have hq0 : (0 : ℝ) ≤ z.1 n := Nat.cast_nonneg _
    have hmx := le_max_right (queueL1 z.1 - B) 0; have hmL := le_max_left (queueL1 z.1 - B) 0
    refine ((le_abs_self _).trans_eq (abs_mul _ _)).trans <| (mul_le_mul_of_nonneg_left
      (abs_dispatchBeta_le_one hμ d m (z.2 m) n) (abs_nonneg _)).trans ?_
    rw [mul_one, estError_def]; dsimp only [P]
    rcases le_total (z.2 m n : ℝ) B with h | h
    · rw [min_eq_left h]; rcases le_total |(z.1 n : ℝ) - z.2 m n| B with h1 | h1
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h1, abs_le]; constructor <;> linarith
    · rw [min_eq_right h, abs_le]; constructor
      · have h3 : (z.2 m n : ℝ) - z.1 n ≤ |(z.1 n : ℝ) - z.2 m n| := by
          rw [← neg_sub]; exact neg_le_abs _
        linarith [le_min ((by linarith : B - z.1 n ≤ z.2 m n - z.1 n).trans h3)
          (by linarith : B - z.1 n ≤ B)]
      · linarith [le_min (abs_nonneg ((z.1 n : ℝ) - z.2 m n)) hB]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hbd; linarith
private lemma sum_arrMean_le {M N : ℕ} (sys : LoadBalancingSystem M N) (f : Fin M → ℝ)
    (hf : ∀ m, 0 ≤ f m) :
    (∑ m : Fin M, sys.arrivalMean m * f m) ≤ sys.totalArrivalMean * ∑ m : Fin M, f m := by
  rw [mul_sum]; exact sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (sys.totalArrivalMean_eq_sum ▸
    single_le_sum (fun m' _ ↦ sys.arrivalMean_nonneg m') (mem_univ m)) (hf m)
private lemma int_q2_split_le {M N : ℕ} [NeZero N] {sys : LoadBalancingSystem M N}
    (pol : LEDPolicy M N) (hsl : 0 ≤ sys.slack) (z : LEDState M N) :
    Integrable (fun z' ↦ ‖queueVec z'.1‖ ^ 2 - ‖queueVec z.1‖ ^ 2) (ledKernel sys pol z) ∧
      (∫ z', (‖queueVec z'.1‖ ^ 2 - ‖queueVec z.1‖ ^ 2) ∂(ledKernel sys pol z)) ≤
        -2 * (sys.slack * sys.minServiceMean / sys.totalServiceMean) * queueL1 z.1 +
          2 * (∑ m : Fin M, sys.arrivalMean m * ∑ n : Fin N, (z.1 n : ℝ) *
            dispatchBeta sys.serviceMean pol.dispatch m (z.2 m) n) +
          slotSecondMomentBound N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  let μ := slotM sys pol z; have ha := fun n ↦ integral_routedArrivals_slotSample sys pol z n
  have hs := fun n ↦ integral_serv_slotSample sys pol z n
  let d : SlotSample M N → Fin N → ℝ := fun ω n ↦ (routedArrivals ω.1 ω.2.1 n : ℝ) - ω.2.2.1 n
  let u : SlotSample M N → ℝ := fun ω ↦ 2 * ∑ n : Fin N, (z.1 n : ℝ) * d ω n +
    ‖queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1‖ ^ 2
  have hil (n : Fin N) : Integrable (fun ω : SlotSample M N ↦ (z.1 n : ℝ) * d ω n) μ :=
    ((ha n).1.sub (hs n).1).const_mul _
  have hiu : Integrable u μ := ((integrable_finsetSum _ fun n _ ↦ hil n).const_mul 2).add
    (integral_norm_arr_sub_serv_sq_le sys pol z).1
  have hub (ω : SlotSample M N) :
      ‖queueVec (slotNextState z ω).1‖ ^ 2 - ‖queueVec z.1‖ ^ 2 ≤ u ω := by
    have hin : inner ℝ (queueVec z.1) (queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1) =
        ∑ n : Fin N, (z.1 n : ℝ) * d ω n := by
      rw [inner_eq_sum]; simp_rw [PiLp.sub_apply, queueVec_apply, d]
    simpa only [u, slotNextState_def, hin] using
      norm_queueVec_nextQueue_sq_sub_le z.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1
  have hilhs : Integrable (fun ω ↦ ‖queueVec (slotNextState z ω).1‖ ^ 2 - ‖queueVec z.1‖ ^ 2) μ :=
    (int_nn (hiu.add (integrable_const (‖queueVec z.1‖ ^ 2))) (fun _ ↦ sq_nonneg _)
      fun ω ↦ by dsimp only [Pi.add_apply]; linarith [hub ω]).sub (integrable_const _)
  refine ⟨led_int sys pol z hilhs, ?_⟩; rw [led_eq_slot]; have hm := integral_mono hilhs hiu hub
  have hbeta (n : Fin N) : (∑ m, pol.dispatch.routeProb m (z.2 m) n * sys.arrivalMean m) -
      sys.serviceMean n = (∑ m, dispatchBeta sys.serviceMean pol.dispatch m (z.2 m) n *
        sys.arrivalMean m) - sys.slack * sys.serviceMean n / sys.totalServiceMean := by
    simp_rw [dispatchBeta_def, sub_mul, sum_sub_distrib, ← mul_sum, ← sys.totalArrivalMean_eq_sum,
      ← sys.totalServiceMean_def, sys.slack_def]
    have := sys.totalServiceMean_pos.ne'; field_simp; ring
  have hue : ∫ ω, u ω ∂μ = 2 * ((∑ m, sys.arrivalMean m * ∑ n, (z.1 n : ℝ) * dispatchBeta
        sys.serviceMean pol.dispatch m (z.2 m) n) - ∑ n, (z.1 n : ℝ) * (sys.slack *
        sys.serviceMean n / sys.totalServiceMean)) +
      ∫ ω, ‖queueVec (routedArrivals ω.1 ω.2.1) - queueVec ω.2.2.1‖ ^ 2 ∂μ := by
    dsimp only [u]; rw [integral_add ((integrable_finsetSum _ fun n _ ↦ hil n).const_mul 2)
      (integral_norm_arr_sub_serv_sq_le sys pol z).1, integral_const_mul,
      integral_finsetSum _ fun n _ ↦ hil n]
    congr 2; rw [show (∑ n : Fin N, ∫ ω, (z.1 n : ℝ) * d ω n ∂μ) = ∑ n : Fin N, (z.1 n : ℝ) *
        ((∑ m, dispatchBeta sys.serviceMean pol.dispatch m (z.2 m) n * sys.arrivalMean m) -
          sys.slack * sys.serviceMean n / sys.totalServiceMean) from sum_congr rfl fun n _ ↦ by
        rw [integral_const_mul]; dsimp only [d]
        rw [integral_sub (ha n).1 (hs n).1, (ha n).2, (hs n).2, hbeta]]
    simp_rw [mul_sub, sum_sub_distrib, mul_sum]; congr 1; rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hT3 : (sys.slack * sys.minServiceMean / sys.totalServiceMean) * queueL1 z.1 ≤
      ∑ n, (z.1 n : ℝ) * (sys.slack * sys.serviceMean n / sys.totalServiceMean) := by
    rw [queueL1_def, mul_sum]; exact sum_le_sum fun n _ ↦ by
      rw [mul_comm (z.1 n : ℝ)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sys.minServiceMean_le n) hsl) sys.totalServiceMean_pos.le)
        (Nat.cast_nonneg _)
  linarith [(integral_norm_arr_sub_serv_sq_le sys pol z).2]

/-- One-step `ℓ²` queue drift under a tilted dispatching strategy (`proof.tex:60-148`). -/
theorem integral_norm_queueVec_sq_sub_le {M N : ℕ} [NeZero N] {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} (hsl : 0 ≤ sys.slack)
    (htilt : pol.dispatch.IsTilted sys.serviceMean) (z : LEDState M N) :
    Integrable (fun z' ↦ ‖queueVec z'.1‖ ^ 2 - ‖queueVec z.1‖ ^ 2) (ledKernel sys pol z) ∧
      (∫ z', (‖queueVec z'.1‖ ^ 2 - ‖queueVec z.1‖ ^ 2) ∂(ledKernel sys pol z)) ≤
        -2 * (sys.slack * sys.minServiceMean / sys.totalServiceMean) * queueL1 z.1 +
          2 * sys.totalArrivalMean * (∑ m : Fin M, ∑ n : Fin N, estError z m n) +
          slotSecondMomentBound N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  obtain ⟨hint, hsplit⟩ := int_q2_split_le pol hsl z; refine ⟨hint, ?_⟩
  have hmu : ∑ j : Fin N, sys.serviceMean j ≠ 0 :=
    sys.totalServiceMean_def.symm ▸ sys.totalServiceMean_pos.ne'
  have hT12 (m : Fin M) : (∑ n, (z.1 n : ℝ) * dispatchBeta sys.serviceMean pol.dispatch m (z.2 m)
      n) ≤ ∑ n, estError z m n := (sum_queue_beta_cap sys.serviceMean_pos hmu
    (DispatchStrategy.isTilted_iff.mp htilt m) z (queueL1_nonneg z.1)).trans
      (by simpa [sub_self] using sum_le_sum fun n _ ↦ min_le_left (estError z m n) (queueL1 z.1))
  have hsum := (sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hT12 m)
    (sys.arrivalMean_nonneg m)).trans (sum_arrMean_le sys (fun m ↦ ∑ n : Fin N, estError z m n)
      fun m ↦ sum_nonneg fun _ _ ↦ estError_nonneg _ _ _)
  linarith

/-- **Foster–Lyapunov positive recurrence and unique invariant law (`proof.tex:150-160`).** -/
theorem positiveRecurrent_of_tilted {M N : ℕ} [NeZero N] {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} (hsl : 0 < sys.slack) (htilt : pol.dispatch.IsTilted sys.serviceMean)
    {p : ℝ} (hp : HasUniformUpdateProb sys pol p) (hzero : HasZeroQueueUpdateStep sys pol) :
    (∀ z : ReachableState sys pol, (restrictedKernel sys pol).IsPositiveRecurrent z) ∧
      ∃! π : Measure (ReachableState sys pol),
        IsProbabilityMeasure π ∧ (restrictedKernel sys pol).Invariant π := by
  have := isIrreducible_restrictedKernel sys pol hzero
  have hp0 : 0 < p := (hasUniformUpdateProb_iff.mp hp).1
  let γ := (2 * sys.totalArrivalMean + 1) / p
  have hγ : 0 < γ := div_pos (by linarith [sys.totalArrivalMean_nonneg]) hp0
  let es : LEDState M N → ℝ := fun z ↦ ∑ m, ∑ n, estError z m n
  let W_led : LEDState M N → ℝ := fun z ↦ ‖queueVec z.1‖ ^ 2 + γ * es z
  let W : ReachableState sys pol → ℝ := fun z ↦ W_led z.1
  have hW_nn (z : ReachableState sys pol) : 0 ≤ W z :=
    add_nonneg (sq_nonneg _) (mul_nonneg hγ.le (sum_estError_nn z.1))
  have hq2 (z : LEDState M N) : Integrable (fun z' ↦ ‖queueVec z'.1‖ ^ 2) (ledKernel sys pol z) :=
    ((integral_norm_queueVec_sq_sub_le hsl.le htilt z).1.add
      (integrable_const (‖queueVec z.1‖ ^ 2))).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
  have he (z : LEDState M N) : Integrable (fun z' ↦ γ * es z') (ledKernel sys pol z) :=
    (integrable_sum2 fun m n ↦ integrable_estError_ledKernel sys pol z m n).const_mul γ
  have hW_int (z : ReachableState sys pol) : Integrable W (restrictedKernel sys pol z) :=
    (pow_one (restrictedKernel sys pol) ▸ (int_rk_pow_iff sys pol 1 z W_led)).mpr
      (by rw [pow_one]; exact (hq2 z.1).add (he z.1))
  let c₁ := 2 * (sys.slack * sys.minServiceMean / sys.totalServiceMean)
  have hc₁ : 0 < c₁ := by
    have := sys.minServiceMean_pos; have := sys.totalServiceMean_pos; positivity
  let C₀ := slotSecondMomentBound N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ +
    γ * ((M : ℝ) * (N : ℝ) * sys.totalArrivalMean + (M : ℝ) * sys.totalServiceMean)
  have hdrift_all (z : ReachableState sys pol) : (∫ z', W z' ∂(restrictedKernel sys pol z)) - W z ≤
      -(c₁ * queueL1 z.1.1 + es z.1) + C₀ := by
    have hi_e := fun m n ↦ integrable_estError_ledKernel sys pol z.1 m n
    rw [show (∫ z', W z' ∂(restrictedKernel sys pol z)) - W z = (∫ z', W_led z'.1
        ∂(((restrictedKernel sys pol) ^ 1) z)) - W_led z.1 by simp [W, pow_one],
      integral_rk_pow, pow_one]
    have hsplit : (∫ z', W_led z' ∂(ledKernel sys pol z.1)) - W_led z.1 =
        (∫ z', (‖queueVec z'.1‖ ^ 2 - ‖queueVec z.1.1‖ ^ 2) ∂(ledKernel sys pol z.1)) + γ * ∑ m,
          ∑ n, ((∫ z', estError z' m n ∂(ledKernel sys pol z.1)) - estError z.1 m n) := by
      dsimp only [W_led, es]; rw [integral_add (hq2 z.1) (he z.1), integral_const_mul,
        integral_sum2 hi_e, int_sub_c (hq2 z.1)]; simp_rw [sum_sub_distrib]; ring
    have hterm (m : Fin M) (n : Fin N) :
        (∫ z', estError z' m n ∂(ledKernel sys pol z.1)) - estError z.1 m n ≤
          -p * estError z.1 m n + (sys.totalArrivalMean + sys.serviceMean n) := by
      linarith [(integral_estError_ledKernel_le hp z.1 m n).2]
    have he_bd : (∑ m, ∑ n, ((∫ z', estError z' m n ∂(ledKernel sys pol z.1)) - estError z.1 m n)) ≤
        -p * es z.1 + ((M : ℝ) * (N : ℝ) * sys.totalArrivalMean + (M : ℝ) * sys.totalServiceMean) :=
      (sum_le_sum fun m _ ↦ sum_le_sum fun n _ ↦ hterm m n).trans_eq (by
        simp_rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← sys.totalServiceMean_def]; dsimp only [es]; ring)
    have hγp : γ * p = 2 * sys.totalArrivalMean + 1 := by dsimp only [γ]; field_simp [hp0.ne']
    rw [hsplit]; refine (add_le_add (integral_norm_queueVec_sq_sub_le hsl.le htilt z.1).2
      (mul_le_mul_of_nonneg_left he_bd hγ.le)).trans_eq ?_
    dsimp only [C₀, c₁, es]; linear_combination -es z.1 * hγp
  let A : Set (ReachableState sys pol) := {z | c₁ * queueL1 z.1.1 + es z.1 ≤ C₀ + 1}
  have hAne : A.Nonempty := ⟨initReachableState sys pol, by
    have := (integral_nonneg fun _ ↦ sq_nonneg _).trans
      (integral_norm_arr_sub_serv_sq_le sys pol (initLEDState M N)).2
    have := sys.totalArrivalMean_nonneg; have := sys.totalServiceMean_pos
    have hC₀ : 0 ≤ C₀ := by positivity
    simp only [A, es, Set.mem_ofPred_eq, coe_initReachableState, estError_initLEDState,
      sum_const_zero, add_zero]; rw [initLEDState_def, queueL1_zero, mul_zero]; linarith⟩
  have hAfin : A.Finite := by
    let Qm := ⌈(C₀ + 1) / c₁⌉₊; let Em := ⌈(C₀ + 1) / c₁ + (C₀ + 1)⌉₊
    have hzA (z : ↥A) : c₁ * queueL1 z.1.1.1 + es z.1.1 ≤ C₀ + 1 := z.2
    have hq' (z : ↥A) (n : Fin N) : (z.1.1.1 n : ℝ) ≤ (C₀ + 1) / c₁ :=
      ((single_le_sum (fun j _ ↦ Nat.cast_nonneg _) (mem_univ n)).trans_eq
        (queueL1_def _).symm).trans
          ((le_div_iff₀' hc₁).mpr (by linarith [hzA z, sum_estError_nn z.1.1]))
    have hqn (z : ↥A) (n : Fin N) : z.1.1.1 n ≤ Qm := by
      exact_mod_cast (hq' z n).trans (Nat.le_ceil _)
    have hem (z : ↥A) (m : Fin M) (n : Fin N) : z.1.1.2 m n ≤ Em := by
      have h1 : estError z.1.1 m n ≤ C₀ + 1 := (estError_le_sum z.1.1 m n).trans
        (by linarith [hzA z, mul_nonneg hc₁.le (queueL1_nonneg z.1.1.1)])
      rw [estError_def, abs_le] at h1
      exact_mod_cast (by linarith [hq' z n] : (z.1.1.2 m n : ℝ) ≤ (C₀ + 1) / c₁ + (C₀ + 1)).trans
        (Nat.le_ceil _)
    have : Finite ↥A := Finite.of_injective (fun z : ↥A ↦
        (fun n ↦ (⟨z.1.1.1 n, Nat.lt_succ_of_le (hqn z n)⟩ : Fin (Qm + 1)),
         fun m n ↦ (⟨z.1.1.2 m n, Nat.lt_succ_of_le (hem z m n)⟩ : Fin (Em + 1))))
      fun _ _ h ↦ Subtype.ext <| Subtype.ext <| Prod.ext
        (funext fun n ↦ congrArg Fin.val (congrFun (congrArg Prod.fst h) n))
        (funext fun m ↦ funext fun n ↦ congrArg Fin.val
          (congrFun (congrFun (congrArg Prod.snd h) m) n))
    exact Set.toFinite A
  have hs_all (z : ReachableState sys pol) :=
    sum_tsum_eq (restrictedKernel sys pol z) hW_nn (hW_int z)
  have hdrift (z : ReachableState sys pol) (hz : z ∉ A) :
      Summable (fun y ↦ (restrictedKernel sys pol z).real {y} * W y) ∧
        1 + ∑' y, (restrictedKernel sys pol z).real {y} * W y ≤ W z := by
    have hz_gt : C₀ + 1 < c₁ * queueL1 z.1.1 + es z.1 := by
      simpa only [A, Set.mem_ofPred_eq, not_le] using hz
    exact ⟨(hs_all z).1, by linarith [(hs_all z).2, hdrift_all z]⟩
  exact ⟨Kernel.isPositiveRecurrent_of_foster_real _ A hAfin hAne 1 one_pos W hW_nn hdrift
      fun a _ ↦ (hs_all a).1, Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real
      _ A hAfin hAne 1 one_pos W hW_nn hdrift fun a _ ↦ (hs_all a).1⟩
end FosterLyapunov

/-! ### 3. Multi-step Hajek drift and Theorem 1 (`thm_throughput`) -/
section HajekThroughput
private lemma int_exp_led_pow_le {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (V : LEDState M N → ℝ) {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hθ₁ : c * θ ≤ sys.θ₁)
    (hθ₂ : 2 * c * θ ≤ sys.θ₂) (hstep : ∀ z ω, |V (slotNextState z ω) - V z| ≤
      c * (‖queueVec (routedArrivals ω.1 ω.2.1)‖ + 2 * ‖queueVec ω.2.2.1‖)) :
    ∀ (T : ℕ) (z : LEDState M N),
      Integrable (fun z' ↦ Real.exp (θ * |V z' - V z|)) (((ledKernel sys pol) ^ T) z) ∧
      (∫ z', Real.exp (θ * |V z' - V z|) ∂(((ledKernel sys pol) ^ T) z)) ≤
        (sys.D₁ * sys.D₂ ^ N) ^ T := by
  let κ := ledKernel sys pol; let D := sys.D₁ * sys.D₂ ^ N
  have hD : 0 ≤ D := (integral_nonneg fun _ ↦ (Real.exp_pos _).le).trans
    (integral_exp_step_norm_le sys pol (initLEDState M N) hc hθ hθ₁ hθ₂).2
  intro T; induction T with
  | zero => intro z; exact ⟨integrable_dirac' Measurable.of_discrete.stronglyMeasurable (by simp),
      by rw [int_pow0]; simp⟩
  | succ T ih =>
    intro z; let f : LEDState M N → ℝ := fun z' ↦ Real.exp (θ * |V z' - V z|)
    have htri (w z' : LEDState M N) :
        f z' ≤ Real.exp (θ * |V w - V z|) * Real.exp (θ * |V z' - V w|) := by
      dsimp only [f]; rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((by ring_nf : |V z' - V z| =
        |(V z' - V w) + (V w - V z)|) ▸ (abs_add_le _ _).trans_eq (add_comm _ _)) hθ.le
    have hti (w : LEDState M N) : Integrable f ((κ ^ T) w) :=
      int_nn ((ih w).1.const_mul _) (fun _ ↦ (Real.exp_pos _).le) (htri w)
    have hdom := integral_exp_step_norm_le sys pol z hc hθ hθ₁ hθ₂
    have h1 := led_le_slot sys pol z (f := f) (fun _ ↦ (Real.exp_pos _).le) hdom.1
      fun ω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hstep z ω) hθ.le)
    obtain ⟨hint, hle⟩ := int_pow_succ_nn κ z T (fun _ ↦ (Real.exp_pos _).le) hti
      (h1.1.mul_const (D ^ T)) fun w ↦ by
        have hm := integral_mono (hti w) ((ih w).1.const_mul _) (htri w)
        rw [integral_const_mul] at hm
        exact hm.trans (mul_le_mul_of_nonneg_left (ih w).2 (Real.exp_pos _).le)
    rw [integral_mul_const] at hle
    exact ⟨hint, hle.trans ((mul_le_mul_of_nonneg_right (h1.2.trans hdom.2)
      (pow_nonneg hD T)).trans_eq (pow_succ' D T).symm)⟩

/-- Multi-step exponential increment MGF bound for any observable `V : LEDState M N → ℝ` with
one-step increment bounded by `c * (‖A(t)‖ + 2 ‖S(t)‖)` (`proof.tex:163-171`). -/
theorem integral_exp_abs_sub_pow_le {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (V : LEDState M N → ℝ) {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (hθ₁ : c * θ ≤ sys.θ₁) (hθ₂ : 2 * c * θ ≤ sys.θ₂)
    (hstep : ∀ z ω, |V (slotNextState z ω) - V z| ≤
      c * (‖queueVec (routedArrivals ω.1 ω.2.1)‖ + 2 * ‖queueVec ω.2.2.1‖)) :
    ∀ (T : ℕ) (z : ReachableState sys pol),
      Integrable (fun z' : ReachableState sys pol ↦ Real.exp (θ * |V z'.1 - V z.1|))
        (((restrictedKernel sys pol) ^ T) z) ∧
      (∫ z' : ReachableState sys pol, Real.exp (θ * |V z'.1 - V z.1|)
        ∂(((restrictedKernel sys pol) ^ T) z)) ≤ (sys.D₁ * sys.D₂ ^ N) ^ T := by
  intro T z; have h := int_exp_led_pow_le sys pol V hc hθ hθ₁ hθ₂ hstep T z.1
  rwa [← int_rk_pow_iff sys pol T z (fun w ↦ Real.exp (θ * |V w - V z.1|)),
    ← integral_rk_pow sys pol T z (fun w ↦ Real.exp (θ * |V w - V z.1|))] at h

private lemma abs_norm_q_step_le {M N : ℕ} (z : LEDState M N) (ω : SlotSample M N) :
    |‖queueVec (slotNextState z ω).1‖ - ‖queueVec z.1‖| ≤
      1 * (‖queueVec (routedArrivals ω.1 ω.2.1)‖ + 2 * ‖queueVec ω.2.2.1‖) := by
  simpa only [one_mul, slotNextState_def] using (abs_norm_sub_norm_le
    (queueVec (nextQueue z.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1)) (queueVec z.1)).trans
    (norm_queueVec_nextQueue_sub_le _ _ _)
private lemma int_pow_norm_bound {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z₀ : LEDState M N) (t : ℕ) :
    Integrable (fun z' ↦ ‖queueVec z'.1‖ ^ 2) (((ledKernel sys pol) ^ t) z₀) ∧
      Integrable (fun z' ↦ queueL1 z'.1) (((ledKernel sys pol) ^ t) z₀) := by
  let θ₀ := min sys.θ₁ (sys.θ₂ / 2); have hθ₀ : 0 < θ₀ := lt_min sys.hθ₁ (half_pos sys.hθ₂)
  let d : LEDState M N → ℝ := fun z' ↦ |‖queueVec z'.1‖ - ‖queueVec z₀.1‖|
  have hexp := (int_exp_led_pow_le sys pol (fun z ↦ ‖queueVec z.1‖) one_pos hθ₀
    ((one_mul θ₀).symm ▸ min_le_left sys.θ₁ (sys.θ₂ / 2))
    (by linarith [min_le_right sys.θ₁ (sys.θ₂ / 2)]) abs_norm_q_step_le t z₀).1
  have hq1 (z' : LEDState M N) : ‖queueVec z'.1‖ ≤ d z' + ‖queueVec z₀.1‖ := by
    linarith [le_abs_self (‖queueVec z'.1‖ - ‖queueVec z₀.1‖)]
  refine ⟨int_nn ((hexp.const_mul (4 / θ₀ ^ 2)).add (integrable_const (2 * ‖queueVec z₀.1‖ ^ 2)))
    (fun _ ↦ sq_nonneg _) fun z' ↦ ?_, int_nn ((hexp.const_mul (Real.sqrt (N : ℝ) / θ₀)).add
      (integrable_const (Real.sqrt (N : ℝ) * ‖queueVec z₀.1‖))) (fun _ ↦ queueL1_nonneg _)
    fun z' ↦ ?_⟩
  · have h0 : 0 ≤ θ₀ * d z' := mul_nonneg hθ₀.le (abs_nonneg _)
    have hq := Real.quadratic_le_exp_of_nonneg h0
    have hsq : d z' ^ 2 ≤ (2 / θ₀ ^ 2) * Real.exp (θ₀ * d z') :=
      (by field_simp [hθ₀.ne'] : d z' ^ 2 = (2 / θ₀ ^ 2) * ((θ₀ * d z') ^ 2 / 2)).trans_le
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h2 : ‖queueVec z'.1‖ ^ 2 ≤ 2 * d z' ^ 2 + 2 * ‖queueVec z₀.1‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hq1 z') 2
      nlinarith [sq_nonneg (d z' - ‖queueVec z₀.1‖)]
    have heq : 2 * ((2 / θ₀ ^ 2) * Real.exp (θ₀ * d z')) =
        4 / θ₀ ^ 2 * Real.exp (θ₀ * d z') := by ring
    dsimp only [Pi.add_apply, d] at *; linarith
  · have hcs : queueL1 z'.1 ≤ Real.sqrt (N : ℝ) * ‖queueVec z'.1‖ := by
      simpa only [queueVec_apply, Nat.abs_cast, ← queueL1_def] using
        sum_abs_le_sqrt_mul_norm (queueVec z'.1)
    have hlin : d z' ≤ (1 / θ₀) * Real.exp (θ₀ * d z') := by
      have := Real.add_one_le_exp (θ₀ * d z'); rw [one_div_mul_eq_div, le_div_iff₀ hθ₀]; linarith
    have hmul := mul_le_mul_of_nonneg_left ((hq1 z').trans (add_le_add hlin le_rfl))
      (Real.sqrt_nonneg N)
    have heq : Real.sqrt (N : ℝ) * (1 / θ₀ * Real.exp (θ₀ * d z') + ‖queueVec z₀.1‖) =
        Real.sqrt (N : ℝ) / θ₀ * Real.exp (θ₀ * d z') + Real.sqrt (N : ℝ) * ‖queueVec z₀.1‖ := by
      ring
    dsimp only [Pi.add_apply, d] at *; linarith
private lemma int_pow_const_le {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (g : LEDState M N → ℝ) (z₀ : LEDState M N) (c : ℝ)
    (hint : ∀ t : ℕ, Integrable g (((ledKernel sys pol) ^ t) z₀))
    (h1 : ∀ w : LEDState M N, (∫ z', g z' ∂(ledKernel sys pol w)) ≤ g w + c) :
    ∀ t : ℕ, (∫ z', g z' ∂(((ledKernel sys pol) ^ t) z₀)) ≤ g z₀ + (t : ℝ) * c := by
  intro t; induction t with
  | zero => rw [int_pow0]; simp
  | succ t ih =>
    have hs := int_pow_aff_le (ledKernel sys pol) g 1 c z₀ t (hint t) (hint (t + 1))
      fun w ↦ by simpa only [one_mul] using h1 w
    rw [one_mul] at hs; push_cast; linarith
private lemma int_qL1_pow_bds {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z₀ : LEDState M N) : ∀ t : ℕ, queueL1 z₀.1 - (t : ℝ) * sys.totalServiceMean ≤
      (∫ z', queueL1 z'.1 ∂(((ledKernel sys pol) ^ t) z₀)) ∧
      (∫ z', max (queueL1 z'.1 - queueL1 z₀.1) 0 ∂(((ledKernel sys pol) ^ t) z₀)) ≤
        (t : ℝ) * sys.totalArrivalMean := by
  let B := queueL1 z₀.1
  have hlow (w : LEDState M N) :
      (∫ z', -queueL1 z'.1 ∂(ledKernel sys pol w)) ≤ -queueL1 w.1 + sys.totalServiceMean := by
    let μ := slotM sys pol w; have hs := fun n ↦ integral_serv_slotSample sys pol w n
    have hi : Integrable (fun z' ↦ -queueL1 z'.1) (ledKernel sys pol w) :=
      pow_one (ledKernel sys pol) ▸ (int_pow_norm_bound sys pol w 1).2.neg
    have hw1 : Integrable (fun ω ↦ -queueL1 (slotNextState w ω).1) μ :=
      (integrable_map_measure (g := fun z' : LEDState M N ↦ -queueL1 z'.1) dASM dAM).mp
        (ledKernel_apply sys pol w ▸ hi)
    have hss : (∫ ω, ∑ n : Fin N, (ω.2.2.1 n : ℝ) ∂μ) = sys.totalServiceMean := by
      rw [integral_finsetSum _ fun n _ ↦ (hs n).1, sys.totalServiceMean_def]
      exact sum_congr rfl fun n _ ↦ (hs n).2
    have hsum : Integrable (fun ω ↦ ∑ n : Fin N, (ω.2.2.1 n : ℝ)) μ :=
      integrable_finsetSum (univ : Finset (Fin N)) fun n _ ↦ (hs n).1
    have hsum_c : Integrable (fun ω ↦ (∑ n : Fin N, (ω.2.2.1 n : ℝ)) + -queueL1 w.1) μ :=
      hsum.add (integrable_const (-queueL1 w.1))
    have hle := (integral_mono hw1 hsum_c fun ω ↦ by
        rw [slotNextState_def, queueL1_nextQueue_eq, queueL1_def (ω.2.2.1)]
        have := queueL1_nonneg (routedArrivals ω.1 ω.2.1)
        have := queueL1_nonneg (unusedService w.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1); linarith
      ).trans_eq (int_add_c hsum (-queueL1 w.1))
    rw [hss, add_comm] at hle
    exact (led_eq_slot sys pol w _).trans_le hle
  have hhi (w : LEDState M N) : (∫ z', max (queueL1 z'.1 - B) 0 ∂(ledKernel sys pol w)) ≤
      max (queueL1 w.1 - B) 0 + sys.totalArrivalMean := by
    have ha := int_arr_slot sys pol w
    have h2 := (led_le_slot sys pol w (f := fun z' ↦ max (queueL1 z'.1 - B) 0)
      (fun _ ↦ le_max_right _ _) (ha.1.add (integrable_const (max (queueL1 w.1 - B) 0)))
      fun ω ↦ by
        have hq : queueL1 (slotNextState w ω).1 ≤ queueL1 w.1 + (totalArrival ω.1 : ℝ) := by
          rw [queueL1_def, queueL1_def, ← queueL1_routedArrivals ω.1 ω.2.1, queueL1_def,
            ← sum_add_distrib]
          exact sum_le_sum fun n _ ↦ by
            simp only [slotNextState_def, nextQueue_apply]
            exact_mod_cast Nat.sub_le (w.1 n + routedArrivals ω.1 ω.2.1 n) (ω.2.2.1 n)
        dsimp only [Pi.add_apply]; have := le_max_left (queueL1 w.1 - B) 0
        have := le_max_right (queueL1 w.1 - B) 0
        have : (0 : ℝ) ≤ totalArrival ω.1 := Nat.cast_nonneg _
        exact max_le (by linarith) (by linarith)).2
    dsimp only [Pi.add_apply] at h2; rwa [int_add_c ha.1 _, ha.2, add_comm] at h2
  intro t
  have hneg := int_pow_const_le sys pol (fun w ↦ -queueL1 w.1) z₀ sys.totalServiceMean
    (fun k ↦ (int_pow_norm_bound sys pol z₀ k).2.neg) hlow t
  rw [integral_neg] at hneg
  have hpos := int_pow_const_le sys pol (fun w ↦ max (queueL1 w.1 - B) 0) z₀ sys.totalArrivalMean
    (fun k ↦ int_nn (int_pow_norm_bound sys pol z₀ k).2 (fun _ ↦ le_max_right _ _)
      (fun w ↦ max_le (sub_le_self _ (queueL1_nonneg z₀.1)) (queueL1_nonneg _))) hhi t
  simp only [B, sub_self, max_self, zero_add] at hpos; exact ⟨by linarith, hpos⟩
private lemma int_le_lin4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g₁ g₂ g₃ : Ω → ℝ} (c₁ c₂ c₃ K : ℝ) (hf : Integrable f μ) (h1 : Integrable g₁ μ)
    (h2 : Integrable g₂ μ) (h3 : Integrable g₃ μ)
    (hle : ∀ ω, f ω ≤ c₁ * g₁ ω + c₂ * g₂ ω + c₃ * g₃ ω + K) :
    (∫ ω, f ω ∂μ) ≤ c₁ * (∫ ω, g₁ ω ∂μ) + c₂ * (∫ ω, g₂ ω ∂μ) + c₃ * (∫ ω, g₃ ω ∂μ) + K := by
  have hm := (integral_mono hf ((((h1.const_mul c₁).add (h2.const_mul c₂)).add
    (h3.const_mul c₃)).add (integrable_const K)) hle).trans_eq
    (int_add_c (((h1.const_mul c₁).add (h2.const_mul c₂)).add (h3.const_mul c₃)) K)
  dsimp only [Pi.add_apply] at hm
  rwa [integral_add (f := fun ω ↦ c₁ * g₁ ω + c₂ * g₂ ω) ((h1.const_mul c₁).add (h2.const_mul c₂))
    (h3.const_mul c₃), integral_add (h1.const_mul c₁) (h2.const_mul c₂), integral_const_mul,
    integral_const_mul, integral_const_mul] at hm
private lemma thm_throughput_quad_drift {M N : ℕ} [NeZero N] {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} (hsl : 0 < sys.slack) (htilt : pol.dispatch.IsTilted sys.serviceMean)
    {p : ℝ} (hp : HasUniformUpdateProb sys pol p) :
    let c₁ : ℝ := 2 * (sys.slack * sys.minServiceMean / sys.totalServiceMean)
    ∃ T : ℕ, 1 ≤ T ∧ ∃ C_T : ℝ, ∀ z₀ : LEDState M N,
      (∫ z', (‖queueVec z'.1‖ ^ 2 - ‖queueVec z₀.1‖ ^ 2) ∂(((ledKernel sys pol) ^ T) z₀)) ≤
        -(c₁ / 2) * (T : ℝ) * queueL1 z₀.1 + C_T := by
  dsimp only; let κ := ledKernel sys pol; have hp0 : 0 < p := (hasUniformUpdateProb_iff.mp hp).1
  let arrM := sys.totalArrivalMean; let servM := sys.totalServiceMean
  let c₁ := 2 * (sys.slack * sys.minServiceMean / servM)
  have hc₁ : 0 < c₁ := by
    have := sys.minServiceMean_pos; have := sys.totalServiceMean_pos; positivity
  let T := ⌈4 * arrM * (M : ℝ) * (N : ℝ) / (p * c₁)⌉₊ + 1
  have hT_ge : 4 * arrM * (M : ℝ) * (N : ℝ) / (p * c₁) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let K := slotSecondMomentBound N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂
  let C_T := c₁ * ((T : ℝ) ^ 2 * servM) + (T : ℝ) * (2 * arrM * (M : ℝ) * (N : ℝ) *
    (2 * servM / p) + 2 * arrM * (N : ℝ) * ((T : ℝ) * arrM) + K)
  refine ⟨T, by omega, C_T, fun z₀ ↦ ?_⟩
  let q2 : LEDState M N → ℝ := fun z ↦ ‖queueVec z.1‖ ^ 2
  let B := queueL1 z₀.1; have hB : 0 ≤ B := queueL1_nonneg z₀.1
  have hn := fun t ↦ int_pow_norm_bound sys pol z₀ t
  have h1q (w : LEDState M N) : (∫ z', (q2 z' - q2 w) ∂(κ w)) = (∫ z', q2 z' ∂(κ w)) - q2 w :=
    int_sub_c (by simpa only [pow_one] using (int_pow_norm_bound sys pol w 1).1) _
  have hstep_eq (t : ℕ) : Integrable (fun w ↦ ∫ z', (q2 z' - q2 w) ∂(κ w)) ((κ ^ t) z₀) ∧
      (∫ w, (∫ z', (q2 z' - q2 w) ∂(κ w)) ∂((κ ^ t) z₀)) =
        (∫ z', q2 z' ∂((κ ^ (t + 1)) z₀)) - ∫ z', q2 z' ∂((κ ^ t) z₀) := by
    have hpow : κ ^ (t + 1) = κ ∘ₖ (κ ^ t) := by rw [pow_succ']; rfl
    have hc : Integrable q2 ((κ ∘ₖ (κ ^ t)) z₀) :=
      hpow ▸ (show Integrable q2 ((κ ^ (t + 1)) z₀) from (hn (t + 1)).1)
    refine ⟨(funext h1q) ▸ hc.integral_comp.sub (hn t).1, ?_⟩
    rw [hpow, Kernel.integral_comp hc, ← integral_sub hc.integral_comp (hn t).1]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [Pi.sub_apply]; exact h1q w)
  have htele : (∫ z', (q2 z' - q2 z₀) ∂((κ ^ T) z₀)) = ∑ t ∈ range T,
      ∫ w, (∫ z', (q2 z' - q2 w) ∂(κ w)) ∂((κ ^ t) z₀) := by
    rw [int_sub_c (hn T).1 _, ← int_pow0 κ q2 z₀,
      ← sum_range_sub (fun t ↦ ∫ z', q2 z' ∂((κ ^ t) z₀)) T]
    exact sum_congr rfl fun t _ ↦ (hstep_eq t).2.symm
  have hmu : ∑ j : Fin N, sys.serviceMean j ≠ 0 :=
    sys.totalServiceMean_def.symm ▸ sys.totalServiceMean_pos.ne'
  have hstep_cap (w : LEDState M N) : (∫ z', (q2 z' - q2 w) ∂(κ w)) ≤
      -c₁ * queueL1 w.1 + 2 * arrM * (∑ m, ∑ n, min (estError w m n) B) +
        2 * arrM * (N : ℝ) * max (queueL1 w.1 - B) 0 + K := by
    have hsp := (int_q2_split_le pol hsl.le w).2
    have h1 := sum_le_sum fun m (_ : m ∈ univ) ↦ mul_le_mul_of_nonneg_left
      (sum_queue_beta_cap sys.serviceMean_pos hmu (DispatchStrategy.isTilted_iff.mp htilt m) w hB)
      (sys.arrivalMean_nonneg m)
    simp_rw [mul_add, sum_add_distrib, ← mul_assoc _ (N : ℝ), ← sum_mul,
      ← sys.totalArrivalMean_eq_sum] at h1
    have h2 := sum_arrMean_le sys (fun m ↦ ∑ n : Fin N, min (estError w m n) B)
      fun m ↦ sum_nonneg fun _ _ ↦ le_min (estError_nonneg w m _) hB
    dsimp only [q2, c₁, arrM, servM, K] at *; linarith
  let A₀ := -c₁ * B + 2 * arrM * (M : ℝ) * (N : ℝ) * (2 * servM / p) + K
  let A₁ := c₁ * servM + 2 * arrM ^ 2 * (N : ℝ); let A₂ := 2 * arrM * (M : ℝ) * (N : ℝ) * B
  have hstep_int (t : ℕ) : (∫ w, (∫ z', (q2 z' - q2 w) ∂(κ w)) ∂((κ ^ t) z₀)) ≤
      A₀ + A₁ * (t : ℝ) + A₂ * (1 - p) ^ t := by
    have hmin (m : Fin M) (n : Fin N) : Integrable (fun w ↦ min (estError w m n) B) ((κ ^ t) z₀) :=
      Integrable.of_bound dASM B (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min (estError_nonneg _ _ _) hB)]; exact min_le_right _ _)
    have hm := int_le_lin4 (-c₁) (2 * arrM) (2 * arrM * (N : ℝ)) K (hstep_eq t).1 (hn t).2
      (integrable_sum2 hmin) (int_nn (hn t).2 (fun _ ↦ le_max_right _ _)
        fun w ↦ max_le (sub_le_self _ hB) (queueL1_nonneg _)) hstep_cap
    rw [integral_sum2 hmin] at hm
    have hmin_sum : (∑ m, ∑ n, ∫ w, min (estError w m n) B ∂((κ ^ t) z₀)) ≤
        (M : ℝ) * (N : ℝ) * ((1 - p) ^ t * B + 2 * servM / p) :=
      (sum_le_sum fun m _ ↦ sum_le_sum fun n _ ↦
        integral_min_estError_pow_le hsl.le hp z₀ m n hB t).trans_eq
          (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    have hql := int_qL1_pow_bds sys pol z₀ t; have ha0 := sys.totalArrivalMean_nonneg
    have := mul_le_mul_of_nonneg_left hql.1 hc₁.le
    have := mul_le_mul_of_nonneg_left hmin_sum (by positivity : 0 ≤ 2 * arrM)
    have := mul_le_mul_of_nonneg_left hql.2 (by positivity : 0 ≤ 2 * arrM * (N : ℝ))
    dsimp only [A₀, A₁, A₂]; linarith
  have hsum_t : (∑ t ∈ range T, (t : ℝ)) ≤ (T : ℝ) ^ 2 :=
    (sum_le_sum fun t ht ↦ Nat.cast_le.mpr (mem_range.mp ht).le).trans_eq (by simp [sq])
  have hA₁ : 0 ≤ A₁ := add_nonneg (mul_nonneg hc₁.le sys.totalServiceMean_pos.le) (by positivity)
  have hA₂ : 0 ≤ A₂ := by have := sys.totalArrivalMean_nonneg; positivity
  have hgeom : A₂ * (∑ t ∈ range T, (1 - p) ^ t) ≤ A₂ * (1 / p) := by
    rcases eq_or_ne M 0 with rfl | hM0
    · simp [A₂]
    · have : NeZero M := ⟨hM0⟩; have hp1 := pow_nonneg (sub_nonneg.mpr hp.le_one) T
      have hle1 : p * (∑ t ∈ range T, (1 - p) ^ t) ≤ 1 := by
        rw [mul_sum]; simp_rw [show ∀ t : ℕ, p * (1 - p) ^ t = (1 - p) ^ t -
          (1 - p) ^ (t + 1) from fun _ ↦ by ring, sum_range_sub' (fun t ↦ (1 - p) ^ t) T,
          pow_zero]; linarith
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hp0).mpr hle1) hA₂
  have hsum_step : (∑ t ∈ range T, ∫ w, (∫ z', (q2 z' - q2 w) ∂(κ w)) ∂((κ ^ t) z₀)) ≤
      (T : ℝ) * A₀ + A₁ * (T : ℝ) ^ 2 + A₂ * (1 / p) :=
    calc _ ≤ (T : ℝ) * A₀ + A₁ * (∑ t ∈ range T, (t : ℝ)) + A₂ * (∑ t ∈ range T, (1 - p) ^ t) :=
          (sum_le_sum fun t (_ : t ∈ range T) ↦ hstep_int t).trans_eq (by
            simp_rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul])
      _ ≤ (T : ℝ) * A₀ + A₁ * (T : ℝ) ^ 2 + A₂ * (1 / p) := by gcongr
  have halg : (T : ℝ) * A₀ + A₁ * (T : ℝ) ^ 2 + A₂ * (1 / p) =
      (-c₁ * (T : ℝ) + 2 * arrM * (M : ℝ) * (N : ℝ) / p) * B + C_T := by
    dsimp only [A₀, A₁, A₂, C_T]; ring
  have hcoeff : -c₁ * (T : ℝ) + 2 * arrM * (M : ℝ) * (N : ℝ) / p ≤ -(c₁ / 2) * (T : ℝ) := by
    have := (div_le_iff₀' (mul_pos hp0 hc₁)).mp hT_ge
    have : 2 * arrM * (M : ℝ) * (N : ℝ) / p ≤ (c₁ / 2) * (T : ℝ) := by
      rw [div_le_iff₀' hp0]; linarith
    linarith
  dsimp only [q2] at htele hsum_step; linarith [htele, mul_le_mul_of_nonneg_right hcoeff hB]

/-- **Theorem 1 (`thm_throughput`, `main.tex:15-24`):** any tilted LED policy with uniform
positive update probability and idle zero-queue synchronization is positive recurrent with a unique
invariant probability distribution `π` under which every polynomial queue moment `‖Q̄‖ ^ r` is
finite. -/
theorem thm_throughput {M N : ℕ} [NeZero N] {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} (hsl : 0 < sys.slack) (htilt : pol.dispatch.IsTilted sys.serviceMean)
    {p : ℝ} (hp : HasUniformUpdateProb sys pol p) (hzero : HasZeroQueueUpdateStep sys pol) :
    IsStableWithFiniteMoments sys pol := by
  obtain ⟨hpos, huniq⟩ := positiveRecurrent_of_tilted hsl htilt hp hzero
  rw [isStableWithFiniteMoments_iff]; refine ⟨hpos, huniq, fun π _ hinv r ↦ ?_⟩
  let κ := ledKernel sys pol; let c₁ := 2 * (sys.slack * sys.minServiceMean / sys.totalServiceMean)
  have hc₁ : 0 < c₁ := by
    have := sys.minServiceMean_pos; have := sys.totalServiceMean_pos; positivity
  obtain ⟨T, hT1, C_T, hquad⟩ := thm_throughput_quad_drift hsl htilt hp
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  let V : ReachableState sys pol → ℝ := fun z ↦ ‖queueVec z.1.1‖
  let θ := min sys.θ₁ (sys.θ₂ / 2); have hθ : 0 < θ := lt_min sys.hθ₁ (half_pos sys.hθ₂)
  let η := c₁ * (T : ℝ) / 8; have hη : 0 < η := by positivity
  let κ₀ := max 1 (C_T / (2 * η))
  have hdrift_V (z : ReachableState sys pol) (hz : κ₀ ≤ V z) :
      (∫ z', (V z' - V z) ∂(((restrictedKernel sys pol) ^ T) z)) ≤ -η := by
    have hVp : 0 < V z := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hz)
    have hCl : C_T / (2 * V z) ≤ η := by
      have hκ := (le_max_right _ _).trans hz; rw [div_le_iff₀ (by positivity)] at hκ ⊢; linarith
    have hpt (z' : LEDState M N) :
        ‖queueVec z'.1‖ - V z ≤ (‖queueVec z'.1‖ ^ 2 - V z ^ 2) / (2 * V z) := by
      simpa only [V, Real.sqrt_sq (norm_nonneg _)] using
        sqrt_sub_sqrt_le_div_two_sqrt (sq_pos_of_pos hVp) (sq_nonneg ‖queueVec z'.1‖)
    have hi1 : Integrable (fun z' ↦ ‖queueVec z'.1‖ - V z) ((κ ^ T) z.1) :=
      (int_nn (int_pow_norm_bound sys pol z.1 T).2 (fun _ ↦ norm_nonneg _)
        (fun z' ↦ norm_queueVec_le_queueL1 z'.1)).sub (integrable_const _)
    have hi2 : Integrable (fun z' ↦ (‖queueVec z'.1‖ ^ 2 - V z ^ 2) / (2 * V z)) ((κ ^ T) z.1) :=
      ((int_pow_norm_bound sys pol z.1 T).1.sub (integrable_const (V z ^ 2))).div_const _
    have hn : -(c₁ / 2) * (T : ℝ) * queueL1 z.1.1 ≤ -(c₁ / 2) * (T : ℝ) * V z := by
      have := mul_le_mul_of_nonneg_left (norm_queueVec_le_queueL1 z.1.1)
        (by positivity : 0 ≤ c₁ / 2 * (T : ℝ))
      linarith
    have hlin : (-(c₁ / 2) * (T : ℝ) * V z + C_T) / (2 * V z) = -2 * η + C_T / (2 * V z) := by
      have := hVp.ne'; dsimp only [η]; field_simp; ring
    calc (∫ z' : ReachableState sys pol, (V z' - V z) ∂(((restrictedKernel sys pol) ^ T) z))
        = ∫ z', (‖queueVec z'.1‖ - V z) ∂((κ ^ T) z.1) :=
          integral_rk_pow sys pol T z (fun w ↦ ‖queueVec w.1‖ - V z)
      _ ≤ (∫ z', (‖queueVec z'.1‖ ^ 2 - V z ^ 2) ∂((κ ^ T) z.1)) / (2 * V z) :=
          (integral_mono hi1 hi2 hpt).trans_eq (integral_div _ _)
      _ ≤ (-(c₁ / 2) * (T : ℝ) * queueL1 z.1.1 + C_T) / (2 * V z) :=
          div_le_div_of_nonneg_right (hquad z.1) (by positivity)
      _ ≤ (-(c₁ / 2) * (T : ℝ) * V z + C_T) / (2 * V z) :=
          div_le_div_of_nonneg_right (add_le_add hn le_rfl) (by positivity)
      _ = -2 * η + C_T / (2 * V z) := hlin
      _ ≤ -η := by linarith
  exact (Kernel.integral_pow_le_of_hajek_invariant (restrictedKernel sys pol) hinv T
    Measurable.of_discrete (fun _ ↦ norm_nonneg _) hη hθ hdrift_V
    (fun z ↦ integral_exp_abs_sub_pow_le sys pol (fun w ↦ ‖queueVec w.1‖) one_pos hθ
      ((one_mul θ).symm ▸ min_le_left sys.θ₁ (sys.θ₂ / 2))
      (by linarith [min_le_right sys.θ₁ (sys.θ₂ / 2)]) abs_norm_q_step_le T z) r).1

/-- **Theorem 1 across a heavy-traffic family (`main.tex:15-24`):** if `pol ε` is tilted with
uniform positive update probability and `HasZeroQueueUpdateStep` for every `ε ∈ (0, ε₀)`, then
`pol` is throughput-optimal on `fam`. -/
theorem isThroughputOptimalOn_of_tilted {M N : ℕ} [NeZero N] (fam : HeavyTrafficFamily M N)
    (pol : ℝ → LEDPolicy M N)
    (htilt : ∀ ε ∈ Set.Ioo 0 fam.ε₀, (pol ε).dispatch.IsTilted (fam.sys ε).serviceMean)
    (hupd : ∀ ε ∈ Set.Ioo 0 fam.ε₀, ∃ p, HasUniformUpdateProb (fam.sys ε) (pol ε) p)
    (hzero : ∀ ε ∈ Set.Ioo 0 fam.ε₀, HasZeroQueueUpdateStep (fam.sys ε) (pol ε)) :
    IsThroughputOptimalOn fam pol := by
  rw [isThroughputOptimalOn_iff]; intro ε hε; obtain ⟨p, hp⟩ := hupd ε hε
  exact thm_throughput ((fam.hSlack ε hε).symm ▸ hε.1) (htilt ε hε) hp (hzero ε hε)
end HajekThroughput

/-! ### 4. Batch-2 arrival Push-Update counterexample (`README.md#formalization-notes` Item 3) -/
section Batch2Counterexample
private lemma pmf_null {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (p : PMF α) (s : Set α) (hs : ∀ x ∈ s, x ∉ p.support) : p.toMeasure s = 0 :=
  (measure_null_iff_singleton (Set.to_countable _)).mpr fun x hx ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact not_ne_iff.mp fun hne ↦ hs x hx ((PMF.mem_support_iff _ _).mpr hne)
private lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have := Real.add_one_le_exp (-(1 / 2 : ℝ))
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at this; linarith
private def arrVal2 : Fin 1 → ℕ := fun _ ↦ 2
private def arrMap2 (b : Bool) : Fin 1 → ℕ := if b then arrVal2 else 0
private def servMap2 (b : Bool) : ℕ := if b then 1 else 0
private lemma mem_supp_slot {M N : ℕ} {sys : LoadBalancingSystem M N} {pol : LEDPolicy M N}
    {z : LEDState M N} {ω : SlotSample M N} : ω ∈ (slotSamplePMF sys pol z).support ↔
      ω.1 ∈ sys.arrLaw.support ∧ (∀ m, ω.2.1 m ∈ (pol.dispatch.routePMF m (z.2 m)).support) ∧
      (∀ n, ω.2.2.1 n ∈ (sys.servLaw n).support) ∧
      ω.2.2.2 ∈ (pol.update.updPMF z ω.1 ω.2.1 ω.2.2.1).support := by
  simp only [slotSamplePMF_def, slotExogPMF_def, PMF.support_bind, PMF.support_map,
    Set.mem_iUnion, Set.mem_image, PMF.mem_support_iff, PMF.pi_apply, prod_ne_zero_iff]
  refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨_, ⟨_, h1, _, fun m _ ↦ h2 m, _, fun n _ ↦ h3 n, rfl⟩, _, h4, rfl⟩⟩
  rintro ⟨_, ⟨a, ha, d, hd, s, hs, rfl⟩, u, hu, rfl⟩
  exact ⟨ha, fun m ↦ hd m (mem_univ m), fun n ↦ hs n (mem_univ n), hu⟩

/-- Batch-2 arrival `PMF` (`0` with prob `3/5`, `2` with prob `2/5`) for `M = 1`. -/
noncomputable def arrLawBatch2 : PMF (Fin 1 → ℕ) := (coinPMF (2 / 5)).map arrMap2
private lemma arrLawBatch2_def : arrLawBatch2 = (coinPMF (2 / 5)).map arrMap2 := by rfl

/-- Bernoulli(`9/10`) service `PMF` at each of `N = 2` servers. -/
noncomputable def servLawBatch2 : Fin 2 → PMF ℕ := fun _ ↦ (coinPMF (9 / 10)).map servMap2
private lemma servLawBatch2_def (n : Fin 2) :
    servLawBatch2 n = (coinPMF (9 / 10)).map servMap2 := by rfl

/-- Explicit `M = 1, N = 2` system with batch-2 arrivals (`λ_Σ = 4/5 < 9/5 = μ_Σ`, `ε = 1 > 0`). -/
noncomputable def sysBatch2 : LoadBalancingSystem 1 2 where
  arrLaw := arrLawBatch2; servLaw := servLawBatch2; p₀ := 2 / 5; hp₀ := (by norm_num)
  θ₁ := 1 / 4; θ₂ := 1 / 2; D₁ := 2; D₂ := 2; hθ₁ := (by norm_num); hθ₂ := (by norm_num)
  hZeroArr := by rw [arrLawBatch2_def]; exact pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp
    (coinPMF_map_mem_support arrMap2 false))
  hArrPos := fun _ ↦ by
    have hpt : arrLawBatch2.toMeasure.real {arrVal2} = 2 / 5 := by
      rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        arrLawBatch2_def]
      change ((coinPMF (2 / 5)).map arrMap2 (arrMap2 true)).toReal = 2 / 5
      rw [coinPMF_map_apply_true (fun h ↦ by simpa [arrMap2, arrVal2] using congrFun h 0)]
      norm_num
    exact hpt ▸ measureReal_mono
      (fun a ha ↦ by rw [Set.mem_singleton_iff] at ha; subst ha; simp [arrVal2])
      (measure_ne_top _ _)
  hLightArr := by
    rw [arrLawBatch2_def]; obtain ⟨hi, heq⟩ := integral_coinPMF_map (2 / 5) arrMap2
      (fun a ↦ Real.exp ((1 / 4 : ℝ) * (totalArrival a : ℝ)))
    have htot : (totalArrival arrVal2 : ℝ) = 2 := by simp [arrVal2, totalArrival_def]
    refine ⟨hi, heq.trans_le ?_⟩
    simp only [arrMap2, reduceIte, Bool.false_eq_true, totalArrival_zero, Nat.cast_zero, mul_zero,
      Real.exp_zero, htot]; nlinarith [exp_half_le_two, show (1 / 4 : ℝ) * 2 = 1 / 2 by ring]
  hLightServ := fun _ ↦ by
    rw [servLawBatch2_def]; obtain ⟨hi, heq⟩ := integral_coinPMF_map (9 / 10) servMap2
      (fun s : ℕ ↦ Real.exp ((1 / 2 : ℝ) * (s : ℝ)))
    refine ⟨hi, heq.trans_le ?_⟩; simp [servMap2]; nlinarith [exp_half_le_two]
  hServMeanPos := fun _ ↦ by
    rw [servLawBatch2_def]
    obtain ⟨_, heq⟩ := integral_coinPMF_map (9 / 10) servMap2 (fun s : ℕ ↦ (s : ℝ))
    rw [heq]; norm_num [servMap2]
private lemma sysBatch2_arrLaw : sysBatch2.arrLaw = arrLawBatch2 := by rfl
private lemma sysBatch2_servLaw : sysBatch2.servLaw = servLawBatch2 := by rfl
private lemma sysBatch2_p₀ : sysBatch2.p₀ = 2 / 5 := by rfl

/-- L-JSQ + Push-Update (`d = 2, p̂ = 1`) policy on `M = 1, N = 2`. -/
noncomputable def polBatch2 : LEDPolicy 1 2 where
  dispatch := ⟨fun _ est ↦ PMF.pure (if est 0 ≤ est 1 then 0 else 1)⟩
  update := ⟨fun _ arr _ _ ↦ PMF.pure (fun _ _ ↦ decide (0 < arr 0))⟩
private lemma polBatch2_dispatch :
    polBatch2.dispatch = ⟨fun _ est ↦ PMF.pure (if est 0 ≤ est 1 then 0 else 1)⟩ := by rfl
private lemma polBatch2_update :
    polBatch2.update = ⟨fun _ arr _ _ ↦ PMF.pure (fun _ _ ↦ decide (0 < arr 0))⟩ := by rfl
private lemma sysBatch2_serviceMean (n : Fin 2) : sysBatch2.serviceMean n = 9 / 10 := by
  rw [sysBatch2.serviceMean_def, sysBatch2_servLaw, servLawBatch2_def]
  obtain ⟨_, heq⟩ := integral_coinPMF_map (9 / 10) servMap2 (fun s : ℕ ↦ (s : ℝ))
  rw [heq]; norm_num [servMap2]

/-- `sysBatch2` has strictly positive capacity slack `ε = 1 > 0`. -/
theorem sysBatch2_slack_pos : 0 < sysBatch2.slack := by
  have harr : sysBatch2.totalArrivalMean = 4 / 5 := by
    rw [sysBatch2.totalArrivalMean_def, sysBatch2_arrLaw, arrLawBatch2_def]
    obtain ⟨_, heq⟩ := integral_coinPMF_map (2 / 5) arrMap2 (fun a ↦ (totalArrival a : ℝ))
    have htot : (totalArrival arrVal2 : ℝ) = 2 := by simp [arrVal2, totalArrival_def]
    rw [heq]; simp [arrMap2, htot]; norm_num
  rw [sysBatch2.slack_def, sysBatch2.totalServiceMean_def, Fin.sum_univ_two,
    sysBatch2_serviceMean 0, sysBatch2_serviceMean 1, harr]; norm_num

/-- `polBatch2.dispatch` is tilted with respect to `sysBatch2.serviceMean`. -/
theorem polBatch2_isTilted : polBatch2.dispatch.IsTilted sysBatch2.serviceMean := by
  rw [DispatchStrategy.isTilted_iff]; intro m; rw [DispatchStrategy.isTiltedAt_iff]; intro est
  have hm0 : m = 0 := Subsingleton.elim m 0; subst hm0
  have hmu (n : Fin 2) :
      sysBatch2.serviceMean n / (∑ j : Fin 2, sysBatch2.serviceMean j) = 1 / 2 := by
    rw [Fin.sum_univ_two, sysBatch2_serviceMean 0, sysBatch2_serviceMean 1, sysBatch2_serviceMean n]
    norm_num
  let σ : Equiv.Perm (Fin 2) := if est 0 ≤ est 1 then Equiv.refl _ else Equiv.swap 0 1
  refine ⟨σ, isEstSortingPerm_iff.mpr fun i j hij ↦ ?_, 1, by simp, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · dsimp only; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hij ⊢ <;>
      by_cases h01 : est 0 ≤ est 1 <;> simp only [σ, h01, reduceIte, Equiv.refl_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right] <;> omega
  · have : n = 0 := by omega
    subst this
    rw [dispatchPref_def, dispatchBeta_def, hmu, DispatchStrategy.routeProb_def, polBatch2_dispatch]
    by_cases h01 : est 0 ≤ est 1 <;> simp [σ, h01] <;> norm_num
  · have : n = 1 := by omega
    subst this
    rw [dispatchPref_def, dispatchBeta_def, hmu, DispatchStrategy.routeProb_def, polBatch2_dispatch]
    by_cases h01 : est 0 ≤ est 1 <;> simp [σ, h01]

/-- `polBatch2` satisfies uniform positive update probability `p = 2 / 5` on `sysBatch2`. -/
theorem polBatch2_hasUniformUpdateProb : HasUniformUpdateProb sysBatch2 polBatch2 (2 / 5) := by
  rw [hasUniformUpdateProb_iff]; refine ⟨by norm_num, fun z m n ↦ ?_⟩; rw [updateProb_def]
  let μ := slotM sysBatch2 polBatch2 z; let E_arr : Set (SlotSample 1 2) := {ω | 0 < ω.1 0}
  let E_upd : Set (SlotSample 1 2) := {ω | ω.2.2.2 m n = true}
  have hnull : μ (E_arr \ E_upd) = 0 := pmf_null _ _ fun ω hω hsupp ↦ by
    rw [mem_supp_slot] at hsupp
    simp only [polBatch2_update, PMF.support_pure, Set.mem_singleton_iff] at hsupp
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, E_arr, E_upd, hsupp.2.2.2] at hω
    exact hω.2 (decide_eq_true hω.1)
  have hle : μ.real E_arr ≤ μ.real E_upd := ENNReal.toReal_mono (measure_ne_top μ _)
    (((measure_mono (μ := μ) fun x hx ↦ by by_cases h : x ∈ E_upd <;> simp [hx, h]).trans
      (measure_union_le E_upd (E_arr \ E_upd))).trans_eq (by rw [hnull, add_zero]))
  have harr_eq : μ.real E_arr = sysBatch2.arrLaw.toMeasure.real {a : Fin 1 → ℕ | 0 < a 0} := by
    have hmp := measurePreserving_arr_slotSample sysBatch2 polBatch2 z
    rw [Measure.real_def, Measure.real_def,
      ← hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]; rfl
  linarith [sysBatch2_p₀, sysBatch2.hArrPos 0]

/-- **Batch-2 Push-Update irreducibility failure (`README.md#formalization-notes` Item 3):**
`sysBatch2` and
`polBatch2` satisfy `0 < slack`, `IsTilted`, and `HasUniformUpdateProb (2 / 5)`, yet reach a
state from which `initLEDState 1 2` is forever unreachable. -/
theorem exists_reachable_not_reaches_init_sysBatch2 :
    ∃ z ∈ ReachableSet sysBatch2 polBatch2,
      ¬ (ledKernel sysBatch2 polBatch2).Reaches z (initLEDState 1 2) := by
  let C : Set (LEDState 1 2) := {z | z.2 ≠ 0}
  have hclosed : (ledKernel sysBatch2 polBatch2).IsClosedSet C := by
    rw [Kernel.isClosedSet_def]; intro z hz
    rw [ledKernel_apply, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    refine pmf_null _ _ fun ω hω hsupp ↦ ?_; rw [mem_supp_slot] at hsupp
    simp only [polBatch2_update, PMF.support_pure, Set.mem_singleton_iff, sysBatch2_arrLaw,
      arrLawBatch2_def, sysBatch2_servLaw, servLawBatch2_def, PMF.mem_support_map_iff] at hsupp
    obtain ⟨⟨b, -, hb⟩, -, hs, hu⟩ := hsupp
    have hnxt : (slotNextState z ω).2 = 0 := by simpa [C] using hω
    cases b
    · have h0a : arrMap2 false = 0 := rfl
      exact hz (by simpa [slotNextState_def, hu, ← hb, h0a] using hnxt)
    · have h1a : arrMap2 true = arrVal2 := rfl; obtain ⟨bs, -, hbs⟩ := hs (ω.2.1 0)
      have h0 := congrFun (congrFun hnxt 0) (ω.2.1 0)
      have hq : 0 < nextQueue z.1 (routedArrivals arrVal2 ω.2.1) ω.2.2.1 (ω.2.1 0) := by
        simp only [nextQueue_apply, routedArrivals_def, arrVal2, Fin.sum_univ_one, reduceIte,
          ← hbs]
        cases bs <;> simp only [servMap2, Bool.false_eq_true, reduceIte] <;> omega
      have hdec : decide (0 < arrVal2 0) = true := by decide
      simp only [slotNextState_def, hu, ← hb, h1a, Pi.zero_apply, hdec, reduceIte] at h0; omega
  let ω₀ : SlotSample 1 2 := (arrVal2, fun _ ↦ 0, 0, fun _ _ ↦ true)
  let z₁ := slotNextState (initLEDState 1 2) ω₀
  have hω₀ : ω₀ ∈ (slotSamplePMF sysBatch2 polBatch2 (initLEDState 1 2)).support := by
    rw [mem_supp_slot, sysBatch2_arrLaw, arrLawBatch2_def, sysBatch2_servLaw]
    refine ⟨coinPMF_map_mem_support arrMap2 true, fun m ↦ ?_, fun n ↦ ?_, ?_⟩
    · simp [polBatch2_dispatch, initLEDState_def, ω₀]
    · rw [servLawBatch2_def]; exact coinPMF_map_mem_support servMap2 false
    · simp [polBatch2_update, ω₀, arrVal2]
  have hz₁_pos : 0 < ledKernel sysBatch2 polBatch2 (initLEDState 1 2) {z₁} := by
    rw [ledKernel_def, Kernel.ofPMF_apply_singleton, pos_iff_ne_zero, ← PMF.mem_support_iff,
      slotStepPMF_def, PMF.support_map]; exact ⟨ω₀, hω₀, rfl⟩
  have hz₁_C : z₁ ∈ C := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0
    simp [z₁, ω₀, arrVal2, slotNextState_def, nextQueue_apply, routedArrivals_def] at this
  refine ⟨z₁, mem_reachableSet_iff.mpr (Kernel.reaches_of_pos hz₁_pos), fun hreach ↦ ?_⟩
  have hinit_C := hclosed.mem_of_reaches MeasurableSet.of_discrete hz₁_C hreach
  simp [C, initLEDState_def] at hinit_C
end Batch2Counterexample
end Papers.arxiv_2002_08908
