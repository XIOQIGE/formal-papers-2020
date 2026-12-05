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

public import Papers.arxiv_2002_08908.DriftLemmas

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Augmented Update-Tracking Coupling for State-Space Collapse

Coupling kernel `augKernel` augmenting `ledKernel` with the cumulative per-server synchronization
mask `(Fin N → Bool)` for a fixed dispatcher `m` (`arXiv:2002.08908v1`, Proposition 1 proof),
together with restricted-kernel projection identities (`map_restrictedKernel_pow`,
`integral_restrictedKernel_pow`), proved under standard Lean axioms:

* `map_restrictedKernel_pow`, `integral_restrictedKernel_pow`, `reach_zero_queue_of_M0`.
* `augStepPMF`, `augKernel`, `integral_augKernel_snd`, `integrable_augKernel_ite`.
* `integral_augKernel_notUniv_norm_le`, `integral_augKernel_estError_le`,
  `integral_augKernel_estSpread_le`.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2002_08908

section RestrictedAndAugmented

private noncomputable abbrev slotM {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) := (slotSamplePMF sys pol z).toMeasure

private lemma dASM {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} : AEStronglyMeasurable f μ := Measurable.of_discrete.aestronglyMeasurable

private lemma dAM {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {f : α → β} : AEMeasurable f μ :=
  Measurable.of_discrete.aemeasurable

private lemma int_nn {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    {f u : Ω → ℝ} (hu : Integrable u μ) (h0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ u ω) :
    Integrable f μ :=
  hu.mono' dASM (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hle ω)

private lemma iAdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma int_add_c {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (c : ℝ) : (∫ x, f x + c ∂μ) = (∫ x, f x ∂μ) + c := by
  rw [integral_add hf (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma int_c_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (c : ℝ) : (∫ x, c + f x ∂μ) = c + ∫ x, f x ∂μ := by
  simpa only [add_comm] using int_add_c hf c

private lemma int_arr_slot {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) : Integrable (fun ω : SlotSample M N ↦ (totalArrival ω.1 : ℝ))
      (slotM sys pol z) ∧ (∫ ω : SlotSample M N, (totalArrival ω.1 : ℝ) ∂(slotM sys pol z)) =
      sys.totalArrivalMean :=
  let h := measurePreserving_arr_slotSample sys pol z
  ⟨h.integrable_comp_of_integrable sys.integrable_totalArrival,
    by rw [sys.totalArrivalMean_def, ← h.map_eq, integral_map h.measurable.aemeasurable dASM]⟩

private lemma routed_le_tot {M N : ℕ} (arr : Fin M → ℕ) (dest : Fin M → Fin N) (n : Fin N) :
    routedArrivals arr dest n ≤ totalArrival arr :=
  sum_routedArrivals arr dest ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ n)

private lemma servMean_le_tot {M N : ℕ} (sys : LoadBalancingSystem M N) (n : Fin N) :
    sys.serviceMean n ≤ sys.totalServiceMean :=
  sys.totalServiceMean_def ▸ single_le_sum (fun j _ ↦ (sys.serviceMean_pos j).le) (mem_univ n)

/-- Pushing forward the `T`-step restricted kernel along `Subtype.val` recovers `ledKernel^T`. -/
theorem map_restrictedKernel_pow {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (T : ℕ) (z : ReachableState sys pol) :
    (((restrictedKernel sys pol) ^ T) z).map Subtype.val = ((ledKernel sys pol) ^ T) z.1 := by
  have h1 := congrArg (fun k : Kernel (ReachableState sys pol) (LEDState M N) ↦ k z)
    (Kernel.map_subtype_pow (ledKernel sys pol) (measurableSet_reachableSet sys pol)
      (isClosedSet_reachableSet sys pol) T)
  simpa [restrictedKernel_def, Kernel.map_apply _ measurable_subtype_coe, Kernel.comap_apply]
    using h1

/-- Integration against `(restrictedKernel sys pol ^ T) z` equals integration against
`(ledKernel sys pol ^ T) z.1`. -/
theorem integral_restrictedKernel_pow {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (T : ℕ) (z : ReachableState sys pol) (f : LEDState M N → ℝ) :
    (∫ z' : ReachableState sys pol, f z'.1 ∂(((restrictedKernel sys pol) ^ T) z)) =
      ∫ w, f w ∂(((ledKernel sys pol) ^ T) z.1) := by
  rw [← map_restrictedKernel_pow sys pol T z, integral_map measurable_subtype_coe.aemeasurable dASM]

/-- When `M = 0` (no dispatchers), every reachable state has zero actual queue lengths. -/
theorem reach_zero_queue_of_M0 {N : ℕ} (sys : LoadBalancingSystem 0 N) (pol : LEDPolicy 0 N)
    {z : LEDState 0 N} (hz : z ∈ ReachableSet sys pol) : z.1 = 0 := by
  let S : Set (LEDState 0 N) := {w | w.1 = 0}
  have hcl : (ledKernel sys pol).IsClosedSet S := by
    rw [Kernel.isClosedSet_def]; intro x hx
    rw [ledKernel_apply, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hemp : slotNextState x ⁻¹' Sᶜ = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, S,
        Set.mem_empty_iff_false, iff_false, not_not]
      ext n; simp [slotNextState_def, nextQueue_apply, routedArrivals_def, show x.1 = 0 from hx]
    rw [hemp, measure_empty]
  exact hcl.mem_of_reaches MeasurableSet.of_discrete (by simp [initLEDState_def, S])
    (mem_reachableSet_iff.mp hz)

/-- Augmented step distribution tracking whether dispatcher `m` has synchronized each server `n`
since time `0`. -/
noncomputable def augStepPMF {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (m : Fin M) (s : (Fin N → Bool) × LEDState M N) : PMF ((Fin N → Bool) × LEDState M N) :=
  (slotSamplePMF sys pol s.2).map fun ω ↦ (fun n ↦ s.1 n || ω.2.2.2 m n, slotNextState s.2 ω)

lemma augStepPMF_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) (m : Fin M)
    (s : (Fin N → Bool) × LEDState M N) :
    augStepPMF sys pol m s = (slotSamplePMF sys pol s.2).map
      fun ω ↦ (fun n ↦ s.1 n || ω.2.2.2 m n, slotNextState s.2 ω) := by rfl

/-- Markov kernel of the augmented update-tracking chain for dispatcher `m`. -/
noncomputable def augKernel {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (m : Fin M) : Kernel ((Fin N → Bool) × LEDState M N) ((Fin N → Bool) × LEDState M N) :=
  Kernel.ofPMF (augStepPMF sys pol m)

lemma augKernel_def {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N) (m : Fin M) :
    augKernel sys pol m = Kernel.ofPMF (augStepPMF sys pol m) := by rfl

instance instIsMarkovKernelAugKernel {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (m : Fin M) : IsMarkovKernel (augKernel sys pol m) := by
  rw [augKernel_def]; infer_instance

private lemma int_aug_slot {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (m : Fin M) (s : (Fin N → Bool) × LEDState M N) (f : (Fin N → Bool) × LEDState M N → ℝ) :
    (∫ s', f s' ∂(augKernel sys pol m s)) =
      ∫ ω, f (fun n ↦ s.1 n || ω.2.2.2 m n, slotNextState s.2 ω) ∂(slotM sys pol s.2) := by
  rw [augKernel_def, Kernel.ofPMF_apply, augStepPMF_def,
    ← PMF.toMeasure_map _ _ Measurable.of_discrete, integral_map dAM dASM]

private lemma map_snd_aug_pow {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (m : Fin M) : ∀ (t : ℕ) (s : (Fin N → Bool) × LEDState M N),
      (((augKernel sys pol m ^ t) s).map Prod.snd) = ((ledKernel sys pol) ^ t) s.2
  | 0, s => by simp [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.map_dirac s]
  | t + 1, s => by
      have h1 : (((augKernel sys pol m) s).map Prod.snd) = ledKernel sys pol s.2 := by
        rw [augKernel_def, Kernel.ofPMF_apply, augStepPMF_def,
          ← PMF.toMeasure_map _ _ Measurable.of_discrete,
          Measure.map_map measurable_snd Measurable.of_discrete, ledKernel_apply]; rfl
      have hpowA : augKernel sys pol m ^ (t + 1) =
          (augKernel sys pol m ^ t) ∘ₖ augKernel sys pol m := by rw [pow_succ]; rfl
      have hpowL : ledKernel sys pol ^ (t + 1) =
          (ledKernel sys pol ^ t) ∘ₖ ledKernel sys pol := by rw [pow_succ]; rfl
      ext A hA; rw [hpowA, hpowL, Measure.map_apply measurable_snd hA,
        Kernel.comp_apply' _ _ _ (measurable_snd hA), Kernel.comp_apply' _ _ _ hA, ← h1,
        lintegral_map (Kernel.measurable_coe _ hA) measurable_snd]
      exact lintegral_congr fun s' ↦ by
        rw [← Measure.map_apply measurable_snd hA, map_snd_aug_pow sys pol m t s']

/-- Marginal law of the second coordinate under `(augKernel sys pol m) ^ t` matches `ledKernel ^ t`.
-/
theorem integral_augKernel_snd {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (m : Fin M) (t : ℕ) (s : (Fin N → Bool) × LEDState M N) (f : LEDState M N → ℝ) :
    (∫ s', f s'.2 ∂(((augKernel sys pol m) ^ t) s)) =
      ∫ w, f w ∂(((ledKernel sys pol) ^ t) s.2) := by
  rw [← map_snd_aug_pow sys pol m t s, integral_map measurable_snd.aemeasurable dASM]

/-- Integrability of masked observables `if P s'.1 then f s'.2 else 0` under `augKernel ^ t`. -/
theorem integrable_augKernel_ite {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (m : Fin M) (P : (Fin N → Bool) → Prop) [DecidablePred P] (f : LEDState M N → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ w, |f w| ≤ C * ledStateL1 w) (t : ℕ)
    (s : (Fin N → Bool) × LEDState M N) :
    Integrable (fun s' : (Fin N → Bool) × LEDState M N ↦ if P s'.1 then f s'.2 else 0)
      (((augKernel sys pol m) ^ t) s) := by
  have hL1 : Integrable (fun s' : (Fin N → Bool) × LEDState M N ↦ ledStateL1 s'.2)
      (((augKernel sys pol m) ^ t) s) :=
    (integrable_map_measure dASM measurable_snd.aemeasurable).mp
      (map_snd_aug_pow sys pol m t s ▸ integrable_ledStateL1_pow sys pol t s.2)
  exact (hL1.const_mul C).mono' dASM (ae_of_all _ fun s' ↦ by
    rw [Real.norm_eq_abs]; split_ifs
    · exact hf s'.2
    · rw [abs_zero]; exact mul_nonneg hC (ledStateL1_nonneg s'.2))

private lemma aug_le_slot {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (m : Fin M) (s : (Fin N → Bool) × LEDState M N) {f : (Fin N → Bool) × LEDState M N → ℝ}
    {u : SlotSample M N → ℝ} (hf0 : ∀ w, 0 ≤ f w) (hu : Integrable u (slotM sys pol s.2))
    (hle : ∀ ω, f (fun k ↦ s.1 k || ω.2.2.2 m k, slotNextState s.2 ω) ≤ u ω) :
    (∫ s', f s' ∂(augKernel sys pol m s)) ≤ ∫ ω, u ω ∂(slotM sys pol s.2) := by
  rw [int_aug_slot]; exact integral_mono (int_nn hu (fun _ ↦ hf0 _) hle) hu hle

private lemma aug_notMem_norm_le {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) {p : ℝ} (hp : HasUniformUpdateProb sys pol p) (m : Fin M) (n : Fin N)
    (z : LEDState M N) (r : ℕ) :
    (∫ s', (if s'.1 n ≠ true then ‖queuePerp s'.2.1‖ else 0)
        ∂(((augKernel sys pol m) ^ r) (fun _ ↦ false, z))) ≤
      (1 - p) ^ r * ‖queuePerp z.1‖ +
        (r : ℝ) * perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  let g : (Fin N → Bool) × LEDState M N → ℝ :=
    fun s' ↦ if s'.1 n ≠ true then ‖queuePerp s'.2.1‖ else 0
  obtain ⟨_, hp_upd⟩ := hasUniformUpdateProb_iff.mp hp
  have hp1 : p ≤ 1 := (hp_upd z m n).trans (updateProb_le_one sys pol z m n)
  refine integral_pow_affine_le (augKernel sys pol m) (sub_nonneg.mpr hp1) (by linarith)
    (perpStepConst_nonneg sys) (fun t s ↦ integrable_augKernel_ite sys pol m (fun b ↦ b n ≠ true)
      (fun w ↦ ‖queuePerp w.1‖) zero_le_one norm_queuePerp_le_ledStateL1 t s)
    (fun s ↦ ?_) (fun _ ↦ false, z) r
  by_cases hsn : s.1 n = true
  · rw [int_aug_slot, show (fun ω : SlotSample M N ↦ g (fun k ↦ s.1 k || ω.2.2.2 m k,
      slotNextState s.2 ω)) = fun _ ↦ 0 from funext fun ω ↦ by simp [g, hsn], integral_zero]
    simpa [g, hsn] using perpStepConst_nonneg sys
  · obtain ⟨hd_i, hd_b⟩ := integrable_slot_perp_step sys pol s.2
    let S : Set (SlotSample M N) := {ω | ω.2.2.2 m n = true}
    have hind :
        (fun ω : SlotSample M N ↦ if ω.2.2.2 m n = true then 0 else ‖queuePerp s.2.1‖) =
        Sᶜ.indicator fun _ ↦ ‖queuePerp s.2.1‖ :=
      funext fun ω ↦ by by_cases h : ω.2.2.2 m n <;> simp [S, h]
    have hu_ind : Integrable (fun ω : SlotSample M N ↦
        if ω.2.2.2 m n = true then 0 else ‖queuePerp s.2.1‖) (slotM sys pol s.2) :=
      hind.symm ▸ (integrable_const _).indicator MeasurableSet.of_discrete
    have hm : (∫ s', g s' ∂(augKernel sys pol m s)) ≤ ∫ ω, ((if ω.2.2.2 m n = true then 0 else
        ‖queuePerp s.2.1‖) + 2 * ((totalArrival ω.1 : ℝ) + 2 * ∑ j : Fin N, (ω.2.2.1 j : ℝ)))
        ∂(slotM sys pol s.2) :=
      aug_le_slot sys pol m s (fun _ ↦ by dsimp [g]; split_ifs <;> positivity)
      (iAdd hu_ind hd_i) fun ω ↦ by
        have hsum_j : 0 ≤ ∑ j : Fin N, (ω.2.2.1 j : ℝ) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        dsimp only [g]; by_cases hu : ω.2.2.2 m n = true
        · simp [hu]; linarith [(Nat.cast_nonneg (totalArrival ω.1) : (0 : ℝ) ≤ _)]
        · simp [hsn, hu]; linarith [(abs_le.mp (abs_norm_queuePerp_slotNextState_le s.2 ω)).2]
    rw [integral_add hu_ind hd_i, hind, integral_indicator_const _ MeasurableSet.of_discrete,
      smul_eq_mul, measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hm
    have := mul_le_mul_of_nonneg_right (sub_le_sub_left (updateProb_def sys pol s.2 m n ▸
      hp_upd s.2 m n) 1) (norm_nonneg (queuePerp s.2.1))
    change _ ≤ (1 - p) * (if s.1 n ≠ true then ‖queuePerp s.2.1‖ else 0) + _
    rw [show (if s.1 n ≠ true then ‖queuePerp s.2.1‖ else 0) = ‖queuePerp s.2.1‖ by simp [hsn]]
    dsimp only [g, slotM, S] at hm ⊢; linarith

/-- Upper bound on the partial-synchronization residual `E[1_{mask ≠ ⊤} ‖Q_⊥‖]` after `r` steps.
-/
theorem integral_augKernel_notUniv_norm_le {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) {p : ℝ} (hp : HasUniformUpdateProb sys pol p) (m : Fin M)
    (z : LEDState M N) (r : ℕ) :
    (∫ s', (if s'.1 ≠ ⊤ then ‖queuePerp s'.2.1‖ else 0)
        ∂(((augKernel sys pol m) ^ r) (fun _ ↦ false, z))) ≤
      (N : ℝ) * (1 - p) ^ r * ‖queuePerp z.1‖ +
        (N : ℝ) * (r : ℝ) * perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂ := by
  have hint (n : Fin N) := integrable_augKernel_ite sys pol m (fun b ↦ b n ≠ true)
    (fun w ↦ ‖queuePerp w.1‖) zero_le_one norm_queuePerp_le_ledStateL1 r (fun _ ↦ false, z)
  have hm := (integral_mono (integrable_augKernel_ite sys pol m (fun b ↦ b ≠ ⊤)
    (fun w ↦ ‖queuePerp w.1‖) zero_le_one norm_queuePerp_le_ledStateL1 r (fun _ ↦ false, z))
    (integrable_finsetSum Finset.univ fun n _ ↦ hint n) fun s' ↦ by
      by_cases htop : s'.1 = ⊤
      · simp only [htop, ne_eq, not_true_eq_false, ↓reduceIte]
        exact sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      · obtain ⟨n, hn⟩ : ∃ n : Fin N, s'.1 n ≠ true := by
          by_contra! h; exact htop (funext h)
        simp only [htop, ne_eq, not_false_eq_true, ↓reduceIte]
        simpa [hn] using single_le_sum (f := fun k : Fin N ↦ if s'.1 k ≠ true then
          ‖queuePerp s'.2.1‖ else 0) (fun _ _ ↦ by split_ifs <;> positivity) (mem_univ n)).trans_eq
    (integral_finsetSum Finset.univ fun n _ ↦ hint n)
  exact hm.trans ((sum_le_sum fun n _ ↦ aug_notMem_norm_le sys pol hp m n z r).trans_eq
    (by simp; ring))

/-- Linear growth bound `E[1_{mask n} estError] ≤ 2 t μ_Σ` after a server update has occurred. -/
theorem integral_augKernel_estError_le {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (hslack : 0 ≤ sys.slack) (m : Fin M) (n : Fin N) (z : LEDState M N)
    (t : ℕ) :
    (∫ s', (if s'.1 n = true then estError s'.2 m n else 0)
        ∂(((augKernel sys pol m) ^ t) (fun _ ↦ false, z))) ≤
      (t : ℝ) * (2 * sys.totalServiceMean) := by
  let g : (Fin N → Bool) × LEDState M N → ℝ :=
    fun s' ↦ if s'.1 n = true then estError s'.2 m n else 0
  refine (integral_pow_affine_le (augKernel sys pol m) zero_le_one le_rfl
    (c := 2 * sys.totalServiceMean) (by linarith [sys.totalServiceMean_pos])
    (fun r s ↦ integrable_augKernel_ite sys pol m (fun b ↦ b n = true)
      (fun w ↦ estError w m n) zero_le_one (fun w ↦ estError_le_ledStateL1 w m n) r s)
    (fun s ↦ ?_) (fun _ ↦ false, z) t).trans_eq (by simp)
  obtain ⟨ha_i, ha_e⟩ := int_arr_slot sys pol s.2
  obtain ⟨hs_i, hs_e⟩ := integral_serv_slotSample sys pol s.2 n
  have has := iAdd ha_i hs_i
  have hm : (∫ s', g s' ∂(augKernel sys pol m s)) ≤
      ∫ ω, (g s + ((totalArrival ω.1 : ℝ) + (ω.2.2.1 n : ℝ))) ∂(slotM sys pol s.2) :=
    aug_le_slot sys pol m s
      (fun s' ↦ by dsimp [g]; split_ifs <;> [exact estError_nonneg _ _ _; rfl])
      (iAdd (integrable_const (g s)) has) fun ω ↦ by
        by_cases hu : ω.2.2.2 m n = true
        · simp only [g, hu, Bool.or_true, ↓reduceIte, estError_def, slotNextState_def, sub_self,
            abs_zero]
          have : 0 ≤ g s := by dsimp [g]; split_ifs <;> [exact estError_nonneg _ _ _; rfl]
          positivity
        · by_cases hsn : s.1 n = true
          · simp only [g, hsn, hu, Bool.or_false, ↓reduceIte, estError_def, slotNextState_def,
              Bool.false_eq_true]
            have : (routedArrivals ω.1 ω.2.1 n : ℝ) ≤ (totalArrival ω.1 : ℝ) := by
              exact_mod_cast routed_le_tot ω.1 ω.2.1 n
            have : (unusedService s.2.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 n : ℝ) ≤
                (ω.2.2.1 n : ℝ) := by
              exact_mod_cast unusedService_le_service _ _ _ _
            have hq : |(nextQueue s.2.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 n : ℝ) - (s.2.1 n : ℝ)| ≤
                (totalArrival ω.1 : ℝ) + (ω.2.2.1 n : ℝ) := by
              rw [nextQueue_cast_eq, abs_le]; constructor <;> linarith
                [(Nat.cast_nonneg (routedArrivals ω.1 ω.2.1 n) : (0 : ℝ) ≤ _),
                 (Nat.cast_nonneg (unusedService s.2.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 n) :
                  (0 : ℝ) ≤ _)]
            linarith [abs_sub_le (nextQueue s.2.1 (routedArrivals ω.1 ω.2.1) ω.2.2.1 n : ℝ)
              (s.2.1 n : ℝ) (s.2.2 m n : ℝ)]
          · simp only [g, hsn, hu, Bool.false_eq_true, ↓reduceIte]; positivity
  rw [int_c_add has, integral_add ha_i hs_i, ha_e, hs_e] at hm
  have hsl : sys.totalArrivalMean ≤ sys.totalServiceMean := by
    rw [sys.slack_def] at hslack; linarith
  linarith [servMean_le_tot sys n]

/-- Negative spread bound on the all-updated event `mask = ⊤` at step `r + 2` whenever
`N (1 - p)^r ≤ 1 / 2`. -/
theorem integral_augKernel_estSpread_le {M N : ℕ} [NeZero N] (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (hslack : 0 ≤ sys.slack) {p : ℝ}
    (hp : HasUniformUpdateProb sys pol p) (m : Fin M) (z : LEDState M N) (r : ℕ)
    (hr_le : (N : ℝ) * (1 - p) ^ r ≤ 1 / 2) :
    (∫ s', (if s'.1 = ⊤ then (queueMin (s'.2.2 m) : ℝ) - (queueMax (s'.2.2 m) : ℝ) else 0)
        ∂(((augKernel sys pol m) ^ (r + 2)) (fun _ ↦ false, z))) ≤
      -(p ^ 2 / Real.sqrt (N : ℝ)) * ((1 / 2) * ‖queuePerp z.1‖ - (1 + (N : ℝ)) * (r : ℝ) *
        perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂) + 4 * sys.totalServiceMean := by
  let κ := ledKernel sys pol; let κ_a := augKernel sys pol m
  let pSC := perpStepConst N sys.θ₁ sys.D₁ sys.θ₂ sys.D₂
  let g₂ : (Fin N → Bool) × LEDState M N → ℝ :=
    fun s' ↦ if s'.1 = ⊤ then (queueMin (s'.2.2 m) : ℝ) - (queueMax (s'.2.2 m) : ℝ) else 0
  have hint_g2 (t : ℕ) (s : (Fin N → Bool) × LEDState M N) :=
    integrable_augKernel_ite sys pol m (fun b ↦ b = ⊤)
      (fun w ↦ (queueMin (w.2 m) : ℝ) - (queueMax (w.2 m) : ℝ))
      zero_le_one (abs_estSpread_le_ledStateL1 m) t s
  have h2_step (s_r : (Fin N → Bool) × LEDState M N) : (∫ s', g₂ s' ∂((κ_a ^ 2) s_r)) ≤
      -(p ^ 2 / Real.sqrt (N : ℝ)) * (if s_r.1 = ⊤ then ‖queuePerp s_r.2.1‖ else 0) +
        4 * sys.totalServiceMean := by
    by_cases htop : s_r.1 = ⊤
    · simp only [htop, ↓reduceIte]
      have htop_k (w : LEDState M N) : κ_a (⊤, w) = (κ w).map (Prod.mk ⊤) := by
        dsimp only [κ_a, κ]; rw [augKernel_def, Kernel.ofPMF_apply, augStepPMF_def,
          ← PMF.toMeasure_map _ _ Measurable.of_discrete, ledKernel_apply,
          Measure.map_map Measurable.of_discrete Measurable.of_discrete]; congr 1
      have hpa2 : κ_a ^ 2 = κ_a ∘ₖ κ_a := by rw [pow_two]; rfl
      have hpk2 : κ ^ 2 = κ ∘ₖ κ := by rw [pow_two]; rfl
      have hrew : (∫ s', g₂ s' ∂((κ_a ^ 2) s_r)) =
          ∫ z₂, ((queueMin (z₂.2 m) : ℝ) - (queueMax (z₂.2 m) : ℝ)) ∂((κ ^ 2) s_r.2) := by
        rw [hpa2, Kernel.integral_comp (hpa2 ▸ hint_g2 2 s_r), hpk2,
          Kernel.integral_comp (hpk2 ▸
            integrable_of_abs_le_ledStateL1 sys pol (abs_estSpread_le_ledStateL1 m) 2 s_r.2),
          show s_r = (⊤, s_r.2) from Prod.ext htop rfl, htop_k s_r.2, integral_map dAM dASM]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          dsimp only; rw [htop_k w, integral_map dAM dASM]
          exact integral_congr_ae (ae_of_all _ fun z₂ ↦ by simp [g₂]))
      rw [hrew]; exact two_step_estSpread_le sys pol hslack hp m s_r.2
    · simp only [htop, ↓reduceIte, mul_zero, zero_add]
      exact (integral_nonpos_of_ae (ae_of_all _ fun s' ↦ by
        dsimp [g₂]; split_ifs
        · exact sub_nonpos.mpr (Nat.cast_le.mpr (queueMin_le_queueMax _))
        · rfl)).trans (mul_nonneg (by norm_num) sys.totalServiceMean_pos.le)
  have hpa : κ_a ^ (r + 2) = (κ_a ^ 2) ∘ₖ (κ_a ^ r) := by
    rw [show r + 2 = 2 + r by omega, pow_add]; rfl
  have hint_all := hint_g2 (r + 2) (fun _ ↦ false, z)
  have hint_r := integrable_augKernel_ite sys pol m (fun b ↦ b = ⊤) (fun w ↦ ‖queuePerp w.1‖)
    zero_le_one norm_queuePerp_le_ledStateL1 r (fun _ ↦ false, z)
  have htop_le : (∫ s', g₂ s' ∂((κ_a ^ (r + 2)) (fun _ ↦ false, z))) ≤
      -(p ^ 2 / Real.sqrt (N : ℝ)) * (∫ s_r, (if s_r.1 = ⊤ then ‖queuePerp s_r.2.1‖ else 0)
        ∂((κ_a ^ r) (fun _ ↦ false, z))) + 4 * sys.totalServiceMean := by
    rw [hpa, Kernel.integral_comp (hpa ▸ hint_all)]
    have hm := integral_mono (hpa ▸ hint_all).integral_comp
      (iAdd (hint_r.const_mul (-(p ^ 2 / Real.sqrt (N : ℝ)))) (integrable_const _)) h2_step
    rwa [int_add_c (hint_r.const_mul _) _, integral_const_mul] at hm
  have hdec : (∫ s_r, ‖queuePerp s_r.2.1‖ ∂((κ_a ^ r) (fun _ ↦ false, z))) =
      (∫ s_r, (if s_r.1 = ⊤ then ‖queuePerp s_r.2.1‖ else 0) ∂((κ_a ^ r) (fun _ ↦ false, z))) +
      (∫ s_r, (if s_r.1 ≠ ⊤ then ‖queuePerp s_r.2.1‖ else 0) ∂((κ_a ^ r) (fun _ ↦ false, z))) := by
    rw [← integral_add hint_r (integrable_augKernel_ite sys pol m (fun b ↦ b ≠ ⊤)
      (fun w ↦ ‖queuePerp w.1‖) zero_le_one norm_queuePerp_le_ledStateL1 r (fun _ ↦ false, z))]
    exact integral_congr_ae (ae_of_all _ fun s_r ↦ by
      dsimp only [Pi.add_apply]; split_ifs <;> simp_all)
  have heq_r := integral_augKernel_snd sys pol m r (fun _ ↦ false, z) (fun w ↦ ‖queuePerp w.1‖)
  have hlo := (integral_norm_queuePerp_pow_bounds sys pol z r).1
  have hnot := integral_augKernel_notUniv_norm_le sys pol hp m z r
  have hlow_aug : (1 / 2) * ‖queuePerp z.1‖ - (1 + (N : ℝ)) * (r : ℝ) * pSC ≤
      ∫ s_r, (if s_r.1 = ⊤ then ‖queuePerp s_r.2.1‖ else 0) ∂((κ_a ^ r) (fun _ ↦ false, z)) := by
    have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - (N : ℝ) * (1 - p) ^ r by linarith)
      (norm_nonneg (queuePerp z.1))
    linarith
  have := mul_le_mul_of_nonpos_left hlow_aug
    (neg_nonpos.mpr (by positivity : 0 ≤ p ^ 2 / Real.sqrt (N : ℝ)))
  dsimp only [g₂] at htop_le; linarith

end RestrictedAndAugmented

end Papers.arxiv_2002_08908
