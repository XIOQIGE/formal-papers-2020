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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Counterexample to Lemma 4 with Constant `3 μ_Σ^2 p^2` (`README.md#formalization-notes`)

Explicit `M = 1, N = 2` load-balancing system `erratumNegDriftSys` with L-JSQ + Pull-Update
policy `erratumNegDriftPol` and reachable state `erratumNegDriftState` demonstrating that the
constant `C = 3 μ_Σ^2 p^2` stated in Lemma 4 (`proof.tex:254`, `appendix.tex:117`) is violated
under all standing paper assumptions (`LHS = 0 > -13 / 10^12 = RHS`), motivating the sharp repair
`C = 4 μ_Σ^2` proved in `lem_neg_drift`.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2002_08908

section NegDriftErratum

private noncomputable abbrev slotM {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) := (slotSamplePMF sys pol z).toMeasure

private lemma routed_le_tot {M N : ℕ} (arr : Fin M → ℕ) (dest : Fin M → Fin N) (n : Fin N) :
    routedArrivals arr dest n ≤ totalArrival arr :=
  sum_routedArrivals arr dest ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ n)

private lemma null_of_singleton {α : Type*} [MeasurableSpace α] [Countable α] {μ : Measure α}
    {S : Set α} (h : ∀ x ∈ S, μ {x} = 0) : μ S = 0 := by
  rw [← Set.biUnion_of_singleton S, measure_biUnion_null_iff (Set.to_countable _)]; exact h

/-- Explicit `M = 1, N = 2` load-balancing system witnessing `README.md#formalization-notes` Item 4:
arrivals are
`fun _ ↦ 1` w.p. `1/100` (`0` w.p. `99/100`), services are `100` w.p. `1/10000` (`0` w.p.
`9999/10000`). -/
noncomputable def erratumNegDriftSys : LoadBalancingSystem 1 2 where
  arrLaw := (coinPMF (1 / 100)).map fun b ↦ if b then (fun _ ↦ 1) else 0
  servLaw := fun _ ↦ (coinPMF (1 / 10000)).map fun b ↦ if b then 100 else 0
  hZeroArr := by
    rw [PMF.map_apply]; refine lt_of_lt_of_le ?_ (le_tsum _ false); simp [coinPMF_apply]; norm_num
  p₀ := 1 / 100; hp₀ := by norm_num
  hArrPos := fun m ↦ by
    rcases Fin.eq_zero m with rfl
    have hne : (0 : Fin 1 → ℕ) ≠ (fun _ ↦ 1) := fun h ↦ by have := congrFun h 0; simp at this
    have h1 := coinPMF_map_measureReal_singleton (1 / 100)
      (fun b ↦ if b then (fun _ : Fin 1 ↦ 1) else 0) (fun _ ↦ 1)
    simp only [reduceIte, Bool.false_eq_true, hne, ↓reduceIte, add_zero] at h1
    exact h1.symm.le.trans
      (measureReal_mono (fun a ha ↦ by subst ha; norm_num) (measure_ne_top _ _))
  θ₁ := 1; θ₂ := 1 / 100; D₁ := 3; D₂ := 3; hθ₁ := by norm_num
  hθ₂ := by norm_num
  hLightArr := by
    have hi := integral_coinPMF_map (1 / 100) (fun b ↦ if b then (fun _ : Fin 1 ↦ 1) else 0)
      (fun a ↦ Real.exp (1 * (totalArrival a : ℝ)))
    refine ⟨hi.1, hi.2.le.trans ?_⟩; have hexp := Real.exp_one_lt_d9.le
    simp only [reduceIte, Bool.false_eq_true, totalArrival_def, Fin.sum_univ_one, Pi.zero_apply,
      Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, Real.exp_zero] at *; linarith
  hLightServ := fun _ ↦ by
    have hi := integral_coinPMF_map (1 / 10000) (fun b ↦ if b then (100 : ℕ) else 0)
      (fun s ↦ Real.exp ((1 / 100 : ℝ) * (s : ℝ)))
    refine ⟨hi.1, hi.2.le.trans ?_⟩; have hexp := Real.exp_one_lt_d9.le
    simp only [reduceIte, Bool.false_eq_true, Nat.cast_ofNat, Nat.cast_zero, mul_zero,
      Real.exp_zero] at *; norm_num at *; linarith
  hServMeanPos := fun _ ↦ by
    rw [(integral_coinPMF_map (1 / 10000)
      (fun b ↦ if b then (100 : ℕ) else 0) (fun s : ℕ ↦ (s : ℝ))).2]
    norm_num

/-- Explicit L-JSQ + Pull-Update policy on `M = 1, N = 2` for the Lemma 4 counterexample. -/
noncomputable def erratumNegDriftPol : LEDPolicy 1 2 where
  dispatch := ⟨fun _ est ↦ PMF.pure (if est 0 ≤ est 1 then (0 : Fin 2) else 1)⟩
  update := ⟨fun _ _ _ serv ↦ PMF.pure (fun _ n ↦ decide (0 < serv n))⟩

/-- Definitional expansion of `erratumNegDriftPol`. -/
lemma erratumNegDriftPol_def : erratumNegDriftPol =
    { dispatch := ⟨fun _ est ↦ PMF.pure (if est 0 ≤ est 1 then (0 : Fin 2) else 1)⟩
      update := ⟨fun _ _ _ serv ↦ PMF.pure (fun _ n ↦ decide (0 < serv n))⟩ } := by rfl

/-- Initial state `z = (![1, 0], 0)` reachable in 1 step under `erratumNegDriftSys`. -/
def erratumNegDriftState : LEDState 1 2 := (fun n ↦ if n = 0 then 1 else 0, 0)

/-- Definitional expansion of `erratumNegDriftState`. -/
lemma erratumNegDriftState_def :
    erratumNegDriftState = (fun n ↦ if n = 0 then 1 else 0, 0) := by rfl

private noncomputable abbrev eSys := erratumNegDriftSys
private noncomputable abbrev ePol := erratumNegDriftPol
private abbrev eZ₀ := erratumNegDriftState

private lemma erratum_slot_supp (z' : LEDState 1 2) (ω : SlotSample 1 2)
    (hω : ω ∈ (slotSamplePMF eSys ePol z').support) :
    totalArrival ω.1 ≤ 1 ∧ (∀ n : Fin 2, ω.2.2.1 n = 0 ∨ ω.2.2.1 n = 100) ∧
      ω.2.2.2 = fun _ n ↦ decide (0 < ω.2.2.1 n) := by
  simp only [slotSamplePMF_def, slotExogPMF_def, PMF.support_bind, PMF.support_map,
    Set.mem_iUnion, Set.mem_image] at hω
  rcases hω with ⟨_, ⟨a, ha, d, -, s, hs, rfl⟩, u, hu, rfl⟩
  simp only [erratumNegDriftPol_def, PMF.support_pure, Set.mem_singleton_iff] at hu; subst hu
  refine ⟨?_, fun n ↦ ?_, rfl⟩
  · rcases (PMF.mem_support_map_iff _ _ _).mp ha with ⟨b, -, rfl⟩
    cases b <;> simp [totalArrival_def]
  · have hn := (PMF.pi_apply eSys.servLaw s) ▸ (PMF.mem_support_iff _ _).mp hs
    rw [prod_ne_zero_iff] at hn
    rcases (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr (hn n (mem_univ n)))
      with ⟨b, -, hb⟩; cases b <;> simp [← hb]

/-- Counterexample to Lemma 4 (`proof.tex:254`, `appendix.tex:117`) with constant `3 μ_Σ^2 p^2`
on `M = 1, N = 2` at reachable state `erratumNegDriftState` (`LHS = 0 > -13 / 10^12`). -/
theorem erratumNegDrift_counterexample :
    0 ≤ erratumNegDriftSys.slack ∧
      erratumNegDriftPol.dispatch.IsDeltaTilted erratumNegDriftSys.serviceMean (1 / 2) ∧
      HasUniformUpdateProb erratumNegDriftSys erratumNegDriftPol (1 / 10000) ∧
      erratumNegDriftState ∈ ReachableSet erratumNegDriftSys erratumNegDriftPol ∧
      -(erratumNegDriftSys.totalArrivalMean * (1 / 2) * (1 / 10000 : ℝ) ^ 2 / Real.sqrt 2) *
          ‖queuePerp erratumNegDriftState.1‖ +
        3 * erratumNegDriftSys.totalServiceMean ^ 2 * (1 / 10000 : ℝ) ^ 2 <
        ∑ t ∈ Finset.range 3,
          (∫ z_t, (∑ n : Fin 2, ∑ m : Fin 1, ((z_t.2 m n : ℝ) - queueAvg (z_t.2 m)) *
            dispatchBeta erratumNegDriftSys.serviceMean erratumNegDriftPol.dispatch
              m (z_t.2 m) n * erratumNegDriftSys.arrivalMean m)
            ∂(((ledKernel erratumNegDriftSys erratumNegDriftPol) ^ t) erratumNegDriftState)) := by
  have hlam : eSys.totalArrivalMean = 1 / 100 := by
    rw [LoadBalancingSystem.totalArrivalMean_def]
    change (∫ a, (totalArrival a : ℝ) ∂((coinPMF (1 / 100)).map _).toMeasure) = 1 / 100
    rw [(integral_coinPMF_map (1 / 100) _ _).2]; simp [totalArrival_def]
  have hserv (n : Fin 2) : eSys.serviceMean n = 1 / 100 := by
    rw [LoadBalancingSystem.serviceMean_def]
    change (∫ s : ℕ, (s : ℝ) ∂((coinPMF (1 / 10000)).map _).toMeasure) = 1 / 100
    rw [(integral_coinPMF_map (1 / 10000) _ _).2]; norm_num
  have hmu : eSys.totalServiceMean = 1 / 50 := by
    rw [LoadBalancingSystem.totalServiceMean_def, Fin.sum_univ_two, hserv 0, hserv 1]; norm_num
  have hslack : 0 ≤ eSys.slack := by rw [LoadBalancingSystem.slack_def, hmu, hlam]; norm_num
  have hδ : ePol.dispatch.IsDeltaTilted eSys.serviceMean (1 / 2) := by
    rw [DispatchStrategy.isDeltaTilted_iff]; intro m; rcases Fin.eq_zero m with rfl
    rw [DispatchStrategy.isDeltaTiltedAt_iff]; refine ⟨by norm_num, fun est ↦ ?_⟩
    let σ : Equiv.Perm (Fin 2) := if est 0 ≤ est 1 then Equiv.refl _ else Equiv.swap 0 1
    have hb (k : Fin 2) : dispatchBeta eSys.serviceMean ePol.dispatch 0 est (σ k) =
        if k = 0 then 1 / 2 else -(1 / 2) := by
      dsimp only [ePol]
      rw [dispatchBeta_def, DispatchStrategy.routeProb_def, erratumNegDriftPol_def,
        ← eSys.totalServiceMean_def, hmu]
      by_cases h : est 0 ≤ est 1 <;> fin_cases k <;> simp [σ, h, hserv] <;> norm_num
    refine ⟨σ, isEstSortingPerm_iff.mpr fun i j hij ↦ ?_,
      ⟨1, le_rfl, fun n hn ↦ ?_, fun n hn ↦ ?_⟩, fun _ ↦ ?_⟩
    · by_cases h : est 0 ≤ est 1 <;> fin_cases i <;> fin_cases j <;> simp [σ, h] at hij ⊢; omega
    · fin_cases n
      · change 0 ≤ dispatchPref _ _ _ _ _ 0; rw [dispatchPref_def, hb 0]; norm_num
      · exact absurd hn (by decide)
    · fin_cases n
      · exact absurd hn (by decide)
      · change dispatchPref _ _ _ _ _ 1 ≤ 0; rw [dispatchPref_def, hb 1]; norm_num
    · change 1 / 2 ≤ dispatchPref _ _ _ _ _ 0 ∧ dispatchPref _ _ _ _ _ 1 ≤ -(1 / 2)
      rw [dispatchPref_def, dispatchPref_def, hb 0, hb 1]; norm_num
  have hp : HasUniformUpdateProb eSys ePol (1 / 10000) := by
    rw [hasUniformUpdateProb_iff]; refine ⟨by norm_num, fun z m n ↦ ?_⟩
    rcases Fin.eq_zero m with rfl; rw [updateProb_def]
    let μ := slotM eSys ePol z
    let Es : Set (SlotSample 1 2) := {ω | ω.2.2.1 n = 100}
    let Eu : Set (SlotSample 1 2) := {ω | ω.2.2.2 0 n = true}
    have h0 : μ (Es \ Eu) = 0 := null_of_singleton fun ω hω ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; by_contra hne
      have ⟨_, _, hu⟩ := erratum_slot_supp z ω ((PMF.mem_support_iff _ _).mpr hne)
      change ω.2.2.1 n = 100 ∧ ¬ω.2.2.2 0 n = true at hω
      exact hω.2 (by rw [hu]; exact decide_eq_true (by omega))
    have hle : μ.real Es ≤ μ.real Eu := ENNReal.toReal_mono (measure_ne_top μ _)
      (((measure_mono (μ := μ) fun x hx ↦ by by_cases h : x ∈ Eu <;> simp [hx, h]).trans
        (measure_union_le Eu (Es \ Eu))).trans_eq (by rw [h0, add_zero]))
    have hmp := (measurePreserving_eval_pmfPi eSys.servLaw n).comp
      (measurePreserving_serv_slotSample eSys ePol z)
    have hserv_eq : μ.real Es = (eSys.servLaw n).toMeasure.real {100} := by
      rw [Measure.real_def, Measure.real_def,
        ← hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]; rfl
    have hpt := coinPMF_map_measureReal_singleton (1 / 10000)
      (fun b ↦ if b then (100 : ℕ) else 0) 100
    change (eSys.servLaw n).toMeasure.real {100} = _ at hpt; norm_num at hpt; linarith
  have hreach : eZ₀ ∈ ReachableSet eSys ePol := by
    rw [mem_reachableSet_iff]; let ω : SlotSample 1 2 := (fun _ ↦ 1, 0, 0, fun _ _ ↦ false)
    have hω : 0 < slotSamplePMF eSys ePol (initLEDState 1 2) ω := by
      refine pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp ?_)
      simp only [slotSamplePMF_def, slotExogPMF_def, PMF.support_bind, PMF.support_map,
        Set.mem_iUnion, Set.mem_image]
      refine ⟨(fun _ ↦ 1, 0, 0), ⟨fun _ ↦ 1, (PMF.mem_support_map_iff _ _ _).mpr
        ⟨true, by simp [coinPMF_apply], rfl⟩, 0, ?_, 0, ?_, rfl⟩, fun _ _ ↦ false, ?_, rfl⟩
      · rw [PMF.mem_support_iff, PMF.pi_apply, Fin.prod_univ_one]
        simp [initLEDState_def, erratumNegDriftPol_def]
      · rw [PMF.mem_support_iff, PMF.pi_apply, Fin.prod_univ_two]
        have hs0 : eSys.servLaw 0 0 ≠ 0 := by
          change ((coinPMF _ _ _).map _) 0 ≠ 0
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp [coinPMF_apply]; norm_num
        exact mul_ne_zero hs0 hs0
      · simp [erratumNegDriftPol_def]
    refine Kernel.reaches_of_pos ?_
    rw [ledKernel_apply, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    exact lt_of_lt_of_le (by rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)])
      (measure_mono (Set.singleton_subset_iff.mpr (by
        ext n <;> fin_cases n <;> simp [slotNextState_def, initLEDState_def,
          erratumNegDriftState_def, ω, nextQueue_apply, routedArrivals_def])))
  have hgood (k : ℕ) (hk : k ≤ 2) (z' : LEDState 1 2) (hq : ∀ n : Fin 2, z'.1 n ≤ k)
      (hest : z'.2 0 = 0) : ∀ᵐ z'' ∂(ledKernel eSys ePol z'),
        (∀ n : Fin 2, z''.1 n ≤ k + 1) ∧ z''.2 0 = 0 := by
    rw [ae_iff, ledKernel_apply, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    refine null_of_singleton fun ω hω ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; by_contra hne
    have ⟨_, hs_cases, hu⟩ := erratum_slot_supp z' ω ((PMF.mem_support_iff _ _).mpr hne)
    apply hω; refine ⟨fun n ↦ ?_, ?_⟩
    · simp only [slotNextState_def, nextQueue_apply]
      have := hq n; have := routed_le_tot ω.1 ω.2.1 n; omega
    · ext n; simp only [slotNextState_def, hu, Pi.zero_apply]
      rcases hs_cases n with hs0 | hs100
      · simp only [hs0, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact congrFun hest n
      · simp only [hs100, show 0 < 100 by decide, decide_true, ↓reduceIte, nextQueue_apply]
        have := hq n; have := routed_le_tot ω.1 ω.2.1 n; omega
  have hae0 : ∀ᵐ z_t ∂(((ledKernel eSys ePol) ^ 0) eZ₀), z_t.2 0 = 0 := by
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, ae_dirac_eq]; rfl
  have hae1 : ∀ᵐ z_t ∂(((ledKernel eSys ePol) ^ 1) eZ₀),
      (∀ n : Fin 2, z_t.1 n ≤ 2) ∧ z_t.2 0 = 0 := by
    rw [pow_one]; exact hgood 1 (by omega) eZ₀ (fun n ↦ by fin_cases n <;> decide) rfl
  have hae2 : ∀ᵐ z_t ∂(((ledKernel eSys ePol) ^ 2) eZ₀), z_t.2 0 = 0 := by
    have hp2 : ledKernel eSys ePol ^ 2 = ledKernel eSys ePol ∘ₖ (ledKernel eSys ePol ^ 1) := by
      rw [pow_succ']; rfl
    rw [hp2, ae_iff, Kernel.comp_apply' _ _ _ MeasurableSet.of_discrete,
      lintegral_eq_zero_iff (Kernel.measurable_coe _ MeasurableSet.of_discrete)]
    filter_upwards [hae1] with z₁ ⟨hq1, hest1⟩
    exact ae_iff.mp ((hgood 2 le_rfl z₁ hq1 hest1).mono fun _ h ↦ h.2)
  let g_err : LEDState 1 2 → ℝ := fun z_t ↦ ∑ n : Fin 2, ∑ m : Fin 1, ((z_t.2 m n : ℝ) -
    queueAvg (z_t.2 m)) * dispatchBeta eSys.serviceMean ePol.dispatch m (z_t.2 m) n *
    eSys.arrivalMean m
  have hzero (t : ℕ) (ht : ∀ᵐ z_t ∂(((ledKernel eSys ePol) ^ t) eZ₀), z_t.2 0 = 0) :
      (∫ z_t, g_err z_t ∂(((ledKernel eSys ePol) ^ t) eZ₀)) = 0 := by
    have h0 : (∫ z_t, g_err z_t ∂(((ledKernel eSys ePol) ^ t) eZ₀)) =
        ∫ _, (0 : ℝ) ∂(((ledKernel eSys ePol) ^ t) eZ₀) :=
      integral_congr_ae (ht.mono fun z_t hz_t ↦ by
        simp [g_err, Fin.sum_univ_two, hz_t, queueAvg_def, queueL1_def])
    rw [h0, integral_zero]
  have hnorm : ‖queuePerp eZ₀.1‖ = 1 / Real.sqrt 2 := by
    have hsq : ‖queuePerp eZ₀.1‖ ^ 2 = 1 / 2 := by
      rw [norm_sq_eq_sum, Fin.sum_univ_two]
      simp [erratumNegDriftState_def, queuePerp_apply, queueAvg_def, queueL1_def]; norm_num
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg (queuePerp eZ₀.1), show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]
  have hlhs : (∑ t ∈ Finset.range 3, ∫ z_t, g_err z_t ∂(((ledKernel eSys ePol) ^ t) eZ₀)) = 0 := by
    rw [sum_range_succ, sum_range_succ, sum_range_one, hzero 0 hae0,
      hzero 1 (hae1.mono fun _ h ↦ h.2), hzero 2 hae2]; norm_num
  refine ⟨hslack, hδ, hp, hreach, ?_⟩
  change _ < ∑ t ∈ Finset.range 3, ∫ z_t, g_err z_t ∂(((ledKernel eSys ePol) ^ t) eZ₀)
  rw [hlhs, hlam, hmu, hnorm]
  have hr2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc -((1 / 100 : ℝ) * (1 / 2) * (1 / 10000) ^ 2 / Real.sqrt 2) * (1 / Real.sqrt 2) +
        3 * (1 / 50) ^ 2 * (1 / 10000) ^ 2
      = -((1 / 100 : ℝ) * (1 / 2) * (1 / 10000) ^ 2) / (Real.sqrt 2 * Real.sqrt 2) +
          3 * (1 / 50) ^ 2 * (1 / 10000) ^ 2 := by ring
    _ = -13 / 10 ^ 12 := by rw [hr2]; norm_num
    _ < 0 := by norm_num

end NegDriftErratum

end Papers.arxiv_2002_08908
