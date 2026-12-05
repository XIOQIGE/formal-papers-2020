module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartika Singh, Veeraruna Kavitha,
   "Asymmetric Information Acquisition Games", arXiv:2009.02053v1,
   https://arxiv.org/abs/2009.02053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_02053.ContactTime
public import PaperLib.Optimization.GameTheory.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# Trajectory Evolution, Full-Game Expected Utility, and Equilibrium Formulation

This module formalizes the stochastic trajectory evolution and full-game strategic payoff for
`arXiv:2009.02053v1`.

## Main declarations

- `stageZeroContact`, `decisionStateProcess`, `measurable_decisionStateProcess`: sequential
  decision state trajectory $z_k^i(\omega) = (l_k^i(\omega), \tau_{k-1}^i(\omega))$ driven by
  independent exponential clocks on `GameSampleSpace`.
- `realizedStagePayoff`, `acquisitionGamePayoff`, `acquisitionGamePayoff_eq_sum_stageUtility`:
  pathwise stage rewards/efforts and the Fubini disintegration identity equating the full-game
  expected utility $\phi^i(\pi^i, \pi^j)$ to the sum of conditional stage expected utilities.
- `IsFullGameBestResponse`, `IsFullGameNashEquilibrium`: constrained best responses and pure Nash
  equilibria on `admissibleStrategySet` via `GameTheory.IsBestResponseOn` and
  `GameTheory.IsNashEquilibriumOn`.

## Source correspondence

- `CDC_Partial_2M_Locks.tex` Section 2 (Eq. (1), `CDC_Partial_2M_Locks.tex:162-165`, and Eq. (7),
  `CDC_Partial_2M_Locks.tex:222-225`): trajectory payoff, disintegration into stage expected
  utilities, best responses, and pure Nash equilibria.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### Section 5: Trajectory Evolution, Full-Game Utility, and Nash Equilibrium -/

/-- Stage-0 (first lock) contact epoch for player `m` under strategy profile `π`. -/
noncomputable def stageZeroContact (p : AcquisitionGameParams) (m : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (ω : GameSampleSpace p.numPlayers p.numLocks) : ℝ :=
  if h0 : 0 < p.numLocks then
    contactTime p.horizon 0 (π m ⟨0, h0⟩ initialState) (ω (m, ⟨0, h0⟩))
  else
    p.horizon + 1

/-- Decision state $z_k^i(\omega) = (l_k^i(\omega), \tau_{k-1}^i(\omega))$ of player `i`
entering stage `k : ℕ` (`k = 0` is `initialState`, `k + 1` is the state after lock `k`). -/
noncomputable def decisionStateProcess (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    ℕ → GameSampleSpace p.numPlayers p.numLocks → DecisionState
  | 0, _ => initialState
  | 1, ω =>
    let τ₀ := stageZeroContact p i π ω
    let ok₀ := decide (τ₀ ≤ p.horizon ∧
      ∀ m ∈ Finset.univ.erase i, τ₀ < stageZeroContact p m π ω)
    ⟨ok₀, τ₀⟩
  | k + 2, ω =>
    let prev := decisionStateProcess p i π (k + 1) ω
    if hk : k + 1 < p.numLocks then
      if prev.successful ∧ 0 ≤ prev.prevContact ∧ prev.prevContact ≤ p.horizon then
        let τ := contactTime p.horizon prev.prevContact
          (π i ⟨k + 1, hk⟩ prev) (ω (i, ⟨k + 1, hk⟩))
        ⟨decide (τ ≤ p.horizon), τ⟩
      else
        ⟨false, p.horizon + 1⟩
    else
      ⟨false, p.horizon + 1⟩

/-- Definitional unfolding of `stageZeroContact`. -/
theorem stageZeroContact_def (p : AcquisitionGameParams) (m : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (ω : GameSampleSpace p.numPlayers p.numLocks) :
    stageZeroContact p m π ω =
      if h0 : 0 < p.numLocks then
        contactTime p.horizon 0 (π m ⟨0, h0⟩ initialState) (ω (m, ⟨0, h0⟩))
      else
        p.horizon + 1 :=
  rfl

@[simp]
theorem decisionStateProcess_zero (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (ω : GameSampleSpace p.numPlayers p.numLocks) :
    decisionStateProcess p i π 0 ω = initialState :=
  rfl

/-- Definitional unfolding of `decisionStateProcess` at stage `1`. -/
theorem decisionStateProcess_one (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (ω : GameSampleSpace p.numPlayers p.numLocks) :
    decisionStateProcess p i π 1 ω =
      let τ₀ := stageZeroContact p i π ω
      let ok₀ := decide (τ₀ ≤ p.horizon ∧
        ∀ m ∈ Finset.univ.erase i, τ₀ < stageZeroContact p m π ω)
      ⟨ok₀, τ₀⟩ :=
  rfl

theorem decisionStateProcess_bounds {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (k : ℕ) (ω : GameSampleSpace p.numPlayers p.numLocks) :
    0 ≤ (decisionStateProcess p i π k ω).prevContact ∧
      (decisionStateProcess p i π k ω).prevContact ≤ p.horizon + 1 ∧
      ((decisionStateProcess p i π k ω).successful = true →
        (decisionStateProcess p i π k ω).prevContact ≤ p.horizon) := by
  induction k with
  | zero =>
    simp [hp.horizon_nonneg]
    linarith [hp.horizon_nonneg]
  | succ k ih =>
    cases k with
    | zero =>
      dsimp only [decisionStateProcess, stageZeroContact]
      split_ifs with h0
      · refine ⟨contactTime_ge_of_nonneg hp.horizon_nonneg _,
          contactTime_le_horizon_add_one hp.horizon_nonneg _, fun hok ↦ ?_⟩
        simpa using (of_decide_eq_true hok).1
      · exact ⟨by linarith [hp.horizon_nonneg], le_rfl,
          fun hok ↦ by linarith [(of_decide_eq_true hok).1]⟩
    | succ k =>
      dsimp only [decisionStateProcess]
      split_ifs with hk hok
      · refine ⟨hok.2.1.trans (contactTime_ge_of_nonneg hok.2.2 _),
          contactTime_le_horizon_add_one hok.2.2 _, fun hdec ↦ of_decide_eq_true hdec⟩
      · exact ⟨by linarith [hp.horizon_nonneg], le_rfl, fun h ↦ absurd h (by decide)⟩
      · exact ⟨by linarith [hp.horizon_nonneg], le_rfl, fun h ↦ absurd h (by decide)⟩

theorem decisionStateProcess_prevContact_nonneg {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) (k : ℕ)
    (ω : GameSampleSpace p.numPlayers p.numLocks) :
    0 ≤ (decisionStateProcess p i π k ω).prevContact :=
  (decisionStateProcess_bounds hp i π k ω).1

theorem decisionStateProcess_prevContact_le_of_successful {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) (k : ℕ)
    (ω : GameSampleSpace p.numPlayers p.numLocks)
    (hsuc : (decisionStateProcess p i π k ω).successful = true) :
    (decisionStateProcess p i π k ω).prevContact ≤ p.horizon :=
  (decisionStateProcess_bounds hp i π k ω).2.2 hsuc

theorem decisionStateProcess_succ_succ_eq {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    {k : ℕ} (hk : k + 1 < p.numLocks) (ω : GameSampleSpace p.numPlayers p.numLocks) :
    decisionStateProcess p i π (k + 2) ω =
      if (decisionStateProcess p i π (k + 1) ω).successful then
        let prev := decisionStateProcess p i π (k + 1) ω
        let τ := contactTime p.horizon prev.prevContact
          (π i ⟨k + 1, hk⟩ prev) (ω (i, ⟨k + 1, hk⟩))
        ⟨decide (τ ≤ p.horizon), τ⟩
      else
        ⟨false, p.horizon + 1⟩ := by
  dsimp only [decisionStateProcess]
  rw [dite_eq_left hk]
  by_cases hsuc : (decisionStateProcess p i π (k + 1) ω).successful = true
  · have hb := decisionStateProcess_bounds hp i π (k + 1) ω
    rw [ite_eq_left ⟨hsuc, hb.1, hb.2.2 hsuc⟩, ite_eq_left hsuc]
  · rw [ite_eq_right (fun h ↦ hsuc h.1), ite_eq_right hsuc]

private lemma setIntegral_Icc_clamp {s u T M : ℝ} (hs0 : 0 ≤ s) (hsu : s ≤ u) (huT : u ≤ T)
    (g : ℝ → ℝ) (hg_nn : ∀ v ∈ Set.Icc s u, 0 ≤ g v) (hg_le : ∀ v ∈ Set.Icc s u, g v ≤ M) :
    (∫ v in Set.Icc 0 (T + 1), if s ≤ v ∧ v ≤ u then max 0 (min (g v) M) else 0) =
      ∫ v in s..u, g v := by
  have hind : Set.indicator (Set.Icc 0 (T + 1))
      (fun v ↦ if s ≤ v ∧ v ≤ u then max 0 (min (g v) M) else 0) =
      Set.indicator (Set.Icc s u) g := by
    ext v
    by_cases hv : v ∈ Set.Icc s u
    · have hv' : v ∈ Set.Icc 0 (T + 1) := ⟨hs0.trans hv.1, hv.2.trans (by linarith)⟩
      simp only [Set.indicator_apply, hv, hv', ↓reduceIte, ite_eq_left (And.intro hv.1 hv.2),
        min_eq_left (hg_le v hv), max_eq_right (hg_nn v hv)]
    · by_cases hv' : v ∈ Set.Icc 0 (T + 1)
      · simp only [Set.indicator_apply, hv, hv', ↓reduceIte]
        exact ite_eq_right fun h ↦ hv ⟨h.1, h.2⟩
      · simp only [Set.indicator_apply, hv, hv', ↓reduceIte]
  rw [← integral_indicator measurableSet_Icc, hind, integral_indicator measurableSet_Icc,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hsu]

private lemma measurable_clamped_contactTime {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (lock : Fin p.numLocks)
    {πi : PlayerStrategy p.numLocks} (hπ : IsAdmissibleStrategy p i πi) :
    Measurable (fun q : ℝ × ℝ ↦
      if 0 ≤ q.1 ∧ q.1 ≤ p.horizon then
        contactTime p.horizon q.1 (πi lock ⟨true, q.1⟩) q.2
      else
        p.horizon + 1) := by
  set f : ℝ → ℝ → ℝ := fun s u ↦ πi lock ⟨true, s⟩ u
  have hf_meas : Measurable (Function.uncurry f) := hπ.measurable_uncurry lock true
  set K : (ℝ × ℝ) × ℝ → ℝ := fun ((s, u), v) ↦
    if s ≤ v ∧ v ≤ u then max 0 (min (f s v) (p.maxRate i)) else 0
  have hK_meas : Measurable K := by
    have hset : MeasurableSet { r : (ℝ × ℝ) × ℝ | r.1.1 ≤ r.2 ∧ r.2 ≤ r.1.2 } := by
      rw [Set.ofPred_and]
      exact (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    have hval : Measurable (fun r : (ℝ × ℝ) × ℝ ↦
        max 0 (min (f r.1.1 r.2) (p.maxRate i))) :=
      measurable_const.max ((hf_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).min measurable_const)
    exact Measurable.ite hset hval measurable_const
  set ν : Measure ℝ := volume.restrict (Set.Icc 0 (p.horizon + 1))
  set Φ : ℝ × ℝ → ℝ := fun su ↦ ∫ v, K (su, v) ∂ν
  have hΦ_meas : Measurable Φ :=
    hK_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hΦ_eq : ∀ s u, 0 ≤ s → s ≤ u → u ≤ p.horizon →
      Φ (s, u) = cumRate (f s) s u := by
    intro s u hs0 hsu huT
    have ha := hπ.control lock ⟨true, s⟩
    rw [cumRate_def]
    exact setIntegral_Icc_clamp hs0 hsu huT (f s)
      (fun v hv ↦ ha.nonneg ⟨hv.1, hv.2.trans huT⟩)
      (fun v hv ↦ ha.le_maxRate ⟨hv.1, hv.2.trans huT⟩)
  refine measurable_of_Iio fun x ↦ ?_
  have hset_eq : { q : ℝ × ℝ | (if 0 ≤ q.1 ∧ q.1 ≤ p.horizon then
      contactTime p.horizon q.1 (f q.1) q.2 else p.horizon + 1) < x } =
      { q : ℝ × ℝ | (0 ≤ q.1 ∧ q.1 ≤ p.horizon) ∧
        ((p.horizon + 1 < x) ∨
         (p.horizon < x ∧ x ≤ p.horizon + 1 ∧ q.2 < Φ (q.1, p.horizon)) ∨
         (q.1 < x ∧ x ≤ p.horizon ∧ q.2 < Φ (q.1, x))) } ∪
      { q : ℝ × ℝ | ¬(0 ≤ q.1 ∧ q.1 ≤ p.horizon) ∧ p.horizon + 1 < x } := by
    ext ⟨s, ω⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hs : 0 ≤ s ∧ s ≤ p.horizon
    · rw [ite_eq_left hs]
      simp only [hs, true_and, not_true_eq_false, false_and, or_false]
      have ha := hπ.control lock ⟨true, s⟩
      rcases lt_or_ge (p.horizon + 1) x with hx1 | hx1
      · simp only [hx1, true_or, iff_true]
        exact (contactTime_le_horizon_add_one hs.2 _).trans_lt hx1
      · simp only [not_lt.mpr hx1, false_or]
        rcases lt_or_ge p.horizon x with hxT | hxT
        · simp only [hxT, hx1, not_le.mpr hxT, false_and, or_false, and_false, true_and]
          rw [hΦ_eq s p.horizon hs.1 hs.2 le_rfl, ← contactTime_le_horizon_iff hp hs.2 ha ω]
          by_cases hex : ∃ t ∈ Set.Icc s p.horizon, ω < cumRate (f s) s t
          · have hbdd : BddBelow { t ∈ Set.Icc s p.horizon | ω < cumRate (f s) s t } :=
              ⟨s, fun _ ht ↦ ht.1.1⟩
            have hle : contactTime p.horizon s (f s) ω ≤ p.horizon := by
              rw [contactTime_of_exists hex]
              exact (csInf_le hbdd hex.choose_spec).trans hex.choose_spec.1.2
            exact ⟨fun _ ↦ hle, fun _ ↦ hle.trans_lt hxT⟩
          · have heq1 : contactTime p.horizon s (f s) ω = p.horizon + 1 :=
              contactTime_of_not_exists hex
            rw [heq1]
            exact ⟨fun h ↦ absurd h (not_lt.mpr hx1), fun h ↦ absurd h (by linarith)⟩
        · simp only [not_lt.mpr hxT, false_and, hxT, false_or]
          by_cases hsx : s < x
          · simp only [hsx, true_and, hΦ_eq s x hs.1 hsx.le hxT]
            exact contactTime_lt_iff hp hs.2 ha ⟨hsx, hxT⟩ ω
          · simp only [hsx, false_and, iff_false, not_lt]
            exact (not_lt.mp hsx).trans (contactTime_ge_of_nonneg hs.2 _)
    · rw [ite_eq_right hs]
      simp [hs]
  change MeasurableSet { q : ℝ × ℝ | (if 0 ≤ q.1 ∧ q.1 ≤ p.horizon then
      contactTime p.horizon q.1 (f q.1) q.2 else p.horizon + 1) < x }
  rw [hset_eq]
  have ms : MeasurableSet { q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ p.horizon } := by
    rw [Set.ofPred_and]
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have m1 : MeasurableSet { q : ℝ × ℝ | (0 ≤ q.1 ∧ q.1 ≤ p.horizon) ∧
      ((p.horizon + 1 < x) ∨
       (p.horizon < x ∧ x ≤ p.horizon + 1 ∧ q.2 < Φ (q.1, p.horizon)) ∨
       (q.1 < x ∧ x ≤ p.horizon ∧ q.2 < Φ (q.1, x))) } := by
    have mb1 : MeasurableSet { q : ℝ × ℝ | q.2 < Φ (q.1, p.horizon) } :=
      measurableSet_lt measurable_snd (hΦ_meas.comp (measurable_fst.prodMk measurable_const))
    have mb2 : MeasurableSet { q : ℝ × ℝ | q.2 < Φ (q.1, x) } :=
      measurableSet_lt measurable_snd (hΦ_meas.comp (measurable_fst.prodMk measurable_const))
    rw [Set.ofPred_and]
    refine ms.inter ?_
    rw [Set.ofPred_or, Set.ofPred_or, Set.ofPred_and, Set.ofPred_and,
      Set.ofPred_and, Set.ofPred_and]
    exact (MeasurableSet.const _).union (((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter mb1)).union
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((MeasurableSet.const _).inter mb2)))
  have m2 : MeasurableSet { q : ℝ × ℝ | ¬(0 ≤ q.1 ∧ q.1 ≤ p.horizon) ∧ p.horizon + 1 < x } := by
    rw [Set.ofPred_and]; exact ms.compl.inter (MeasurableSet.const _)
  exact m1.union m2

theorem measurable_decisionStateProcess {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) (k : ℕ) :
    Measurable (fun ω ↦ (decisionStateProcess p i π k ω).successful) ∧
      Measurable (fun ω ↦ (decisionStateProcess p i π k ω).prevContact) := by
  induction k with
  | zero => exact ⟨measurable_const, measurable_const⟩
  | succ k ih =>
    cases k with
    | zero =>
      have h0 : 0 < p.numLocks := hp.numLocks_pos
      have hcoord : ∀ m, Measurable
          (fun ω : GameSampleSpace p.numPlayers p.numLocks ↦ ω (m, ⟨0, h0⟩)) :=
        fun m ↦ measurable_pi_apply _
      have hm_τ : ∀ m, Measurable (fun ω ↦ stageZeroContact p m π ω) := fun m ↦ by
        simp only [stageZeroContact, dite_eq_left h0]
        exact (measurable_contactTime p.horizon 0 _).comp (hcoord m)
      refine ⟨?_, hm_τ i⟩
      have hpred_set : MeasurableSet { ω : GameSampleSpace p.numPlayers p.numLocks |
          stageZeroContact p i π ω ≤ p.horizon ∧
          ∀ m ∈ Finset.univ.erase i, stageZeroContact p i π ω < stageZeroContact p m π ω } := by
        rw [Set.ofPred_and]
        refine (measurableSet_le (hm_τ i) measurable_const).inter ?_
        have hfin : { ω : GameSampleSpace p.numPlayers p.numLocks |
            ∀ m ∈ Finset.univ.erase i, stageZeroContact p i π ω < stageZeroContact p m π ω } =
            ⋂ m ∈ Finset.univ.erase i,
              { ω | stageZeroContact p i π ω < stageZeroContact p m π ω } := by
          ext ω; simp
        rw [hfin]
        exact Finset.measurableSet_biInter _ fun m _ ↦ measurableSet_lt (hm_τ i) (hm_τ m)
      have hpred_eq : (fun ω ↦ decide (stageZeroContact p i π ω ≤ p.horizon ∧
          ∀ m ∈ Finset.univ.erase i, stageZeroContact p i π ω < stageZeroContact p m π ω)) =
          fun ω ↦ if stageZeroContact p i π ω ≤ p.horizon ∧
            ∀ m ∈ Finset.univ.erase i, stageZeroContact p i π ω < stageZeroContact p m π ω
            then true else false := funext fun ω ↦ by
        by_cases h : stageZeroContact p i π ω ≤ p.horizon ∧
            ∀ m ∈ Finset.univ.erase i, stageZeroContact p i π ω < stageZeroContact p m π ω <;>
          simp [h]
      change Measurable (fun ω ↦ decide (stageZeroContact p i π ω ≤ p.horizon ∧
        ∀ m ∈ Finset.univ.erase i, stageZeroContact p i π ω < stageZeroContact p m π ω))
      rw [hpred_eq]
      exact Measurable.ite hpred_set measurable_const measurable_const
    | succ k =>
      dsimp only [decisionStateProcess]
      by_cases hk : k + 1 < p.numLocks
      · simp only [dite_eq_left hk]
        set condSet : Set (GameSampleSpace p.numPlayers p.numLocks) :=
          { ω | (decisionStateProcess p i π (k + 1) ω).successful ∧
            0 ≤ (decisionStateProcess p i π (k + 1) ω).prevContact ∧
            (decisionStateProcess p i π (k + 1) ω).prevContact ≤ p.horizon }
        have hcond : MeasurableSet condSet := by
          dsimp only [condSet]
          rw [Set.ofPred_and, Set.ofPred_and]
          exact (ih.1 (measurableSet_singleton true)).inter
            ((measurableSet_le measurable_const ih.2).inter
              (measurableSet_le ih.2 measurable_const))
        have hg_meas := measurable_clamped_contactTime hp i ⟨k + 1, hk⟩ (hπ i)
        have hcoord2 : Measurable
            (fun ω : GameSampleSpace p.numPlayers p.numLocks ↦ ω (i, ⟨k + 1, hk⟩)) :=
          measurable_pi_apply _
        have htrip_meas : Measurable (fun ω ↦
            (((decisionStateProcess p i π (k + 1) ω).successful,
              (decisionStateProcess p i π (k + 1) ω).prevContact),
             ω (i, ⟨k + 1, hk⟩))) :=
          (ih.1.prodMk ih.2).prodMk hcoord2
        have hg3_meas : Measurable (fun q : (Bool × ℝ) × ℝ ↦
            if q.1.1 = true then
              (if 0 ≤ q.1.2 ∧ q.1.2 ≤ p.horizon then
                contactTime p.horizon q.1.2 (π i ⟨k + 1, hk⟩ ⟨true, q.1.2⟩) q.2
              else p.horizon + 1)
            else p.horizon + 1) := by
          refine Measurable.ite
            ((measurable_fst.comp measurable_fst) (measurableSet_singleton true))
            (hg_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
            measurable_const
        have hτ_eq : (fun ω ↦
            if ω ∈ condSet then
              contactTime p.horizon (decisionStateProcess p i π (k + 1) ω).prevContact
                (π i ⟨k + 1, hk⟩ (decisionStateProcess p i π (k + 1) ω))
                (ω (i, ⟨k + 1, hk⟩))
            else p.horizon + 1) =
            (fun q : (Bool × ℝ) × ℝ ↦
              if q.1.1 = true then
                (if 0 ≤ q.1.2 ∧ q.1.2 ≤ p.horizon then
                  contactTime p.horizon q.1.2 (π i ⟨k + 1, hk⟩ ⟨true, q.1.2⟩) q.2
                else p.horizon + 1)
              else p.horizon + 1) ∘
              fun ω ↦ (((decisionStateProcess p i π (k + 1) ω).successful,
                (decisionStateProcess p i π (k + 1) ω).prevContact),
               ω (i, ⟨k + 1, hk⟩)) := by
          ext ω
          dsimp only [condSet, Function.comp_apply]
          by_cases h1 : (decisionStateProcess p i π (k + 1) ω).successful = true
          · have hprev : decisionStateProcess p i π (k + 1) ω =
                ⟨true, (decisionStateProcess p i π (k + 1) ω).prevContact⟩ :=
              DecisionState.ext h1 rfl
            rw [ite_eq_left h1]
            by_cases h2 : 0 ≤ (decisionStateProcess p i π (k + 1) ω).prevContact ∧
                (decisionStateProcess p i π (k + 1) ω).prevContact ≤ p.horizon
            · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]
              congr 2
            · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right h2]
          · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1]
        have hτ_meas : Measurable (fun ω ↦
            if ω ∈ condSet then
              contactTime p.horizon (decisionStateProcess p i π (k + 1) ω).prevContact
                (π i ⟨k + 1, hk⟩ (decisionStateProcess p i π (k + 1) ω))
                (ω (i, ⟨k + 1, hk⟩))
            else p.horizon + 1) :=
          hτ_eq ▸ hg3_meas.comp htrip_meas
        constructor
        · have hsuc_eq : (fun ω ↦
              (if (decisionStateProcess p i π (k + 1) ω).successful = true ∧
                0 ≤ (decisionStateProcess p i π (k + 1) ω).prevContact ∧
                (decisionStateProcess p i π (k + 1) ω).prevContact ≤ p.horizon then
                DecisionState.mk
                  (decide (contactTime p.horizon (decisionStateProcess p i π (k + 1) ω).prevContact
                    (π i ⟨k + 1, hk⟩ (decisionStateProcess p i π (k + 1) ω))
                    (ω (i, ⟨k + 1, hk⟩)) ≤ p.horizon))
                  (contactTime p.horizon (decisionStateProcess p i π (k + 1) ω).prevContact
                    (π i ⟨k + 1, hk⟩ (decisionStateProcess p i π (k + 1) ω))
                    (ω (i, ⟨k + 1, hk⟩)))
              else DecisionState.mk false (p.horizon + 1)).successful) =
              fun ω ↦ if ω ∈ condSet ∧
                (if ω ∈ condSet then
                  contactTime p.horizon (decisionStateProcess p i π (k + 1) ω).prevContact
                    (π i ⟨k + 1, hk⟩ (decisionStateProcess p i π (k + 1) ω))
                    (ω (i, ⟨k + 1, hk⟩))
                else p.horizon + 1) ≤ p.horizon then true else false := by
            ext ω
            by_cases h1 : (decisionStateProcess p i π (k + 1) ω).successful = true ∧
                0 ≤ (decisionStateProcess p i π (k + 1) ω).prevContact ∧
                (decisionStateProcess p i π (k + 1) ω).prevContact ≤ p.horizon
            · have h1c : ω ∈ condSet := h1
              rw [ite_eq_left h1, ite_eq_left h1c]
              by_cases h2 : contactTime p.horizon (decisionStateProcess p i π (k + 1) ω).prevContact
                  (π i ⟨k + 1, hk⟩ (decisionStateProcess p i π (k + 1) ω))
                  (ω (i, ⟨k + 1, hk⟩)) ≤ p.horizon
              · rw [ite_eq_left ⟨h1c, h2⟩, decide_eq_true h2]
              · rw [ite_eq_right (fun h ↦ h2 h.2), decide_eq_false h2]
            · have h1c : ω ∉ condSet := h1
              rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1c h.1)]
          rw [hsuc_eq]
          exact Measurable.ite (hcond.inter (measurableSet_le hτ_meas measurable_const))
            measurable_const measurable_const
        · have hprev_eq : (fun ω ↦
              (if (decisionStateProcess p i π (k + 1) ω).successful = true ∧
                0 ≤ (decisionStateProcess p i π (k + 1) ω).prevContact ∧
                (decisionStateProcess p i π (k + 1) ω).prevContact ≤ p.horizon then
                DecisionState.mk
                  (decide (contactTime p.horizon (decisionStateProcess p i π (k + 1) ω).prevContact
                    (π i ⟨k + 1, hk⟩ (decisionStateProcess p i π (k + 1) ω))
                    (ω (i, ⟨k + 1, hk⟩)) ≤ p.horizon))
                  (contactTime p.horizon (decisionStateProcess p i π (k + 1) ω).prevContact
                    (π i ⟨k + 1, hk⟩ (decisionStateProcess p i π (k + 1) ω))
                    (ω (i, ⟨k + 1, hk⟩)))
              else DecisionState.mk false (p.horizon + 1)).prevContact) =
              fun ω ↦ if ω ∈ condSet then
                contactTime p.horizon (decisionStateProcess p i π (k + 1) ω).prevContact
                  (π i ⟨k + 1, hk⟩ (decisionStateProcess p i π (k + 1) ω))
                  (ω (i, ⟨k + 1, hk⟩))
              else p.horizon + 1 := by
            ext ω
            by_cases h1 : (decisionStateProcess p i π (k + 1) ω).successful = true ∧
                0 ≤ (decisionStateProcess p i π (k + 1) ω).prevContact ∧
                (decisionStateProcess p i π (k + 1) ω).prevContact ≤ p.horizon
            · have h1c : ω ∈ condSet := h1
              rw [ite_eq_left h1, ite_eq_left h1c]
            · have h1c : ω ∉ condSet := h1
              rw [ite_eq_right h1, ite_eq_right h1c]
          rw [hprev_eq]
          exact hτ_meas
      · simp only [dite_eq_right hk]
        exact ⟨measurable_const, measurable_const⟩

/-- Realized stage payoff of player `i` at lock `k : Fin p.numLocks` under strategy profile `π`
on sample outcome `ω`. -/
noncomputable def realizedStagePayoff (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : Fin p.numLocks) (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (ω : GameSampleSpace p.numPlayers p.numLocks) : ℝ :=
  let z := decisionStateProcess p i π k.1 ω
  let zNext := decisionStateProcess p i π (k.1 + 1) ω
  if z.successful then
    (if zNext.successful then p.reward i k else 0) -
      p.tradeoff * cumRate (π i k z) z.prevContact (min p.horizon zNext.prevContact)
  else
    0

/-- Definitional unfolding of `realizedStagePayoff`. -/
theorem realizedStagePayoff_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (k : Fin p.numLocks) (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (ω : GameSampleSpace p.numPlayers p.numLocks) :
    realizedStagePayoff p i k π ω =
      let z := decisionStateProcess p i π k.1 ω
      let zNext := decisionStateProcess p i π (k.1 + 1) ω
      if z.successful then
        (if zNext.successful then p.reward i k else 0) -
          p.tradeoff * cumRate (π i k z) z.prevContact (min p.horizon zNext.prevContact)
      else
        0 :=
  rfl

/-- Full-game expected payoff
$\phi^i(\pi^i, \pi^j) = \sum_{k=0}^{M-1} \mathbb{E}[r_k^i(z_k^i, a_k^i; \pi^j)]$
defined directly over the canonical product space `gameMeasure`. -/
noncomputable def acquisitionGamePayoff (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) : ℝ :=
  ∫ ω, (∑ k : Fin p.numLocks, realizedStagePayoff p i k π ω)
    ∂(gameMeasure p.numPlayers p.numLocks)

/-- Definitional unfolding of `acquisitionGamePayoff`. -/
theorem acquisitionGamePayoff_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    acquisitionGamePayoff p i π =
      ∫ ω, (∑ k : Fin p.numLocks, realizedStagePayoff p i k π ω)
        ∂(gameMeasure p.numPlayers p.numLocks) :=
  rfl

private lemma decisionStateProcess_prevContact_le_min {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (k : Fin p.numLocks)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (ω : GameSampleSpace p.numPlayers p.numLocks)
    (hsuc : (decisionStateProcess p i π k.1 ω).successful = true)
    (hsT : (decisionStateProcess p i π k.1 ω).prevContact ≤ p.horizon) :
    (decisionStateProcess p i π k.1 ω).prevContact ≤
      min p.horizon (decisionStateProcess p i π (k.1 + 1) ω).prevContact := by
  refine le_min hsT ?_
  cases hk0 : k.1 with
  | zero =>
    have h0 : (decisionStateProcess p i π 0 ω).prevContact = 0 := rfl
    rw [h0, ← hk0]
    exact decisionStateProcess_prevContact_nonneg hp i π (k.1 + 1) ω
  | succ m =>
    have hk' : m + 1 < p.numLocks := hk0 ▸ k.2
    have heq := decisionStateProcess_succ_succ_eq hp i π hk' ω
    have hsuc' : (decisionStateProcess p i π (m + 1) ω).successful = true := hk0 ▸ hsuc
    have hsT' : (decisionStateProcess p i π (m + 1) ω).prevContact ≤ p.horizon := hk0 ▸ hsT
    have hgoal : (decisionStateProcess p i π (m + 1) ω).prevContact ≤
        (decisionStateProcess p i π (m + 2) ω).prevContact := by
      rw [heq, ite_eq_left hsuc']
      exact contactTime_ge_of_nonneg hsT' _
    exact hgoal

/-- Measurability and uniform bound of `realizedStagePayoff`. -/
theorem measurable_and_bound_realizedStagePayoff {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (k : Fin p.numLocks)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    Measurable (realizedStagePayoff p i k π) ∧
      ∀ ω, ‖realizedStagePayoff p i k π ω‖ ≤
        p.reward i k + p.tradeoff * (p.maxRate i * p.horizon) := by
  have hm_z := measurable_decisionStateProcess hp i hπ k.1
  have hm_zN := measurable_decisionStateProcess hp i hπ (k.1 + 1)
  have hcond : MeasurableSet { ω : GameSampleSpace p.numPlayers p.numLocks |
      (decisionStateProcess p i π k.1 ω).successful = true } :=
    hm_z.1 (measurableSet_singleton true)
  have hf_meas := (hπ i).measurable_uncurry k true
  set K : (ℝ × ℝ) × ℝ → ℝ := fun ((s, u), v) ↦
    if s ≤ v ∧ v ≤ u then max 0 (min (π i k ⟨true, s⟩ v) (p.maxRate i)) else 0
  have hK_meas : Measurable K := by
    have hset : MeasurableSet { r : (ℝ × ℝ) × ℝ | r.1.1 ≤ r.2 ∧ r.2 ≤ r.1.2 } := by
      rw [Set.ofPred_and]
      exact (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    have hval : Measurable (fun r : (ℝ × ℝ) × ℝ ↦
        max 0 (min (π i k ⟨true, r.1.1⟩ r.2) (p.maxRate i))) :=
      measurable_const.max ((hf_meas.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).min measurable_const)
    exact Measurable.ite hset hval measurable_const
  set Φ : ℝ × ℝ → ℝ := fun su ↦ ∫ v, K (su, v) ∂(volume.restrict (Set.Icc 0 (p.horizon + 1)))
  have hΦ_meas : Measurable Φ :=
    hK_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hcum_meas : Measurable (fun ω ↦
      if (decisionStateProcess p i π k.1 ω).successful then
        cumRate (π i k (decisionStateProcess p i π k.1 ω))
          (decisionStateProcess p i π k.1 ω).prevContact
          (min p.horizon (decisionStateProcess p i π (k.1 + 1) ω).prevContact)
      else 0) := by
    have heq_cum : (fun ω ↦
        if (decisionStateProcess p i π k.1 ω).successful then
          cumRate (π i k (decisionStateProcess p i π k.1 ω))
            (decisionStateProcess p i π k.1 ω).prevContact
            (min p.horizon (decisionStateProcess p i π (k.1 + 1) ω).prevContact)
        else 0) =
        fun ω ↦ if (decisionStateProcess p i π k.1 ω).successful = true then
          Φ ((decisionStateProcess p i π k.1 ω).prevContact,
            min p.horizon (decisionStateProcess p i π (k.1 + 1) ω).prevContact)
        else 0 := by
      ext ω
      by_cases hsuc : (decisionStateProcess p i π k.1 ω).successful = true
      · rw [ite_eq_left hsuc, ite_eq_left hsuc]
        have hz_eq : decisionStateProcess p i π k.1 ω =
            ⟨true, (decisionStateProcess p i π k.1 ω).prevContact⟩ :=
          DecisionState.ext hsuc rfl
        have hs0 := decisionStateProcess_prevContact_nonneg hp i π k.1 ω
        have hsT := decisionStateProcess_prevContact_le_of_successful hp i π k.1 ω hsuc
        have hs_le_min := decisionStateProcess_prevContact_le_min hp i k π ω hsuc hsT
        have ha := (hπ i).control k (decisionStateProcess p i π k.1 ω)
        set s := (decisionStateProcess p i π k.1 ω).prevContact
        set u := min p.horizon (decisionStateProcess p i π (k.1 + 1) ω).prevContact
        have ha' : IsAdmissibleControl p i s (π i k ⟨true, s⟩) := hz_eq ▸ ha
        rw [cumRate_def]
        dsimp only [Φ, K]
        have heq_fn : (π i k (decisionStateProcess p i π k.1 ω)) = π i k ⟨true, s⟩ := by
          rw [← hz_eq]
        rw [heq_fn]
        exact (setIntegral_Icc_clamp hs0 hs_le_min (min_le_left _ _) (π i k ⟨true, s⟩)
          (fun v hv ↦ ha'.nonneg ⟨hv.1, hv.2.trans (min_le_left _ _)⟩)
          (fun v hv ↦ ha'.le_maxRate ⟨hv.1, hv.2.trans (min_le_left _ _)⟩)).symm
      · rw [ite_eq_right hsuc, ite_eq_right hsuc]
    rw [heq_cum]
    exact Measurable.ite hcond (hΦ_meas.comp
      (hm_z.2.prodMk (measurable_const.min hm_zN.2))) measurable_const
  refine ⟨?_, fun ω ↦ ?_⟩
  · have hrew : Measurable (fun ω ↦
        if (decisionStateProcess p i π (k.1 + 1) ω).successful then p.reward i k else 0) :=
      Measurable.ite (hm_zN.1 (measurableSet_singleton true)) measurable_const measurable_const
    have heq_pay : realizedStagePayoff p i k π = fun ω ↦
        if (decisionStateProcess p i π k.1 ω).successful = true then
          (if (decisionStateProcess p i π (k.1 + 1) ω).successful then p.reward i k else 0) -
            p.tradeoff * (if (decisionStateProcess p i π k.1 ω).successful then
              cumRate (π i k (decisionStateProcess p i π k.1 ω))
                (decisionStateProcess p i π k.1 ω).prevContact
                (min p.horizon (decisionStateProcess p i π (k.1 + 1) ω).prevContact)
            else 0)
        else 0 := by
      ext ω
      dsimp only [realizedStagePayoff]
      by_cases hsuc : (decisionStateProcess p i π k.1 ω).successful = true
      · rw [ite_eq_left hsuc, ite_eq_left hsuc, ite_eq_left hsuc]
      · rw [ite_eq_right hsuc, ite_eq_right hsuc]
    rw [heq_pay]
    exact Measurable.ite hcond (hrew.sub (measurable_const.mul hcum_meas)) measurable_const
  · dsimp only [realizedStagePayoff]
    by_cases hsuc : (decisionStateProcess p i π k.1 ω).successful = true
    · rw [ite_eq_left hsuc]
      have hs0 := decisionStateProcess_prevContact_nonneg hp i π k.1 ω
      have hsT := decisionStateProcess_prevContact_le_of_successful hp i π k.1 ω hsuc
      have hs_le_min := decisionStateProcess_prevContact_le_min hp i k π ω hsuc hsT
      have ha := (hπ i).control k (decisionStateProcess p i π k.1 ω)
      have hint := ha.intervalIntegrable le_rfl hs_le_min (min_le_left _ _)
      set c := cumRate (π i k (decisionStateProcess p i π k.1 ω))
          (decisionStateProcess p i π k.1 ω).prevContact
          (min p.horizon (decisionStateProcess p i π (k.1 + 1) ω).prevContact)
      have hcum_nn : 0 ≤ c :=
        cumRate_nonneg hs_le_min fun u hu ↦ ha.nonneg ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
      have hcum_le : c ≤ p.maxRate i * p.horizon := by
        have hsub := cumRate_sub_le le_rfl hs_le_min hint fun u hu ↦
          ha.le_maxRate ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
        rw [cumRate_self, sub_zero] at hsub
        exact hsub.trans (mul_le_mul_of_nonneg_left
          ((sub_le_self _ hs0).trans (min_le_left _ _)) (hp.maxRate_pos i).le)
      set rew : ℝ := if (decisionStateProcess p i π (k.1 + 1) ω).successful then p.reward i k else 0
      have hrw : 0 ≤ rew ∧ rew ≤ p.reward i k := by
        dsimp only [rew]
        split_ifs <;> simp [hp.reward_nonneg i k]
      have h1 : p.tradeoff * c ≤ p.tradeoff * (p.maxRate i * p.horizon) :=
        mul_le_mul_of_nonneg_left hcum_le hp.tradeoff_pos.le
      have h2 : 0 ≤ p.tradeoff * c := mul_nonneg hp.tradeoff_pos.le hcum_nn
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      constructor <;> linarith
    · rw [ite_eq_right hsuc, norm_zero]
      exact add_nonneg (hp.reward_nonneg i k)
        (mul_nonneg hp.tradeoff_pos.le (mul_nonneg (hp.maxRate_pos i).le hp.horizon_nonneg))

private lemma stage_integral_eq_expected_stageUtility {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (k : Fin p.numLocks)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    ∫ ω, realizedStagePayoff p i k π ω ∂(gameMeasure p.numPlayers p.numLocks) =
      ∫ ω, stageUtility p i k.1 (decisionStateProcess p i π k.1 ω)
        (π i k (decisionStateProcess p i π k.1 ω)) π
        ∂(gameMeasure p.numPlayers p.numLocks) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (gameMeasure p.numPlayers p.numLocks) :=
    instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  cases hk : k.1 with
  | zero =>
    have hk_eq : k = ⟨0, hp.numLocks_pos⟩ := Fin.ext hk
    subst hk_eq
    simp only [decisionStateProcess_zero]
    have hconst : ∫ ω, stageUtility p i 0 initialState (π i ⟨0, hp.numLocks_pos⟩ initialState) π
        ∂(gameMeasure p.numPlayers p.numLocks) =
        stageUtility p i 0 initialState (π i ⟨0, hp.numLocks_pos⟩ initialState) π := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst]
    set P : Fin p.numPlayers × Fin p.numLocks → Prop := fun q ↦ q.2 = ⟨0, hp.numLocks_pos⟩
    have hmp := measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin p.numPlayers × Fin p.numLocks ↦ (expMeasure 1 : Measure ℝ)) P
    set e := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Fin p.numPlayers × Fin p.numLocks ↦ ℝ) P
    let e0 : (Fin p.numPlayers → ℝ) ≃ᵐ ({ q : Fin p.numPlayers × Fin p.numLocks // P q } → ℝ) :=
      { toFun := fun x q ↦ x q.1.1
        invFun := fun y m ↦ y ⟨(m, ⟨0, hp.numLocks_pos⟩), rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ by ext ⟨⟨m, l⟩, hl⟩; cases (hl : l = _); rfl
        measurable_toFun := Measurable.of_eval
          fun (q : { q : Fin p.numPlayers × Fin p.numLocks // P q }) ↦ measurable_pi_apply q.1.1
        measurable_invFun := Measurable.of_eval fun (m : Fin p.numPlayers) ↦
          measurable_pi_apply _ }
    have hmp0 : MeasurePreserving e0 (Measure.pi fun _ : Fin p.numPlayers ↦ expMeasure 1)
        (Measure.pi fun _ : { q : Fin p.numPlayers × Fin p.numLocks // P q } ↦ expMeasure 1) := by
      refine ⟨e0.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
      have hpre : e0 ⁻¹' Set.pi Set.univ s =
          Set.pi Set.univ fun m : Fin p.numPlayers ↦ s ⟨(m, ⟨0, hp.numLocks_pos⟩), rfl⟩ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_univ_pi, e0, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        exact ⟨fun h m ↦ h ⟨(m, ⟨0, hp.numLocks_pos⟩), rfl⟩,
          fun h ⟨⟨m, l⟩, hl⟩ ↦ by cases (hl : l = _); exact h m⟩
      rw [e0.map_apply, hpre, Measure.pi_pi]
      refine Finset.prod_bij
        (fun (m : Fin p.numPlayers) _ ↦
          (⟨(m, ⟨0, hp.numLocks_pos⟩), rfl⟩ : { q : Fin p.numPlayers × Fin p.numLocks // P q }))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ congrArg (Prod.fst ∘ Subtype.val) hab)
        (fun ⟨⟨m, l⟩, hl⟩ _ ↦ ⟨m, Finset.mem_univ _, Subtype.ext (Prod.ext rfl hl.symm)⟩)
        (fun _ _ ↦ rfl)
    let f0 : (Fin p.numPlayers → ℝ) → ℝ := fun x ↦
      let τi := contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i)
      let win := decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
        τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) (x m))
      (if win then p.reward i ⟨0, hp.numLocks_pos⟩ else 0) -
        p.tradeoff * cumRate (π i ⟨0, hp.numLocks_pos⟩ initialState) 0 (min p.horizon τi)
    have hf0_eq : ∀ ω, realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π ω =
        f0 (e0.symm (e ω).1) := by
      intro ω
      dsimp only [realizedStagePayoff, decisionStateProcess, stageZeroContact, f0, e0, e]
      simp [dite_eq_left hp.numLocks_pos]
    have hsplit_int : ∫ ω, realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π ω
        ∂(gameMeasure p.numPlayers p.numLocks) =
        ∫ x : Fin p.numPlayers → ℝ, f0 x ∂(Measure.pi fun _ ↦ expMeasure 1) := by
      have h1 : (fun ω ↦ realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π ω) =
          fun ω ↦ f0 (e0.symm (e ω).1) := funext hf0_eq
      rw [gameMeasure_def, h1, ← (hmp.integral_comp' (fun z ↦ f0 (e0.symm z.1))).symm]
      have _ : IsProbabilityMeasure
          (Measure.pi fun _ : { q : Fin p.numPlayers × Fin p.numLocks // ¬P q } ↦ expMeasure 1) :=
        Measure.pi.instIsProbabilityMeasure _
      have hint0_prod : Integrable (fun z : ({ q // P q } → ℝ) × ({ q // ¬P q } → ℝ) ↦
          f0 (e0.symm z.1))
          ((Measure.pi fun _ : { q : Fin p.numPlayers × Fin p.numLocks // P q } ↦
              expMeasure 1).prod
            (Measure.pi fun _ : { q : Fin p.numPlayers × Fin p.numLocks // ¬P q } ↦
              expMeasure 1)) := by
        have hb0 := measurable_and_bound_realizedStagePayoff hp i ⟨0, hp.numLocks_pos⟩ hπ
        have hint0 : Integrable (realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π)
            (gameMeasure p.numPlayers p.numLocks) :=
          Integrable.of_bound hb0.1.aestronglyMeasurable _ (ae_of_all _ hb0.2)
        have heq_f : (realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π) ∘ e.symm =
            fun z ↦ f0 (e0.symm z.1) := by
          ext z
          simp only [Function.comp_apply, hf0_eq, MeasurableEquiv.apply_symm_apply]
        rw [← heq_f]
        exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
          (by simpa [gameMeasure_def] using hint0)
      rw [integral_prod _ hint0_prod]
      simp only [integral_const, probReal_univ, one_smul]
      have hcomp0 := (hmp0.integral_comp' (fun z : { q // P q } → ℝ ↦ f0 (e0.symm z))).symm
      have hid0 : (fun x : Fin p.numPlayers → ℝ ↦ f0 (e0.symm (e0 x))) = f0 := by
        ext x
        rw [e0.symm_apply_apply]
      rwa [hid0] at hcomp0
    rw [hsplit_int]
    set P_i : Fin p.numPlayers → Prop := fun m ↦ m ≠ i
    have hmp_i := measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin p.numPlayers ↦ (expMeasure 1 : Measure ℝ)) P_i
    set e_i := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin p.numPlayers ↦ ℝ) P_i
    have htau_meas : ∀ m, Measurable (fun y : ℝ ↦
        contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) y) := fun m ↦
      measurable_contactTime p.horizon 0 _
    have heval : ∀ m : Fin p.numPlayers, Measurable (fun x : Fin p.numPlayers → ℝ ↦ x m) :=
      fun m ↦ measurable_pi_apply m
    have hf0_meas : Measurable f0 := by
      have hwin_set : MeasurableSet { x : Fin p.numPlayers → ℝ |
          contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) ≤
            p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
            contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) <
              contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) (x m) } := by
        rw [Set.ofPred_and]
        refine (measurableSet_le ((htau_meas i).comp (heval i)) measurable_const).inter ?_
        have hfin : { x : Fin p.numPlayers → ℝ | ∀ m ∈ Finset.univ.erase i,
            contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) <
              contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) (x m) } =
            ⋂ m ∈ Finset.univ.erase i, { x |
              contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) <
                contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) (x m) } := by
          ext x; simp
        rw [hfin]
        exact Finset.measurableSet_biInter _ fun m _ ↦
          measurableSet_lt ((htau_meas i).comp (heval i)) ((htau_meas m).comp (heval m))
      have hwin_eq : (fun x : Fin p.numPlayers → ℝ ↦
          decide (contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) ≤
            p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
            contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) <
              contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) (x m))) =
          fun x ↦ if contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) ≤
            p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
            contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) <
              contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) (x m)
            then true else false := funext fun x ↦ by
        by_cases h : contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) ≤
            p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
            contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) <
              contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) (x m) <;> simp [h]
      have hwin : Measurable (fun x : Fin p.numPlayers → ℝ ↦
          decide (contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) ≤
            p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
            contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i) <
              contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) (x m))) := by
        rw [hwin_eq]
        exact Measurable.ite hwin_set measurable_const measurable_const
      have hcum : Measurable (fun x : Fin p.numPlayers → ℝ ↦
          cumRate (π i ⟨0, hp.numLocks_pos⟩ initialState) 0
            (min p.horizon (contactTime p.horizon 0
              (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i)))) := by
        have hcont_proj : Continuous (fun t : ℝ ↦
            cumRate (π i ⟨0, hp.numLocks_pos⟩ initialState) 0
              (Set.projIcc 0 p.horizon hp.horizon_nonneg t)) :=
          (continuousOn_iff_continuous_domRestrict.mp
            (continuousOn_cumRate hp ((hπ i).control ⟨0, hp.numLocks_pos⟩ initialState)
              hp.horizon_nonneg)).comp continuous_projIcc
        have heq_proj : (fun x : Fin p.numPlayers → ℝ ↦
            cumRate (π i ⟨0, hp.numLocks_pos⟩ initialState) 0
              (Set.projIcc 0 p.horizon hp.horizon_nonneg
                (min p.horizon (contactTime p.horizon 0
                  (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i))))) =
            fun x ↦ cumRate (π i ⟨0, hp.numLocks_pos⟩ initialState) 0
              (min p.horizon (contactTime p.horizon 0
                (π i ⟨0, hp.numLocks_pos⟩ initialState) (x i))) := by
          ext x
          rw [Set.projIcc_of_mem hp.horizon_nonneg
            ⟨le_min hp.horizon_nonneg (contactTime_ge_of_nonneg hp.horizon_nonneg _),
              min_le_left _ _⟩]
        rw [← heq_proj]
        exact hcont_proj.measurable.comp (measurable_const.min ((htau_meas i).comp (heval i)))
      exact (Measurable.ite (hwin (measurableSet_singleton true))
        measurable_const measurable_const).sub (measurable_const.mul hcum)
    have hf0_int : Integrable f0 (Measure.pi fun _ ↦ expMeasure 1) := by
      refine Integrable.of_bound hf0_meas.aestronglyMeasurable
        (p.reward i ⟨0, hp.numLocks_pos⟩ + p.tradeoff * (p.maxRate i * p.horizon))
        (ae_of_all _ fun x ↦ ?_)
      have hx_eq : e0.symm (e fun q ↦ x q.1).1 = x := by ext m; rfl
      have hb := (measurable_and_bound_realizedStagePayoff hp i ⟨0, hp.numLocks_pos⟩ hπ).2
        (fun q ↦ x q.1)
      rw [hf0_eq, hx_eq] at hb
      exact hb
    have hf0_prod : Integrable (fun z ↦ f0 (e_i.symm z))
        ((Measure.pi fun _ : { m : Fin p.numPlayers // P_i m } ↦ expMeasure 1).prod
          (Measure.pi fun _ : { m : Fin p.numPlayers // ¬P_i m } ↦ expMeasure 1)) :=
      (hmp_i.symm.integrable_comp_emb e_i.symm.measurableEmbedding).mpr hf0_int
    rw [(hmp_i.symm.integral_comp' f0).symm, integral_prod_symm _ hf0_prod]
    let e_self : ℝ ≃ᵐ ({ m : Fin p.numPlayers // ¬P_i m } → ℝ) :=
      { toFun := fun ωi _ ↦ ωi
        invFun := fun y ↦ y ⟨i, not_not.mpr rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ by ext ⟨m, hm⟩; have hmi : m = i := not_not.mp hm; subst hmi; rfl
        measurable_toFun := Measurable.of_eval fun _ ↦ measurable_id
        measurable_invFun := measurable_pi_apply _ }
    have hmp_self : MeasurePreserving e_self (expMeasure 1)
        (Measure.pi fun _ : { m : Fin p.numPlayers // ¬P_i m } ↦ expMeasure 1) := by
      refine ⟨e_self.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
      have hpre : e_self ⁻¹' Set.pi Set.univ s = s ⟨i, not_not.mpr rfl⟩ := by
        ext ωi
        simp only [Set.mem_preimage, Set.mem_univ_pi, e_self, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk]
        exact ⟨fun h ↦ h ⟨i, not_not.mpr rfl⟩,
          fun h ⟨m, hm⟩ ↦ by have hmi : m = i := not_not.mp hm; subst hmi; exact h⟩
      rw [e_self.map_apply, hpre]
      have hprod1 : ∏ m : { m : Fin p.numPlayers // ¬P_i m }, (expMeasure 1) (s m) =
          (expMeasure 1) (s ⟨i, not_not.mpr rfl⟩) := by
        refine Finset.prod_eq_single
          (⟨i, not_not.mpr rfl⟩ : { m : Fin p.numPlayers // ¬P_i m })
          (fun ⟨m, hm⟩ _ hmi ↦ by
            have hm2 : m = i := not_not.mp hm
            subst hm2
            exact absurd rfl hmi)
          (fun h ↦ absurd (Finset.mem_univ _) h)
      exact hprod1.symm
    rw [← hmp_self.integral_comp']
    have h_inner_eval : ∀ ωi : ℝ,
        (∫ x_opp : ({ m : Fin p.numPlayers // P_i m } → ℝ),
          f0 (e_i.symm (x_opp, e_self ωi))
            ∂(Measure.pi fun _ : { m : Fin p.numPlayers // P_i m } ↦ expMeasure 1)) =
        (if contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) ωi ≤ p.horizon then
          p.reward i ⟨0, hp.numLocks_pos⟩ * opponentSurvival p i 0 π
            (contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) ωi)
        else 0) -
          p.tradeoff * cumRate (π i ⟨0, hp.numLocks_pos⟩ initialState) 0
            (min p.horizon
              (contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) ωi)) := by
      intro ωi
      set τi := contactTime p.horizon 0 (π i ⟨0, hp.numLocks_pos⟩ initialState) ωi
      set cost := p.tradeoff * cumRate (π i ⟨0, hp.numLocks_pos⟩ initialState) 0 (min p.horizon τi)
      have _ : IsProbabilityMeasure
          (Measure.pi fun _ : { m : Fin p.numPlayers // P_i m } ↦ expMeasure 1) :=
        Measure.pi.instIsProbabilityMeasure _
      by_cases hτi : τi ≤ p.horizon
      · have hfn : (fun x_opp : { m : Fin p.numPlayers // P_i m } → ℝ ↦
            f0 (e_i.symm (x_opp, e_self ωi))) =
            fun x_opp ↦ p.reward i ⟨0, hp.numLocks_pos⟩ *
              (∏ m : { m : Fin p.numPlayers // P_i m },
                if τi < contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState)
                  (x_opp m) then (1 : ℝ) else 0) - cost := by
          ext x_opp
          dsimp only [f0, e_self, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          have hself : e_i.symm (x_opp, fun _ ↦ ωi) i = ωi := by simp [e_i, P_i]
          have hopp : ∀ m : Fin p.numPlayers, (hm : m ≠ i) →
              e_i.symm (x_opp, fun _ ↦ ωi) m = x_opp ⟨m, hm⟩ := fun m hm ↦ by
            simp [e_i, P_i, hm]
          have hprod_ind : (if decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
              τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
                (e_i.symm (x_opp, fun _ ↦ ωi) m)) then (1 : ℝ) else 0) =
              ∏ m : { m : Fin p.numPlayers // P_i m },
                if τi < contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState)
                  (x_opp m) then (1 : ℝ) else 0 := by
            rw [Finset.prod_boole]
            by_cases hall : ∀ m ∈ Finset.univ.erase i,
                τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
                  (e_i.symm (x_opp, fun _ ↦ ωi) m)
            · have hdec : decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
                  τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
                    (e_i.symm (x_opp, fun _ ↦ ωi) m)) = true :=
                decide_eq_true ⟨hτi, hall⟩
              have hall' : ∀ m : { m : Fin p.numPlayers // P_i m }, m ∈ Finset.univ →
                  τi < contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState)
                    (x_opp m) := fun ⟨m, hm⟩ _ ↦ by
                have hlt := hall m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
                rwa [hopp m hm] at hlt
              rw [ite_eq_left hdec, ite_eq_left hall']
            · have hdec : ¬(decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
                  τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
                    (e_i.symm (x_opp, fun _ ↦ ωi) m)) = true) := by
                intro h; exact hall (of_decide_eq_true h).2
              push Not at hall
              rcases hall with ⟨m, hm, hnot⟩
              have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
              rw [hopp m hmi] at hnot
              have hnot' : ¬(∀ m' : { m' : Fin p.numPlayers // P_i m' }, m' ∈ Finset.univ →
                  τi < contactTime p.horizon 0 (π m'.1 ⟨0, hp.numLocks_pos⟩ initialState)
                    (x_opp m')) :=
                fun h ↦ absurd (h ⟨m, hmi⟩ (Finset.mem_univ _)) (not_lt.mpr hnot)
              rw [ite_eq_right hdec, ite_eq_right hnot']
          have hrew_prod : (if decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
              τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
                (e_i.symm (x_opp, fun _ ↦ ωi) m)) then p.reward i ⟨0, hp.numLocks_pos⟩ else 0) =
              p.reward i ⟨0, hp.numLocks_pos⟩ *
                (if decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
                  τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
                    (e_i.symm (x_opp, fun _ ↦ ωi) m)) then (1 : ℝ) else 0) := by
            split_ifs <;> ring
          rw [hself, hrew_prod, hprod_ind]
        rw [hfn, integral_sub]
        · rw [integral_const_mul, integral_fintype_prod_eq_prod
            (fun (m : { m : Fin p.numPlayers // P_i m }) (x : ℝ) ↦
              if τi < contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState) x
                then (1 : ℝ) else 0)]
          have hτi_mem : τi ∈ Set.Icc 0 p.horizon :=
            ⟨contactTime_ge_of_nonneg hp.horizon_nonneg _, hτi⟩
          have hprod_eq : (∏ m : { m : Fin p.numPlayers // P_i m },
              ∫ x : ℝ, (if τi < contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState) x
                then (1 : ℝ) else 0) ∂(expMeasure 1)) =
              opponentSurvival p i 0 π τi := by
            have hterm : ∀ m : { m : Fin p.numPlayers // P_i m },
                ∫ x : ℝ, (if τi < contactTime p.horizon 0
                  (π m.1 ⟨0, hp.numLocks_pos⟩ initialState) x then (1 : ℝ) else 0)
                  ∂(expMeasure 1) =
                Real.exp (-cumRate (π m.1 ⟨0, hp.numLocks_pos⟩ initialState) 0 τi) := by
              intro m
              set tauM := contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState)
              have hmeas_m : MeasurableSet { x : ℝ | τi < tauM x } :=
                (htau_meas m.1) measurableSet_Ioi
              have hind : (fun x : ℝ ↦ if τi < tauM x then (1 : ℝ) else 0) =
                  { x : ℝ | τi < tauM x }.indicator (fun _ ↦ (1 : ℝ)) := by
                ext x; simp [Set.indicator_apply]
              rw [hind, integral_indicator hmeas_m, setIntegral_const, smul_eq_mul, mul_one]
              exact measureReal_contactTime_gt hp hp.horizon_nonneg
                ((hπ m.1).control ⟨0, hp.numLocks_pos⟩ initialState) hτi_mem
            simp_rw [hterm]
            rw [opponentSurvival_def, ite_eq_left rfl, ← Real.exp_sum]
            congr 1
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun (m : { m : Fin p.numPlayers // P_i m }) _ ↦ m.1)
              (fun m _ ↦ Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ m.1⟩)
              (fun a _ b _ hab ↦ Subtype.ext hab)
              (fun m hm ↦ ⟨⟨m, (Finset.mem_erase.mp hm).1⟩, Finset.mem_univ _, rfl⟩)
              (fun m _ ↦ by rw [dite_eq_left hp.numLocks_pos])
          rw [hprod_eq, integral_const, probReal_univ, one_smul, ite_eq_left hτi]
        · refine Integrable.const_mul (Integrable.of_bound ?_ 1 (ae_of_all _ fun x_opp ↦ ?_)) _
          · have heval_opp : ∀ m : { m : Fin p.numPlayers // P_i m },
                Measurable (fun x_opp : { m : Fin p.numPlayers // P_i m } → ℝ ↦ x_opp m) :=
              fun m ↦ measurable_pi_apply m
            refine Measurable.aestronglyMeasurable
              (Finset.measurable_prod _ fun m _ ↦ Measurable.ite
                (((htau_meas m.1).comp (heval_opp m)) measurableSet_Ioi)
                measurable_const measurable_const)
          · rw [Finset.prod_boole]
            split_ifs <;> norm_num
        · exact integrable_const cost
      · have hfn : (fun x_opp : { m : Fin p.numPlayers // P_i m } → ℝ ↦
            f0 (e_i.symm (x_opp, e_self ωi))) = fun _ ↦ -cost := by
          ext x_opp
          dsimp only [f0, e_i, e_self, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          have hself : e_i.symm (x_opp, fun _ ↦ ωi) i = ωi := by simp [e_i, P_i]
          have hdec : ¬(decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
              τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
                (e_i.symm (x_opp, fun _ ↦ ωi) m)) = true) := by
            intro h; exact hτi (of_decide_eq_true h).1
          rw [hself, ite_eq_right hdec, zero_sub]
        rw [hfn, integral_const, probReal_univ, one_smul, ite_eq_right hτi, zero_sub]
    simp_rw [h_inner_eval]
    set a0 := π i ⟨0, hp.numLocks_pos⟩ initialState
    have ha0 := (hπ i).control ⟨0, hp.numLocks_pos⟩ initialState
    have hint1 : Integrable (fun ωi ↦
        if contactTime p.horizon 0 a0 ωi ≤ p.horizon then
          p.reward i ⟨0, hp.numLocks_pos⟩ * opponentSurvival p i 0 π
            (contactTime p.horizon 0 a0 ωi)
        else 0) (expMeasure 1) := by
      refine Integrable.of_bound ?_ (p.reward i ⟨0, hp.numLocks_pos⟩) (ae_of_all _ fun ωi ↦ ?_)
      · have hcont_proj : Continuous (fun t : ℝ ↦
            opponentSurvival p i 0 π (Set.projIcc 0 p.horizon hp.horizon_nonneg t)) :=
          (continuousOn_iff_continuous_domRestrict.mp
            (continuousOn_opponentSurvival hp i 0 hπ)).comp continuous_projIcc
        have hle_meas : MeasurableSet { ωi : ℝ | contactTime p.horizon 0 a0 ωi ≤ p.horizon } :=
          measurableSet_le (measurable_contactTime p.horizon 0 a0) measurable_const
        have hmin_meas : Measurable (fun ωi : ℝ ↦ min p.horizon (contactTime p.horizon 0 a0 ωi)) :=
          (measurable_const : Measurable fun _ : ℝ ↦ p.horizon).min
            (measurable_contactTime p.horizon 0 a0)
        have hm_ite : Measurable (fun ωi : ℝ ↦
            if contactTime p.horizon 0 a0 ωi ≤ p.horizon then
              p.reward i ⟨0, hp.numLocks_pos⟩ * opponentSurvival p i 0 π
                (Set.projIcc 0 p.horizon hp.horizon_nonneg
                  (min p.horizon (contactTime p.horizon 0 a0 ωi)))
            else 0) :=
          Measurable.ite hle_meas (measurable_const.mul (hcont_proj.measurable.comp hmin_meas))
            measurable_const
        refine hm_ite.aestronglyMeasurable.congr (ae_of_all _ fun ωi ↦ ?_)
        dsimp only
        by_cases hle : contactTime p.horizon 0 a0 ωi ≤ p.horizon
        · rw [ite_eq_left hle, ite_eq_left hle]
          have hmem : contactTime p.horizon 0 a0 ωi ∈ Set.Icc 0 p.horizon :=
            ⟨contactTime_ge_of_nonneg hp.horizon_nonneg _, hle⟩
          rw [min_eq_right hle, Set.projIcc_of_mem hp.horizon_nonneg hmem]
        · rw [ite_eq_right hle, ite_eq_right hle]
      · by_cases hle : contactTime p.horizon 0 a0 ωi ≤ p.horizon
        · rw [ite_eq_left hle, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hp.reward_nonneg i ⟨0, hp.numLocks_pos⟩),
            abs_of_nonneg (opponentSurvival_pos p i 0 π _).le]
          exact mul_le_of_le_one_right (hp.reward_nonneg i ⟨0, hp.numLocks_pos⟩)
            (opponentSurvival_le_one hp i 0 hπ
              (contactTime_ge_of_nonneg hp.horizon_nonneg _) hle)
        · rw [ite_eq_right hle, norm_zero]
          exact hp.reward_nonneg i ⟨0, hp.numLocks_pos⟩
    have hint2 : Integrable (fun ωi ↦
        p.tradeoff * cumRate a0 0 (min p.horizon (contactTime p.horizon 0 a0 ωi)))
        (expMeasure 1) := by
      refine Integrable.const_mul (Integrable.of_bound ?_ (p.maxRate i * p.horizon)
        (ae_of_all _ fun ωi ↦ ?_)) _
      · have hcont_proj : Continuous (fun t : ℝ ↦
            cumRate a0 0 (Set.projIcc 0 p.horizon hp.horizon_nonneg t)) :=
          (continuousOn_iff_continuous_domRestrict.mp
            (continuousOn_cumRate hp ha0 hp.horizon_nonneg)).comp continuous_projIcc
        have heq_proj : (fun ωi : ℝ ↦
            cumRate a0 0 (Set.projIcc 0 p.horizon hp.horizon_nonneg
              (min p.horizon (contactTime p.horizon 0 a0 ωi)))) =
            fun ωi ↦ cumRate a0 0 (min p.horizon (contactTime p.horizon 0 a0 ωi)) := by
          ext ωi
          rw [Set.projIcc_of_mem hp.horizon_nonneg
            ⟨le_min hp.horizon_nonneg (contactTime_ge_of_nonneg hp.horizon_nonneg _),
              min_le_left _ _⟩]
        rw [← heq_proj]
        exact (hcont_proj.measurable.comp
          (measurable_const.min (measurable_contactTime p.horizon 0 a0))).aestronglyMeasurable
      · have hmin_mem : min p.horizon (contactTime p.horizon 0 a0 ωi) ∈ Set.Icc 0 p.horizon :=
          ⟨le_min hp.horizon_nonneg (contactTime_ge_of_nonneg hp.horizon_nonneg _), min_le_left _ _⟩
        have hnn := cumRate_nonneg hmin_mem.1 fun u hu ↦ ha0.nonneg ⟨hu.1, hu.2.trans hmin_mem.2⟩
        rw [Real.norm_of_nonneg hnn]
        have hsub := cumRate_sub_le le_rfl hmin_mem.1
          (ha0.intervalIntegrable le_rfl hmin_mem.1 hmin_mem.2) fun u hu ↦
          ha0.le_maxRate ⟨hu.1, hu.2.trans hmin_mem.2⟩
        rw [cumRate_self, sub_zero] at hsub
        have hle_T : min p.horizon (contactTime p.horizon 0 a0 ωi) - 0 ≤ p.horizon := by
          linarith [hmin_mem.2]
        exact hsub.trans (mul_le_mul_of_nonneg_left hle_T (hp.maxRate_pos i).le)
    rw [integral_sub hint1 hint2]
    obtain ⟨K_surv, hK_surv⟩ := lipschitzOnWith_opponentSurvival hp i 0 hπ
    have hK_prod : LipschitzOnWith
        (Real.toNNReal (p.reward i ⟨0, hp.numLocks_pos⟩) * K_surv)
        (fun t ↦ p.reward i ⟨0, hp.numLocks_pos⟩ * opponentSurvival p i 0 π t)
        (Set.Icc 0 p.horizon) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      rw [Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_nonneg (hp.reward_nonneg i ⟨0, hp.numLocks_pos⟩), NNReal.coe_mul,
        Real.coe_toNNReal _ (hp.reward_nonneg i ⟨0, hp.numLocks_pos⟩), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK_surv.dist_le_mul x hx y hy)
        (hp.reward_nonneg i ⟨0, hp.numLocks_pos⟩)
    have h1_eval := integral_indicator_contactTime_of_lipschitz hp hp.horizon_nonneg ha0 hK_prod
    have h2_eval := integral_min_contactTime_of_lipschitz hp hp.horizon_nonneg ha0
      (lipschitzOnWith_cumRate hp ha0 hp.horizon_nonneg)
    rw [h1_eval, integral_const_mul, h2_eval, stageUtility_def,
      ite_eq_left ⟨rfl, hp.horizon_pos⟩, lockReward_of_lt p i hp.numLocks_pos,
      successProb_def, expectedCost_def]
    simp only [initialState_prevContact]
    rw [← intervalIntegral.integral_const_mul]
    have hcongr_sp : ∫ t in (0 : ℝ)..p.horizon,
        p.reward i ⟨0, hp.numLocks_pos⟩ * opponentSurvival p i 0 π t *
          Real.exp (-cumRate a0 0 t) * a0 t =
        ∫ t in (0 : ℝ)..p.horizon,
          p.reward i ⟨0, hp.numLocks_pos⟩ *
            (opponentSurvival p i 0 π t * Real.exp (-cumRate a0 0 t) * a0 t) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr_sp]
  | succ m =>
    rcases k with ⟨k_val, hm_lt⟩
    dsimp only at hk
    subst hk
    have hm_lt : m + 1 < p.numLocks := hm_lt
    set q₀ : Fin p.numPlayers × Fin p.numLocks := (i, ⟨m + 1, hm_lt⟩)
    set P : Fin p.numPlayers × Fin p.numLocks → Prop := fun q ↦ q ≠ q₀
    have hmp := measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin p.numPlayers × Fin p.numLocks ↦ (expMeasure 1 : Measure ℝ)) P
    set e := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Fin p.numPlayers × Fin p.numLocks ↦ ℝ) P
    let e_self : ℝ ≃ᵐ ({ q : Fin p.numPlayers × Fin p.numLocks // ¬P q } → ℝ) :=
      { toFun := fun x _ ↦ x
        invFun := fun y ↦ y ⟨q₀, not_not.mpr rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ by ext ⟨q, hq⟩; have hqq : q = q₀ := not_not.mp hq; subst hqq; rfl
        measurable_toFun := Measurable.of_eval fun _ ↦ measurable_id
        measurable_invFun := measurable_pi_apply _ }
    have hmp_self : MeasurePreserving e_self (expMeasure 1)
        (Measure.pi fun _ : { q : Fin p.numPlayers × Fin p.numLocks // ¬P q } ↦ expMeasure 1) := by
      refine ⟨e_self.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
      have hpre : e_self ⁻¹' Set.pi Set.univ s = s ⟨q₀, not_not.mpr rfl⟩ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_univ_pi, e_self, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk]
        exact ⟨fun h ↦ h ⟨q₀, not_not.mpr rfl⟩,
          fun h ⟨q, hq⟩ ↦ by have hqq : q = q₀ := not_not.mp hq; subst hqq; exact h⟩
      rw [e_self.map_apply, hpre]
      have hprod1 : ∏ q : { q : Fin p.numPlayers × Fin p.numLocks // ¬P q }, (expMeasure 1) (s q) =
          (expMeasure 1) (s ⟨q₀, not_not.mpr rfl⟩) := by
        refine Finset.prod_eq_single (⟨q₀, not_not.mpr rfl⟩ :
            { q : Fin p.numPlayers × Fin p.numLocks // ¬P q })
          (fun ⟨q, hq⟩ _ hqq ↦ by
            have hq2 : q = q₀ := not_not.mp hq
            subst hq2
            exact absurd rfl hqq)
          (fun h ↦ absurd (Finset.mem_univ _) h)
      exact hprod1.symm
    have hmeas_pay := (measurable_and_bound_realizedStagePayoff hp i ⟨m + 1, hm_lt⟩ hπ).1
    have hbound_pay := (measurable_and_bound_realizedStagePayoff hp i ⟨m + 1, hm_lt⟩ hπ).2
    have hint_pay : Integrable (realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π)
        (gameMeasure p.numPlayers p.numLocks) :=
      Integrable.of_bound hmeas_pay.aestronglyMeasurable _ (ae_of_all _ hbound_pay)
    have hint_prod : Integrable ((realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π) ∘ e.symm)
        ((Measure.pi fun _ : { q // P q } ↦ expMeasure 1).prod
          (Measure.pi fun _ : { q // ¬P q } ↦ expMeasure 1)) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (by simpa [gameMeasure_def] using hint_pay)
    have hz_indep : ∀ (ω_rest : { q // P q } → ℝ) (x : ℝ),
        decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self x)) =
          decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self 0)) := by
      intro ω_rest x
      have hcoord : ∀ (m' : Fin p.numPlayers) (l' : Fin p.numLocks), l'.1 < m + 1 →
          e.symm (ω_rest, e_self x) (m', l') = e.symm (ω_rest, e_self 0) (m', l') := by
        intro m' l' hl'
        have hne : (m', l') ≠ q₀ := fun h ↦ by
          have hl_eq : l' = ⟨m + 1, hm_lt⟩ := (Prod.ext_iff.mp h).2
          rw [hl_eq] at hl'
          exact Nat.lt_irrefl (m + 1) hl'
        simp [e, P, hne]
      have hrec : ∀ k' ≤ m + 1,
          decisionStateProcess p i π k' (e.symm (ω_rest, e_self x)) =
            decisionStateProcess p i π k' (e.symm (ω_rest, e_self 0)) := by
        intro k' hk'
        induction k' with
        | zero => rfl
        | succ k' ih' =>
          cases k' with
          | zero =>
            dsimp only [decisionStateProcess, stageZeroContact]
            split_ifs with h0
            · simp_rw [hcoord _ ⟨0, h0⟩ (Nat.succ_pos m)]
            · rfl
          | succ k' =>
            dsimp only [decisionStateProcess]
            rw [ih' (Nat.le_of_succ_le hk')]
            split_ifs with hk'' _
            · rw [hcoord i ⟨k' + 1, hk''⟩ hk']
            · rfl
            · rfl
      exact hrec (m + 1) le_rfl
    have h_inner_eq : ∀ ω_rest : { q // P q } → ℝ,
        (∫ x : ℝ, realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π (e.symm (ω_rest, e_self x))
          ∂(expMeasure 1)) =
        stageUtility p i (m + 1)
          (decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self 0)))
          (π i ⟨m + 1, hm_lt⟩
            (decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self 0)))) π := by
      intro ω_rest
      set z := decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self 0))
      by_cases hsuc : z.successful = true
      · have hs0 := decisionStateProcess_prevContact_nonneg hp i π (m + 1)
          (e.symm (ω_rest, e_self 0))
        have hsT := decisionStateProcess_prevContact_le_of_successful hp i π (m + 1)
          (e.symm (ω_rest, e_self 0)) hsuc
        set a := π i ⟨m + 1, hm_lt⟩ z
        have ha := (hπ i).control ⟨m + 1, hm_lt⟩ z
        have hfn_x : ∀ x : ℝ,
            realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π (e.symm (ω_rest, e_self x)) =
            (if contactTime p.horizon z.prevContact a x ≤ p.horizon then
              p.reward i ⟨m + 1, hm_lt⟩ else 0) -
              p.tradeoff * cumRate a z.prevContact
                (min p.horizon (contactTime p.horizon z.prevContact a x)) := by
          intro x
          dsimp only [realizedStagePayoff]
          rw [hz_indep ω_rest x, ite_eq_left hsuc]
          have hstep := decisionStateProcess_succ_succ_eq hp i π hm_lt
            (e.symm (ω_rest, e_self x))
          rw [hz_indep ω_rest x, ite_eq_left hsuc] at hstep
          have hself_x : e.symm (ω_rest, e_self x) q₀ = x := by
            simp [e, P, e_self]
          have heq_sub : decisionStateProcess p i π (m + 2) (e.symm (ω_rest, e_self x)) =
              ⟨decide (contactTime p.horizon z.prevContact a x ≤ p.horizon),
                contactTime p.horizon z.prevContact a x⟩ := by
            rw [hstep, hself_x]
          rw [heq_sub]
          by_cases hτ : contactTime p.horizon z.prevContact a x ≤ p.horizon
          · rw [ite_eq_left (decide_eq_true hτ), ite_eq_left hτ]
          · rw [ite_eq_right (by simp [hτ]), ite_eq_right hτ, zero_sub]
        simp_rw [hfn_x]
        have hint1 : Integrable (fun x : ℝ ↦
            if contactTime p.horizon z.prevContact a x ≤ p.horizon then
              p.reward i ⟨m + 1, hm_lt⟩ else 0) (expMeasure 1) := by
          have hmeas_x : MeasurableSet { x : ℝ |
              contactTime p.horizon z.prevContact a x ≤ p.horizon } :=
            measurable_contactTime p.horizon z.prevContact a measurableSet_Iic
          exact ((integrable_const (p.reward i ⟨m + 1, hm_lt⟩)).indicator hmeas_x).congr
            (ae_of_all _ fun x ↦ Set.indicator_apply _ _ x)
        have hint2 : Integrable (fun x : ℝ ↦
            p.tradeoff * cumRate a z.prevContact
              (min p.horizon (contactTime p.horizon z.prevContact a x))) (expMeasure 1) := by
          refine Integrable.const_mul (Integrable.of_bound ?_ (p.maxRate i * p.horizon)
            (ae_of_all _ fun x ↦ ?_)) _
          · have hcont_proj : Continuous (fun t : ℝ ↦
                cumRate a z.prevContact (Set.projIcc z.prevContact p.horizon hsT t)) :=
              (continuousOn_iff_continuous_domRestrict.mp
                (continuousOn_cumRate hp ha hsT)).comp continuous_projIcc
            have heq_proj : (fun x : ℝ ↦
                cumRate a z.prevContact (Set.projIcc z.prevContact p.horizon hsT
                  (min p.horizon (contactTime p.horizon z.prevContact a x)))) =
                fun x ↦ cumRate a z.prevContact
                  (min p.horizon (contactTime p.horizon z.prevContact a x)) := by
              ext x
              rw [Set.projIcc_of_mem hsT
                ⟨le_min hsT (contactTime_ge_of_nonneg hsT _), min_le_left _ _⟩]
            rw [← heq_proj]
            exact (hcont_proj.measurable.comp
              (measurable_const.min
                (measurable_contactTime p.horizon z.prevContact a))).aestronglyMeasurable
          · have hmin_mem : min p.horizon (contactTime p.horizon z.prevContact a x) ∈
                Set.Icc z.prevContact p.horizon :=
              ⟨le_min hsT (contactTime_ge_of_nonneg hsT _), min_le_left _ _⟩
            have hnn := cumRate_nonneg hmin_mem.1 fun u hu ↦
              ha.nonneg ⟨hu.1, hu.2.trans hmin_mem.2⟩
            rw [Real.norm_of_nonneg hnn]
            have hsub := cumRate_sub_le le_rfl hmin_mem.1
              (ha.intervalIntegrable le_rfl hmin_mem.1 hmin_mem.2) fun u hu ↦
              ha.le_maxRate ⟨hu.1, hu.2.trans hmin_mem.2⟩
            rw [cumRate_self, sub_zero] at hsub
            exact hsub.trans (mul_le_mul_of_nonneg_left
              ((sub_le_self _ hs0).trans (min_le_left _ _))
              (hp.maxRate_pos i).le)
        rw [integral_sub hint1 hint2]
        have h1_eval := integral_indicator_contactTime_of_lipschitz hp hsT ha
          (LipschitzWith.const (p.reward i ⟨m + 1, hm_lt⟩)).lipschitzOnWith
        have h2_eval := integral_min_contactTime_of_lipschitz hp hsT ha
          (lipschitzOnWith_cumRate hp ha hsT)
        rw [h1_eval, integral_const_mul, h2_eval]
        rcases eq_or_lt_of_le hsT with hsT_eq | hsT_lt
        · rw [stageUtility_of_horizon_le p i (m + 1) z hsT_eq.ge a π]
          simp [hsT_eq]
        · rw [stageUtility_def, ite_eq_left ⟨hsuc, hsT_lt⟩,
            lockReward_of_lt p i hm_lt, successProb_def, expectedCost_def]
          have hsurv : ∀ t, opponentSurvival p i (m + 1) π t = 1 := fun t ↦
            opponentSurvival_succ p i m π t
          simp_rw [hsurv, one_mul, ← intervalIntegral.integral_const_mul]
          simp only [z, a, mul_assoc]
      · have hz_false : z = ⟨false, z.prevContact⟩ :=
          DecisionState.ext (Bool.eq_false_iff.mpr hsuc) rfl
        have hfn_x : ∀ x : ℝ,
            realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π (e.symm (ω_rest, e_self x)) = 0 := by
          intro x
          dsimp only [realizedStagePayoff]
          rw [hz_indep ω_rest x, ite_eq_right hsuc]
        simp_rw [hfn_x, integral_zero]
        rw [hz_false, stageUtility_of_false]
    have hmeas_su : Measurable (fun ω : GameSampleSpace p.numPlayers p.numLocks ↦
        stageUtility p i (m + 1) (decisionStateProcess p i π (m + 1) ω)
          (π i ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω)) π) := by
      have hm_z := measurable_decisionStateProcess hp i hπ (m + 1)
      have hcond : MeasurableSet { ω : GameSampleSpace p.numPlayers p.numLocks |
          (decisionStateProcess p i π (m + 1) ω).successful = true } :=
        hm_z.1 (measurableSet_singleton true)
      have hf_meas := (hπ i).measurable_uncurry ⟨m + 1, hm_lt⟩ true
      set K : (ℝ × ℝ) × ℝ → ℝ := fun ((s, u), v) ↦
        if s ≤ v ∧ v ≤ u then max 0 (min (π i ⟨m + 1, hm_lt⟩ ⟨true, s⟩ v) (p.maxRate i)) else 0
      have hK_meas : Measurable K := by
        have hset : MeasurableSet { r : (ℝ × ℝ) × ℝ | r.1.1 ≤ r.2 ∧ r.2 ≤ r.1.2 } :=
          (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd).inter
            (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
        have hval : Measurable (fun r : (ℝ × ℝ) × ℝ ↦
            max 0 (min (π i ⟨m + 1, hm_lt⟩ ⟨true, r.1.1⟩ r.2) (p.maxRate i))) :=
          measurable_const.max ((hf_meas.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).min measurable_const)
        exact Measurable.ite hset hval measurable_const
      set Φ : ℝ × ℝ → ℝ := fun su ↦
        ∫ v, K (su, v) ∂(volume.restrict (Set.Icc 0 (p.horizon + 1)))
      have hΦ_meas : Measurable Φ :=
        hK_meas.stronglyMeasurable.integral_prod_right'.measurable
      have hmeas_g : Measurable (fun ω : GameSampleSpace p.numPlayers p.numLocks ↦
          if (decisionStateProcess p i π (m + 1) ω).successful = true ∧
              (decisionStateProcess p i π (m + 1) ω).prevContact < p.horizon then
            (p.reward i ⟨m + 1, hm_lt⟩ - p.tradeoff) *
              (1 - Real.exp (-Φ ((decisionStateProcess p i π (m + 1) ω).prevContact, p.horizon)))
          else 0) :=
        Measurable.ite (hcond.inter (measurableSet_lt hm_z.2 measurable_const))
          (measurable_const.mul (measurable_const.sub
            (Real.continuous_exp.measurable.comp (Measurable.neg (hΦ_meas.comp
              (hm_z.2.prodMk measurable_const))))))
          measurable_const
      have heq_g : (fun ω : GameSampleSpace p.numPlayers p.numLocks ↦
          if (decisionStateProcess p i π (m + 1) ω).successful = true ∧
              (decisionStateProcess p i π (m + 1) ω).prevContact < p.horizon then
            (p.reward i ⟨m + 1, hm_lt⟩ - p.tradeoff) *
              (1 - Real.exp (-Φ ((decisionStateProcess p i π (m + 1) ω).prevContact, p.horizon)))
          else 0) =
          fun ω ↦ stageUtility p i (m + 1) (decisionStateProcess p i π (m + 1) ω)
            (π i ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω)) π := by
        ext ω
        by_cases hok : (decisionStateProcess p i π (m + 1) ω).successful = true ∧
            (decisionStateProcess p i π (m + 1) ω).prevContact < p.horizon
        · have hz_eq : decisionStateProcess p i π (m + 1) ω =
              ⟨true, (decisionStateProcess p i π (m + 1) ω).prevContact⟩ :=
            DecisionState.ext hok.1 rfl
          have ha := (hπ i).control ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω)
          have ha' : IsAdmissibleControl p i (decisionStateProcess p i π (m + 1) ω).prevContact
              (π i ⟨m + 1, hm_lt⟩ ⟨true, (decisionStateProcess p i π (m + 1) ω).prevContact⟩) :=
            hz_eq ▸ ha
          rw [ite_eq_left hok, hz_eq, stageUtility_eq_integral hp i (m + 1)
            (decisionStateProcess_prevContact_nonneg hp i π (m + 1) ω) hok.2 ha' hπ, ← hz_eq]
          set s := (decisionStateProcess p i π (m + 1) ω).prevContact
          have hcongr_su : (∫ t in s..p.horizon,
              (lockReward p i (m + 1) * opponentSurvival p i (m + 1) π t - p.tradeoff) *
                Real.exp (-cumRate (π i ⟨m + 1, hm_lt⟩
                  (decisionStateProcess p i π (m + 1) ω)) s t) *
                π i ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω) t) =
              (p.reward i ⟨m + 1, hm_lt⟩ - p.tradeoff) *
                ∫ t in s..p.horizon, Real.exp (-cumRate (π i ⟨m + 1, hm_lt⟩
                  (decisionStateProcess p i π (m + 1) ω)) s t) *
                  π i ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω) t := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            rw [opponentSurvival_succ p i m π t, lockReward_of_lt p i hm_lt]; ring
          rw [hcongr_su, integral_exp_neg_cumRate_mul hok.2.le ha]
          congr 2
          dsimp only [Φ, K, s]
          rw [cumRate_def]
          congr 2
          rw [hz_eq]
          exact setIntegral_Icc_clamp
            (decisionStateProcess_prevContact_nonneg hp i π (m + 1) ω)
            hok.2.le le_rfl
            (π i ⟨m + 1, hm_lt⟩ ⟨true, (decisionStateProcess p i π (m + 1) ω).prevContact⟩)
            (fun v hv ↦ ha'.nonneg hv) (fun v hv ↦ ha'.le_maxRate hv)
        · rw [ite_eq_right hok, stageUtility_def, ite_eq_right hok]
      exact heq_g ▸ hmeas_g
    have hbound_su : ∀ ω : GameSampleSpace p.numPlayers p.numLocks,
        ‖stageUtility p i (m + 1) (decisionStateProcess p i π (m + 1) ω)
          (π i ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω)) π‖ ≤
        p.reward i ⟨m + 1, hm_lt⟩ + p.tradeoff := by
      intro ω
      by_cases hok : (decisionStateProcess p i π (m + 1) ω).successful = true ∧
          (decisionStateProcess p i π (m + 1) ω).prevContact < p.horizon
      · have hs0 := decisionStateProcess_prevContact_nonneg hp i π (m + 1) ω
        have ha := (hπ i).control ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω)
        rw [stageUtility_def, ite_eq_left hok, lockReward_of_lt p i hm_lt,
          expectedCost_eq_one_sub_exp hok.2.le ha, successProb_def]
        simp_rw [opponentSurvival_succ p i m π, one_mul, integral_exp_neg_cumRate_mul hok.2.le ha]
        set c := cumRate (π i ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω))
          (decisionStateProcess p i π (m + 1) ω).prevContact p.horizon
        have hc_nn : 0 ≤ c := cumRate_nonneg hok.2.le fun u hu ↦ ha.nonneg ⟨hu.1, hu.2⟩
        have hexp_le : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc_nn)
        have h01 : 0 ≤ 1 - Real.exp (-c) ∧ 1 - Real.exp (-c) ≤ 1 :=
          ⟨by linarith, by linarith [Real.exp_pos (-c)]⟩
        rw [Real.norm_eq_abs, abs_sub_le_iff]
        constructor <;> nlinarith [hp.reward_nonneg i ⟨m + 1, hm_lt⟩, hp.tradeoff_pos]
      · rw [stageUtility_def, ite_eq_right hok, norm_zero]
        exact add_nonneg (hp.reward_nonneg i ⟨m + 1, hm_lt⟩) hp.tradeoff_pos.le
    have hint_su : Integrable (fun ω ↦
        stageUtility p i (m + 1) (decisionStateProcess p i π (m + 1) ω)
          (π i ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω)) π)
        (gameMeasure p.numPlayers p.numLocks) :=
      Integrable.of_bound hmeas_su.aestronglyMeasurable _ (ae_of_all _ hbound_su)
    have hint_prod' : Integrable ((realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π) ∘ e.symm)
        ((Measure.pi fun _ : { q // P q } ↦ expMeasure 1).prod
          (Measure.pi fun _ : { q // ¬P q } ↦ expMeasure 1)) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (by simpa [gameMeasure_def] using hint_pay)
    have hint_su_prod : Integrable ((fun ω ↦
        stageUtility p i (m + 1) (decisionStateProcess p i π (m + 1) ω)
          (π i ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω)) π) ∘ e.symm)
        ((Measure.pi fun _ : { q // P q } ↦ expMeasure 1).prod
          (Measure.pi fun _ : { q // ¬P q } ↦ expMeasure 1)) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (by simpa [gameMeasure_def] using hint_su)
    rw [gameMeasure_def, ← hmp.symm.integral_comp' (realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π),
      ← hmp.symm.integral_comp' (fun ω ↦ stageUtility p i (m + 1)
        (decisionStateProcess p i π (m + 1) ω)
        (π i ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω)) π)]
    change (∫ x, ((realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π) ∘ e.symm) x ∂_) =
      ∫ x, ((fun ω ↦ stageUtility p i (m + 1) (decisionStateProcess p i π (m + 1) ω)
        (π i ⟨m + 1, hm_lt⟩ (decisionStateProcess p i π (m + 1) ω)) π) ∘ e.symm) x ∂_
    rw [integral_prod _ hint_prod', integral_prod _ hint_su_prod]
    refine integral_congr_ae (ae_of_all _ fun ω_rest ↦ ?_)
    simp only [Function.comp_apply]
    rw [← hmp_self.integral_comp', ← hmp_self.integral_comp']
    rw [h_inner_eq ω_rest]
    have hsu_const : (fun x : ℝ ↦ stageUtility p i (m + 1)
        (decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self x)))
        (π i ⟨m + 1, hm_lt⟩
          (decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self x)))) π) =
        fun _ ↦ stageUtility p i (m + 1)
          (decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self 0)))
          (π i ⟨m + 1, hm_lt⟩
            (decisionStateProcess p i π (m + 1) (e.symm (ω_rest, e_self 0)))) π := by
      ext x
      rw [hz_indep ω_rest x]
    rw [hsu_const, integral_const, probReal_univ, one_smul]

/-- Trajectory-to-stage expectation identity: for any valid game and admissible strategy profile
$\pi$, the full-game stochastic payoff `acquisitionGamePayoff p i π` equals the sum of stage-wise
expected utilities
$\sum_{k=0}^{M-1} \mathbb{E}[r_k^i(z_k^i(\omega), \pi^i_k(z_k^i(\omega)); \pi^{-i})]$. -/
theorem acquisitionGamePayoff_eq_sum_stageUtility {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    acquisitionGamePayoff p i π =
      ∑ k : Fin p.numLocks,
        ∫ ω, stageUtility p i k.1 (decisionStateProcess p i π k.1 ω)
          (π i k (decisionStateProcess p i π k.1 ω)) π
          ∂(gameMeasure p.numPlayers p.numLocks) := by
  have _ : IsProbabilityMeasure (gameMeasure p.numPlayers p.numLocks) :=
    instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  rw [acquisitionGamePayoff_def, integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ ↦ stage_integral_eq_expected_stageUtility hp i k hπ
  · intro k _
    have h := measurable_and_bound_realizedStagePayoff hp i k hπ
    exact Integrable.of_bound h.1.aestronglyMeasurable _ (ae_of_all _ h.2)

/-- Full-game constrained best response on `admissibleStrategySet p`. -/
def IsFullGameBestResponse (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (σ : PlayerStrategy p.numLocks) : Prop :=
  GameTheory.IsBestResponseOn (admissibleStrategySet p) (acquisitionGamePayoff p) i π σ

/-- Definitional unfolding of `IsFullGameBestResponse`. -/
theorem isFullGameBestResponse_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (σ : PlayerStrategy p.numLocks) :
    IsFullGameBestResponse p i π σ =
      GameTheory.IsBestResponseOn (admissibleStrategySet p) (acquisitionGamePayoff p) i π σ :=
  rfl

/-- Full-game pure Nash equilibrium on `admissibleStrategySet p`. -/
def IsFullGameNashEquilibrium (p : AcquisitionGameParams)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) : Prop :=
  GameTheory.IsNashEquilibriumOn (admissibleStrategySet p) (acquisitionGamePayoff p) π

/-- Definitional unfolding of `IsFullGameNashEquilibrium`. -/
theorem isFullGameNashEquilibrium_def (p : AcquisitionGameParams)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    IsFullGameNashEquilibrium p π =
      GameTheory.IsNashEquilibriumOn (admissibleStrategySet p) (acquisitionGamePayoff p) π :=
  rfl

theorem isFullGameNashEquilibrium_iff_forall_isFullGameBestResponse
    (p : AcquisitionGameParams) (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    IsFullGameNashEquilibrium p π ↔ ∀ i, IsFullGameBestResponse p i π (π i) :=
  GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn

end Papers.arxiv_2009_02053

end
