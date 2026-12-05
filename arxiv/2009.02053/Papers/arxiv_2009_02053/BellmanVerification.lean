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

public import Papers.arxiv_2009_02053.DPVerification

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# Full-Game Dynamic Programming Verification

This module completes the multi-stage dynamic programming verification theorem of Vartika Singh
and Veeraruna Kavitha, *"Asymmetric Information Acquisition Games"* (`arXiv:2009.02053v1`).

## Main declarations

- `acquisitionGamePayoff_le_dpValueFun`: upper bound
  $\phi^i(\sigma, \pi^{-i}) \le v_0^i((1, 0); \pi^{-i})$ for every admissible strategy $\sigma$.
- `acquisitionGamePayoff_eq_dpValueFun_of_stageOptimal`: exact attainment
  $\phi^i(\sigma, \pi^{-i}) = v_0^i((1, 0); \pi^{-i})$ for any stagewise optimal strategy
  (`IsStageOptimalStrategy`).
- `dpValueFun_eq_sSup_acquisitionGamePayoff`: supremum characterization
  $v_0^i((1, 0); \pi^{-i}) = \sup_{\sigma \in S^i} \phi^i(\sigma, \pi^{-i})$.

## Source correspondence

- `CDC_Partial_2M_Locks.tex` Section 3 (Eq. (8), `CDC_Partial_2M_Locks.tex:327-332`, and Remark at
  `CDC_Partial_2M_Locks.tex:398-400`): multi-stage Bellman verification.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-- Stage-$(m+1)$ Bellman inequality and optimality equality along any trajectory. -/
theorem single_stage_dp_bellman_succ {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (m : ℕ) (hm_lt : m + 1 < p.numLocks)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ r, IsAdmissibleStrategy p r (π r))
    {σ : PlayerStrategy p.numLocks} (hσ : IsAdmissibleStrategy p i σ) :
    let π' := Function.update π i σ
    (∫ ω, (realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π' ω +
        dpValueFun p i (m + 2) (decisionStateProcess p i π' (m + 2) ω) π)
      ∂(gameMeasure p.numPlayers p.numLocks)) ≤
      ∫ ω, dpValueFun p i (m + 1) (decisionStateProcess p i π' (m + 1) ω) π
        ∂(gameMeasure p.numPlayers p.numLocks) ∧
    ((∀ s ∈ Set.Icc 0 p.horizon,
        IsOptimalStageControl (dpWeight p i (m + 1) π) p.tradeoff (p.maxRate i) s p.horizon 0
          (σ ⟨m + 1, hm_lt⟩ ⟨true, s⟩)) →
      (∫ ω, (realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π' ω +
          dpValueFun p i (m + 2) (decisionStateProcess p i π' (m + 2) ω) π)
        ∂(gameMeasure p.numPlayers p.numLocks)) =
        ∫ ω, dpValueFun p i (m + 1) (decisionStateProcess p i π' (m + 1) ω) π
          ∂(gameMeasure p.numPlayers p.numLocks)) := by
  intro π'
  have hπ' : ∀ r, IsAdmissibleStrategy p r (π' r) := fun r ↦ by
    by_cases hr : r = i
    · subst hr; simpa [π'] using hσ
    · simpa [π', hr] using hπ r
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (gameMeasure p.numPlayers p.numLocks) :=
    instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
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
      simp only [Set.mem_preimage, Set.mem_univ_pi, e_self, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h ↦ h ⟨q₀, not_not.mpr rfl⟩,
        fun h ⟨q, hq⟩ ↦ by have hqq : q = q₀ := not_not.mp hq; subst hqq; exact h⟩
    rw [e_self.map_apply, hpre]
    have hprod1 : ∏ q : { q : Fin p.numPlayers × Fin p.numLocks // ¬P q }, (expMeasure 1) (s q) =
        (expMeasure 1) (s ⟨q₀, not_not.mpr rfl⟩) := by
      refine Finset.prod_eq_single (⟨q₀, not_not.mpr rfl⟩ :
          { q : Fin p.numPlayers × Fin p.numLocks // ¬P q })
        (fun ⟨q, hq⟩ _ hqq ↦ by
          have hq2 : q = q₀ := not_not.mp hq; subst hq2; exact absurd rfl hqq)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    exact hprod1.symm
  have hz_indep : ∀ (ω_rest : { q // P q } → ℝ) (x : ℝ),
      decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self x)) =
        decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self 0)) := by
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
        decisionStateProcess p i π' k' (e.symm (ω_rest, e_self x)) =
          decisionStateProcess p i π' k' (e.symm (ω_rest, e_self 0)) := by
      intro k' hk'
      induction k' with
      | zero => rfl
      | succ k' ih' =>
        cases k' with
        | zero =>
          rw [decisionStateProcess_one, decisionStateProcess_one]
          have hs0 : ∀ r, stageZeroContact p r π' (e.symm (ω_rest, e_self x)) =
              stageZeroContact p r π' (e.symm (ω_rest, e_self 0)) := fun r ↦ by
            rw [stageZeroContact_def, stageZeroContact_def]
            split_ifs with h0
            · rw [hcoord r ⟨0, h0⟩ (Nat.succ_pos m)]
            · rfl
          simp_rw [hs0]
        | succ k' =>
          have hk'' : k' + 1 < p.numLocks := lt_of_lt_of_le (Nat.lt_of_succ_le hk') hm_lt.le
          rw [decisionStateProcess_succ_succ_eq hp i π' hk'',
            decisionStateProcess_succ_succ_eq hp i π' hk'',
            ih' (Nat.le_of_succ_le hk')]
          split_ifs with hok
          · rw [hcoord i ⟨k' + 1, hk''⟩ hk']
          · rfl
    exact hrec (m + 1) le_rfl
  have hm_r := measurable_and_bound_realizedStagePayoff hp i ⟨m + 1, hm_lt⟩ hπ'
  have hm_vN := measurable_and_bound_dpValueProcess hp i hπ hπ' (m + 2)
  have hm_v := measurable_and_bound_dpValueProcess hp i hπ hπ' (m + 1)
  have hint_lhs : Integrable (fun ω ↦ realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π' ω +
      dpValueFun p i (m + 2) (decisionStateProcess p i π' (m + 2) ω) π)
      (gameMeasure p.numPlayers p.numLocks) :=
    (Integrable.of_bound hm_r.1.aestronglyMeasurable _ (ae_of_all _ hm_r.2)).add
      (Integrable.of_bound hm_vN.1.aestronglyMeasurable _ (ae_of_all _ hm_vN.2.choose_spec))
  have hint_rhs : Integrable
      (fun ω ↦ dpValueFun p i (m + 1) (decisionStateProcess p i π' (m + 1) ω) π)
      (gameMeasure p.numPlayers p.numLocks) :=
    Integrable.of_bound hm_v.1.aestronglyMeasurable _ (ae_of_all _ hm_v.2.choose_spec)
  have hint_lhs_prod : Integrable ((fun ω ↦ realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π' ω +
      dpValueFun p i (m + 2) (decisionStateProcess p i π' (m + 2) ω) π) ∘ e.symm)
      ((Measure.pi fun _ : { q // P q } ↦ expMeasure 1).prod
        (Measure.pi fun _ : { q // ¬P q } ↦ expMeasure 1)) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (by simpa [gameMeasure_def] using hint_lhs)
  have hint_rhs_prod : Integrable ((fun ω ↦
      dpValueFun p i (m + 1) (decisionStateProcess p i π' (m + 1) ω) π) ∘ e.symm)
      ((Measure.pi fun _ : { q // P q } ↦ expMeasure 1).prod
        (Measure.pi fun _ : { q // ¬P q } ↦ expMeasure 1)) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (by simpa [gameMeasure_def] using hint_rhs)
  have h_inner_bound : ∀ (ω_rest : { q // P q } → ℝ),
      (∫ x : ℝ, (realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π' (e.symm (ω_rest, e_self x)) +
          dpValueFun p i (m + 2)
            (decisionStateProcess p i π' (m + 2) (e.symm (ω_rest, e_self x))) π)
        ∂(expMeasure 1)) ≤
      dpValueFun p i (m + 1) (decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self 0))) π ∧
      ((∀ s ∈ Set.Icc 0 p.horizon,
          IsOptimalStageControl (dpWeight p i (m + 1) π) p.tradeoff (p.maxRate i) s p.horizon 0
            (σ ⟨m + 1, hm_lt⟩ ⟨true, s⟩)) →
        (∫ x : ℝ, (realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π' (e.symm (ω_rest, e_self x)) +
            dpValueFun p i (m + 2)
              (decisionStateProcess p i π' (m + 2) (e.symm (ω_rest, e_self x))) π)
          ∂(expMeasure 1)) =
        dpValueFun p i (m + 1)
          (decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self 0))) π) := by
    intro ω_rest
    set z := decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self 0))
    by_cases hsuc : z.successful = true
    · have hz_eq : z = ⟨true, z.prevContact⟩ := DecisionState.ext hsuc rfl
      have hs0 := decisionStateProcess_prevContact_nonneg hp i π' (m + 1)
        (e.symm (ω_rest, e_self 0))
      have hsT := decisionStateProcess_prevContact_le_of_successful hp i π' (m + 1)
        (e.symm (ω_rest, e_self 0)) hsuc
      set s := z.prevContact
      set a := σ ⟨m + 1, hm_lt⟩ ⟨true, s⟩
      have ha_adm : IsAdmissibleControl p i s a := hσ.control ⟨m + 1, hm_lt⟩ ⟨true, s⟩
      have ha_stage : IsStageAdmissibleControl (p.maxRate i) s p.horizon a :=
        (isStageAdmissibleControl_iff_isAdmissibleControl i s a).mpr ha_adm
      have ha_eq : π' i ⟨m + 1, hm_lt⟩ z = a := by
        rw [hz_eq]; simp [π', a]
      have hfn_x : ∀ x : ℝ,
          realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π' (e.symm (ω_rest, e_self x)) +
            dpValueFun p i (m + 2)
              (decisionStateProcess p i π' (m + 2) (e.symm (ω_rest, e_self x))) π =
          (if contactTime p.horizon s a x ≤ p.horizon then
            dpWeight p i (m + 1) π (contactTime p.horizon s a x)
          else 0) -
            p.tradeoff * cumRate a s (min p.horizon (contactTime p.horizon s a x)) := by
        intro x
        rw [realizedStagePayoff_def, hz_indep ω_rest x, ite_eq_left hsuc]
        have hstep := decisionStateProcess_succ_succ_eq hp i π' hm_lt
          (e.symm (ω_rest, e_self x))
        rw [hz_indep ω_rest x, ite_eq_left hsuc] at hstep
        have hself_x : e.symm (ω_rest, e_self x) q₀ = x := by simp [e, P, e_self]
        rw [hstep, hself_x]
        dsimp only
        have ha_z : π' i ⟨m + 1, hm_lt⟩
            (decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self 0))) = a := ha_eq
        have hs_z :
            (decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self 0))).prevContact = s :=
          rfl
        simp only [ha_z, hs_z]
        set τ := contactTime p.horizon s a x
        by_cases hτ : τ ≤ p.horizon
        · rw [ite_eq_left (decide_eq_true hτ), ite_eq_left hτ, decide_eq_true hτ,
            dpWeight_def, lockReward_of_lt p i hm_lt, opponentSurvival_succ p i m π τ, mul_one]
          ring
        · rw [ite_eq_right (Bool.not_eq_true _ ▸ decide_eq_false hτ), ite_eq_right hτ,
            decide_eq_false hτ, dpValueFun_of_false]
          ring
      simp_rw [hfn_x]
      obtain ⟨Kw, hKw⟩ := lipschitzOnWith_dpWeight hp i (m + 1) hπ
      have hKw_s : LipschitzOnWith Kw (dpWeight p i (m + 1) π) (Set.Icc s p.horizon) :=
        hKw.mono (Set.Icc_subset_Icc_left hs0)
      obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hKw_s.continuousOn
      have hMw_nn : 0 ≤ Mw := (abs_nonneg _).trans (hMw s ⟨le_rfl, hsT⟩)
      have hint1 : Integrable (fun x : ℝ ↦
          if contactTime p.horizon s a x ≤ p.horizon then
            dpWeight p i (m + 1) π (contactTime p.horizon s a x)
          else 0) (expMeasure 1) := by
        refine Integrable.of_bound ?_ Mw (ae_of_all _ fun x ↦ ?_)
        · have hcont_proj : Continuous (fun t : ℝ ↦
              dpWeight p i (m + 1) π (Set.projIcc s p.horizon hsT t)) :=
            (continuousOn_iff_continuous_domRestrict.mp hKw_s.continuousOn).comp continuous_projIcc
          have hle_meas : MeasurableSet { x : ℝ | contactTime p.horizon s a x ≤ p.horizon } :=
            measurableSet_le (measurable_contactTime p.horizon s a) measurable_const
          have hmin_meas : Measurable (fun x : ℝ ↦ min p.horizon (contactTime p.horizon s a x)) :=
            measurable_const.min (measurable_contactTime p.horizon s a)
          have hm_ite : Measurable (fun x : ℝ ↦
              if contactTime p.horizon s a x ≤ p.horizon then
                dpWeight p i (m + 1) π
                  (Set.projIcc s p.horizon hsT (min p.horizon (contactTime p.horizon s a x)))
              else 0) :=
            Measurable.ite hle_meas (hcont_proj.measurable.comp hmin_meas) measurable_const
          refine hm_ite.aestronglyMeasurable.congr (ae_of_all _ fun x ↦ ?_)
          dsimp only
          by_cases hle : contactTime p.horizon s a x ≤ p.horizon
          · rw [ite_eq_left hle, ite_eq_left hle]
            have hmem : contactTime p.horizon s a x ∈ Set.Icc s p.horizon :=
              ⟨contactTime_ge_of_nonneg hsT _, hle⟩
            rw [min_eq_right hle, Set.projIcc_of_mem hsT hmem]
          · rw [ite_eq_right hle, ite_eq_right hle]
        · by_cases hle : contactTime p.horizon s a x ≤ p.horizon
          · rw [ite_eq_left hle]
            exact hMw _ ⟨contactTime_ge_of_nonneg hsT _, hle⟩
          · rw [ite_eq_right hle, norm_zero]
            exact hMw_nn
      have hint2 : Integrable (fun x : ℝ ↦
          p.tradeoff * cumRate a s (min p.horizon (contactTime p.horizon s a x)))
          (expMeasure 1) := by
        refine Integrable.const_mul (Integrable.of_bound ?_ (p.maxRate i * p.horizon)
          (ae_of_all _ fun x ↦ ?_)) _
        · have hcont_proj : Continuous (fun t : ℝ ↦
              cumRate a s (Set.projIcc s p.horizon hsT t)) :=
            (continuousOn_iff_continuous_domRestrict.mp
              (continuousOn_cumRate hp ha_adm hsT)).comp continuous_projIcc
          have heq_proj : (fun x : ℝ ↦
              cumRate a s (Set.projIcc s p.horizon hsT
                (min p.horizon (contactTime p.horizon s a x)))) =
              fun x ↦ cumRate a s (min p.horizon (contactTime p.horizon s a x)) := by
            ext x
            rw [Set.projIcc_of_mem hsT
              ⟨le_min hsT (contactTime_ge_of_nonneg hsT _), min_le_left _ _⟩]
          rw [← heq_proj]
          exact (hcont_proj.measurable.comp
            (measurable_const.min (measurable_contactTime p.horizon s a))).aestronglyMeasurable
        · have hmin_mem : min p.horizon (contactTime p.horizon s a x) ∈ Set.Icc s p.horizon :=
            ⟨le_min hsT (contactTime_ge_of_nonneg hsT _), min_le_left _ _⟩
          have hnn := cumRate_nonneg hmin_mem.1
            fun u hu ↦ ha_adm.nonneg ⟨hu.1, hu.2.trans hmin_mem.2⟩
          rw [Real.norm_of_nonneg hnn]
          have hsub := cumRate_sub_le le_rfl hmin_mem.1
            (ha_adm.intervalIntegrable le_rfl hmin_mem.1 hmin_mem.2) fun u hu ↦
            ha_adm.le_maxRate ⟨hu.1, hu.2.trans hmin_mem.2⟩
          rw [cumRate_self, sub_zero] at hsub
          exact hsub.trans (mul_le_mul_of_nonneg_left
            (by linarith [hmin_mem.2]) (hp.maxRate_pos i).le)
      have h1_eval := integral_indicator_contactTime_of_lipschitz hp hsT ha_adm hKw_s
      have h2_eval := integral_min_contactTime_of_lipschitz hp hsT ha_adm
        (lipschitzOnWith_cumRate hp ha_adm hsT)
      have hcont_uIcc : ContinuousOn (dpWeight p i (m + 1) π) (Set.uIcc s p.horizon) := by
        rw [Set.uIcc_of_le hsT]
        exact (continuousOn_dpWeight hp i (m + 1) hπ).mono (Set.Icc_subset_Icc_left hs0)
      have hint_w : IntervalIntegrable
          (fun t ↦ dpWeight p i (m + 1) π t * Real.exp (-cumRate a s t) * a t) volume s p.horizon :=
        (intervalIntegrable_congr fun t _ ↦ by ring).mp
          ((intervalIntegrable_exp_neg_cumRate_mul hp hsT ha_adm).continuousOn_mul hcont_uIcc)
      have hint_c := (intervalIntegrable_exp_neg_cumRate_mul hp hsT ha_adm).const_mul p.tradeoff
      have h_sub_int : (∫ t in s..p.horizon,
          dpWeight p i (m + 1) π t * Real.exp (-cumRate a s t) * a t) -
          (∫ t in s..p.horizon, p.tradeoff * (Real.exp (-cumRate a s t) * a t)) =
          ∫ t in s..p.horizon, (dpWeight p i (m + 1) π t - p.tradeoff) * a t *
            Real.exp (-cumRate a s t) := by
        rw [← intervalIntegral.integral_sub hint_w hint_c]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [integral_sub hint1 hint2, h1_eval, integral_const_mul, h2_eval,
        ← expectedCost_def, expectedCost_eq_one_sub_exp hsT ha_adm,
        ← integral_exp_neg_cumRate_mul hsT ha_adm,
        ← intervalIntegral.integral_const_mul, h_sub_int,
        ← stageControlObjective_zero_eq hsT (hp.maxRate_pos i).le
          ((continuousOn_dpWeight hp i (m + 1) hπ).mono (Set.Icc_subset_Icc_left hs0)) ha_stage,
        hz_eq, dpValueFun_eq_closedFormReducedValue i hm_lt ⟨hs0, hsT⟩ π]
      refine ⟨stageControlObjective_zero_le_closedForm hs0 hsT (hp.maxRate_pos i).le
          (continuousOn_dpWeight hp i (m + 1) hπ)
          (antitoneOn_dpWeight hp i (m + 1) hπ) ha_stage, fun hopt ↦ ?_⟩
      have hopts := (hopt s ⟨hs0, hsT⟩).2
      rw [← dpValueFun_eq_closedFormReducedValue i hm_lt ⟨hs0, hsT⟩ π,
        dpValueFun_eq_stageValueFun hp i hm_lt ⟨hs0, hsT⟩ hπ]
      exact hopts
    · have hz_false : z = ⟨false, z.prevContact⟩ :=
        DecisionState.ext (Bool.eq_false_iff.mpr hsuc) rfl
      have hfn_x : ∀ x : ℝ,
          realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π' (e.symm (ω_rest, e_self x)) +
            dpValueFun p i (m + 2)
              (decisionStateProcess p i π' (m + 2) (e.symm (ω_rest, e_self x))) π = 0 := by
        intro x
        rw [realizedStagePayoff_def, hz_indep ω_rest x, ite_eq_right hsuc]
        have hstep := decisionStateProcess_succ_succ_eq hp i π' hm_lt
          (e.symm (ω_rest, e_self x))
        rw [hz_indep ω_rest x, ite_eq_right hsuc] at hstep
        rw [hstep, dpValueFun_of_false, add_zero]
      simp_rw [hfn_x, integral_zero]
      rw [hz_false, dpValueFun_of_false]
      exact ⟨le_rfl, fun _ ↦ rfl⟩
  have hrew_both : ∀ g : GameSampleSpace p.numPlayers p.numLocks → ℝ,
      Integrable (g ∘ e.symm)
        ((Measure.pi fun _ : { q // P q } ↦ expMeasure 1).prod
          (Measure.pi fun _ : { q // ¬P q } ↦ expMeasure 1)) →
      (∫ ω, g ω ∂(gameMeasure p.numPlayers p.numLocks)) =
        ∫ ω_rest : { q // P q } → ℝ,
          (∫ x : ℝ, g (e.symm (ω_rest, e_self x)) ∂(expMeasure 1))
          ∂(Measure.pi fun _ : { q // P q } ↦ expMeasure 1) := by
    intro g hg_int
    rw [gameMeasure_def, ← hmp.symm.integral_comp' g]
    change (∫ z, (g ∘ e.symm) z ∂_) = _
    rw [integral_prod _ hg_int]
    refine integral_congr_ae (ae_of_all _ fun ω_rest ↦ ?_)
    simp only [Function.comp_apply]
    rw [← hmp_self.integral_comp']
  rw [hrew_both _ hint_lhs_prod, hrew_both _ hint_rhs_prod]
  have hrhs_inner : ∀ ω_rest : { q // P q } → ℝ,
      (∫ x : ℝ, dpValueFun p i (m + 1)
          (decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self x))) π ∂(expMeasure 1)) =
        dpValueFun p i (m + 1)
          (decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self 0))) π := by
    intro ω_rest
    have hconst : (fun x : ℝ ↦ dpValueFun p i (m + 1)
        (decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self x))) π) =
        fun _ ↦ dpValueFun p i (m + 1)
          (decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self 0))) π := by
      ext x; rw [hz_indep ω_rest x]
    rw [hconst, integral_const, probReal_univ, one_smul]
  simp_rw [hrhs_inner]
  have hint_l_outer := hint_lhs_prod.integral_prod_left
  have hint_r_outer := hint_rhs_prod.integral_prod_left
  have hint_l_congr : (fun ω_rest : { q // P q } → ℝ ↦
      ∫ x : ℝ, (realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π' (e.symm (ω_rest, e_self x)) +
        dpValueFun p i (m + 2)
          (decisionStateProcess p i π' (m + 2) (e.symm (ω_rest, e_self x))) π)
        ∂(expMeasure 1)) =
      fun ω_rest ↦ ∫ y : { q // ¬P q } → ℝ,
        ((fun ω ↦ realizedStagePayoff p i ⟨m + 1, hm_lt⟩ π' ω +
          dpValueFun p i (m + 2) (decisionStateProcess p i π' (m + 2) ω) π) ∘ e.symm)
          (ω_rest, y) ∂(Measure.pi fun _ ↦ expMeasure 1) := by
    ext ω_rest; simp only [Function.comp_apply]; rw [← hmp_self.integral_comp']
  have hint_r_congr : (fun ω_rest : { q // P q } → ℝ ↦
      dpValueFun p i (m + 1)
        (decisionStateProcess p i π' (m + 1) (e.symm (ω_rest, e_self 0))) π) =
      fun ω_rest ↦ ∫ y : { q // ¬P q } → ℝ,
        ((fun ω ↦ dpValueFun p i (m + 1) (decisionStateProcess p i π' (m + 1) ω) π) ∘ e.symm)
          (ω_rest, y) ∂(Measure.pi fun _ ↦ expMeasure 1) := by
    ext ω_rest
    simp only [Function.comp_apply]
    rw [← hmp_self.integral_comp', hrhs_inner ω_rest]
  refine ⟨?_, fun hopt ↦ ?_⟩
  · refine integral_mono_ae (hint_l_congr ▸ hint_l_outer) (hint_r_congr ▸ hint_r_outer) ?_
    exact ae_of_all _ fun ω_rest ↦ (h_inner_bound ω_rest).1
  · refine integral_congr_ae (ae_of_all _ fun ω_rest ↦ ?_)
    exact (h_inner_bound ω_rest).2 hopt

private lemma single_stage_dp_bellman {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers) (k : Fin p.numLocks)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m))
    {σ : PlayerStrategy p.numLocks} (hσ : IsAdmissibleStrategy p i σ) :
    let π' := Function.update π i σ
    (∫ ω, realizedStagePayoff p i k π' ω ∂(gameMeasure p.numPlayers p.numLocks)) +
      (∫ ω, dpValueFun p i (k.1 + 1) (decisionStateProcess p i π' (k.1 + 1) ω) π
        ∂(gameMeasure p.numPlayers p.numLocks)) ≤
      ∫ ω, dpValueFun p i k.1 (decisionStateProcess p i π' k.1 ω) π
        ∂(gameMeasure p.numPlayers p.numLocks) ∧
    ((∀ s ∈ Set.Icc 0 p.horizon,
        IsOptimalStageControl (dpWeight p i k.1 π) p.tradeoff (p.maxRate i) s p.horizon 0
          (σ k ⟨true, s⟩)) →
      (∫ ω, realizedStagePayoff p i k π' ω ∂(gameMeasure p.numPlayers p.numLocks)) +
        (∫ ω, dpValueFun p i (k.1 + 1) (decisionStateProcess p i π' (k.1 + 1) ω) π
          ∂(gameMeasure p.numPlayers p.numLocks)) =
        ∫ ω, dpValueFun p i k.1 (decisionStateProcess p i π' k.1 ω) π
          ∂(gameMeasure p.numPlayers p.numLocks)) := by
  intro π'
  have hπ' : ∀ m, IsAdmissibleStrategy p m (π' m) := fun m ↦ by
    by_cases hm : m = i
    · subst hm; simpa [π'] using hσ
    · simpa [π', hm] using hπ m
  have hm_r := measurable_and_bound_realizedStagePayoff hp i k hπ'
  have hint_r : Integrable (realizedStagePayoff p i k π')
      (gameMeasure p.numPlayers p.numLocks) :=
    Integrable.of_bound hm_r.1.aestronglyMeasurable _ (ae_of_all _ hm_r.2)
  have hm_vN := measurable_and_bound_dpValueProcess hp i hπ hπ' (k.1 + 1)
  have hint_vN : Integrable
      (fun ω ↦ dpValueFun p i (k.1 + 1) (decisionStateProcess p i π' (k.1 + 1) ω) π)
      (gameMeasure p.numPlayers p.numLocks) :=
    Integrable.of_bound hm_vN.1.aestronglyMeasurable _ (ae_of_all _ hm_vN.2.choose_spec)
  rw [← integral_add hint_r hint_vN]
  rcases k with ⟨k_val, hk_lt⟩
  cases k_val with
  | zero => exact single_stage_dp_bellman_zero hp i hπ hσ
  | succ m => exact single_stage_dp_bellman_succ hp i m hk_lt hπ hσ

private lemma prefix_dp_bellman {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m))
    {σ : PlayerStrategy p.numLocks} (hσ : IsAdmissibleStrategy p i σ)
    {n : ℕ} (hn : n ≤ p.numLocks) :
    let π' := Function.update π i σ
    (∑ k ∈ Finset.range n,
        if hk : k < p.numLocks then
          ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π' ω ∂(gameMeasure p.numPlayers p.numLocks)
        else 0) +
      (∫ ω, dpValueFun p i n (decisionStateProcess p i π' n ω) π
        ∂(gameMeasure p.numPlayers p.numLocks)) ≤
      dpValueFun p i 0 initialState π ∧
    ((∀ (k : Fin p.numLocks) (s : ℝ), s ∈ Set.Icc 0 p.horizon →
        IsOptimalStageControl (dpWeight p i k.1 π) p.tradeoff (p.maxRate i) s p.horizon 0
          (σ k ⟨true, s⟩)) →
      (∑ k ∈ Finset.range n,
          if hk : k < p.numLocks then
            ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π' ω ∂(gameMeasure p.numPlayers p.numLocks)
          else 0) +
        (∫ ω, dpValueFun p i n (decisionStateProcess p i π' n ω) π
          ∂(gameMeasure p.numPlayers p.numLocks)) =
        dpValueFun p i 0 initialState π) := by
  intro π'
  have _ : IsProbabilityMeasure (gameMeasure p.numPlayers p.numLocks) :=
    instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, decisionStateProcess_zero,
      integral_const, probReal_univ, one_smul]
    exact ⟨le_rfl, fun _ ↦ trivial⟩
  | succ m ih =>
    have hm_lt : m < p.numLocks := Nat.lt_of_succ_le hn
    have ih' := ih (Nat.le_of_succ_le hn)
    have hstep := single_stage_dp_bellman hp i ⟨m, hm_lt⟩ hπ hσ
    rw [Finset.sum_range_succ, dite_eq_left hm_lt]
    refine ⟨?_, fun hopt ↦ ?_⟩
    · have h1 : (∫ ω, realizedStagePayoff p i ⟨m, hm_lt⟩ π' ω
            ∂(gameMeasure p.numPlayers p.numLocks)) +
          (∫ ω, dpValueFun p i (m + 1) (decisionStateProcess p i π' (m + 1) ω) π
            ∂(gameMeasure p.numPlayers p.numLocks)) ≤
          ∫ ω, dpValueFun p i m (decisionStateProcess p i π' m ω) π
            ∂(gameMeasure p.numPlayers p.numLocks) := hstep.1
      linarith [ih'.1, h1]
    · have h1 := hstep.2 (hopt ⟨m, hm_lt⟩)
      have h2 := ih'.2 hopt
      linarith

/-- **Dynamic Programming Verification Upper Bound**:
For any valid game, admissible strategy profile $\pi$, and admissible deviation $\sigma$,
$$\phi^i(\sigma, \pi^{-i}) \le v_0^i((1, 0); \pi^{-i}).$$ -/
theorem acquisitionGamePayoff_le_dpValueFun {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m))
    {σ : PlayerStrategy p.numLocks} (hσ : IsAdmissibleStrategy p i σ) :
    acquisitionGamePayoff p i (Function.update π i σ) ≤ dpValueFun p i 0 initialState π := by
  let π' := Function.update π i σ
  have hπ' : ∀ m, IsAdmissibleStrategy p m (π' m) := fun m ↦ by
    by_cases hm : m = i
    · subst hm; simpa [π'] using hσ
    · simpa [π', hm] using hπ m
  have _ : IsProbabilityMeasure (gameMeasure p.numPlayers p.numLocks) :=
    instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  have hfull := (prefix_dp_bellman hp i hπ hσ le_rfl).1
  simp only [dpValueFun_of_ge p i le_rfl, integral_zero, add_zero] at hfull
  have hsum_eq : (∑ k ∈ Finset.range p.numLocks,
      if hk : k < p.numLocks then
        ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π' ω ∂(gameMeasure p.numPlayers p.numLocks)
      else 0) =
      acquisitionGamePayoff p i π' := by
    rw [acquisitionGamePayoff_def, integral_finsetSum, Finset.sum_fin_eq_sum_range (β := ℝ)]
    · intro k _
      have h := measurable_and_bound_realizedStagePayoff hp i k hπ'
      exact Integrable.of_bound h.1.aestronglyMeasurable _ (ae_of_all _ h.2)
  rwa [hsum_eq] at hfull

/-- Dynamic programming verification attainment: if $\sigma$ is stagewise optimal
(`IsStageOptimalStrategy p i π σ`), then $\sigma$ attains the initial DP value function:
$$\phi^i(\sigma, \pi^{-i}) = v_0^i((1, 0); \pi^{-i}).$$ -/
theorem acquisitionGamePayoff_eq_dpValueFun_of_stageOptimal {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m))
    {σ : PlayerStrategy p.numLocks} (hσ : IsStageOptimalStrategy p i π σ) :
    acquisitionGamePayoff p i (Function.update π i σ) = dpValueFun p i 0 initialState π := by
  let π' := Function.update π i σ
  have hπ' : ∀ m, IsAdmissibleStrategy p m (π' m) := fun m ↦ by
    by_cases hm : m = i
    · subst hm; simpa [π'] using hσ.1
    · simpa [π', hm] using hπ m
  have _ : IsProbabilityMeasure (gameMeasure p.numPlayers p.numLocks) :=
    instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  have hfull := (prefix_dp_bellman hp i hπ hσ.1 le_rfl).2 hσ.2
  simp only [dpValueFun_of_ge p i le_rfl, integral_zero, add_zero] at hfull
  have hsum_eq : (∑ k ∈ Finset.range p.numLocks,
      if hk : k < p.numLocks then
        ∫ ω, realizedStagePayoff p i ⟨k, hk⟩ π' ω ∂(gameMeasure p.numPlayers p.numLocks)
      else 0) =
      acquisitionGamePayoff p i π' := by
    rw [acquisitionGamePayoff_def, integral_finsetSum, Finset.sum_fin_eq_sum_range (β := ℝ)]
    · intro k _
      have h := measurable_and_bound_realizedStagePayoff hp i k hπ'
      exact Integrable.of_bound h.1.aestronglyMeasurable _ (ae_of_all _ h.2)
  rwa [hsum_eq] at hfull

end Papers.arxiv_2009_02053

end
