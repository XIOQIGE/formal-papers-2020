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

public import Papers.arxiv_2009_02053.StochasticDominance

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Stage Optimal Control, Closed-Form Threshold Value, and Monotonicity

This module formalizes the single-stage optimal control reduction, initial-state factorization,
closed-form threshold optimizer, dynamic programming principle, and start-time monotonicity for
`arXiv:2009.02053v1`.

## Main declarations

- **Single-stage optimal control problem**:
  `terminalCost`, `IsStageAdmissibleControl`, `stageControlObjective`, `stageValueFun`, and
  `IsOptimalStageControl`.
- **Initial-state factorization and control invariance**:
  `stageControlObjective_eq_mul_exp`, `stageValueFun_eq_mul_exp`,
  `isOptimalStageControl_iff_zero`, and `lemma_3`.
- **Explicit threshold optimizer and closed-form value function**:
  `optimalStageThreshold` ($\theta^* = \inf \{ t \in [0, T] : h(t) \le \nu \}$),
  `closedFormReducedValue`, `closedFormValue`, global optimality
  `stageValueFun_eq_closedFormValue`, and attainment `exists_optimalStageControl`.
- **Dynamic programming principle and start-time monotonicity**:
  `stageValueFun_dpp`, `stageValueFun_antitoneOn`, and `stageValueFun_strictAntiOn`.

## Source correspondence

- `CDC_Partial_2M_Locks.tex` Section 3 (Eqs. (11) and (13), `CDC_Partial_2M_Locks.tex:362-366`,
  `500-504`), Lemma 2 (`CDC_Partial_2M_Locks.tex:424-430`), and `Appendix_2M_locks.tex` Lemma 3
  (`Appendix_2M_locks.tex:409-432`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### Single-Stage Optimal Control Problem and Initial-State Factorization -/

/-- Terminal cost $g(x) = -\nu x e^{-x}$ in the single-stage optimal control problem. -/
noncomputable def terminalCost (ν x : ℝ) : ℝ :=
  -ν * x * Real.exp (-x)

/-- Definitional unfolding of `terminalCost`. -/
theorem terminalCost_def (ν x : ℝ) :
    terminalCost ν x = -ν * x * Real.exp (-x) :=
  rfl

/-- Admissibility of an open-loop control $a : \mathbb{R} \to \mathbb{R}$ on $[s, T]$ with
maximum rate $\beta$: $a$ is measurable and $0 \le a(t) \le \beta$ on $[s, T]$. -/
def IsStageAdmissibleControl (β s T : ℝ) (a : OpenLoopPolicy) : Prop :=
  Measurable a ∧ ∀ t ∈ Set.Icc s T, 0 ≤ a t ∧ a t ≤ β

/-- Definitional unfolding of `IsStageAdmissibleControl`. -/
theorem isStageAdmissibleControl_def (β s T : ℝ) (a : OpenLoopPolicy) :
    IsStageAdmissibleControl β s T a =
      (Measurable a ∧ ∀ t ∈ Set.Icc s T, 0 ≤ a t ∧ a t ≤ β) :=
  rfl

theorem IsStageAdmissibleControl.mono_start {β s₁ s₂ T : ℝ} (hs : s₁ ≤ s₂)
    {a : OpenLoopPolicy} (ha : IsStageAdmissibleControl β s₁ T a) :
    IsStageAdmissibleControl β s₂ T a :=
  ⟨ha.1, fun t ht ↦ ha.2 t ⟨hs.trans ht.1, ht.2⟩⟩

theorem IsStageAdmissibleControl.mono_end {β s T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {a : OpenLoopPolicy} (ha : IsStageAdmissibleControl β s T₂ a) :
    IsStageAdmissibleControl β s T₁ a :=
  ⟨ha.1, fun t ht ↦ ha.2 t ⟨ht.1, ht.2.trans hT⟩⟩

theorem isStageAdmissibleControl_thresholdControl {β s T : ℝ} (hβ : 0 ≤ β) (θ : ℝ) :
    IsStageAdmissibleControl β s T (thresholdControl β s θ) := by
  refine ⟨measurable_thresholdControl β s θ, fun t _ ↦ ?_⟩
  rw [thresholdControl_apply]
  split_ifs
  · exact ⟨hβ, le_rfl⟩
  · exact ⟨le_rfl, hβ⟩

theorem isStageAdmissibleControl_iff_isAdmissibleControl {p : AcquisitionGameParams}
    (i : Fin p.numPlayers) (s : ℝ) (a : OpenLoopPolicy) :
    IsStageAdmissibleControl (p.maxRate i) s p.horizon a ↔ IsAdmissibleControl p i s a := by
  simp [isStageAdmissibleControl_def, isAdmissibleControl_def]

/-- Objective functional $J_h(s, x, a)$ starting at time $s$ and initial cumulative rate $x$. -/
noncomputable def stageControlObjective (h : ℝ → ℝ) (ν _β s T x : ℝ)
    (a : OpenLoopPolicy) : ℝ :=
  (∫ t in s..T, (h t - ν * (x + cumRate a s t)) * a t * Real.exp (-(x + cumRate a s t))) +
    terminalCost ν (x + cumRate a s T)

/-- Definitional unfolding of `stageControlObjective`. -/
theorem stageControlObjective_def (h : ℝ → ℝ) (ν β s T x : ℝ) (a : OpenLoopPolicy) :
    stageControlObjective h ν β s T x a =
      (∫ t in s..T, (h t - ν * (x + cumRate a s t)) * a t * Real.exp (-(x + cumRate a s t))) +
        terminalCost ν (x + cumRate a s T) :=
  rfl

/-- Value function $u(s, x) = \sup_{a \in L^\infty[s, T]} J_h(s, x, a)$ for the single-stage
optimal control problem. -/
noncomputable def stageValueFun (h : ℝ → ℝ) (ν β s T x : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ a, IsStageAdmissibleControl β s T a ∧
    r = stageControlObjective h ν β s T x a }

/-- Definitional unfolding of `stageValueFun`. -/
theorem stageValueFun_def (h : ℝ → ℝ) (ν β s T x : ℝ) :
    stageValueFun h ν β s T x =
      sSup { r : ℝ | ∃ a, IsStageAdmissibleControl β s T a ∧
        r = stageControlObjective h ν β s T x a } :=
  rfl

/-- Optimality of an admissible control $a^*$ for `stageValueFun h ν β s T x`. -/
def IsOptimalStageControl (h : ℝ → ℝ) (ν β s T x : ℝ) (a : OpenLoopPolicy) : Prop :=
  IsStageAdmissibleControl β s T a ∧
    stageControlObjective h ν β s T x a = stageValueFun h ν β s T x

/-- Definitional unfolding of `IsOptimalStageControl`. -/
theorem isOptimalStageControl_def (h : ℝ → ℝ) (ν β s T x : ℝ) (a : OpenLoopPolicy) :
    IsOptimalStageControl h ν β s T x a =
      (IsStageAdmissibleControl β s T a ∧
        stageControlObjective h ν β s T x a = stageValueFun h ν β s T x) :=
  rfl

private def auxParams (T β : ℝ) : AcquisitionGameParams :=
  ⟨1, 1, max T 1, 1, fun _ ↦ max β 1, fun _ _ ↦ 0⟩

private lemma isValidGameParams_auxParams (T β : ℝ) : IsValidGameParams (auxParams T β) :=
  ⟨one_pos, one_pos, lt_of_lt_of_le one_pos (le_max_right T 1), one_pos,
    fun _ ↦ lt_of_lt_of_le one_pos (le_max_right β 1), fun _ _ ↦ le_rfl⟩

private noncomputable def cutControl (T : ℝ) (a : OpenLoopPolicy) : OpenLoopPolicy :=
  fun t ↦ if t ≤ T then a t else 0

private lemma isAdmissibleControl_cutControl {β s T : ℝ}
    {a : OpenLoopPolicy} (ha : IsStageAdmissibleControl β s T a) :
    IsAdmissibleControl (auxParams T β) ⟨0, one_pos⟩ s (cutControl T a) := by
  refine ⟨Measurable.ite measurableSet_Iic ha.1 measurable_const, fun t ht ↦ ?_⟩
  dsimp only [cutControl, auxParams]
  split_ifs with hle
  · have ht' : t ∈ Set.Icc s T := ⟨ht.1, hle⟩
    exact ⟨(ha.2 t ht').1, (ha.2 t ht').2.trans (le_max_left _ _)⟩
  · exact ⟨le_rfl, le_trans zero_le_one (le_max_right β 1)⟩

private lemma cumRate_cutControl_eq {s T u : ℝ} (hsu : s ≤ u) (huT : u ≤ T)
    (a : OpenLoopPolicy) :
    cumRate (cutControl T a) s u = cumRate a s u := by
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hsu] at hr
  exact ite_eq_left (hr.2.trans huT)

private lemma cumRate_cutControl_of_ge {β s T u : ℝ} (hsT : s ≤ T) (hTu : T ≤ u)
    (huM : u ≤ max T 1) {a : OpenLoopPolicy}
    (ha : IsStageAdmissibleControl β s T a) :
    cumRate (cutControl T a) s u = cumRate a s T := by
  have ha0 := isAdmissibleControl_cutControl ha
  have hint1 : IntervalIntegrable (cutControl T a) volume s T :=
    ha0.intervalIntegrable le_rfl hsT (le_max_left T 1)
  have hint2 : IntervalIntegrable (cutControl T a) volume T u :=
    ha0.intervalIntegrable hsT hTu huM
  have hzero : ∫ r in T..u, cutControl T a r = 0 := by
    rw [intervalIntegral.integral_of_le hTu]
    have hfn : EqOn (cutControl T a) (fun _ ↦ 0) (Set.Ioc T u) :=
      fun r hr ↦ ite_eq_right (not_le.mpr hr.1)
    rw [setIntegral_congr_fun measurableSet_Ioc hfn, integral_zero]
  rw [cumRate_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hzero,
    add_zero, ← cumRate_def]
  exact cumRate_cutControl_eq hsT le_rfl a

private lemma continuousOn_cumRate_stage {β s T : ℝ}
    (hsT : s ≤ T) {a : OpenLoopPolicy} (ha : IsStageAdmissibleControl β s T a) :
    ContinuousOn (cumRate a s) (Set.Icc s T) := by
  have hp0 := isValidGameParams_auxParams T β
  have ha0 := isAdmissibleControl_cutControl ha
  have hc := (continuousOn_cumRate hp0 ha0 (hsT.trans (le_max_left T 1))).mono
    (Set.Icc_subset_Icc_right (le_max_left T 1))
  exact hc.congr fun t ht ↦ (cumRate_cutControl_eq ht.1 ht.2 a).symm

/-- Integrability of $t \mapsto e^{-\bar{a}(s, t)} a(t)$ on $[s, T]$ for any stage-admissible
control $a$. -/
theorem intervalIntegrable_exp_neg_cumRate_mul_stage {β s T : ℝ}
    (hsT : s ≤ T) {a : OpenLoopPolicy} (ha : IsStageAdmissibleControl β s T a) :
    IntervalIntegrable (fun t ↦ Real.exp (-cumRate a s t) * a t) volume s T := by
  have hp0 := isValidGameParams_auxParams T β
  have ha0 := isAdmissibleControl_cutControl ha
  have hbase := (intervalIntegrable_exp_neg_cumRate_mul hp0
    (hsT.trans (le_max_left T 1)) ha0).mono_set
    (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hsT (le_max_left T 1)))
  refine (intervalIntegrable_congr fun t ht ↦ ?_).mp hbase
  have ht' : t ∈ Set.Icc s T := by
    rw [Set.uIoc_of_le hsT] at ht
    exact ⟨ht.1.le, ht.2⟩
  rw [cumRate_cutControl_eq ht'.1 ht'.2 a, cutControl, ite_eq_left ht'.2]

private lemma integral_exp_neg_cumRate_mul_stage {β s T : ℝ}
    (hsT : s ≤ T) {a : OpenLoopPolicy} (ha : IsStageAdmissibleControl β s T a) :
    ∫ t in s..T, Real.exp (-cumRate a s t) * a t = 1 - Real.exp (-cumRate a s T) := by
  have hp0 := isValidGameParams_auxParams T β
  have ha0 := isAdmissibleControl_cutControl ha
  have hT_le : T ≤ max T 1 := le_max_left T 1
  have hfull := integral_exp_neg_cumRate_mul (hsT.trans hT_le) ha0
  have hint_all :=
    intervalIntegrable_exp_neg_cumRate_mul hp0 (hsT.trans hT_le) ha0
  have hint1 := hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hsT hT_le))
  have hint2 := hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hsT hT_le))
  have hzero :
      ∫ t in T..max T 1, Real.exp (-cumRate (cutControl T a) s t) * cutControl T a t = 0 := by
    rw [intervalIntegral.integral_of_le hT_le]
    have hfn : EqOn (fun t ↦ Real.exp (-cumRate (cutControl T a) s t) * cutControl T a t)
        (fun _ ↦ 0) (Set.Ioc T (max T 1)) := fun t ht ↦ by
      simp [cutControl, not_le.mpr ht.1]
    rw [setIntegral_congr_fun measurableSet_Ioc hfn, integral_zero]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hcongr : ∫ t in s..T, Real.exp (-cumRate (cutControl T a) s t) * cutControl T a t =
      ∫ t in s..T, Real.exp (-cumRate a s t) * a t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hsT] at ht
    rw [cumRate_cutControl_eq ht.1 ht.2 a, cutControl, ite_eq_left ht.2]
  have hcumT : cumRate (cutControl T a) s (max T 1) = cumRate a s T :=
    cumRate_cutControl_of_ge hsT hT_le le_rfl ha
  dsimp only [auxParams] at hfull hsplit
  rw [hcumT] at hfull
  linarith

private lemma expectedCost_stage {β s T : ℝ}
    (hsT : s ≤ T) {a : OpenLoopPolicy} (ha : IsStageAdmissibleControl β s T a) :
    cumRate a s T * Real.exp (-cumRate a s T) +
      ∫ t in s..T, cumRate a s t * Real.exp (-cumRate a s t) * a t =
        1 - Real.exp (-cumRate a s T) := by
  have hp0 := isValidGameParams_auxParams T β
  have ha0 := isAdmissibleControl_cutControl ha
  have hT_le : T ≤ max T 1 := le_max_left T 1
  have hfull := expectedCost_eq_one_sub_exp (hsT.trans hT_le) ha0
  rw [expectedCost_def] at hfull
  have hint_all : IntervalIntegrable
      (fun t ↦ cumRate (cutControl T a) s t * Real.exp (-cumRate (cutControl T a) s t) *
        cutControl T a t) volume s (max T 1) := by
    have hbase := intervalIntegrable_exp_neg_cumRate_mul hp0 (hsT.trans hT_le) ha0
    have hc : ContinuousOn (cumRate (cutControl T a) s) (Set.uIcc s (max T 1)) := by
      rw [Set.uIcc_of_le (hsT.trans hT_le)]
      exact continuousOn_cumRate hp0 ha0 (hsT.trans hT_le)
    exact (intervalIntegrable_congr fun t _ ↦ by ring).mp (hbase.continuousOn_mul hc)
  have hint1 := hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hsT hT_le))
  have hint2 := hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hsT hT_le))
  have hzero : ∫ t in T..max T 1,
      cumRate (cutControl T a) s t * Real.exp (-cumRate (cutControl T a) s t) *
        cutControl T a t = 0 := by
    rw [intervalIntegral.integral_of_le hT_le]
    have hfn : EqOn
        (fun t ↦ cumRate (cutControl T a) s t * Real.exp (-cumRate (cutControl T a) s t) *
          cutControl T a t)
        (fun _ ↦ 0) (Set.Ioc T (max T 1)) := fun t ht ↦ by
      simp [cutControl, not_le.mpr ht.1]
    rw [setIntegral_congr_fun measurableSet_Ioc hfn, integral_zero]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hcongr : ∫ t in s..T,
      cumRate (cutControl T a) s t * Real.exp (-cumRate (cutControl T a) s t) * cutControl T a t =
      ∫ t in s..T, cumRate a s t * Real.exp (-cumRate a s t) * a t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hsT] at ht
    rw [cumRate_cutControl_eq ht.1 ht.2 a, cutControl, ite_eq_left ht.2]
  have hcumT : cumRate (cutControl T a) s (max T 1) = cumRate a s T :=
    cumRate_cutControl_of_ge hsT hT_le le_rfl ha
  dsimp only [auxParams] at hfull hsplit
  rw [hcumT] at hfull
  linarith

/-- Initial-state factorization of the stage objective: for any continuous weight $h$ on $[t, T]$,
any $t \le T$, any $x \in \mathbb{R}$, and any admissible control $a$,
$$J_h(t, x, a) = e^{-x}\big(J_h(t, 0, a) - \nu x\big).$$ -/
theorem stageControlObjective_eq_mul_exp {h : ℝ → ℝ} {ν β t T : ℝ}
    (htT : t ≤ T) (_hβ : 0 ≤ β) (hh : ContinuousOn h (Set.Icc t T)) (x : ℝ)
    {a : OpenLoopPolicy} (ha : IsStageAdmissibleControl β t T a) :
    stageControlObjective h ν β t T x a =
      Real.exp (-x) * (stageControlObjective h ν β t T 0 a - ν * x) := by
  have hint1 : IntervalIntegrable
      (fun s ↦ (h s - ν * cumRate a t s) * a s * Real.exp (-cumRate a t s)) volume t T := by
    have hbase := intervalIntegrable_exp_neg_cumRate_mul_stage htT ha
    have hcont_c : ContinuousOn (fun s ↦ h s - ν * cumRate a t s) (Set.uIcc t T) := by
      rw [Set.uIcc_of_le htT]
      exact hh.sub (continuousOn_const.mul (continuousOn_cumRate_stage htT ha))
    exact (intervalIntegrable_congr fun s _ ↦ by ring).mp (hbase.continuousOn_mul hcont_c)
  have hint2 : IntervalIntegrable
      (fun s ↦ ν * x * (a s * Real.exp (-cumRate a t s))) volume t T := by
    have hbase := intervalIntegrable_exp_neg_cumRate_mul_stage htT ha
    exact (intervalIntegrable_congr fun s _ ↦ by ring).mp (hbase.const_mul (ν * x))
  have heq_int :
      ∫ s in t..T, (h s - ν * (x + cumRate a t s)) * a s * Real.exp (-(x + cumRate a t s)) =
      Real.exp (-x) *
        ((∫ s in t..T, (h s - ν * cumRate a t s) * a s * Real.exp (-cumRate a t s)) -
          ν * x * (1 - Real.exp (-cumRate a t T))) := by
    have hcongr1 : (∫ s in t..T,
        (h s - ν * (x + cumRate a t s)) * a s * Real.exp (-(x + cumRate a t s))) =
        ∫ s in t..T, Real.exp (-x) *
          ((h s - ν * cumRate a t s) * a s * Real.exp (-cumRate a t s) -
            ν * x * (a s * Real.exp (-cumRate a t s))) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [neg_add, Real.exp_add]
      ring
    rw [hcongr1, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2]
    have hexp_int : ∫ s in t..T, ν * x * (a s * Real.exp (-cumRate a t s)) =
        ν * x * (1 - Real.exp (-cumRate a t T)) := by
      have hcomm : ∫ s in t..T, ν * x * (a s * Real.exp (-cumRate a t s)) =
          ν * x * ∫ s in t..T, Real.exp (-cumRate a t s) * a s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hcomm, integral_exp_neg_cumRate_mul_stage htT ha]
    rw [hexp_int]
  have hzero_int :
      (∫ s in t..T, (h s - ν * (0 + cumRate a t s)) * a s * Real.exp (-(0 + cumRate a t s))) =
      ∫ s in t..T, (h s - ν * cumRate a t s) * a s * Real.exp (-cumRate a t s) :=
    intervalIntegral.integral_congr fun s _ ↦ by simp
  rw [stageControlObjective_def, stageControlObjective_def, hzero_int, heq_int,
    terminalCost_def, terminalCost_def, zero_add, neg_add, Real.exp_add]
  ring

/-- Simplified integration-by-parts form of `stageControlObjective h ν β s T 0 a`:
$$J_h(s, 0, a) = \int_s^T (h(t) - \nu)\,a(t)\,e^{-\bar{a}(t)}\,dt.$$ -/
theorem stageControlObjective_zero_eq {h : ℝ → ℝ} {ν β s T : ℝ}
    (hsT : s ≤ T) (_hβ : 0 ≤ β) (hh : ContinuousOn h (Set.Icc s T))
    {a : OpenLoopPolicy} (ha : IsStageAdmissibleControl β s T a) :
    stageControlObjective h ν β s T 0 a =
      ∫ t in s..T, (h t - ν) * a t * Real.exp (-cumRate a s t) := by
  have hcost := expectedCost_stage hsT ha
  have hexp := integral_exp_neg_cumRate_mul_stage hsT ha
  have hcomm : ∫ t in s..T, cumRate a s t * a t * Real.exp (-cumRate a s t) =
      ∫ t in s..T, cumRate a s t * Real.exp (-cumRate a s t) * a t :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  have hcost' : cumRate a s T * Real.exp (-cumRate a s T) +
      ∫ t in s..T, cumRate a s t * a t * Real.exp (-cumRate a s t) =
      1 - Real.exp (-cumRate a s T) := by
    rw [hcomm]
    exact hcost
  have hint_h : IntervalIntegrable
      (fun t ↦ h t * a t * Real.exp (-cumRate a s t)) volume s T := by
    have hbase := intervalIntegrable_exp_neg_cumRate_mul_stage hsT ha
    have hh_u : ContinuousOn h (Set.uIcc s T) := by rwa [Set.uIcc_of_le hsT]
    exact (intervalIntegrable_congr fun t _ ↦ by ring).mp (hbase.continuousOn_mul hh_u)
  have hint_c : IntervalIntegrable
      (fun t ↦ ν * cumRate a s t * a t * Real.exp (-cumRate a s t)) volume s T := by
    have hbase := intervalIntegrable_exp_neg_cumRate_mul_stage hsT ha
    have hc_u : ContinuousOn (fun t ↦ ν * cumRate a s t) (Set.uIcc s T) := by
      rw [Set.uIcc_of_le hsT]
      exact continuousOn_const.mul (continuousOn_cumRate_stage hsT ha)
    exact (intervalIntegrable_congr fun t _ ↦ by ring).mp (hbase.continuousOn_mul hc_u)
  have hint_nu : IntervalIntegrable
      (fun t ↦ ν * a t * Real.exp (-cumRate a s t)) volume s T := by
    have hbase := intervalIntegrable_exp_neg_cumRate_mul_stage hsT ha
    exact (intervalIntegrable_congr fun t _ ↦ by ring).mp (hbase.const_mul ν)
  have hzero_int :
      (∫ t in s..T, (h t - ν * (0 + cumRate a s t)) * a t * Real.exp (-(0 + cumRate a s t))) =
      ∫ t in s..T, (h t - ν * cumRate a s t) * a t * Real.exp (-cumRate a s t) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp
  rw [stageControlObjective_def, terminalCost_def, zero_add, hzero_int]
  have hsplit1 : (∫ t in s..T, (h t - ν * cumRate a s t) * a t * Real.exp (-cumRate a s t)) =
      (∫ t in s..T, h t * a t * Real.exp (-cumRate a s t)) -
        ν * ∫ t in s..T, cumRate a s t * a t * Real.exp (-cumRate a s t) := by
    have hsub := intervalIntegral.integral_sub hint_h hint_c
    have hcongr : (∫ t in s..T, (h t - ν * cumRate a s t) * a t * Real.exp (-cumRate a s t)) =
        ∫ t in s..T, (h t * a t * Real.exp (-cumRate a s t) -
          ν * cumRate a s t * a t * Real.exp (-cumRate a s t)) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    have hpull : (∫ t in s..T, ν * cumRate a s t * a t * Real.exp (-cumRate a s t)) =
        ν * ∫ t in s..T, cumRate a s t * a t * Real.exp (-cumRate a s t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr, hsub, hpull]
  have hsplit2 : (∫ t in s..T, (h t - ν) * a t * Real.exp (-cumRate a s t)) =
      (∫ t in s..T, h t * a t * Real.exp (-cumRate a s t)) -
        ν * (1 - Real.exp (-cumRate a s T)) := by
    have hsub := intervalIntegral.integral_sub hint_h hint_nu
    have hcongr : (∫ t in s..T, (h t - ν) * a t * Real.exp (-cumRate a s t)) =
        ∫ t in s..T, (h t * a t * Real.exp (-cumRate a s t) -
          ν * a t * Real.exp (-cumRate a s t)) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    have hpull : (∫ t in s..T, ν * a t * Real.exp (-cumRate a s t)) =
        ν * (1 - Real.exp (-cumRate a s T)) := by
      rw [← hexp, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr, hsub, hpull]
  rw [hsplit1, hsplit2, ← hcost']
  ring

private lemma bddAbove_stageControlObjective_zero {h : ℝ → ℝ} {ν β s T : ℝ}
    (hsT : s ≤ T) (hβ : 0 ≤ β) (hh : ContinuousOn h (Set.Icc s T)) :
    BddAbove { r : ℝ | ∃ a, IsStageAdmissibleControl β s T a ∧
      r = stageControlObjective h ν β s T 0 a } := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hM_nn : 0 ≤ M := (abs_nonneg (h s)).trans (hM s ⟨le_rfl, hsT⟩)
  refine ⟨(M + |ν|) * β * (T - s), ?_⟩
  rintro r ⟨a, ha, rfl⟩
  rw [stageControlObjective_zero_eq hsT hβ hh ha]
  have hint_pos : IntervalIntegrable (fun _ : ℝ ↦ (M + |ν|) * β) volume s T :=
    intervalIntegrable_const
  have hint_lhs : IntervalIntegrable
      (fun t ↦ (h t - ν) * a t * Real.exp (-cumRate a s t)) volume s T := by
    have hbase := intervalIntegrable_exp_neg_cumRate_mul_stage hsT ha
    have hcont : ContinuousOn (fun t ↦ h t - ν) (Set.uIcc s T) := by
      rw [Set.uIcc_of_le hsT]
      exact hh.sub continuousOn_const
    exact (intervalIntegrable_congr fun t _ ↦ by ring).mp (hbase.continuousOn_mul hcont)
  have hle : ∫ t in s..T, (h t - ν) * a t * Real.exp (-cumRate a s t) ≤
      ∫ _ in s..T, (M + |ν|) * β := by
    refine intervalIntegral.integral_mono_on hsT hint_lhs hint_pos fun t ht ↦ ?_
    have hht : h t - ν ≤ M + |ν| := by
      have h1 : h t ≤ M := (le_abs_self (h t)).trans (hM t ht)
      have h2 : -ν ≤ |ν| := neg_le_abs ν
      linarith
    have ha_nn : 0 ≤ a t := (ha.2 t ht).1
    have ha_le : a t ≤ β := (ha.2 t ht).2
    have hcn : 0 ≤ cumRate a s t :=
      cumRate_nonneg ht.1 fun u hu ↦ (ha.2 u ⟨hu.1, hu.2.trans ht.2⟩).1
    have hexp1 : Real.exp (-cumRate a s t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hcn)
    have hprod1 : (h t - ν) * a t ≤ (M + |ν|) * β := by
      rcases le_total 0 (h t - ν) with hpos | hneg
      · exact mul_le_mul hht ha_le ha_nn (by positivity)
      · exact (mul_nonpos_of_nonpos_of_nonneg hneg ha_nn).trans (by positivity)
    calc (h t - ν) * a t * Real.exp (-cumRate a s t)
        ≤ (M + |ν|) * β * Real.exp (-cumRate a s t) :=
          mul_le_mul_of_nonneg_right hprod1 (Real.exp_pos _).le
      _ ≤ (M + |ν|) * β * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = (M + |ν|) * β := mul_one _
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

/-- Initial-state factorization of the stage value function: for any continuous weight $h$ on
$[t, T]$, any $t \le T$, and any $x \in \mathbb{R}$,
$$u(t, x) = e^{-x}\big(u(t, 0) - \nu x\big).$$ -/
theorem stageValueFun_eq_mul_exp {h : ℝ → ℝ} {ν β t T : ℝ}
    (htT : t ≤ T) (hβ : 0 ≤ β) (hh : ContinuousOn h (Set.Icc t T)) (x : ℝ) :
    stageValueFun h ν β t T x =
      Real.exp (-x) * (stageValueFun h ν β t T 0 - ν * x) := by
  let S0 : Set ℝ :=
    { r : ℝ | ∃ a, IsStageAdmissibleControl β t T a ∧ r = stageControlObjective h ν β t T 0 a }
  let Sx : Set ℝ :=
    { r : ℝ | ∃ a, IsStageAdmissibleControl β t T a ∧ r = stageControlObjective h ν β t T x a }
  have hS0_ne : S0.Nonempty :=
    ⟨stageControlObjective h ν β t T 0 (fun _ ↦ 0),
      ⟨fun _ ↦ 0, ⟨measurable_const, fun _ _ ↦ ⟨le_rfl, hβ⟩⟩, rfl⟩⟩
  have hS0_bdd : BddAbove S0 := bddAbove_stageControlObjective_zero htT hβ hh
  have hSx_ne : Sx.Nonempty :=
    ⟨stageControlObjective h ν β t T x (fun _ ↦ 0),
      ⟨fun _ ↦ 0, ⟨measurable_const, fun _ _ ↦ ⟨le_rfl, hβ⟩⟩, rfl⟩⟩
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hSx_bdd : BddAbove Sx := by
    obtain ⟨B, hB⟩ := hS0_bdd
    refine ⟨Real.exp (-x) * (B - ν * x), ?_⟩
    rintro r ⟨a, ha, rfl⟩
    rw [stageControlObjective_eq_mul_exp htT hβ hh x ha]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hB ⟨a, ha, rfl⟩) _) hexp_pos.le
  apply le_antisymm
  · refine csSup_le hSx_ne ?_
    rintro r ⟨a, ha, rfl⟩
    rw [stageControlObjective_eq_mul_exp htT hβ hh x ha]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (le_csSup hS0_bdd ⟨a, ha, rfl⟩) _) hexp_pos.le
  · rw [← le_div_iff₀' hexp_pos, sub_le_iff_le_add]
    refine csSup_le hS0_ne ?_
    rintro r ⟨a, ha, rfl⟩
    have hle_x : Real.exp (-x) * (stageControlObjective h ν β t T 0 a - ν * x) ≤ sSup Sx := by
      rw [← stageControlObjective_eq_mul_exp htT hβ hh x ha]
      exact le_csSup hSx_bdd ⟨a, ha, rfl⟩
    rw [← le_div_iff₀' hexp_pos] at hle_x
    dsimp only [Sx] at hle_x
    rw [← stageValueFun_def] at hle_x
    linarith

/-- Initial-state independence of optimal stage controls: an admissible control $a^*$ maximizes
$J_h(t, x, a)$ if and only if it maximizes $J_h(t, 0, a)$. -/
theorem isOptimalStageControl_iff_zero {h : ℝ → ℝ} {ν β t T : ℝ}
    (htT : t ≤ T) (hβ : 0 ≤ β) (hh : ContinuousOn h (Set.Icc t T)) (x : ℝ)
    (a : OpenLoopPolicy) :
    IsOptimalStageControl h ν β t T x a ↔ IsOptimalStageControl h ν β t T 0 a := by
  simp only [isOptimalStageControl_def]
  constructor
  · rintro ⟨ha, hopt⟩
    refine ⟨ha, ?_⟩
    rw [stageControlObjective_eq_mul_exp htT hβ hh x ha,
      stageValueFun_eq_mul_exp htT hβ hh x] at hopt
    have hsub := mul_left_cancel₀ (Real.exp_pos (-x)).ne' hopt
    linarith
  · rintro ⟨ha, hopt⟩
    refine ⟨ha, ?_⟩
    rw [stageControlObjective_eq_mul_exp htT hβ hh x ha,
      stageValueFun_eq_mul_exp htT hβ hh x, hopt]

/-- Combined initial-state factorization and control-invariance equivalence for single-stage
optimal control. -/
theorem lemma_3 {h : ℝ → ℝ} {ν β t T : ℝ}
    (htT : t ≤ T) (hβ : 0 ≤ β) (hh : ContinuousOn h (Set.Icc t T)) (x : ℝ) :
    (∀ a, IsStageAdmissibleControl β t T a →
      stageControlObjective h ν β t T x a =
        Real.exp (-x) * (stageControlObjective h ν β t T 0 a - ν * x)) ∧
    stageValueFun h ν β t T x =
      Real.exp (-x) * (stageValueFun h ν β t T 0 - ν * x) ∧
    (∀ a, IsOptimalStageControl h ν β t T x a ↔ IsOptimalStageControl h ν β t T 0 a) :=
  ⟨fun _ ha ↦ stageControlObjective_eq_mul_exp htT hβ hh x ha,
    stageValueFun_eq_mul_exp htT hβ hh x,
    isOptimalStageControl_iff_zero htT hβ hh x⟩

/-! ### Explicit Closed-Form Threshold Optimizer and Value Function -/

/-- Optimal switching threshold $\theta^* = \inf \{ t \in [0, T] : h(t) \le \nu \}$
(with $\inf \emptyset = T$) for the single-stage optimal control problem. -/
noncomputable def optimalStageThreshold (h : ℝ → ℝ) (ν T : ℝ) : ℝ :=
  sInf ({ t ∈ Set.Icc 0 T | h t ≤ ν } ∪ {T})

/-- Definitional unfolding of `optimalStageThreshold`. -/
theorem optimalStageThreshold_def (h : ℝ → ℝ) (ν T : ℝ) :
    optimalStageThreshold h ν T = sInf ({ t ∈ Set.Icc 0 T | h t ≤ ν } ∪ {T}) :=
  rfl

theorem optimalStageThreshold_mem_Icc {h : ℝ → ℝ} {ν T : ℝ} (hT : 0 ≤ T) :
    optimalStageThreshold h ν T ∈ Set.Icc 0 T := by
  let S : Set ℝ := { t ∈ Set.Icc 0 T | h t ≤ ν } ∪ {T}
  have hS_ne : S.Nonempty := ⟨T, Or.inr rfl⟩
  have hS_sub : S ⊆ Set.Icc 0 T := by
    rintro t (ht | rfl)
    · exact ht.1
    · exact ⟨hT, le_rfl⟩
  exact ⟨le_csInf hS_ne fun t ht ↦ (hS_sub ht).1,
    csInf_le ⟨0, fun t ht ↦ (hS_sub ht).1⟩ (Or.inr rfl)⟩

theorem lt_of_lt_optimalStageThreshold {h : ℝ → ℝ} {ν T : ℝ}
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hlt : t < optimalStageThreshold h ν T) :
    ν < h t := by
  by_contra hle
  have hle' : h t ≤ ν := not_lt.mp hle
  have hmem : t ∈ { u ∈ Set.Icc 0 T | h u ≤ ν } ∪ {T} := Or.inl ⟨ht, hle'⟩
  have hbdd : BddBelow ({ u ∈ Set.Icc 0 T | h u ≤ ν } ∪ {T}) := by
    refine ⟨0, ?_⟩
    rintro u (hu | rfl)
    · exact hu.1.1
    · exact ht.1.trans ht.2
  exact not_le.mpr hlt (csInf_le hbdd hmem)

theorem optimalStageThreshold_spec_of_lt {h : ℝ → ℝ} {ν T : ℝ} (hT : 0 ≤ T)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hlt : optimalStageThreshold h ν T < T) :
    h (optimalStageThreshold h ν T) ≤ ν := by
  let S₁ : Set ℝ := { t ∈ Set.Icc 0 T | h t ≤ ν }
  let S : Set ℝ := S₁ ∪ {T}
  have hS₁_closed : IsClosed S₁ := hh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_closed : IsClosed S := hS₁_closed.union isClosed_singleton
  have hS_ne : S.Nonempty := ⟨T, Or.inr rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro t (ht | rfl)
    · exact ht.1.1
    · exact hT
  have hmem := hS_closed.csInf_mem hS_ne hS_bdd
  rcases hmem with h1 | h2
  · exact h1.2
  · exact absurd (Set.mem_singleton_iff.mp h2) hlt.ne

theorem le_of_optimalStageThreshold_le {h : ℝ → ℝ} {ν T : ℝ} (hT : 0 ≤ T)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T))
    (hlt : optimalStageThreshold h ν T < T) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hle : optimalStageThreshold h ν T ≤ t) :
    h t ≤ ν :=
  (hanti (optimalStageThreshold_mem_Icc hT) ht hle).trans
    (optimalStageThreshold_spec_of_lt hT hh hlt)

theorem eq_of_pos_of_lt_optimalStageThreshold {h : ℝ → ℝ} {ν T : ℝ} (hT : 0 ≤ T)
    (hh : ContinuousOn h (Set.Icc 0 T))
    (hpos : 0 < optimalStageThreshold h ν T) (hlt : optimalStageThreshold h ν T < T) :
    h (optimalStageThreshold h ν T) = ν := by
  set θ := optimalStageThreshold h ν T
  have hle : h θ ≤ ν := optimalStageThreshold_spec_of_lt hT hh hlt
  have hge : ν ≤ h θ := by
    have hmem : θ ∈ Set.Icc 0 T := optimalStageThreshold_mem_Icc hT
    have hcont_at : ContinuousWithinAt h (Set.Icc 0 T) θ := hh θ hmem
    have hlim : Tendsto h (𝓝[Set.Ioo 0 θ] θ) (𝓝 (h θ)) :=
      hcont_at.tendsto.mono_left (nhdsWithin_mono θ fun u hu ↦ ⟨hu.1.le, hu.2.le.trans hmem.2⟩)
    have hne_bot : (𝓝[Set.Ioo 0 θ] θ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hpos.ne]
      exact ⟨hpos.le, le_rfl⟩
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (lt_of_lt_optimalStageThreshold ⟨hu.1.le, hu.2.le.trans hmem.2⟩ hu.2).le
  exact hle.antisymm hge

/-- Closed-form reduced value function $w(s) = u(s, 0)$:
$w(s) = \mathbf{1}_{\{s < \theta^*\}} e^{\beta s}
\int_s^{\theta^*} (h(t) - \nu)\beta e^{-\beta t}\,dt$. -/
noncomputable def closedFormReducedValue (h : ℝ → ℝ) (ν β T s : ℝ) : ℝ :=
  if s < optimalStageThreshold h ν T then
    Real.exp (β * s) * ∫ t in s..optimalStageThreshold h ν T, (h t - ν) * β * Real.exp (-β * t)
  else
    0

/-- Definitional unfolding of `closedFormReducedValue`. -/
theorem closedFormReducedValue_def (h : ℝ → ℝ) (ν β T s : ℝ) :
    closedFormReducedValue h ν β T s =
      if s < optimalStageThreshold h ν T then
        Real.exp (β * s) *
          ∫ t in s..optimalStageThreshold h ν T, (h t - ν) * β * Real.exp (-β * t)
      else
        0 :=
  rfl

/-- Closed-form value function $u(s, x) = e^{-x}(w(s) - \nu x)$. -/
noncomputable def closedFormValue (h : ℝ → ℝ) (ν β T s x : ℝ) : ℝ :=
  Real.exp (-x) * (closedFormReducedValue h ν β T s - ν * x)

/-- Definitional unfolding of `closedFormValue`. -/
theorem closedFormValue_def (h : ℝ → ℝ) (ν β T s x : ℝ) :
    closedFormValue h ν β T s x =
      Real.exp (-x) * (closedFormReducedValue h ν β T s - ν * x) :=
  rfl

theorem closedFormReducedValue_of_le {h : ℝ → ℝ} {ν β T s : ℝ}
    (hs : optimalStageThreshold h ν T ≤ s) :
    closedFormReducedValue h ν β T s = 0 :=
  ite_eq_right (not_lt.mpr hs)

theorem closedFormReducedValue_eq_integral_of_le {h : ℝ → ℝ} {ν β T s : ℝ}
    (hs : s ≤ optimalStageThreshold h ν T) :
    closedFormReducedValue h ν β T s =
      Real.exp (β * s) *
        ∫ t in s..optimalStageThreshold h ν T, (h t - ν) * β * Real.exp (-β * t) := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp [closedFormReducedValue_def]
  · rw [closedFormReducedValue_def, ite_eq_left hlt]

theorem closedFormReducedValue_eq_integral_shift {h : ℝ → ℝ} {ν β T s : ℝ}
    (hs : s ≤ optimalStageThreshold h ν T) :
    closedFormReducedValue h ν β T s =
      ∫ t in s..optimalStageThreshold h ν T, (h t - ν) * β * Real.exp (-β * (t - s)) := by
  rw [closedFormReducedValue_eq_integral_of_le hs, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hexp : Real.exp (β * s) * Real.exp (-β * t) = Real.exp (-β * (t - s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (β * s) * ((h t - ν) * β * Real.exp (-β * t))
      = (h t - ν) * β * (Real.exp (β * s) * Real.exp (-β * t)) := by ring
    _ = (h t - ν) * β * Real.exp (-β * (t - s)) := by rw [hexp]

theorem closedFormReducedValue_nonneg {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ closedFormReducedValue h ν β T s := by
  dsimp only [closedFormReducedValue]
  split_ifs with hlt
  · refine mul_nonneg (Real.exp_pos _).le ?_
    rw [intervalIntegral.integral_of_le hlt.le]
    refine setIntegral_nonneg_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ t ∂volume, t ≠ optimalStageThreshold h ν T := ae_iff.2 (by simp)
    filter_upwards [hne] with t ht_ne ht_mem
    have hmem : t ∈ Set.Icc 0 T :=
      ⟨hs.trans ht_mem.1.le, ht_mem.2.trans (optimalStageThreshold_mem_Icc hT).2⟩
    have ht_lt : t < optimalStageThreshold h ν T := ht_mem.2.lt_of_ne ht_ne
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (lt_of_lt_optimalStageThreshold hmem ht_lt).le) hβ)
      (Real.exp_pos _).le
  · exact le_rfl

theorem closedFormReducedValue_le_sub {h : ℝ → ℝ} {ν β T s : ℝ}
    (hs0 : 0 ≤ s) (hβ : 0 ≤ β) (hanti : AntitoneOn h (Set.Icc 0 T))
    (hlt : s < optimalStageThreshold h ν T) (hθT : optimalStageThreshold h ν T ≤ T) :
    closedFormReducedValue h ν β T s ≤ h s - ν := by
  set θ := optimalStageThreshold h ν T
  rw [closedFormReducedValue_eq_integral_shift hlt.le]
  have hsT : s ≤ T := hlt.le.trans hθT
  have hexp_cont : Continuous (fun t : ℝ ↦ (h s - ν) * β * Real.exp (-β * (t - s))) :=
    continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hle_const : ∫ t in s..θ, (h t - ν) * β * Real.exp (-β * (t - s)) ≤
      ∫ t in s..θ, (h s - ν) * β * Real.exp (-β * (t - s)) := by
    have hint2 : IntervalIntegrable
        (fun t ↦ (h s - ν) * β * Real.exp (-β * (t - s))) volume s θ :=
      hexp_cont.continuousOn.intervalIntegrable
    by_cases hint1 : IntervalIntegrable
        (fun t ↦ (h t - ν) * β * Real.exp (-β * (t - s))) volume s θ
    · refine intervalIntegral.integral_mono_on hlt.le hint1 hint2 fun t ht ↦ ?_
      have hht : h t ≤ h s := hanti ⟨hs0, hsT⟩ ⟨hs0.trans ht.1, ht.2.trans hθT⟩ ht.1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hht ν) hβ)
        (Real.exp_pos _).le
    · rw [intervalIntegral.integral_undef hint1]
      exact intervalIntegral.integral_nonneg hlt.le fun t _ ↦
        mul_nonneg (mul_nonneg (sub_nonneg.mpr (lt_of_lt_optimalStageThreshold ⟨hs0, hsT⟩ hlt).le)
          hβ) (Real.exp_pos _).le
  have hval : ∫ t in s..θ, (h s - ν) * β * Real.exp (-β * (t - s)) =
      (h s - ν) * (1 - Real.exp (-β * (θ - s))) := by
    have hderiv : ∀ t ∈ Set.uIcc s θ,
        HasDerivAt (fun u : ℝ ↦ -(h s - ν) * Real.exp (-β * (u - s)))
          ((h s - ν) * β * Real.exp (-β * (t - s))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -β * (u - s)) (-β) t := by
        simpa using ((hasDerivAt_id t).sub_const s).const_mul (-β)
      convert h1.exp.const_mul (-(h s - ν)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      hexp_cont.continuousOn.intervalIntegrable]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    ring
  have hpos : 0 ≤ h s - ν := sub_nonneg.mpr (lt_of_lt_optimalStageThreshold ⟨hs0, hsT⟩ hlt).le
  have hexp_le : 1 - Real.exp (-β * (θ - s)) ≤ 1 := by
    linarith [Real.exp_pos (-β * (θ - s))]
  calc ∫ t in s..θ, (h t - ν) * β * Real.exp (-β * (t - s))
      ≤ (h s - ν) * (1 - Real.exp (-β * (θ - s))) := hle_const.trans_eq hval
    _ ≤ (h s - ν) * 1 := mul_le_mul_of_nonneg_left hexp_le hpos
    _ = h s - ν := mul_one _

private lemma intervalIntegral_pos_of_lt_threshold {h : ℝ → ℝ} {ν β T s a b : ℝ}
    (hT : 0 ≤ T) (hβ : 0 < β) (hh : ContinuousOn h (Set.Icc 0 T))
    (h0a : 0 ≤ a) (hab : a < b) (hbθ : b ≤ optimalStageThreshold h ν T) (_hsa : s ≤ a) :
    0 < ∫ t in a..b, (h t - ν) * β * Real.exp (-β * (t - s)) := by
  set θ := optimalStageThreshold h ν T
  have hθT : θ ≤ T := (optimalStageThreshold_mem_Icc hT).2
  set c := (a + b) / 2
  have hac : a < c := by dsimp only [c]; linarith
  have hcb : c < b := by dsimp only [c]; linarith
  have hcθ : c < θ := hcb.trans_le hbθ
  have hc_mem : c ∈ Set.Icc 0 T := ⟨h0a.trans hac.le, hcθ.le.trans hθT⟩
  let f : ℝ → ℝ := fun t ↦ (h t - ν) * β * Real.exp (-β * (t - s))
  have hf_pos : 0 < f c :=
    mul_pos (mul_pos (sub_pos.mpr (lt_of_lt_optimalStageThreshold hc_mem hcθ)) hβ) (Real.exp_pos _)
  have hf_cont_c : ContinuousWithinAt f (Set.Icc 0 T) c := by
    refine (((hh c hc_mem).sub continuousWithinAt_const).mul continuousWithinAt_const).mul ?_
    exact (Real.continuous_exp.continuousAt.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt)).continuousWithinAt
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousWithinAt_iff.mp hf_cont_c (f c / 2) (half_pos hf_pos)
  set r := min (min (c - a) (b - c)) (δ / 2)
  have hr_pos : 0 < r := lt_min (lt_min (sub_pos.mpr hac) (sub_pos.mpr hcb)) (half_pos hδ_pos)
  have har : a ≤ c - r := by
    linarith [min_le_left (min (c - a) (b - c)) (δ / 2), min_le_left (c - a) (b - c)]
  have hrr : c - r ≤ c + r := by linarith
  have hrb : c + r ≤ b := by
    linarith [min_le_left (min (c - a) (b - c)) (δ / 2), min_le_right (c - a) (b - c)]
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc h0a (hbθ.trans hθT)
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    refine (((hh.mono hsub).sub continuousOn_const).mul continuousOn_const).mul ?_
    exact Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hi1 : IntervalIntegrable f volume a (c - r) :=
    (hf_cont.mono (Set.Icc_subset_Icc_right (hrr.trans hrb))).intervalIntegrable_of_Icc har
  have hi2 : IntervalIntegrable f volume (c - r) (c + r) :=
    (hf_cont.mono (Set.Icc_subset_Icc har hrb)).intervalIntegrable_of_Icc hrr
  have hi3 : IntervalIntegrable f volume (c + r) b :=
    (hf_cont.mono (Set.Icc_subset_Icc_left (har.trans hrr))).intervalIntegrable_of_Icc hrb
  have hp1 : 0 ≤ ∫ t in a..(c - r), f t := by
    refine intervalIntegral.integral_nonneg har fun t ht ↦ ?_
    have hmem : t ∈ Set.Icc 0 T := ⟨h0a.trans ht.1, ht.2.trans (hrr.trans (hrb.trans
      (hbθ.trans hθT)))⟩
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (lt_of_lt_optimalStageThreshold hmem
      ((ht.2.trans_lt (by linarith)).trans_le hbθ)).le) hβ.le) (Real.exp_pos _).le
  have hp3 : 0 ≤ ∫ t in (c + r)..b, f t := by
    rw [intervalIntegral.integral_of_le hrb]
    refine setIntegral_nonneg_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ t ∂volume, t ≠ b := ae_iff.2 (by simp)
    filter_upwards [hne] with t ht_ne ht_mem
    have hmem : t ∈ Set.Icc 0 T := ⟨h0a.trans (har.trans (hrr.trans ht_mem.1.le)),
      ht_mem.2.trans (hbθ.trans hθT)⟩
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (lt_of_lt_optimalStageThreshold hmem
      ((ht_mem.2.lt_of_ne ht_ne).trans_le hbθ)).le) hβ.le) (Real.exp_pos _).le
  have hp2 : 0 < ∫ t in (c - r)..(c + r), f t := by
    have hlow : ∫ _ in (c - r)..(c + r), f c / 2 ≤ ∫ t in (c - r)..(c + r), f t := by
      refine intervalIntegral.integral_mono_on hrr intervalIntegrable_const hi2 fun t ht ↦ ?_
      have hmem : t ∈ Set.Icc 0 T := ⟨h0a.trans (har.trans ht.1),
        ht.2.trans (hrb.trans (hbθ.trans hθT))⟩
      have hdist : dist t c < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        have hr_half : r ≤ δ / 2 := min_le_right _ _
        constructor <;> linarith [ht.1, ht.2]
      have hball := hδ_ball hmem hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hball
      linarith
    have hcp : 0 < ∫ _ in (c - r)..(c + r), f c / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have : (c + r) - (c - r) = 2 * r := by ring
      rw [this]
      positivity
    exact hcp.trans_le hlow
  have hs_a := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hs_b := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
  linarith

private lemma closedFormReducedValue_eq_integral_zero_sub {h : ℝ → ℝ} {ν β T s : ℝ}
    (hs : s ≤ optimalStageThreshold h ν T) :
    closedFormReducedValue h ν β T s =
      ∫ u in (0 : ℝ)..(optimalStageThreshold h ν T - s),
        (h (s + u) - ν) * β * Real.exp (-β * u) := by
  rw [closedFormReducedValue_eq_integral_shift hs]
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun t ↦ (h t - ν) * β * Real.exp (-β * (t - s))) s (a := 0)
    (b := optimalStageThreshold h ν T - s)
  simp only [add_zero, add_sub_cancel, add_sub_cancel_left] at hcomp
  exact hcomp.symm

theorem closedFormReducedValue_antitoneOn {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hh : ContinuousOn h (Set.Icc 0 T))
    (hanti : AntitoneOn h (Set.Icc 0 T)) :
    AntitoneOn (closedFormReducedValue h ν β T) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rw [Set.mem_Ici] at hs₁ hs₂
  set θ := optimalStageThreshold h ν T
  have hθT : θ ≤ T := (optimalStageThreshold_mem_Icc hT).2
  by_cases hθ2 : θ ≤ s₂
  · rw [closedFormReducedValue_of_le hθ2]
    exact closedFormReducedValue_nonneg hT hβ hs₁
  · have hs₂θ : s₂ < θ := not_le.mp hθ2
    have hs₁θ : s₁ < θ := hs₁₂.trans_lt hs₂θ
    set d₁ := θ - s₁
    set d₂ := θ - s₂
    have hd₂ : 0 ≤ d₂ := sub_nonneg.mpr hs₂θ.le
    have hd₂₁ : d₂ ≤ d₁ := sub_le_sub_left hs₁₂ θ
    rw [closedFormReducedValue_eq_integral_zero_sub hs₁θ.le,
      closedFormReducedValue_eq_integral_zero_sub hs₂θ.le]
    have hcont₁ : ContinuousOn (fun u ↦ (h (s₁ + u) - ν) * β * Real.exp (-β * u))
        (Set.Icc 0 d₁) := by
      have hmap : Set.MapsTo (fun u : ℝ ↦ s₁ + u) (Set.Icc 0 d₁) (Set.Icc 0 T) :=
        fun u hu ↦ ⟨by linarith [hs₁, hu.1], by linarith [hu.2, hθT]⟩
      refine (((hh.comp (continuousOn_const.add continuousOn_id) hmap).sub
        continuousOn_const).mul continuousOn_const).mul ?_
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    have hcont₂ : ContinuousOn (fun u ↦ (h (s₂ + u) - ν) * β * Real.exp (-β * u))
        (Set.Icc 0 d₂) := by
      have hmap : Set.MapsTo (fun u : ℝ ↦ s₂ + u) (Set.Icc 0 d₂) (Set.Icc 0 T) :=
        fun u hu ↦ ⟨by linarith [hs₂, hu.1], by linarith [hu.2, hθT]⟩
      refine (((hh.comp (continuousOn_const.add continuousOn_id) hmap).sub
        continuousOn_const).mul continuousOn_const).mul ?_
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    have hint1 : IntervalIntegrable (fun u ↦ (h (s₁ + u) - ν) * β * Real.exp (-β * u))
        volume 0 d₂ :=
      (hcont₁.mono (Set.Icc_subset_Icc_right hd₂₁)).intervalIntegrable_of_Icc hd₂
    have hint2 : IntervalIntegrable (fun u ↦ (h (s₁ + u) - ν) * β * Real.exp (-β * u))
        volume d₂ d₁ :=
      (hcont₁.mono (Set.Icc_subset_Icc_left hd₂)).intervalIntegrable_of_Icc hd₂₁
    have hint3 : IntervalIntegrable (fun u ↦ (h (s₂ + u) - ν) * β * Real.exp (-β * u))
        volume 0 d₂ :=
      hcont₂.intervalIntegrable_of_Icc hd₂
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hle13 : ∫ u in (0 : ℝ)..d₂, (h (s₂ + u) - ν) * β * Real.exp (-β * u) ≤
        ∫ u in (0 : ℝ)..d₂, (h (s₁ + u) - ν) * β * Real.exp (-β * u) := by
      refine intervalIntegral.integral_mono_on hd₂ hint3 hint1 fun u hu ↦ ?_
      have hm₁ : s₁ + u ∈ Set.Icc 0 T := ⟨by linarith [hs₁, hu.1], by linarith [hu.2, hs₁₂, hθT]⟩
      have hm₂ : s₂ + u ∈ Set.Icc 0 T := ⟨by linarith [hs₂, hu.1], by linarith [hu.2, hθT]⟩
      have hht : h (s₂ + u) ≤ h (s₁ + u) := hanti hm₁ hm₂ (by linarith)
      have hfac : 0 ≤ β * Real.exp (-β * u) := mul_nonneg hβ (Real.exp_pos _).le
      calc (h (s₂ + u) - ν) * β * Real.exp (-β * u)
          = (h (s₂ + u) - ν) * (β * Real.exp (-β * u)) := by ring
        _ ≤ (h (s₁ + u) - ν) * (β * Real.exp (-β * u)) :=
          mul_le_mul_of_nonneg_right (sub_le_sub_right hht ν) hfac
        _ = (h (s₁ + u) - ν) * β * Real.exp (-β * u) := by ring
    have htail_nn : 0 ≤ ∫ u in d₂..d₁, (h (s₁ + u) - ν) * β * Real.exp (-β * u) := by
      rw [intervalIntegral.integral_of_le hd₂₁]
      refine setIntegral_nonneg_ae measurableSet_Ioc ?_
      have hne : ∀ᵐ u ∂volume, u ≠ d₁ := ae_iff.2 (by simp)
      filter_upwards [hne] with u hu_ne hu_mem
      have hu_lt : u < d₁ := hu_mem.2.lt_of_ne hu_ne
      have hmem : s₁ + u ∈ Set.Icc 0 T :=
        ⟨by linarith [hs₁, hd₂, hu_mem.1], by linarith [hu_mem.2, hθT]⟩
      have hgt : ν < h (s₁ + u) :=
        lt_of_lt_optimalStageThreshold hmem (by dsimp only [d₁] at hu_lt; linarith)
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hgt.le) hβ) (Real.exp_pos _).le
    linarith

theorem closedFormReducedValue_pos_of_lt {h : ℝ → ℝ} {ν β T s : ℝ}
    (hT : 0 ≤ T) (hβ : 0 < β) (hh : ContinuousOn h (Set.Icc 0 T))
    (hs0 : 0 ≤ s) (hlt : s < optimalStageThreshold h ν T) :
    0 < closedFormReducedValue h ν β T s := by
  rw [closedFormReducedValue_eq_integral_shift hlt.le]
  exact intervalIntegral_pos_of_lt_threshold hT hβ hh hs0 hlt le_rfl le_rfl

theorem closedFormReducedValue_strictAntiOn {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 < β) (hh : ContinuousOn h (Set.Icc 0 T))
    (hanti : AntitoneOn h (Set.Icc 0 T)) :
    StrictAntiOn (closedFormReducedValue h ν β T)
      (Set.Icc 0 (optimalStageThreshold h ν T)) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  set θ := optimalStageThreshold h ν T
  have hθT : θ ≤ T := (optimalStageThreshold_mem_Icc hT).2
  have hs₁θ : s₁ < θ := hs₁₂.trans_le hs₂.2
  rcases eq_or_lt_of_le hs₂.2 with rfl | hs₂θ
  · rw [closedFormReducedValue_of_le le_rfl]
    exact closedFormReducedValue_pos_of_lt hT hβ hh hs₁.1 hs₁θ
  · set d₁ := θ - s₁
    set d₂ := θ - s₂
    have hd₂ : 0 ≤ d₂ := sub_nonneg.mpr hs₂θ.le
    have hd₂₁ : d₂ < d₁ := sub_lt_sub_left hs₁₂ θ
    rw [closedFormReducedValue_eq_integral_zero_sub hs₁θ.le,
      closedFormReducedValue_eq_integral_zero_sub hs₂θ.le]
    have hcont₁ : ContinuousOn (fun u ↦ (h (s₁ + u) - ν) * β * Real.exp (-β * u))
        (Set.Icc 0 d₁) := by
      have hmap : Set.MapsTo (fun u : ℝ ↦ s₁ + u) (Set.Icc 0 d₁) (Set.Icc 0 T) :=
        fun u hu ↦ ⟨by linarith [hs₁.1, hu.1], by linarith [hu.2, hθT]⟩
      refine (((hh.comp (continuousOn_const.add continuousOn_id) hmap).sub
        continuousOn_const).mul continuousOn_const).mul ?_
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    have hcont₂ : ContinuousOn (fun u ↦ (h (s₂ + u) - ν) * β * Real.exp (-β * u))
        (Set.Icc 0 d₂) := by
      have hmap : Set.MapsTo (fun u : ℝ ↦ s₂ + u) (Set.Icc 0 d₂) (Set.Icc 0 T) :=
        fun u hu ↦ ⟨by linarith [hs₂.1, hu.1], by linarith [hu.2, hθT]⟩
      refine (((hh.comp (continuousOn_const.add continuousOn_id) hmap).sub
        continuousOn_const).mul continuousOn_const).mul ?_
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    have hint1 : IntervalIntegrable (fun u ↦ (h (s₁ + u) - ν) * β * Real.exp (-β * u))
        volume 0 d₂ :=
      (hcont₁.mono (Set.Icc_subset_Icc_right hd₂₁.le)).intervalIntegrable_of_Icc hd₂
    have hint2 : IntervalIntegrable (fun u ↦ (h (s₁ + u) - ν) * β * Real.exp (-β * u))
        volume d₂ d₁ :=
      (hcont₁.mono (Set.Icc_subset_Icc_left hd₂)).intervalIntegrable_of_Icc hd₂₁.le
    have hint3 : IntervalIntegrable (fun u ↦ (h (s₂ + u) - ν) * β * Real.exp (-β * u))
        volume 0 d₂ :=
      hcont₂.intervalIntegrable_of_Icc hd₂
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hle13 : ∫ u in (0 : ℝ)..d₂, (h (s₂ + u) - ν) * β * Real.exp (-β * u) ≤
        ∫ u in (0 : ℝ)..d₂, (h (s₁ + u) - ν) * β * Real.exp (-β * u) := by
      refine intervalIntegral.integral_mono_on hd₂ hint3 hint1 fun u hu ↦ ?_
      have hm₁ : s₁ + u ∈ Set.Icc 0 T :=
        ⟨by linarith [hs₁.1, hu.1], by linarith [hu.2, hs₁₂, hθT]⟩
      have hm₂ : s₂ + u ∈ Set.Icc 0 T := ⟨by linarith [hs₂.1, hu.1], by linarith [hu.2, hθT]⟩
      have hht : h (s₂ + u) ≤ h (s₁ + u) := hanti hm₁ hm₂ (by linarith)
      have hfac : 0 ≤ β * Real.exp (-β * u) := mul_nonneg hβ.le (Real.exp_pos _).le
      calc (h (s₂ + u) - ν) * β * Real.exp (-β * u)
          = (h (s₂ + u) - ν) * (β * Real.exp (-β * u)) := by ring
        _ ≤ (h (s₁ + u) - ν) * (β * Real.exp (-β * u)) :=
          mul_le_mul_of_nonneg_right (sub_le_sub_right hht ν) hfac
        _ = (h (s₁ + u) - ν) * β * Real.exp (-β * u) := by ring
    have htail_pos : 0 < ∫ u in d₂..d₁, (h (s₁ + u) - ν) * β * Real.exp (-β * u) := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun t ↦ (h t - ν) * β * Real.exp (-β * (t - s₁))) s₁ (a := d₂) (b := d₁)
      simp only [add_sub_cancel_left] at hcomp
      have hsd₁ : s₁ + d₁ = θ := by dsimp only [d₁]; ring
      rw [hsd₁] at hcomp
      rw [hcomp]
      exact intervalIntegral_pos_of_lt_threshold hT hβ hh (by linarith [hs₁.1, hd₂])
        (by dsimp only [d₁, d₂] at hd₂₁ ⊢; linarith) le_rfl (by linarith [hd₂])
    linarith

/-! ### Global Optimality of Threshold Control and Dynamic Programming Principle -/

theorem stageControlObjective_thresholdControl_eq {h : ℝ → ℝ} {ν β s T : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hβ : 0 ≤ β) (hh : ContinuousOn h (Set.Icc 0 T)) :
    stageControlObjective h ν β s T 0
        (thresholdControl β s (optimalStageThreshold h ν T)) =
      closedFormReducedValue h ν β T s := by
  set θ := optimalStageThreshold h ν T
  have hθT : θ ≤ T := (optimalStageThreshold_mem_Icc (hs0.trans hsT)).2
  have hadm := isStageAdmissibleControl_thresholdControl (s := s) (T := T) hβ θ
  rw [stageControlObjective_zero_eq hsT hβ (hh.mono (Set.Icc_subset_Icc_left hs0)) hadm]
  rcases lt_or_ge s θ with hlt | hle
  · have hsθ : s ≤ θ := hlt.le
    have hint_all : IntervalIntegrable
        (fun t ↦ (h t - ν) * thresholdControl β s θ t *
          Real.exp (-cumRate (thresholdControl β s θ) s t)) volume s T := by
      have hbase := intervalIntegrable_exp_neg_cumRate_mul_stage hsT hadm
      have hc : ContinuousOn (fun t ↦ h t - ν) (Set.uIcc s T) := by
        rw [Set.uIcc_of_le hsT]
        exact (hh.mono (Set.Icc_subset_Icc_left hs0)).sub continuousOn_const
      exact (intervalIntegrable_congr fun t _ ↦ by ring).mp (hbase.continuousOn_mul hc)
    have hint1 := hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hsθ hθT))
    have hint2 := hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hsθ hθT))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hzero : ∫ t in θ..T, (h t - ν) * thresholdControl β s θ t *
        Real.exp (-cumRate (thresholdControl β s θ) s t) = 0 := by
      rw [intervalIntegral.integral_of_le hθT]
      have hfn : EqOn (fun t ↦ (h t - ν) * thresholdControl β s θ t *
          Real.exp (-cumRate (thresholdControl β s θ) s t))
          (fun _ ↦ 0) (Set.Ioc θ T) := fun t ht ↦ by
        dsimp only
        rw [thresholdControl_apply, ite_eq_right (fun hle ↦ not_le.mpr ht.1 hle.2)]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioc hfn, integral_zero]
    have hfirst : ∫ t in s..θ, (h t - ν) * thresholdControl β s θ t *
        Real.exp (-cumRate (thresholdControl β s θ) s t) =
        ∫ t in s..θ, (h t - ν) * β * Real.exp (-β * (t - s)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hsθ] at ht
      rw [thresholdControl_apply, ite_eq_left ⟨ht.1, ht.2⟩,
        cumRate_thresholdControl_of_le ht.1 hsθ, min_eq_left ht.2, neg_mul]
    rw [← hsplit, hzero, add_zero, hfirst, closedFormReducedValue_eq_integral_shift hsθ]
  · rw [closedFormReducedValue_of_le hle, intervalIntegral.integral_of_le hsT]
    have hfn : EqOn (fun t ↦ (h t - ν) * thresholdControl β s θ t *
        Real.exp (-cumRate (thresholdControl β s θ) s t))
        (fun _ ↦ 0) (Set.Ioc s T) := fun t ht ↦ by
      dsimp only
      rw [thresholdControl_apply, ite_eq_right (fun hmem ↦ not_le.mpr (hle.trans_lt ht.1) hmem.2)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hfn, integral_zero]

theorem stageControlObjective_zero_le_closedForm {h : ℝ → ℝ} {ν β s T : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T))
    {a : OpenLoopPolicy} (ha : IsStageAdmissibleControl β s T a) :
    stageControlObjective h ν β s T 0 a ≤ closedFormReducedValue h ν β T s := by
  have hT0 : 0 ≤ T := hs0.trans hsT
  set θ := optimalStageThreshold h ν T
  set θ' := max s θ
  have hsθ' : s ≤ θ' := le_max_left s θ
  have hθ'T : θ' ≤ T := max_le hsT (optimalStageThreshold_mem_Icc hT0).2
  rw [stageControlObjective_zero_eq hsT hβ (hh.mono (Set.Icc_subset_Icc_left hs0)) ha]
  have hint_all : IntervalIntegrable
      (fun t ↦ (h t - ν) * a t * Real.exp (-cumRate a s t)) volume s T := by
    have hbase := intervalIntegrable_exp_neg_cumRate_mul_stage hsT ha
    have hc : ContinuousOn (fun t ↦ h t - ν) (Set.uIcc s T) := by
      rw [Set.uIcc_of_le hsT]
      exact (hh.mono (Set.Icc_subset_Icc_left hs0)).sub continuousOn_const
    exact (intervalIntegrable_congr fun t _ ↦ by ring).mp (hbase.continuousOn_mul hc)
  have hint1 := hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hsθ' hθ'T))
  have hint2 := hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hsθ' hθ'T))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have htail : ∫ t in θ'..T, (h t - ν) * a t * Real.exp (-cumRate a s t) ≤ 0 := by
    rcases eq_or_lt_of_le hθ'T with hEq | hlt_T
    · rw [hEq, intervalIntegral.integral_same]
    · have hθ_lt : θ < T := (le_max_right s θ).trans_lt hlt_T
      have hneg : 0 ≤ ∫ t in θ'..T, -((h t - ν) * a t * Real.exp (-cumRate a s t)) := by
        refine intervalIntegral.integral_nonneg hθ'T fun t ht ↦ ?_
        have ht_0T : t ∈ Set.Icc 0 T := ⟨hs0.trans (hsθ'.trans ht.1), ht.2⟩
        have hht : h t ≤ ν :=
          le_of_optimalStageThreshold_le hT0 hh hanti hθ_lt ht_0T ((le_max_right s θ).trans ht.1)
        have ha_nn : 0 ≤ a t := (ha.2 t ⟨hsθ'.trans ht.1, ht.2⟩).1
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hht) ha_nn) (Real.exp_pos _).le)
      rw [intervalIntegral.integral_neg] at hneg
      linarith
  have hhead : ∫ t in s..θ', (h t - ν) * a t * Real.exp (-cumRate a s t) ≤
      closedFormReducedValue h ν β T s := by
    rcases lt_or_ge s θ with hlt | hle
    · have hθ'_eq : θ' = θ := max_eq_right hlt.le
      rw [hθ'_eq]
      have h0θ : 0 ≤ h θ - ν := by
        have hθ_mem := optimalStageThreshold_mem_Icc (h := h) (ν := ν) hT0
        rcases eq_or_lt_of_le hθ_mem.2 with hEq | hlt_T
        · have hlim : Tendsto (fun t ↦ h t - ν) (𝓝[Set.Ioo s θ] θ) (𝓝 (h θ - ν)) :=
            ((hh θ hθ_mem).sub continuousWithinAt_const).tendsto.mono_left
              (nhdsWithin_mono θ fun u hu ↦ ⟨hs0.trans hu.1.le, hu.2.le.trans hθ_mem.2⟩)
          have hne_bot : (𝓝[Set.Ioo s θ] θ).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]
            exact ⟨hlt.le, le_rfl⟩
          refine ge_of_tendsto hlim ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact sub_nonneg.mpr (lt_of_lt_optimalStageThreshold
            ⟨hs0.trans hu.1.le, hu.2.le.trans hθ_mem.2⟩ hu.2).le
        · rw [eq_of_pos_of_lt_optimalStageThreshold hT0 hh (hs0.trans_lt hlt) hlt_T, sub_self]
      have hsub_0T : Set.Icc s θ ⊆ Set.Icc 0 T :=
        Set.Icc_subset_Icc hs0 (optimalStageThreshold_mem_Icc hT0).2
      have hanti_sub : AntitoneOn (fun t ↦ h t - ν) (Set.Icc s θ) :=
        fun x hx y hy hxy ↦ sub_le_sub_right (hanti (hsub_0T hx) (hsub_0T hy) hxy) ν
      have hdom := integral_antitone_mul_exp_neg_cumRate_le hlt.le hβ
        (φ := fun t ↦ h t - ν) ((hh.mono hsub_0T).sub continuousOn_const) hanti_sub h0θ
        ha.1 fun t ht ↦ ha.2 t ⟨ht.1, ht.2.trans (optimalStageThreshold_mem_Icc hT0).2⟩
      have hcongr_l : ∫ t in s..θ, (h t - ν) * a t * Real.exp (-cumRate a s t) =
          ∫ t in s..θ, (h t - ν) * (a t * Real.exp (-cumRate a s t)) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      have hcongr_r : ∫ t in s..θ, (h t - ν) * (β * Real.exp (-β * (t - s))) =
          ∫ t in s..θ, (h t - ν) * β * Real.exp (-β * (t - s)) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      calc ∫ t in s..θ, (h t - ν) * a t * Real.exp (-cumRate a s t)
          ≤ ∫ t in s..θ, (h t - ν) * β * Real.exp (-β * (t - s)) := by
            rw [hcongr_l, ← hcongr_r]
            exact hdom
        _ = closedFormReducedValue h ν β T s :=
            (closedFormReducedValue_eq_integral_shift hlt.le).symm
    · have hθ'_eq : θ' = s := max_eq_left hle
      rw [hθ'_eq, intervalIntegral.integral_same, closedFormReducedValue_of_le hle]
  linarith

theorem stageValueFun_zero_eq_closedFormReducedValue {h : ℝ → ℝ} {ν β s T : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) :
    stageValueFun h ν β s T 0 = closedFormReducedValue h ν β T s := by
  let S0 : Set ℝ :=
    { r : ℝ | ∃ a, IsStageAdmissibleControl β s T a ∧ r = stageControlObjective h ν β s T 0 a }
  have hh_sT := hh.mono (Set.Icc_subset_Icc_left hs0)
  have hS0_bdd : BddAbove S0 := bddAbove_stageControlObjective_zero hsT hβ hh_sT
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨stageControlObjective h ν β s T 0 (fun _ ↦ 0),
        ⟨fun _ ↦ 0, ⟨measurable_const, fun _ _ ↦ ⟨le_rfl, hβ⟩⟩, rfl⟩⟩
    · rintro r ⟨a, ha, rfl⟩
      exact stageControlObjective_zero_le_closedForm hs0 hsT hβ hh hanti ha
  · rw [← stageControlObjective_thresholdControl_eq hs0 hsT hβ hh]
    exact le_csSup hS0_bdd
      ⟨thresholdControl β s (optimalStageThreshold h ν T),
        isStageAdmissibleControl_thresholdControl hβ _, rfl⟩

/-- **Global Optimality and Closed-Form Value**:
For any continuous antitone weight $h$ on $[0, T]$, $0 \le \beta$, $0 \le s \le T$, and
$x \in \mathbb{R}$,
$$u(s, x) = e^{-x}\big(w(s) - \nu x\big),$$
and the threshold control $\Gamma_{\theta^*; s}$ is optimal for $u(s, x)$. -/
theorem stageValueFun_eq_closedFormValue {h : ℝ → ℝ} {ν β s T : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) (x : ℝ) :
    stageValueFun h ν β s T x = closedFormValue h ν β T s x := by
  rw [stageValueFun_eq_mul_exp hsT hβ (hh.mono (Set.Icc_subset_Icc_left hs0)) x,
    stageValueFun_zero_eq_closedFormReducedValue hs0 hsT hβ hh hanti, closedFormValue_def]

theorem isOptimalStageControl_thresholdControl {h : ℝ → ℝ} {ν β s T : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) (x : ℝ) :
    IsOptimalStageControl h ν β s T x
      (thresholdControl β s (optimalStageThreshold h ν T)) := by
  refine ⟨isStageAdmissibleControl_thresholdControl hβ _, ?_⟩
  rw [stageControlObjective_eq_mul_exp hsT hβ (hh.mono (Set.Icc_subset_Icc_left hs0)) x
      (isStageAdmissibleControl_thresholdControl hβ _),
    stageControlObjective_thresholdControl_eq hs0 hsT hβ hh,
    stageValueFun_eq_closedFormValue hs0 hsT hβ hh hanti x, closedFormValue_def]

theorem exists_optimalStageControl {h : ℝ → ℝ} {ν β s T : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) :
    ∃ a : OpenLoopPolicy,
      (∀ t, 0 ≤ a t ∧ a t ≤ β) ∧
      ∀ x : ℝ, IsOptimalStageControl h ν β s T x a := by
  refine ⟨thresholdControl β s (optimalStageThreshold h ν T), fun t ↦ ?_,
    isOptimalStageControl_thresholdControl hs0 hsT hβ hh hanti⟩
  rw [thresholdControl_apply]
  split_ifs
  · exact ⟨hβ, le_rfl⟩
  · exact ⟨le_rfl, hβ⟩

/-! ### Dynamic Programming Principle and Start-Time Monotonicity -/

/-- Single-stage dynamic programming principle: for any $0 \le t \le \tau \le T$, $0 \le \beta$,
$x \in \mathbb{R}$, and continuous antitone $h$ on $[0, T]$,
$$u(t, x) = \sup_{a \in \mathcal{A}_{[t, \tau]}} \left\{
  \int_t^\tau \big(h(s) - \nu(x + \bar{a}(t, s))\big) a(s) e^{-(x + \bar{a}(t, s))}\,ds
  + u(\tau, x + \bar{a}(t, \tau)) \right\}.$$ -/
theorem stageValueFun_dpp {h : ℝ → ℝ} {ν β t τ T : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) (x : ℝ) :
    stageValueFun h ν β t T x =
      sSup { r : ℝ | ∃ a, IsStageAdmissibleControl β t τ a ∧
        r = (∫ s in t..τ, (h s - ν * (x + cumRate a t s)) * a s *
          Real.exp (-(x + cumRate a t s))) +
          stageValueFun h ν β τ T (x + cumRate a t τ) } := by
  let D : Set ℝ := { r : ℝ | ∃ a, IsStageAdmissibleControl β t τ a ∧
    r = (∫ s in t..τ, (h s - ν * (x + cumRate a t s)) * a s *
      Real.exp (-(x + cumRate a t s))) +
      stageValueFun h ν β τ T (x + cumRate a t τ) }
  have htT : t ≤ T := htτ.trans hτT
  have hτ0 : 0 ≤ τ := ht0.trans htτ
  have hD_ne : D.Nonempty :=
    ⟨_, ⟨fun _ ↦ 0, ⟨measurable_const, fun _ _ ↦ ⟨le_rfl, hβ⟩⟩, rfl⟩⟩
  have hsplit_obj : ∀ (a : OpenLoopPolicy) (ha : IsStageAdmissibleControl β t T a),
      stageControlObjective h ν β t T x a =
        (∫ s in t..τ, (h s - ν * (x + cumRate a t s)) * a s *
          Real.exp (-(x + cumRate a t s))) +
        stageControlObjective h ν β τ T (x + cumRate a t τ) a := by
    intro a ha
    have hint_all : IntervalIntegrable
        (fun s ↦ (h s - ν * (x + cumRate a t s)) * a s * Real.exp (-(x + cumRate a t s)))
        volume t T := by
      have hbase := intervalIntegrable_exp_neg_cumRate_mul_stage htT ha
      have hcont : ContinuousOn
          (fun s ↦ Real.exp (-x) * (h s - ν * (x + cumRate a t s))) (Set.uIcc t T) := by
        rw [Set.uIcc_of_le htT]
        exact continuousOn_const.mul ((hh.mono (Set.Icc_subset_Icc_left ht0)).sub
          (continuousOn_const.mul (continuousOn_const.add (continuousOn_cumRate_stage htT ha))))
      exact (intervalIntegrable_congr
        fun s _ ↦ by rw [neg_add, Real.exp_add]; ring).mp (hbase.continuousOn_mul hcont)
    have hint1 := hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le htτ hτT))
    have hint2 := hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le htτ hτT))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have ha_int_tT : IntervalIntegrable a volume t T := by
      have hcut :=
        (isAdmissibleControl_cutControl ha).intervalIntegrable le_rfl htT (le_max_left T 1)
      refine (intervalIntegrable_congr fun s hs ↦ ?_).mp hcut
      rw [Set.uIoc_of_le htT] at hs
      exact ite_eq_left hs.2
    have ha_int_tτ : IntervalIntegrable a volume t τ :=
      ha_int_tT.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le htτ hτT))
    have hcum_eq : ∀ s ∈ Set.uIcc τ T, cumRate a t s = cumRate a t τ + cumRate a τ s := by
      intro s hs
      rw [Set.uIcc_of_le hτT] at hs
      have ha_int_τs : IntervalIntegrable a volume τ s :=
        (ha_int_tT.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le htτ hτT))).mono_set
          (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hs.1 hs.2))
      rw [cumRate_def, cumRate_def, cumRate_def,
        intervalIntegral.integral_add_adjacent_intervals ha_int_tτ ha_int_τs]
    have hcongr2 : ∫ s in τ..T, (h s - ν * (x + cumRate a t s)) * a s *
        Real.exp (-(x + cumRate a t s)) =
        ∫ s in τ..T, (h s - ν * ((x + cumRate a t τ) + cumRate a τ s)) * a s *
          Real.exp (-((x + cumRate a t τ) + cumRate a τ s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [hcum_eq s hs]
      have hexp_eq : -(x + (cumRate a t τ + cumRate a τ s)) =
          -((x + cumRate a t τ) + cumRate a τ s) := by ring
      have hmul_eq : (h s - ν * (x + (cumRate a t τ + cumRate a τ s))) * a s =
          (h s - ν * ((x + cumRate a t τ) + cumRate a τ s)) * a s := by ring
      rw [hexp_eq, hmul_eq]
    have hcumT : cumRate a t T = cumRate a t τ + cumRate a τ T :=
      hcum_eq T right_mem_uIcc
    have hterm_eq : terminalCost ν (x + cumRate a t T) =
        terminalCost ν ((x + cumRate a t τ) + cumRate a τ T) := by
      rw [hcumT, add_assoc]
    rw [stageControlObjective_def, stageControlObjective_def, ← hadd, hcongr2, hterm_eq]
    exact add_assoc _ _ _
  have hupper : ∀ r ∈ D, r ≤ stageValueFun h ν β t T x := by
    rintro r ⟨a, ha, rfl⟩
    set θ := optimalStageThreshold h ν T
    set a_tail := thresholdControl β τ θ
    set a_ext : OpenLoopPolicy := fun s ↦ if s ≤ τ then a s else a_tail s
    have ha_ext : IsStageAdmissibleControl β t T a_ext := by
      refine ⟨Measurable.ite measurableSet_Iic ha.1 (measurable_thresholdControl β τ θ),
        fun s hs ↦ ?_⟩
      dsimp only [a_ext]
      split_ifs with hle
      · exact ha.2 s ⟨hs.1, hle⟩
      · have hτs : τ ≤ s := (not_le.mp hle).le
        exact (isStageAdmissibleControl_thresholdControl (T := T) hβ θ).2 s ⟨hτs, hs.2⟩
    have hcum_tτ : cumRate a_ext t τ = cumRate a t τ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le htτ] at hs
      exact ite_eq_left hs.2
    have hcum_ts : ∀ s ∈ Set.uIcc t τ, cumRate a_ext t s = cumRate a t s := by
      intro s hs
      rw [Set.uIcc_of_le htτ] at hs
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hs.1] at hu
      exact ite_eq_left (hu.2.trans hs.2)
    have hcongr_head : ∫ s in t..τ, (h s - ν * (x + cumRate a_ext t s)) * a_ext s *
        Real.exp (-(x + cumRate a_ext t s)) =
        ∫ s in t..τ, (h s - ν * (x + cumRate a t s)) * a s *
          Real.exp (-(x + cumRate a t s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [hcum_ts s hs]
      rw [Set.uIcc_of_le htτ] at hs
      simp [a_ext, hs.2]
    have hcongr_tail : stageControlObjective h ν β τ T (x + cumRate a_ext t τ) a_ext =
        stageControlObjective h ν β τ T (x + cumRate a t τ) a_tail := by
      rw [hcum_tτ]
      set x' := x + cumRate a t τ
      have ha_ext_τT : IsStageAdmissibleControl β τ T a_ext := ha_ext.mono_start htτ
      have ha_tail_τT : IsStageAdmissibleControl β τ T a_tail :=
        isStageAdmissibleControl_thresholdControl hβ θ
      rw [stageControlObjective_eq_mul_exp hτT hβ (hh.mono (Set.Icc_subset_Icc_left hτ0)) x'
          ha_ext_τT,
        stageControlObjective_eq_mul_exp hτT hβ (hh.mono (Set.Icc_subset_Icc_left hτ0)) x'
          ha_tail_τT,
        stageControlObjective_zero_eq hτT hβ (hh.mono (Set.Icc_subset_Icc_left hτ0)) ha_ext_τT,
        stageControlObjective_zero_eq hτT hβ (hh.mono (Set.Icc_subset_Icc_left hτ0)) ha_tail_τT]
      have hcum_eq_τ : ∀ s ∈ Set.uIcc τ T, cumRate a_ext τ s = cumRate a_tail τ s := by
        intro s hs
        rw [Set.uIcc_of_le hτT] at hs
        rw [cumRate_def, cumRate_def, intervalIntegral.integral_of_le hs.1,
          intervalIntegral.integral_of_le hs.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        exact ite_eq_right (not_le.mpr hu.1)
      have hint_eq : ∫ s in τ..T, (h s - ν) * a_ext s * Real.exp (-cumRate a_ext τ s) =
          ∫ s in τ..T, (h s - ν) * a_tail s * Real.exp (-cumRate a_tail τ s) := by
        rw [intervalIntegral.integral_of_le hτT, intervalIntegral.integral_of_le hτT]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hs' : s ∈ Set.uIcc τ T := Set.uIcc_of_le hτT ▸ Set.Ioc_subset_Icc_self hs
        rw [hcum_eq_τ s hs']
        dsimp only [a_ext]
        rw [ite_eq_right (not_le.mpr hs.1)]
      rw [hint_eq]
    have hopt_tail : stageControlObjective h ν β τ T (x + cumRate a t τ) a_tail =
        stageValueFun h ν β τ T (x + cumRate a t τ) := by
      have hh' := hh.mono (Set.Icc_subset_Icc_left hτ0)
      rw [stageControlObjective_eq_mul_exp hτT hβ hh' _
          (isStageAdmissibleControl_thresholdControl hβ θ),
        stageControlObjective_thresholdControl_eq hτ0 hτT hβ hh,
        stageValueFun_eq_closedFormValue hτ0 hτT hβ hh hanti _, closedFormValue_def]
    have heq_ext : stageControlObjective h ν β t T x a_ext =
        (∫ s in t..τ, (h s - ν * (x + cumRate a t s)) * a s *
          Real.exp (-(x + cumRate a t s))) +
        stageValueFun h ν β τ T (x + cumRate a t τ) := by
      rw [hsplit_obj a_ext ha_ext, hcongr_head, hcongr_tail, hopt_tail]
    rw [← heq_ext]
    exact le_csSup (by
      obtain ⟨B, hB⟩ := bddAbove_stageControlObjective_zero htT hβ
        (hh.mono (Set.Icc_subset_Icc_left ht0))
      refine ⟨Real.exp (-x) * (B - ν * x), ?_⟩
      rintro y ⟨b, hb, rfl⟩
      rw [stageControlObjective_eq_mul_exp htT hβ (hh.mono (Set.Icc_subset_Icc_left ht0)) x hb]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hB ⟨b, hb, rfl⟩) _)
        (Real.exp_pos (-x)).le) ⟨a_ext, ha_ext, rfl⟩
  apply le_antisymm
  · set θ := optimalStageThreshold h ν T
    set aOpt := thresholdControl β t θ
    have haOpt_adm := isStageAdmissibleControl_thresholdControl (s := t) (T := T) hβ θ
    have hval_eq : stageValueFun h ν β t T x = stageControlObjective h ν β t T x aOpt := by
      rw [stageControlObjective_eq_mul_exp htT hβ (hh.mono (Set.Icc_subset_Icc_left ht0)) x
          haOpt_adm,
        stageControlObjective_thresholdControl_eq ht0 htT hβ hh,
        stageValueFun_eq_closedFormValue ht0 htT hβ hh hanti x, closedFormValue_def]
    have haOpt_tail : ∀ s, τ ≤ s → aOpt s = thresholdControl β τ θ s := by
      intro s hτs
      simp only [aOpt, thresholdControl_apply, htτ.trans hτs, hτs]
    have htail_opt : stageControlObjective h ν β τ T (x + cumRate aOpt t τ) aOpt =
        stageValueFun h ν β τ T (x + cumRate aOpt t τ) := by
      set a_tail := thresholdControl β τ θ
      have ha_tail : IsStageAdmissibleControl β τ T a_tail :=
        isStageAdmissibleControl_thresholdControl hβ θ
      have haOpt_τT : IsStageAdmissibleControl β τ T aOpt := haOpt_adm.mono_start htτ
      have hh' := hh.mono (Set.Icc_subset_Icc_left hτ0)
      rw [stageControlObjective_eq_mul_exp hτT hβ hh' _ haOpt_τT,
        stageControlObjective_zero_eq hτT hβ hh' haOpt_τT]
      have hcum_eq : ∀ s ∈ Set.uIcc τ T, cumRate aOpt τ s = cumRate a_tail τ s := fun s hs ↦ by
        rw [Set.uIcc_of_le hτT] at hs
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hs.1] at hu
        exact haOpt_tail u hu.1
      have hint_eq : ∫ s in τ..T, (h s - ν) * aOpt s * Real.exp (-cumRate aOpt τ s) =
          ∫ s in τ..T, (h s - ν) * a_tail s * Real.exp (-cumRate a_tail τ s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [hcum_eq s hs]
        rw [Set.uIcc_of_le hτT] at hs
        rw [haOpt_tail s hs.1]
      rw [hint_eq, ← stageControlObjective_zero_eq hτT hβ hh' ha_tail,
        stageControlObjective_thresholdControl_eq hτ0 hτT hβ hh,
        stageValueFun_eq_closedFormValue hτ0 hτT hβ hh hanti _, closedFormValue_def]
    rw [hval_eq, hsplit_obj aOpt haOpt_adm, htail_opt]
    exact le_csSup ⟨stageValueFun h ν β t T x, hupper⟩ ⟨aOpt, haOpt_adm.mono_end hτT, rfl⟩
  · exact csSup_le hD_ne hupper

/-- Monotonicity of the single-stage value function in start time: for any continuous antitone $h$
on $[0, T]$, $0 \le \beta$, and $0 \le t \le \tau \le T$, $u(\tau, 0) \le u(t, 0)$. -/
theorem stageValueFun_antitoneOn {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) :
    AntitoneOn (fun s ↦ stageValueFun h ν β s T 0) (Set.Icc 0 T) := by
  intro t ht τ hτ htτ
  dsimp only
  rw [stageValueFun_zero_eq_closedFormReducedValue ht.1 ht.2 hβ hh hanti,
    stageValueFun_zero_eq_closedFormReducedValue hτ.1 hτ.2 hβ hh hanti]
  exact closedFormReducedValue_antitoneOn hT hβ hh hanti ht.1 hτ.1 htτ

theorem stageValueFun_strictAntiOn {h : ℝ → ℝ} {ν β T : ℝ}
    (hT : 0 ≤ T) (hβ : 0 < β)
    (hh : ContinuousOn h (Set.Icc 0 T)) (hanti : AntitoneOn h (Set.Icc 0 T)) :
    StrictAntiOn (fun s ↦ stageValueFun h ν β s T 0)
      (Set.Icc 0 (optimalStageThreshold h ν T)) := by
  intro t ht τ hτ htτ
  dsimp only
  have hθT : optimalStageThreshold h ν T ≤ T := (optimalStageThreshold_mem_Icc hT).2
  rw [stageValueFun_zero_eq_closedFormReducedValue ht.1 (ht.2.trans hθT) hβ.le hh hanti,
    stageValueFun_zero_eq_closedFormReducedValue hτ.1 (hτ.2.trans hθT) hβ.le hh hanti]
  exact closedFormReducedValue_strictAntiOn hT hβ hh hanti ht hτ htτ

end Papers.arxiv_2009_02053

end
