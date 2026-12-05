module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheetal Swain, Rakesh Mohanty, Debasis
   Dwibedy, "Results on Competitiveness of Online Shortest Remaining Processing Time(SRPT)
   Scheduling with Special Classes of Inputs", arXiv:2012.10307,
   https://arxiv.org/abs/2012.10307. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiprocessor Scheduling Instances, Schedules, and Offline Optimal Makespan

This module defines the scheduling model of Swain, Mohanty, and Dwibedy (`arXiv:2012.10307`,
Sections 1–3): identical-processor discrete-time preemptive schedules, makespan, optimal offline
makespan (with all jobs available at time `0`), and the special input classes `S₁`–`S₅`
(`main.tex:61-96`).

## Main definitions

* `Papers.arxiv_2012_10307.SchedulingInstance`: an online multiprocessor scheduling instance.
* `Papers.arxiv_2012_10307.SchedulingInstance.offline`: the offline instance where every job
  arrives at time `0` (`main.tex:58, 106, 124, 142`).
* `Papers.arxiv_2012_10307.uniformInstance`, `classS1`, `classS2`, `classS3`,
  `classS3Shifted`, `classS4`, `classS5`: the special uniform unit-arrival input classes
  (`main.tex:92-96`).
* `Papers.arxiv_2012_10307.Schedule`: a valid discrete-time preemptive schedule.
* `Papers.arxiv_2012_10307.Schedule.completionTime`, `Schedule.makespan`: job completion time
  and schedule makespan (`main.tex:67`).
* `Papers.arxiv_2012_10307.optMakespan`: optimal offline makespan `w_OPT` (`main.tex:69`).

## Main results

* `Schedule.procTime_le_makespan` and `Schedule.sum_procTime_le_mul_makespan`: job-length and
  total-work lower bounds on any valid schedule.
* `optMakespan_exists` and `optMakespan_le`: attainment and minimality of `optMakespan`.
* `optMakespan_uniform`: exact closed-form optimal offline makespan
  `max p ((N * p + m - 1) / m)` for any uniform instance via McNaughton wrap-around scheduling.
-/

public section

namespace Papers.arxiv_2012_10307

/-- A discrete-time multiprocessor scheduling instance with `numProcessors` identical processors
and `numJobs` independent jobs, where job `j` arrives at integer time `arrival j` and requires
`procTime j` units of processing (`main.tex:64-66`). -/
@[ext]
structure SchedulingInstance where
  /-- Number of identical processors `m`. -/
  numProcessors : ℕ
  /-- Number of independent jobs `n`. -/
  numJobs : ℕ
  /-- Arrival (release) time of each job. -/
  arrival : Fin numJobs → ℕ
  /-- Processing time of each job. -/
  procTime : Fin numJobs → ℕ

/-- The offline version of a scheduling instance, in which all jobs are available at time `0`
(`main.tex:58, 106, 124, 142`). -/
abbrev SchedulingInstance.offline (inst : SchedulingInstance) : SchedulingInstance where
  numProcessors := inst.numProcessors
  numJobs := inst.numJobs
  arrival := fun _ ↦ 0
  procTime := inst.procTime

/-- Permuting the job sequence of `inst` by `σ` while keeping arrival slots fixed
(`main.tex:56`). -/
abbrev SchedulingInstance.permuteJobs (inst : SchedulingInstance)
    (σ : Equiv.Perm (Fin inst.numJobs)) : SchedulingInstance where
  numProcessors := inst.numProcessors
  numJobs := inst.numJobs
  arrival := inst.arrival
  procTime := inst.procTime ∘ σ

/-- A uniform unit-arrival instance with `m` identical processors and `N` independent jobs arriving
at times `0, 1, ..., N - 1`, each with processing time `p` (`main.tex:82, 91`). -/
abbrev uniformInstance (m N p : ℕ) : SchedulingInstance where
  numProcessors := m
  numJobs := N
  arrival := fun j ↦ j.val
  procTime := fun _ ↦ p

/-- Class `S₁`: `n` jobs arriving at unit intervals, each with processing time `n`
(`main.tex:92`). -/
abbrev classS1 (m n : ℕ) : SchedulingInstance :=
  uniformInstance m n n

/-- Class `S₂`: `n` jobs arriving at unit intervals, each with processing time `n + 1`
(`main.tex:93`). -/
abbrev classS2 (m n : ℕ) : SchedulingInstance :=
  uniformInstance m n (n + 1)

/-- Class `S₃`: `n` jobs arriving at unit intervals, each with processing time `2n`
(`main.tex:94`). -/
abbrev classS3 (m n : ℕ) : SchedulingInstance :=
  uniformInstance m n (2 * n)

/-- Shifted companion class `S₃'`: `n` jobs arriving at unit intervals, each with processing time
`n + 2`, matching the makespan expressions `w_SRPT = 2n + 1` and `w_OPT = n + 2` in the proof
sketch of Theorem 3.4 (`main.tex:151, 158, 165`). -/
abbrev classS3Shifted (m n : ℕ) : SchedulingInstance :=
  uniformInstance m n (n + 2)

/-- Class `S₄`: `2n` jobs arriving at unit intervals, each with processing time `n`
(`main.tex:95`). -/
abbrev classS4 (m n : ℕ) : SchedulingInstance :=
  uniformInstance m (2 * n) n

/-- Class `S₅`: `2n` jobs on `n` processors arriving at unit intervals, each with processing time
`2n` (`main.tex:96`). -/
abbrev classS5 (n : ℕ) : SchedulingInstance :=
  uniformInstance n (2 * n) (2 * n)

/-- Permuting the jobs of a uniform equal-processing-time instance leaves it unchanged. -/
theorem uniformInstance_permuteJobs (m N p : ℕ) (σ : Equiv.Perm (Fin N)) :
    (uniformInstance m N p).permuteJobs σ = uniformInstance m N p := by
  ext <;> rfl

/-- A valid discrete-time preemptive multiprocessor schedule for `inst`.
During unit time slot `[t, t + 1)`, processor `k` executes `assign t k` (or is idle if `none`). -/
@[ext]
structure Schedule (inst : SchedulingInstance) where
  /-- Processor-to-job assignment at each unit time slot `t`. -/
  assign : ℕ → Fin inst.numProcessors → Option (Fin inst.numJobs)
  /-- A time horizon at and after which all processors are idle. -/
  horizon : ℕ
  /-- All processors are idle at all slots `t ≥ horizon`. -/
  idle_after : ∀ t, horizon ≤ t → ∀ k, assign t k = none
  /-- No job executes before its arrival time. -/
  respects_arrival : ∀ t k j, assign t k = some j → inst.arrival j ≤ t
  /-- No job executes on two distinct processors during the same unit time slot. -/
  no_parallel : ∀ t k₁ k₂ j, assign t k₁ = some j → assign t k₂ = some j → k₁ = k₂
  /-- Every job receives exact total processing time `inst.procTime j`. -/
  completes : ∀ j,
    (∑ t ∈ Finset.range horizon,
      (Finset.univ.filter fun k ↦ assign t k = some j).card) = inst.procTime j

/-- The completion time of job `j` under schedule `s`: the latest end time `t + 1` among slots
`[t, t + 1)` in which `j` is processed (`0` if `j` requires `0` processing time). -/
def Schedule.completionTime {inst : SchedulingInstance} (s : Schedule inst)
    (j : Fin inst.numJobs) : ℕ :=
  ((Finset.range s.horizon).filter fun t ↦ ∃ k, s.assign t k = some j).sup (fun t ↦ t + 1)

/-- The makespan `w` of schedule `s`: the completion time of the job that finishes last
(`main.tex:67`). -/
def Schedule.makespan {inst : SchedulingInstance} (s : Schedule inst) : ℕ :=
  Finset.univ.sup s.completionTime

/-- Every valid online schedule of `inst` is also a valid schedule of `inst.offline`. -/
def Schedule.toOffline {inst : SchedulingInstance} (s : Schedule inst) :
    Schedule inst.offline where
  assign := s.assign
  horizon := s.horizon
  idle_after := s.idle_after
  respects_arrival := fun _ _ _ _ ↦ Nat.zero_le _
  no_parallel := s.no_parallel
  completes := s.completes

/-- Converting a schedule to `inst.offline` preserves every job's completion time. -/
@[simp]
theorem Schedule.toOffline_completionTime {inst : SchedulingInstance} (s : Schedule inst)
    (j : Fin inst.numJobs) :
    s.toOffline.completionTime j = s.completionTime j := by
  rfl

/-- Converting a schedule to `inst.offline` preserves its makespan. -/
@[simp]
theorem Schedule.toOffline_makespan {inst : SchedulingInstance} (s : Schedule inst) :
    s.toOffline.makespan = s.makespan := by
  rfl

/-- Every job's completion time is bounded above by the schedule makespan. -/
theorem Schedule.completionTime_le_makespan {inst : SchedulingInstance} (s : Schedule inst)
    (j : Fin inst.numJobs) :
    s.completionTime j ≤ s.makespan :=
  Finset.le_sup (f := s.completionTime) (Finset.mem_univ j)

/-- The makespan is at most `w` iff every job completes by time `w`. -/
theorem Schedule.makespan_le_iff_completionTime {inst : SchedulingInstance} (s : Schedule inst)
    (w : ℕ) :
    s.makespan ≤ w ↔ ∀ j, s.completionTime j ≤ w := by
  unfold Schedule.makespan
  exact ⟨fun h j ↦ (Finset.le_sup (f := s.completionTime) (Finset.mem_univ j)).trans h,
    fun h ↦ Finset.sup_le fun j _ ↦ h j⟩

/-- If job `j` executes on processor `k` at slot `t`, then `t < s.horizon`. -/
theorem Schedule.lt_horizon_of_assign {inst : SchedulingInstance} (s : Schedule inst)
    {t : ℕ} {k : Fin inst.numProcessors} {j : Fin inst.numJobs}
    (h : s.assign t k = some j) :
    t < s.horizon := by
  by_contra hlt
  have hge : s.horizon ≤ t := Nat.le_of_not_lt hlt
  have hnone := s.idle_after t hge k
  rw [h] at hnone
  cases hnone

/-- If job `j` executes on processor `k` at slot `t`, then `t + 1 ≤ s.completionTime j`. -/
theorem Schedule.succ_le_completionTime_of_assign {inst : SchedulingInstance} (s : Schedule inst)
    {t : ℕ} {k : Fin inst.numProcessors} {j : Fin inst.numJobs}
    (h : s.assign t k = some j) :
    t + 1 ≤ s.completionTime j := by
  refine Finset.le_sup (f := fun t ↦ t + 1) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (s.lt_horizon_of_assign h), k, h⟩

/-- If job `j` executes on processor `k` at slot `t`, then `t + 1 ≤ s.makespan`. -/
theorem Schedule.succ_le_makespan_of_assign {inst : SchedulingInstance} (s : Schedule inst)
    {t : ℕ} {k : Fin inst.numProcessors} {j : Fin inst.numJobs}
    (h : s.assign t k = some j) :
    t + 1 ≤ s.makespan :=
  (s.succ_le_completionTime_of_assign h).trans (s.completionTime_le_makespan j)

/-- A job's completion time is at most `w` iff every slot executing it satisfies `t + 1 ≤ w`. -/
theorem Schedule.completionTime_le_iff {inst : SchedulingInstance} (s : Schedule inst)
    (j : Fin inst.numJobs) (w : ℕ) :
    s.completionTime j ≤ w ↔ ∀ t k, s.assign t k = some j → t + 1 ≤ w := by
  constructor
  · intro h t k hassign
    exact (s.succ_le_completionTime_of_assign hassign).trans h
  · intro h
    refine Finset.sup_le ?_
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨k, hassign⟩
    exact h t k hassign

/-- The makespan is at most `w` iff every active slot satisfies `t + 1 ≤ w`. -/
theorem Schedule.makespan_le_iff {inst : SchedulingInstance} (s : Schedule inst) (w : ℕ) :
    s.makespan ≤ w ↔ ∀ t k j, s.assign t k = some j → t + 1 ≤ w := by
  constructor
  · intro h t k j hassign
    exact (s.succ_le_makespan_of_assign hassign).trans h
  · intro h
    refine Finset.sup_le ?_
    intro j _
    exact (s.completionTime_le_iff j w).mpr (fun t k hassign ↦ h t k j hassign)

/-- Every processor is idle at every time slot at or after `s.makespan`. -/
theorem Schedule.assign_eq_none_of_makespan_le {inst : SchedulingInstance} (s : Schedule inst)
    {t : ℕ} (ht : s.makespan ≤ t) (k : Fin inst.numProcessors) :
    s.assign t k = none := by
  cases h : s.assign t k with
  | none => rfl
  | some j =>
    have hlt := s.succ_le_makespan_of_assign h
    omega

/-- The makespan never exceeds the schedule horizon. -/
theorem Schedule.makespan_le_horizon {inst : SchedulingInstance} (s : Schedule inst) :
    s.makespan ≤ s.horizon := by
  refine (s.makespan_le_iff s.horizon).mpr ?_
  intro t k j hassign
  exact s.lt_horizon_of_assign hassign

/-- A job with positive processing time completes at or after `arrival j + procTime j`. -/
theorem Schedule.arrival_add_procTime_le_completionTime {inst : SchedulingInstance}
    (s : Schedule inst) (j : Fin inst.numJobs) (hp : 0 < inst.procTime j) :
    inst.arrival j + inst.procTime j ≤ s.completionTime j := by
  let S := (Finset.range s.horizon).filter fun t ↦ ∃ k, s.assign t k = some j
  have hcard : S.card = inst.procTime j := by
    rw [← s.completes j, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro t _
    by_cases hex : ∃ k, s.assign t k = some j
    · rcases hex with ⟨k₀, hk₀⟩
      have hex' : ∃ k, s.assign t k = some j := ⟨k₀, hk₀⟩
      simp only [hex', ↓reduceIte]
      have hfilt : (Finset.univ.filter fun k ↦ s.assign t k = some j) = {k₀} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hk ↦ s.no_parallel t k k₀ j hk hk₀, fun hk ↦ hk ▸ hk₀⟩
      rw [hfilt, Finset.card_singleton]
    · simp only [hex, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun k ↦ s.assign t k = some j) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hk ↦ hex ⟨k, hk⟩
      rw [hfilt, Finset.card_empty]
  have hsub : S ⊆ Finset.Ico (inst.arrival j) (s.completionTime j) := by
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨k, hassign⟩
    exact Finset.mem_Ico.mpr
      ⟨s.respects_arrival t k j hassign, s.succ_le_completionTime_of_assign hassign⟩
  have hle : S.card ≤ (Finset.Ico (inst.arrival j) (s.completionTime j)).card :=
    Finset.card_le_card hsub
  rw [hcard, Nat.card_Ico] at hle
  have hne : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hp)
  rcases hne with ⟨t₀, ht₀⟩
  have hlt : inst.arrival j < s.completionTime j := by
    rcases (Finset.mem_filter.mp ht₀).2 with ⟨k₀, hk₀⟩
    have h1 := s.respects_arrival t₀ k₀ j hk₀
    have h2 := s.succ_le_completionTime_of_assign hk₀
    omega
  omega

/-- Every job's processing time is a lower bound on its completion time. -/
theorem Schedule.procTime_le_completionTime {inst : SchedulingInstance} (s : Schedule inst)
    (j : Fin inst.numJobs) :
    inst.procTime j ≤ s.completionTime j := by
  rcases Nat.eq_zero_or_pos (inst.procTime j) with h0 | hp
  · rw [h0]; exact Nat.zero_le _
  · have h := s.arrival_add_procTime_le_completionTime j hp
    omega

/-- Every job's processing time is a lower bound on the schedule makespan. -/
theorem Schedule.procTime_le_makespan {inst : SchedulingInstance} (s : Schedule inst)
    (j : Fin inst.numJobs) :
    inst.procTime j ≤ s.makespan :=
  (s.procTime_le_completionTime j).trans (s.completionTime_le_makespan j)

/-- Volume (total-work) lower bound: the sum of all processing times is at most
`inst.numProcessors * s.makespan`. -/
theorem Schedule.sum_procTime_le_mul_makespan {inst : SchedulingInstance} (s : Schedule inst) :
    (∑ j : Fin inst.numJobs, inst.procTime j) ≤ inst.numProcessors * s.makespan := by
  have h1 : (∑ j : Fin inst.numJobs, inst.procTime j) =
      ∑ t ∈ Finset.range s.horizon,
        (Finset.univ.filter fun k : Fin inst.numProcessors ↦ (s.assign t k).isSome).card := by
    calc
      ∑ j : Fin inst.numJobs, inst.procTime j
          = ∑ j : Fin inst.numJobs, ∑ t ∈ Finset.range s.horizon,
              (Finset.univ.filter fun k ↦ s.assign t k = some j).card := by
            refine Finset.sum_congr rfl fun j _ ↦ (s.completes j).symm
      _ = ∑ t ∈ Finset.range s.horizon, ∑ j : Fin inst.numJobs,
            (Finset.univ.filter fun k ↦ s.assign t k = some j).card :=
            Finset.sum_comm
      _ = ∑ t ∈ Finset.range s.horizon,
            (Finset.univ.filter fun k : Fin inst.numProcessors ↦ (s.assign t k).isSome).card := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp_rw [Finset.card_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            cases h : s.assign t k with
            | none => simp
            | some j₀ => simp
  have h2 : (∑ t ∈ Finset.range s.horizon,
        (Finset.univ.filter fun k : Fin inst.numProcessors ↦ (s.assign t k).isSome).card) =
      ∑ t ∈ Finset.range s.makespan,
        (Finset.univ.filter fun k : Fin inst.numProcessors ↦ (s.assign t k).isSome).card := by
    symm
    refine Finset.sum_subset (Finset.range_mono s.makespan_le_horizon) ?_
    intro t _ hnot
    have hge : s.makespan ≤ t := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
    have hfilt :
        (Finset.univ.filter fun k : Fin inst.numProcessors ↦ (s.assign t k).isSome) = ∅ := by
      ext k
      simp [s.assign_eq_none_of_makespan_le hge k]
    rw [hfilt, Finset.card_empty]
  have h3 : (∑ t ∈ Finset.range s.makespan,
        (Finset.univ.filter fun k : Fin inst.numProcessors ↦ (s.assign t k).isSome).card) ≤
      ∑ _t ∈ Finset.range s.makespan, inst.numProcessors := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    calc
      (Finset.univ.filter fun k : Fin inst.numProcessors ↦ (s.assign t k).isSome).card
          ≤ (Finset.univ : Finset (Fin inst.numProcessors)).card := Finset.card_filter_le _ _
      _ = inst.numProcessors := Fintype.card_fin inst.numProcessors
  rw [h1, h2]
  simpa [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] using h3

/-- The optimal offline makespan `w_OPT` of a scheduling instance: the infimum of makespans over
all valid schedules of `inst.offline` (`main.tex:69`). -/
noncomputable def optMakespan (inst : SchedulingInstance) : ℕ :=
  sInf { w : ℕ | ∃ s : Schedule inst.offline, s.makespan = w }

private def prefixProcTime (inst : SchedulingInstance) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, if h : i < inst.numJobs then inst.procTime ⟨i, h⟩ else 0

private lemma prefixProcTime_succ_of_lt (inst : SchedulingInstance) {i : ℕ}
    (hi : i < inst.numJobs) :
    prefixProcTime inst (i + 1) = prefixProcTime inst i + inst.procTime ⟨i, hi⟩ := by
  simp [prefixProcTime, Finset.sum_range_succ, hi]

private lemma prefixProcTime_mono (inst : SchedulingInstance) {a b : ℕ} (hab : a ≤ b) :
    prefixProcTime inst a ≤ prefixProcTime inst b := by
  refine Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private def seqJobAt (inst : SchedulingInstance) (t : ℕ) : Option (Fin inst.numJobs) :=
  (List.finRange inst.numJobs).find? fun j ↦
    decide (prefixProcTime inst j.val ≤ t ∧ t < prefixProcTime inst (j.val + 1))

private lemma seqJobAt_eq_some_iff (inst : SchedulingInstance) (t : ℕ) (j : Fin inst.numJobs) :
    seqJobAt inst t = some j ↔
      prefixProcTime inst j.val ≤ t ∧ t < prefixProcTime inst (j.val + 1) := by
  let p : Fin inst.numJobs → Bool :=
    fun i ↦ decide (prefixProcTime inst i.val ≤ t ∧ t < prefixProcTime inst (i.val + 1))
  have hdef : seqJobAt inst t = (List.finRange inst.numJobs).find? p := rfl
  rw [hdef]
  constructor
  · intro h
    have hp : p j = true := List.find?_some h
    exact of_decide_eq_true hp
  · intro h
    have hmem : j ∈ List.finRange inst.numJobs := List.mem_finRange j
    have hsome : ((List.finRange inst.numJobs).find? p).isSome :=
      List.find?_isSome.mpr ⟨j, hmem, decide_eq_true h⟩
    cases hval : (List.finRange inst.numJobs).find? p with
    | none => rw [hval] at hsome; cases hsome
    | some j' =>
      have hp' : p j' = true := List.find?_some hval
      have h' : prefixProcTime inst j'.val ≤ t ∧ t < prefixProcTime inst (j'.val + 1) :=
        of_decide_eq_true hp'
      have heq : j' = j := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hle : prefixProcTime inst (j'.val + 1) ≤ prefixProcTime inst j.val :=
            prefixProcTime_mono inst hlt
          omega
        · have hle : prefixProcTime inst (j.val + 1) ≤ prefixProcTime inst j'.val :=
            prefixProcTime_mono inst hgt
          omega
      rw [heq]

private def sequentialOfflineSchedule (inst : SchedulingInstance) (hm : 0 < inst.numProcessors) :
    Schedule inst.offline where
  assign := fun t k ↦ if k.val = 0 then seqJobAt inst t else none
  horizon := prefixProcTime inst inst.numJobs
  idle_after := by
    intro t ht k
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]
      cases h : seqJobAt inst t with
      | none => rfl
      | some j =>
        have hlt := ((seqJobAt_eq_some_iff inst t j).mp h).2
        have hle : prefixProcTime inst (j.val + 1) ≤ prefixProcTime inst inst.numJobs :=
          prefixProcTime_mono inst j.isLt
        omega
    · simp only [hk, ↓reduceIte]
  respects_arrival := fun _ _ _ _ ↦ Nat.zero_le _
  no_parallel := by
    intro t k₁ k₂ j h₁ h₂
    have hk₁ : k₁.val = 0 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at h₁
      cases h₁
    have hk₂ : k₂.val = 0 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at h₂
      cases h₂
    exact Fin.ext (hk₁.trans hk₂.symm)
  completes := by
    intro j₀
    let j : Fin inst.numJobs := j₀
    change (∑ t ∈ Finset.range (prefixProcTime inst inst.numJobs),
      (Finset.univ.filter fun k : Fin inst.numProcessors ↦
        (if k.val = 0 then seqJobAt inst t else none) = some j).card) = inst.procTime j
    have hcard_t : ∀ t,
        (Finset.univ.filter fun k : Fin inst.numProcessors ↦
          (if k.val = 0 then seqJobAt inst t else none) = some j).card =
        if seqJobAt inst t = some j then 1 else 0 := by
      intro t
      by_cases hs : seqJobAt inst t = some j
      · have hfilt :
            (Finset.univ.filter fun k : Fin inst.numProcessors ↦
              (if k.val = 0 then seqJobAt inst t else none) = some j) = {⟨0, hm⟩} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hk
            by_cases h0 : k.val = 0
            · exact Fin.ext h0
            · simp only [h0, ↓reduceIte] at hk; cases hk
          · intro hk
            subst hk
            simp [hs]
        rw [hfilt, Finset.card_singleton]
        simp only [hs, ↓reduceIte]
      · have hfilt :
            (Finset.univ.filter fun k : Fin inst.numProcessors ↦
              (if k.val = 0 then seqJobAt inst t else none) = some j) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hk
          by_cases h0 : k.val = 0
          · simp only [h0, ↓reduceIte] at hk; exact hs hk
          · simp only [h0, ↓reduceIte] at hk; cases hk
        rw [hfilt, Finset.card_empty]
        simp only [hs, ↓reduceIte]
    simp_rw [hcard_t]
    rw [← Finset.card_filter]
    have hset :
        ((Finset.range (prefixProcTime inst inst.numJobs)).filter
          fun t ↦ seqJobAt inst t = some j) =
        Finset.Ico (prefixProcTime inst j.val) (prefixProcTime inst (j.val + 1)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, seqJobAt_eq_some_iff, Finset.mem_Ico]
      constructor
      · exact fun h ↦ h.2
      · intro h
        have hle : prefixProcTime inst (j.val + 1) ≤ prefixProcTime inst inst.numJobs :=
          prefixProcTime_mono inst j.isLt
        exact ⟨lt_of_lt_of_le h.2 hle, h⟩
    rw [hset, Nat.card_Ico, prefixProcTime_succ_of_lt inst j.isLt]
    simp

/-- Whenever `inst` has at least one processor, the set of offline schedule makespans is
nonempty. -/
theorem offlineMakespanSet_nonempty (inst : SchedulingInstance) (hm : 0 < inst.numProcessors) :
    { w : ℕ | ∃ s : Schedule inst.offline, s.makespan = w }.Nonempty :=
  ⟨(sequentialOfflineSchedule inst hm).makespan, sequentialOfflineSchedule inst hm, rfl⟩

/-- Whenever `0 < inst.numProcessors`, some valid offline schedule attains `optMakespan inst`. -/
theorem optMakespan_exists (inst : SchedulingInstance) (hm : 0 < inst.numProcessors) :
    ∃ s : Schedule inst.offline, s.makespan = optMakespan inst :=
  Nat.sInf_mem (offlineMakespanSet_nonempty inst hm)

/-- `optMakespan inst` is a lower bound on the makespan of every valid offline schedule. -/
theorem optMakespan_le {inst : SchedulingInstance} (s : Schedule inst.offline) :
    optMakespan inst ≤ s.makespan :=
  Nat.sInf_le ⟨s, rfl⟩

/-- `optMakespan inst` is a lower bound on the makespan of every valid online schedule. -/
theorem optMakespan_le_makespan {inst : SchedulingInstance} (s : Schedule inst) :
    optMakespan inst ≤ s.makespan := by
  simpa using optMakespan_le s.toOffline

/-- Every job's processing time is a lower bound on `optMakespan inst`. -/
theorem le_optMakespan_of_procTime (inst : SchedulingInstance) (hm : 0 < inst.numProcessors)
    (j : Fin inst.numJobs) :
    inst.procTime j ≤ optMakespan inst := by
  rcases optMakespan_exists inst hm with ⟨s, hs⟩
  rw [← hs]
  exact s.procTime_le_makespan j

/-- Total-work lower bound on `optMakespan inst`. -/
theorem sum_procTime_le_mul_optMakespan (inst : SchedulingInstance)
    (hm : 0 < inst.numProcessors) :
    (∑ j : Fin inst.numJobs, inst.procTime j) ≤ inst.numProcessors * optMakespan inst := by
  rcases optMakespan_exists inst hm with ⟨s, hs⟩
  rw [← hs]
  exact s.sum_procTime_le_mul_makespan

private def wrapAssign (m N p W : ℕ) (t : ℕ) (k : Fin m) : Option (Fin N) :=
  if h : t < W ∧ k.val * W + t < N * p then
    some ⟨(k.val * W + t) / p, Nat.div_lt_of_lt_mul (by rw [mul_comm p N]; exact h.2)⟩
  else
    none

private lemma wrapAssign_eq_some_iff {m N p W t : ℕ} {k : Fin m} {j : Fin N} :
    wrapAssign m N p W t k = some j ↔
      t < W ∧ k.val * W + t < N * p ∧ (k.val * W + t) / p = j.val := by
  unfold wrapAssign
  split_ifs with hc
  · simp only [Option.some.injEq, Fin.ext_iff, hc, true_and]
  · simp only [false_iff]
    intro h
    exact hc ⟨h.1, h.2.1⟩

private def wrapOfflineSchedule (m N p W : ℕ) (hp : 0 < p) (hpW : p ≤ W)
    (hcap : N * p ≤ m * W) : Schedule (uniformInstance m N p).offline where
  assign := wrapAssign m N p W
  horizon := W
  idle_after := by
    intro t ht k
    unfold wrapAssign
    have hnot : ¬ (t < W ∧ k.val * W + t < N * p) := fun h ↦ by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
  respects_arrival := fun _ _ _ _ ↦ Nat.zero_le _
  no_parallel := by
    intro t k₁ k₂ j h₁ h₂
    change wrapAssign m N p W t k₁ = some j at h₁
    change wrapAssign m N p W t k₂ = some j at h₂
    rcases wrapAssign_eq_some_iff.mp h₁ with ⟨_, _, hdiv₁⟩
    rcases wrapAssign_eq_some_iff.mp h₂ with ⟨_, _, hdiv₂⟩
    have hdiv : (k₁.val * W + t) / p = (k₂.val * W + t) / p := hdiv₁.trans hdiv₂.symm
    have hlt₁ : k₁.val * W + t < ((k₁.val * W + t) / p + 1) * p := by
      have := Nat.div_add_mod (k₁.val * W + t) p
      have := Nat.mod_lt (k₁.val * W + t) hp
      nlinarith
    have hge₁ : (k₁.val * W + t) / p * p ≤ k₁.val * W + t := Nat.div_mul_le_self _ _
    have hlt₂ : k₂.val * W + t < ((k₂.val * W + t) / p + 1) * p := by
      have := Nat.div_add_mod (k₂.val * W + t) p
      have := Nat.mod_lt (k₂.val * W + t) hp
      nlinarith
    have hge₂ : (k₂.val * W + t) / p * p ≤ k₂.val * W + t := Nat.div_mul_le_self _ _
    rw [hdiv] at hlt₁ hge₁
    have hk : k₁.val = k₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁.val + 1) * W ≤ k₂.val * W := Nat.mul_le_mul_right W hlt
        nlinarith
      · have : (k₂.val + 1) * W ≤ k₁.val * W := Nat.mul_le_mul_right W hgt
        nlinarith
    exact Fin.ext hk
  completes := by
    intro j₀
    let j : Fin N := j₀
    change (∑ t ∈ Finset.range W,
      (Finset.univ.filter fun k : Fin m ↦ wrapAssign m N p W t k = some j).card) = p
    have hW : 0 < W := lt_of_lt_of_le hp hpW
    let L := ((Finset.range W).sigma fun _ ↦ (Finset.univ : Finset (Fin m))).filter
      fun tk ↦ wrapAssign m N p W tk.1 tk.2 = some j
    have hsum :
        (∑ t ∈ Finset.range W,
          (Finset.univ.filter fun k : Fin m ↦ wrapAssign m N p W t k = some j).card) =
        L.card := by
      rw [Finset.card_filter, Finset.sum_sigma]
      simp_rw [Finset.card_filter]
    rw [hsum]
    have hbij : L.card = (Finset.Ico (j.val * p) ((j.val + 1) * p)).card := by
      refine Finset.card_bij (fun tk _ ↦ tk.2.val * W + tk.1) ?_ ?_ ?_
      · intro tk htk
        rcases wrapAssign_eq_some_iff.mp (Finset.mem_filter.mp htk).2 with ⟨_, _, hdiv⟩
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · rw [← hdiv]
          exact Nat.div_mul_le_self _ _
        · rw [← hdiv]
          have hdm := Nat.div_add_mod (tk.2.val * W + tk.1) p
          have hml := Nat.mod_lt (tk.2.val * W + tk.1) hp
          nlinarith
      · intro a ha b hb hab
        have haW : a.1 < W :=
          Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp ha).1).1
        have hbW : b.1 < W :=
          Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hb).1).1
        have h1 : a.1 = b.1 := by
          have := congr_arg (· % W) hab
          simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt haW, Nat.mod_eq_of_lt hbW] using this
        have h2 : a.2.val = b.2.val := by
          have hmul : a.2.val * W = b.2.val * W := by omega
          exact Nat.eq_of_mul_eq_mul_right hW hmul
        cases a; cases b
        simp only at h1 h2
        subst h1
        congr 1
        exact Fin.ext h2
      · intro u hu
        rcases Finset.mem_Ico.mp hu with ⟨hu_lo, hu_hi⟩
        have huNp : u < N * p := by
          have : (j.val + 1) * p ≤ N * p := Nat.mul_le_mul_right p j.isLt
          omega
        have hu_divW : u / W < m := by
          have : u < m * W := lt_of_lt_of_le huNp hcap
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
        refine ⟨⟨u % W, ⟨u / W, hu_divW⟩⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · exact Finset.mem_sigma.mpr
              ⟨Finset.mem_range.mpr (Nat.mod_lt u hW), Finset.mem_univ _⟩
          · rw [wrapAssign_eq_some_iff]
            have heq : u / W * W + u % W = u := by
              rw [mul_comm]; exact Nat.div_add_mod u W
            refine ⟨Nat.mod_lt u hW, heq.symm ▸ huNp, ?_⟩
            rw [heq]
            have hdm : u / p * p + u % p = u := by rw [mul_comm]; exact Nat.div_add_mod u p
            have hml := Nat.mod_lt u hp
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (u / p + 1) * p ≤ j.val * p := Nat.mul_le_mul_right p hlt
              nlinarith
            · have : (j.val + 1) * p ≤ u / p * p := Nat.mul_le_mul_right p hgt
              omega
        · simp only
          rw [mul_comm]
          exact Nat.div_add_mod u W
    rw [hbij, Nat.card_Ico]
    have : (j.val + 1) * p = j.val * p + p := by ring
    omega

/-- Exact optimal offline makespan for any uniform instance `uniformInstance m N p` with
`0 < m` and `0 < N`: `w_OPT = max p ⌈(N * p) / m⌉`. -/
theorem optMakespan_uniform {m N p : ℕ} (hm : 0 < m) (hN : 0 < N) :
    optMakespan (uniformInstance m N p) = max p ((N * p + m - 1) / m) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hceil : (N * 0 + m - 1) / m = 0 := by
      simp only [mul_zero, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    rw [hceil, max_self]
    let s0 : Schedule (uniformInstance m N 0).offline :=
      { assign := fun _ _ ↦ none
        horizon := 0
        idle_after := fun _ _ _ ↦ rfl
        respects_arrival := fun _ _ _ h ↦ by cases h
        no_parallel := fun _ _ _ _ h _ ↦ by cases h
        completes := fun _ ↦ by simp [SchedulingInstance.offline, uniformInstance] }
    have hle : optMakespan (uniformInstance m N 0) ≤ s0.makespan := optMakespan_le s0
    have hmk : s0.makespan ≤ 0 := s0.makespan_le_horizon
    omega
  · set W := max p ((N * p + m - 1) / m)
    have hle : optMakespan (uniformInstance m N p) ≤ W := by
      have hcap : N * p ≤ m * W := by
        have h1 : (N * p + m - 1) / m ≤ W := le_max_right _ _
        have h2 : N * p ≤ m * ((N * p + m - 1) / m) := by
          have hdm := Nat.div_add_mod (N * p + m - 1) m
          have hml := Nat.mod_lt (N * p + m - 1) hm
          omega
        exact h2.trans (Nat.mul_le_mul_left m h1)
      let s := wrapOfflineSchedule m N p W hp (le_max_left _ _) hcap
      exact (optMakespan_le s).trans s.makespan_le_horizon
    have hge : W ≤ optMakespan (uniformInstance m N p) := by
      refine max_le ?_ ?_
      · exact le_optMakespan_of_procTime (uniformInstance m N p) hm ⟨0, hN⟩
      · have hvol := sum_procTime_le_mul_optMakespan (uniformInstance m N p) hm
        change (∑ _j : Fin N, p) ≤ m * optMakespan (uniformInstance m N p) at hvol
        have hvol' : N * p ≤ m * optMakespan (uniformInstance m N p) := by
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hvol
        have hmul : m * (optMakespan (uniformInstance m N p) + 1) =
            m * optMakespan (uniformInstance m N p) + m := by ring
        have hnum : N * p + m - 1 < m * (optMakespan (uniformInstance m N p) + 1) := by
          omega
        have hlt : (N * p + m - 1) / m < optMakespan (uniformInstance m N p) + 1 :=
          Nat.div_lt_of_lt_mul hnum
        omega
    exact le_antisymm hle hge

/-- Specialization of `optMakespan_uniform` when `N = k * m` with `0 < k` and `0 < m`:
`optMakespan (uniformInstance m (k * m) p) = k * p`. -/
theorem optMakespan_uniform_mul {m k p : ℕ} (hm : 0 < m) (hk : 0 < k) :
    optMakespan (uniformInstance m (k * m) p) = k * p := by
  have hN : 0 < k * m := Nat.mul_pos hk hm
  rw [optMakespan_uniform hm hN]
  have hceil : (k * m * p + m - 1) / m = k * p := by
    have hmul : k * m * p = m * (k * p) := by ring
    rw [hmul]
    have h1 : m * (k * p) + m - 1 = m * (k * p) + (m - 1) := by omega
    rw [h1, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
  rw [hceil]
  have hp : p ≤ k * p := Nat.le_mul_of_pos_left p hk
  exact max_eq_right hp

/-- Positivity of `optMakespan` for any uniform instance with positive parameters. -/
theorem optMakespan_uniform_pos {m N p : ℕ} (hm : 0 < m) (hN : 0 < N) (hp : 0 < p) :
    0 < optMakespan (uniformInstance m N p) := by
  have h := le_optMakespan_of_procTime (uniformInstance m N p) hm ⟨0, hN⟩
  exact lt_of_lt_of_le hp h

/-- Total-work lower bound specialized to uniform instances:
`N * p ≤ m * optMakespan (uniformInstance m N p)`. -/
theorem mul_optMakespan_ge_uniform {m N p : ℕ} (hm : 0 < m) :
    N * p ≤ m * optMakespan (uniformInstance m N p) := by
  have hvol := sum_procTime_le_mul_optMakespan (uniformInstance m N p) hm
  change (∑ _j : Fin N, p) ≤ m * optMakespan (uniformInstance m N p) at hvol
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hvol

end Papers.arxiv_2012_10307
