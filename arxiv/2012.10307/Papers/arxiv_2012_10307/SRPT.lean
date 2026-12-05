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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2012_10307.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online SRPT Scheduling Algorithm and Exact Uniform Makespan Analysis

This module formalizes the online Shortest Remaining Processing Time (SRPT) multiprocessor
scheduling algorithm of Swain, Mohanty, and Dwibedy (`arXiv:2012.10307`, Section 2.2,
`main.tex:81-88`), proves that SRPT produces a valid preemptive schedule for every instance with
`numProcessors > 0`, defines the competitive ratio `w_SRPT / w_OPT` (`main.tex:70`), and derives
the exact closed-form SRPT execution trajectory and makespan on uniform unit-arrival instances
`uniformInstance m N p` whenever `0 < m` and `m ≤ p`.

## Main definitions

* `Papers.arxiv_2012_10307.srptLe`: SRPT priority relation (shortest remaining processing time,
  breaking ties by smaller job index).
* `Papers.arxiv_2012_10307.srptRem`, `srptAssign`, `srptSchedule`, `srptMakespan`: step-by-step
  SRPT execution, valid schedule, and makespan `w_SRPT` (`main.tex:68, 82`).
* `Papers.arxiv_2012_10307.srptCompetitiveRatio`, `IsSRPTCompetitive`: competitive ratio
  `CR_SRPT = w_SRPT / w_OPT` and `c`-competitiveness (`main.tex:56, 70`).

## Main results

* `optMakespan_le_srptMakespan` and `one_le_srptCompetitiveRatio`: `w_OPT ≤ w_SRPT` and
  `1 ≤ CR_SRPT`.
* `srptRem_uniform`: exact remaining processing time of every job at every time `t` on
  `uniformInstance m N p` (`0 < m`, `m ≤ p`).
* `srptCompletionTime_uniform` and `srptMakespan_uniform`: exact completion time
  `(j / m + 1) * p + j % m` and makespan `((N - 1) / m + 1) * p + (N - 1) % m`.
-/

public section

namespace Papers.arxiv_2012_10307

/-- SRPT priority order on jobs: smaller remaining processing time first, breaking ties by smaller
job index (`main.tex:82`). -/
def srptLe {n : ℕ} (rem : Fin n → ℕ) (i j : Fin n) : Prop :=
  rem i < rem j ∨ (rem i = rem j ∧ i.val ≤ j.val)

instance instDecidableRelSrptLe {n : ℕ} (rem : Fin n → ℕ) : DecidableRel (srptLe rem) :=
  fun i j ↦ inferInstanceAs (Decidable (rem i < rem j ∨ (rem i = rem j ∧ i.val ≤ j.val)))

instance instIsTransSrptLe {n : ℕ} (rem : Fin n → ℕ) : IsTrans (Fin n) (srptLe rem) where
  trans a b c hab hbc := by
    rcases hab with h₁ | ⟨h₁, h₂⟩ <;> rcases hbc with h₃ | ⟨h₃, h₄⟩
    · exact Or.inl (lt_trans h₁ h₃)
    · exact Or.inl (h₃ ▸ h₁)
    · exact Or.inl (h₁.symm ▸ h₃)
    · exact Or.inr ⟨h₁.trans h₃, le_trans h₂ h₄⟩

instance instAntisymmSrptLe {n : ℕ} (rem : Fin n → ℕ) : Std.Antisymm (srptLe rem) where
  antisymm a b hab hba := by
    rcases hab with h₁ | ⟨h₁, h₂⟩ <;> rcases hba with h₃ | ⟨_, h₄⟩
    · omega
    · omega
    · omega
    · exact Fin.ext (le_antisymm h₂ h₄)

instance instTotalSrptLe {n : ℕ} (rem : Fin n → ℕ) : Std.Total (srptLe rem) where
  total a b := by
    rcases lt_trichotomy (rem a) (rem b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a.val b.val with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)

/-- Available (arrived and unfinished) jobs at time `t` given remaining processing times `rem`. -/
def srptAvail (inst : SchedulingInstance) (t : ℕ)
    (rem : Fin inst.numJobs → ℕ) : Finset (Fin inst.numJobs) :=
  Finset.univ.filter fun j ↦ inst.arrival j ≤ t ∧ 0 < rem j

/-- Available jobs at time `t`, sorted by SRPT priority (`srptLe rem`). -/
def srptOrderedAvail (inst : SchedulingInstance) (t : ℕ)
    (rem : Fin inst.numJobs → ℕ) : List (Fin inst.numJobs) :=
  (srptAvail inst t rem).sort (srptLe rem)

/-- Processor assignment chosen by SRPT at time `t` from remaining processing times `rem`:
processor `k` executes the `k`-th job in `srptOrderedAvail` (or is idle if fewer than `k + 1`
jobs are available) (`main.tex:82`). -/
def srptStepAssign (inst : SchedulingInstance) (t : ℕ)
    (rem : Fin inst.numJobs → ℕ) (k : Fin inst.numProcessors) : Option (Fin inst.numJobs) :=
  (srptOrderedAvail inst t rem)[k.val]?

/-- Updated remaining processing times after one unit slot of SRPT at time `t`. -/
def srptStepRem (inst : SchedulingInstance) (t : ℕ)
    (rem : Fin inst.numJobs → ℕ) : Fin inst.numJobs → ℕ :=
  fun j ↦
    if j ∈ (srptOrderedAvail inst t rem).take inst.numProcessors then
      rem j - 1
    else
      rem j

/-- Remaining processing times of all jobs at the start of slot `[t, t + 1)` during SRPT execution
on `inst`. -/
def srptRem (inst : SchedulingInstance) : ℕ → Fin inst.numJobs → ℕ
  | 0 => inst.procTime
  | t + 1 => srptStepRem inst t (srptRem inst t)

/-- Processor-to-job assignment of SRPT on `inst` during unit slot `[t, t + 1)`. -/
def srptAssign (inst : SchedulingInstance) (t : ℕ)
    (k : Fin inst.numProcessors) : Option (Fin inst.numJobs) :=
  srptStepAssign inst t (srptRem inst t) k

/-- Initial remaining processing times at `t = 0` equal `inst.procTime`. -/
@[simp]
theorem srptRem_zero (inst : SchedulingInstance) :
    srptRem inst 0 = inst.procTime := by
  rfl

/-- One-step recurrence for `srptRem`. -/
@[simp]
theorem srptRem_succ (inst : SchedulingInstance) (t : ℕ) :
    srptRem inst (t + 1) = srptStepRem inst t (srptRem inst t) := by
  rfl

private lemma mem_take_iff_exists_getElem? {α : Type*} (l : List α) (m : ℕ) (x : α) :
    x ∈ l.take m ↔ ∃ k : Fin m, l[k.val]? = some x := by
  constructor
  · intro hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, hget⟩
    have him : i < m := lt_of_lt_of_le hi (List.length_take_le m l)
    have hil : i < l.length := by
      have : i < min m l.length := by simpa [List.length_take] using hi
      exact lt_of_lt_of_le this (min_le_right _ _)
    refine ⟨⟨i, him⟩, ?_⟩
    rw [List.getElem?_eq_getElem hil]
    congr 1
    simpa [List.getElem_take] using hget
  · rintro ⟨k, hk⟩
    have hkl : k.val < l.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk
      cases hk
    rw [List.getElem?_eq_getElem hkl, Option.some.injEq] at hk
    have hkt : k.val < (l.take m).length := by
      rw [List.length_take]
      exact lt_min k.isLt hkl
    rw [List.mem_iff_getElem]
    exact ⟨k.val, hkt, by simpa [List.getElem_take] using hk⟩

private lemma srptStepAssign_mem_avail (inst : SchedulingInstance) (t : ℕ)
    (rem : Fin inst.numJobs → ℕ) {k : Fin inst.numProcessors} {j : Fin inst.numJobs}
    (h : srptStepAssign inst t rem k = some j) :
    j ∈ srptAvail inst t rem := by
  have hmem : j ∈ srptOrderedAvail inst t rem :=
    List.mem_of_getElem? h
  exact (Finset.mem_sort (srptLe rem)).mp hmem

private lemma srptStepAssign_no_parallel (inst : SchedulingInstance) (t : ℕ)
    (rem : Fin inst.numJobs → ℕ) {k₁ k₂ : Fin inst.numProcessors} {j : Fin inst.numJobs}
    (h₁ : srptStepAssign inst t rem k₁ = some j)
    (h₂ : srptStepAssign inst t rem k₂ = some j) :
    k₁ = k₂ := by
  have hnodup : (srptOrderedAvail inst t rem).Nodup :=
    Finset.sort_nodup (srptAvail inst t rem) (srptLe rem)
  have hk₁ : k₁.val < (srptOrderedAvail inst t rem).length := by
    by_contra hge
    rw [srptStepAssign, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h₁
    cases h₁
  have hk₂ : k₂.val < (srptOrderedAvail inst t rem).length := by
    by_contra hge
    rw [srptStepAssign, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h₂
    cases h₂
  rw [srptStepAssign, List.getElem?_eq_getElem hk₁, Option.some.injEq] at h₁
  rw [srptStepAssign, List.getElem?_eq_getElem hk₂, Option.some.injEq] at h₂
  have heq : k₁.val = k₂.val :=
    (List.Nodup.getElem_inj_iff hnodup).mp (h₁.trans h₂.symm)
  exact Fin.ext heq

private lemma srptStepAssign_card_eq (inst : SchedulingInstance) (t : ℕ)
    (rem : Fin inst.numJobs → ℕ) (j : Fin inst.numJobs) :
    (Finset.univ.filter fun k : Fin inst.numProcessors ↦
      srptStepAssign inst t rem k = some j).card =
    if j ∈ (srptOrderedAvail inst t rem).take inst.numProcessors then 1 else 0 := by
  by_cases hmem : j ∈ (srptOrderedAvail inst t rem).take inst.numProcessors
  · rcases (mem_take_iff_exists_getElem? _ _ _).mp hmem with ⟨k₀, hk₀⟩
    have hfilt :
        (Finset.univ.filter fun k : Fin inst.numProcessors ↦
          srptStepAssign inst t rem k = some j) = {k₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hk ↦ srptStepAssign_no_parallel inst t rem hk hk₀, fun hk ↦ hk ▸ hk₀⟩
    rw [hfilt, Finset.card_singleton]
    simp only [hmem, ↓reduceIte]
  · have hfilt :
        (Finset.univ.filter fun k : Fin inst.numProcessors ↦
          srptStepAssign inst t rem k = some j) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hk
      exact hmem ((mem_take_iff_exists_getElem? _ _ _).mpr ⟨k, hk⟩)
    rw [hfilt, Finset.card_empty]
    simp only [hmem, ↓reduceIte]

private lemma srptRem_add_work (inst : SchedulingInstance) (t : ℕ) (j : Fin inst.numJobs) :
    srptRem inst t j +
      (∑ s ∈ Finset.range t,
        (Finset.univ.filter fun k : Fin inst.numProcessors ↦
          srptAssign inst s k = some j).card) = inst.procTime j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, srptRem_succ]
    have hcard :
        (Finset.univ.filter fun k : Fin inst.numProcessors ↦
          srptAssign inst t k = some j).card =
        if j ∈ (srptOrderedAvail inst t (srptRem inst t)).take inst.numProcessors then 1 else 0 :=
      srptStepAssign_card_eq inst t (srptRem inst t) j
    rw [hcard]
    dsimp only [srptStepRem]
    by_cases hmem : j ∈ (srptOrderedAvail inst t (srptRem inst t)).take inst.numProcessors
    · simp only [hmem, ↓reduceIte]
      have havail : j ∈ srptAvail inst t (srptRem inst t) :=
        (Finset.mem_sort (srptLe (srptRem inst t))).mp (List.mem_of_mem_take hmem)
      have hpos : 0 < srptRem inst t j := (Finset.mem_filter.mp havail).2.2
      omega
    · simp only [hmem, ↓reduceIte]
      omega

private lemma srptRem_step_le (inst : SchedulingInstance) (t : ℕ) (j : Fin inst.numJobs) :
    srptRem inst (t + 1) j ≤ srptRem inst t j := by
  rw [srptRem_succ]
  dsimp only [srptStepRem]
  split_ifs <;> omega

private lemma srptRem_sum_step_lt (inst : SchedulingInstance) (hm : 0 < inst.numProcessors)
    {t : ℕ} (ht : Finset.univ.sup inst.arrival ≤ t)
    (hpos : 0 < ∑ j : Fin inst.numJobs, srptRem inst t j) :
    (∑ j : Fin inst.numJobs, srptRem inst (t + 1) j) <
      ∑ j : Fin inst.numJobs, srptRem inst t j := by
  have hex : ∃ j₀ : Fin inst.numJobs, 0 < srptRem inst t j₀ := by
    by_contra hall
    push Not at hall
    have hzero : (∑ j : Fin inst.numJobs, srptRem inst t j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hall j)
    omega
  rcases hex with ⟨j₀, hj₀⟩
  have hj₀_avail : j₀ ∈ srptAvail inst t (srptRem inst t) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ?_, hj₀⟩
    exact (Finset.le_sup (f := inst.arrival) (Finset.mem_univ j₀)).trans ht
  have hlen : 0 < (srptOrderedAvail inst t (srptRem inst t)).length := by
    rw [srptOrderedAvail, Finset.length_sort]
    exact Finset.card_pos.mpr ⟨j₀, hj₀_avail⟩
  let j₁ : Fin inst.numJobs := (srptOrderedAvail inst t (srptRem inst t))[0]'hlen
  have hj₁_take : j₁ ∈ (srptOrderedAvail inst t (srptRem inst t)).take inst.numProcessors := by
    rw [mem_take_iff_exists_getElem?]
    exact ⟨⟨0, hm⟩, List.getElem?_eq_getElem hlen⟩
  have hj₁_avail : j₁ ∈ srptAvail inst t (srptRem inst t) :=
    (Finset.mem_sort (srptLe (srptRem inst t))).mp (List.mem_of_mem_take hj₁_take)
  have hj₁_pos : 0 < srptRem inst t j₁ := (Finset.mem_filter.mp hj₁_avail).2.2
  refine Finset.sum_lt_sum (fun j _ ↦ srptRem_step_le inst t j) ⟨j₁, Finset.mem_univ j₁, ?_⟩
  rw [srptRem_succ]
  dsimp only [srptStepRem]
  simp only [hj₁_take, ↓reduceIte]
  omega

private lemma srptRem_sum_le_sub (inst : SchedulingInstance) (hm : 0 < inst.numProcessors)
    (k : ℕ) :
    (∑ j : Fin inst.numJobs, srptRem inst (Finset.univ.sup inst.arrival + k) j) ≤
      (∑ j : Fin inst.numJobs, inst.procTime j) - k := by
  induction k with
  | zero =>
    simp only [add_zero, Nat.sub_zero]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := srptRem_add_work inst (Finset.univ.sup inst.arrival) j
    omega
  | succ k ih =>
    have ht : Finset.univ.sup inst.arrival ≤ Finset.univ.sup inst.arrival + k :=
      Nat.le_add_right _ _
    have hrew : Finset.univ.sup inst.arrival + (k + 1) =
        Finset.univ.sup inst.arrival + k + 1 := by omega
    rw [hrew]
    rcases Nat.eq_zero_or_pos
      (∑ j : Fin inst.numJobs, srptRem inst (Finset.univ.sup inst.arrival + k) j) with h0 | hpos
    · have hle : (∑ j : Fin inst.numJobs, srptRem inst (Finset.univ.sup inst.arrival + k + 1) j) ≤
          ∑ j : Fin inst.numJobs, srptRem inst (Finset.univ.sup inst.arrival + k) j :=
        Finset.sum_le_sum fun j _ ↦ srptRem_step_le inst _ j
      omega
    · have hlt := srptRem_sum_step_lt inst hm ht hpos
      omega

private lemma srptRem_eq_zero_of_ge_horizon (inst : SchedulingInstance)
    (hm : 0 < inst.numProcessors)
    {t : ℕ} (ht : Finset.univ.sup inst.arrival + (∑ j : Fin inst.numJobs, inst.procTime j) ≤ t)
    (j : Fin inst.numJobs) :
    srptRem inst t j = 0 := by
  set k := t - Finset.univ.sup inst.arrival
  have htk : Finset.univ.sup inst.arrival + k = t := by omega
  have hsum := srptRem_sum_le_sub inst hm k
  rw [htk] at hsum
  have hsub : (∑ i : Fin inst.numJobs, inst.procTime i) - k = 0 := by omega
  rw [hsub] at hsum
  have hzero : (∑ i : Fin inst.numJobs, srptRem inst t i) = 0 := Nat.eq_zero_of_le_zero hsum
  exact (Finset.sum_eq_zero_iff.mp hzero) j (Finset.mem_univ j)

/-- The valid preemptive schedule produced by online algorithm SRPT on any instance `inst` with
`0 < inst.numProcessors` (`main.tex:81-88`). -/
def srptSchedule (inst : SchedulingInstance) (hm : 0 < inst.numProcessors) : Schedule inst where
  assign := srptAssign inst
  horizon := Finset.univ.sup inst.arrival + ∑ j : Fin inst.numJobs, inst.procTime j
  idle_after := by
    intro t ht k
    have hrem : ∀ j, srptRem inst t j = 0 := fun j ↦ srptRem_eq_zero_of_ge_horizon inst hm ht j
    have havail : srptAvail inst t (srptRem inst t) = ∅ := by
      ext j
      simp [srptAvail, hrem j]
    simp [srptAssign, srptStepAssign, srptOrderedAvail, havail]
  respects_arrival := by
    intro t k j h
    exact (Finset.mem_filter.mp (srptStepAssign_mem_avail inst t (srptRem inst t) h)).2.1
  no_parallel := by
    intro t k₁ k₂ j h₁ h₂
    exact srptStepAssign_no_parallel inst t (srptRem inst t) h₁ h₂
  completes := by
    intro j
    have hsum := srptRem_add_work inst
      (Finset.univ.sup inst.arrival + ∑ i : Fin inst.numJobs, inst.procTime i) j
    have hzero := srptRem_eq_zero_of_ge_horizon inst hm le_rfl j
    omega

/-- The assignment function of `srptSchedule` is `srptAssign`. -/
@[simp]
theorem srptSchedule_assign (inst : SchedulingInstance) (hm : 0 < inst.numProcessors) :
    (srptSchedule inst hm).assign = srptAssign inst := by
  rfl

/-- The makespan `w_SRPT` incurred by algorithm SRPT on `inst` (`main.tex:68`). -/
def srptMakespan (inst : SchedulingInstance) (hm : 0 < inst.numProcessors) : ℕ :=
  (srptSchedule inst hm).makespan

/-- The competitive ratio `CR_SRPT = w_SRPT / w_OPT` of algorithm SRPT (`main.tex:70`). -/
noncomputable def srptCompetitiveRatio (inst : SchedulingInstance)
    (hm : 0 < inst.numProcessors) : ℝ :=
  (srptMakespan inst hm : ℝ) / (optMakespan inst : ℝ)

/-- Ratio formula for `srptCompetitiveRatio`: `w_SRPT / w_OPT`. -/
theorem srptCompetitiveRatio_eq_div (inst : SchedulingInstance)
    (hm : 0 < inst.numProcessors) :
    srptCompetitiveRatio inst hm = (srptMakespan inst hm : ℝ) / (optMakespan inst : ℝ) := by
  rfl

/-- Algorithm SRPT is `c`-competitive on `inst`: `w_SRPT ≤ c * w_OPT` (`main.tex:56, 70`). -/
def IsSRPTCompetitive (inst : SchedulingInstance) (hm : 0 < inst.numProcessors) (c : ℝ) : Prop :=
  (srptMakespan inst hm : ℝ) ≤ c * (optMakespan inst : ℝ)

/-- When `0 < optMakespan inst`, `IsSRPTCompetitive inst hm c` is equivalent to
`srptCompetitiveRatio inst hm ≤ c`. -/
theorem isSRPTCompetitive_iff_ratio_le (inst : SchedulingInstance)
    (hm : 0 < inst.numProcessors) (hopt : 0 < optMakespan inst) (c : ℝ) :
    IsSRPTCompetitive inst hm c ↔ srptCompetitiveRatio inst hm ≤ c := by
  have hpos : (0 : ℝ) < (optMakespan inst : ℝ) := Nat.cast_pos.mpr hopt
  unfold IsSRPTCompetitive srptCompetitiveRatio
  exact (div_le_iff₀ hpos).symm

/-- The optimal offline makespan never exceeds the SRPT makespan. -/
theorem optMakespan_le_srptMakespan (inst : SchedulingInstance) (hm : 0 < inst.numProcessors) :
    optMakespan inst ≤ srptMakespan inst hm :=
  optMakespan_le_makespan (srptSchedule inst hm)

/-- Whenever `0 < optMakespan inst`, the competitive ratio is at least `1` (`main.tex:56`). -/
theorem one_le_srptCompetitiveRatio (inst : SchedulingInstance) (hm : 0 < inst.numProcessors)
    (hopt : 0 < optMakespan inst) :
    (1 : ℝ) ≤ srptCompetitiveRatio inst hm := by
  have hpos : (0 : ℝ) < (optMakespan inst : ℝ) := Nat.cast_pos.mpr hopt
  unfold srptCompetitiveRatio
  rw [one_le_div hpos]
  exact_mod_cast optMakespan_le_srptMakespan inst hm

/-- Start time of job `j` under SRPT on `uniformInstance m N p` (`m ≤ p`). -/
def uniformStart (m p j : ℕ) : ℕ :=
  (j / m) * p + j % m

/-- Expected remaining processing time of job `j` at time `t` under SRPT on
`uniformInstance m N p` (`0 < m`, `m ≤ p`). -/
def uniformExpectedRem (m p t j : ℕ) : ℕ :=
  if t ≤ uniformStart m p j then p
  else if t ≤ uniformStart m p j + p then uniformStart m p j + p - t
  else 0

private lemma uniformStart_mul_add {m p q r : ℕ} (hm : 0 < m) (hr : r < m) :
    uniformStart m p (q * m + r) = q * p + r := by
  unfold uniformStart
  rw [mul_comm q m, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma uniformStart_lt_iff {m p a b : ℕ} (hm : 0 < m) (hmp : m ≤ p) :
    uniformStart m p a < uniformStart m p b ↔ a < b := by
  unfold uniformStart
  have ham : a % m < m := Nat.mod_lt a hm
  have hbm : b % m < m := Nat.mod_lt b hm
  have hda : a / m * m + a % m = a := by rw [mul_comm]; exact Nat.div_add_mod a m
  have hdb : b / m * m + b % m = b := by rw [mul_comm]; exact Nat.div_add_mod b m
  rcases lt_trichotomy (a / m) (b / m) with hlt | heq | hgt
  · have hp_step : a / m * p + p ≤ b / m * p := by
      simpa [add_mul] using Nat.mul_le_mul_right p hlt
    have hm_step : a / m * m + m ≤ b / m * m := by
      simpa [add_mul] using Nat.mul_le_mul_right m hlt
    exact iff_of_true (by omega) (by omega)
  · rw [heq] at hda ⊢
    constructor <;> intro h <;> omega
  · have hp_step : b / m * p + p ≤ a / m * p := by
      simpa [add_mul] using Nat.mul_le_mul_right p hgt
    have hm_step : b / m * m + m ≤ a / m * m := by
      simpa [add_mul] using Nat.mul_le_mul_right m hgt
    exact iff_of_false (by omega) (by omega)

private lemma uniformStart_le_iff {m p a b : ℕ} (hm : 0 < m) (hmp : m ≤ p) :
    uniformStart m p a ≤ uniformStart m p b ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, uniformStart_lt_iff hm hmp]

private lemma mem_take_sort_iff {α : Type*} [DecidableEq α] (A S : Finset α)
    (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r]
    (m : ℕ) (hSA : S ⊆ A) (hcard : S.card ≤ m)
    (hord : ∀ x ∈ S, ∀ y ∈ A \ S, r x y)
    (hfull : S.card = m ∨ S = A) (x : α) :
    x ∈ (A.sort r).take m ↔ x ∈ S := by
  rcases hfull with hSm | hSAeq
  · set l := A.sort r
    have hnodup : l.Nodup := Finset.sort_nodup A r
    have hpair : l.Pairwise r := Finset.pairwise_sort A r
    have hlen : l.length = A.card := Finset.length_sort r
    have hm_le_len : m ≤ l.length := by
      rw [hlen, ← hSm]
      exact Finset.card_le_card hSA
    have hsub : S ⊆ (l.take m).toFinset := by
      intro z hz
      rw [List.mem_toFinset]
      by_contra hnot
      have hzl : z ∈ l := (Finset.mem_sort r).mpr (hSA hz)
      rcases List.mem_iff_getElem.mp hzl with ⟨i, hi, hzi⟩
      have hmi : m ≤ i := by
        by_contra hlt
        have him : i < m := Nat.lt_of_not_le hlt
        have hit : i < (l.take m).length := by
          rw [List.length_take]
          exact lt_min him hi
        apply hnot
        rw [List.mem_iff_getElem]
        exact ⟨i, hit, by simpa [List.getElem_take] using hzi⟩
      have htake_sub : (l.take m).toFinset ⊆ S.erase z := by
        intro u hu
        rw [List.mem_toFinset] at hu
        rcases List.mem_iff_getElem.mp hu with ⟨k, hk, hku⟩
        have hkm : k < m := lt_of_lt_of_le hk (List.length_take_le m l)
        have hki : k < i := lt_of_lt_of_le hkm hmi
        have hkl : k < l.length := lt_trans hki hi
        have hlk : l[k] = u := by simpa [List.getElem_take] using hku
        have hru : r u z := by
          rw [← hlk, ← hzi]
          exact List.pairwise_iff_getElem.mp hpair k i hkl hi hki
        have hne : u ≠ z := by
          intro heq
          have : k = i :=
            (List.Nodup.getElem_inj_iff hnodup).mp (hlk.trans (heq.trans hzi.symm))
          omega
        have huA : u ∈ A := (Finset.mem_sort r).mp (List.mem_of_mem_take hu)
        have huS : u ∈ S := by
          by_contra huNotS
          have hrz : r z u := hord z hz u (Finset.mem_sdiff.mpr ⟨huA, huNotS⟩)
          exact hne (Std.Antisymm.antisymm u z hru hrz)
        exact Finset.mem_erase.mpr ⟨hne, huS⟩
      have hcard_le := Finset.card_le_card htake_sub
      have htake_card : (l.take m).toFinset.card = m := by
        rw [List.toFinset_card_of_nodup (hnodup.take), List.length_take, min_eq_left hm_le_len]
      have herase_card : (S.erase z).card = m - 1 := by
        rw [Finset.card_erase_of_mem hz, hSm]
      have hm_pos : 0 < m := hSm ▸ Finset.card_pos.mpr ⟨z, hz⟩
      omega
    have htake_le : (l.take m).toFinset.card ≤ S.card := by
      rw [hSm]
      exact (List.toFinset_card_le _).trans (List.length_take_le m l)
    have heq : S = (l.take m).toFinset := Finset.eq_of_subset_of_card_le hsub htake_le
    rw [heq, List.mem_toFinset]
  · rw [← hSAeq]
    have hlen : (S.sort r).length ≤ m := by
      rw [Finset.length_sort]
      exact hcard
    rw [List.take_of_length_le hlen]
    exact Finset.mem_sort r

private lemma mem_take_srptOrderedAvail_uniform {m N p : ℕ} (hm : 0 < m) (hmp : m ≤ p) (t : ℕ)
    (j : Fin N) :
    j ∈ (srptOrderedAvail (uniformInstance m N p) t
        (fun i : Fin N ↦ uniformExpectedRem m p t i.val)).take m ↔
      uniformStart m p j.val ≤ t ∧ t < uniformStart m p j.val + p := by
  let rem : Fin (uniformInstance m N p).numJobs → ℕ := fun i ↦ uniformExpectedRem m p t i.val
  let A : Finset (Fin N) := srptAvail (uniformInstance m N p) t rem
  let S : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦
      uniformStart m p i.val ≤ t ∧ t < uniformStart m p i.val + p
  have hSA : S ⊆ A := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hlo, hhi⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
    · change i.val ≤ t
      have hle : i.val ≤ uniformStart m p i.val := by
        unfold uniformStart
        have hdm : i.val / m * m + i.val % m = i.val := by
          rw [mul_comm]; exact Nat.div_add_mod i.val m
        have hmul : i.val / m * m ≤ i.val / m * p := Nat.mul_le_mul_left _ hmp
        omega
      exact hle.trans hlo
    · change 0 < uniformExpectedRem m p t i.val
      unfold uniformExpectedRem
      split_ifs <;> omega
  have hcard : S.card ≤ m := by
    have hinj : Set.InjOn
        (fun i : Fin N ↦ (⟨i.val % m, Nat.mod_lt i.val hm⟩ : Fin m)) (S : Set (Fin N)) := by
      intro a ha b hb hab
      rcases (Finset.mem_filter.mp ha).2 with ⟨ha_lo, ha_hi⟩
      rcases (Finset.mem_filter.mp hb).2 with ⟨hb_lo, hb_hi⟩
      have hmod : a.val % m = b.val % m := congr_arg Fin.val hab
      unfold uniformStart at ha_lo ha_hi hb_lo hb_hi
      have hq : a.val / m = b.val / m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : a.val / m * p + p ≤ b.val / m * p := by
            simpa [add_mul] using Nat.mul_le_mul_right p hlt
          omega
        · have : b.val / m * p + p ≤ a.val / m * p := by
            simpa [add_mul] using Nat.mul_le_mul_right p hgt
          omega
      have hda : a.val / m * m + a.val % m = a.val := by
        rw [mul_comm]; exact Nat.div_add_mod a.val m
      have hdb : b.val / m * m + b.val % m = b.val := by
        rw [mul_comm]; exact Nat.div_add_mod b.val m
      rw [hq] at hda
      exact Fin.ext (by omega)
    have hle := Finset.card_le_card_of_injOn
      (f := fun i : Fin N ↦ (⟨i.val % m, Nat.mod_lt i.val hm⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa [Fintype.card_fin] using hle
  have hord : ∀ x ∈ S, ∀ y ∈ A \ S, srptLe rem x y := by
    intro x hx y hy
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx_lo, hx_hi⟩
    rcases Finset.mem_sdiff.mp hy with ⟨hyA, hyNotS⟩
    have hy_pos : 0 < uniformExpectedRem m p t y.val := (Finset.mem_filter.mp hyA).2.2
    have hy_lt : t < uniformStart m p y.val := by
      by_contra hge
      have hle : uniformStart m p y.val ≤ t := Nat.le_of_not_lt hge
      have hlt : t < uniformStart m p y.val + p := by
        unfold uniformExpectedRem at hy_pos
        split_ifs at hy_pos <;> omega
      exact hyNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle, hlt⟩)
    have hrem_y : rem y = p := by
      change uniformExpectedRem m p t y.val = p
      unfold uniformExpectedRem
      have hle : t ≤ uniformStart m p y.val := le_of_lt hy_lt
      simp only [hle, ↓reduceIte]
    rcases eq_or_lt_of_le hx_lo with hxeq | hxlt
    · have hrem_x : rem x = p := by
        change uniformExpectedRem m p t x.val = p
        unfold uniformExpectedRem
        have hle : t ≤ uniformStart m p x.val := le_of_eq hxeq.symm
        simp only [hle, ↓reduceIte]
      have hxy : x.val < y.val := (uniformStart_lt_iff hm hmp).mp (hxeq.symm ▸ hy_lt)
      exact Or.inr ⟨hrem_x.trans hrem_y.symm, le_of_lt hxy⟩
    · have hrem_x : rem x < p := by
        change uniformExpectedRem m p t x.val < p
        unfold uniformExpectedRem
        split_ifs <;> omega
      exact Or.inl (hrem_y ▸ hrem_x)
  have hfull : S.card = m ∨ S = A := by
    by_cases heq : S = A
    · exact Or.inr heq
    · left
      have hne : (A \ S).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact heq (Finset.Subset.antisymm hSA hempty)
      rcases hne with ⟨y, hy⟩
      rcases Finset.mem_sdiff.mp hy with ⟨hyA, hyNotS⟩
      have hy_arr : y.val ≤ t := (Finset.mem_filter.mp hyA).2.1
      have hy_pos : 0 < uniformExpectedRem m p t y.val := (Finset.mem_filter.mp hyA).2.2
      have hy_lt : t < uniformStart m p y.val := by
        by_contra hge
        have hle : uniformStart m p y.val ≤ t := Nat.le_of_not_lt hge
        have hlt : t < uniformStart m p y.val + p := by
          unfold uniformExpectedRem at hy_pos
          split_ifs at hy_pos <;> omega
        exact hyNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle, hlt⟩)
      have hm_le_y : m ≤ y.val := by
        by_contra hlt
        have hylt : y.val < m := Nat.lt_of_not_le hlt
        have hs : uniformStart m p y.val = y.val := by
          unfold uniformStart
          rw [Nat.div_eq_of_lt hylt, Nat.mod_eq_of_lt hylt]
          omega
        omega
      have hm_le_t : m ≤ t := hm_le_y.trans hy_arr
      have hp_pos : 0 < p := lt_of_lt_of_le hm hmp
      have hge : m ≤ S.card := by
        have hsurj : (Finset.univ : Finset (Fin m)).card ≤ S.card := by
          refine Finset.card_le_card_of_injOn
            (f := fun r : Fin m ↦
              let xVal := (t - r.val) / p * m + r.val
              have hsx : uniformStart m p xVal ≤ t := by
                dsimp only [xVal]
                rw [uniformStart_mul_add hm r.isLt]
                have := Nat.div_mul_le_self (t - r.val) p
                omega
              have hx_lt_y : xVal < y.val :=
                (uniformStart_lt_iff hm hmp).mp (lt_of_le_of_lt hsx hy_lt)
              (⟨xVal, lt_trans hx_lt_y y.isLt⟩ : Fin N)) ?_ ?_
          · intro r _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · simp only
              rw [uniformStart_mul_add hm r.isLt]
              have := Nat.div_mul_le_self (t - r.val) p
              omega
            · simp only
              rw [uniformStart_mul_add hm r.isLt]
              have hdm : (t - r.val) / p * p + (t - r.val) % p = t - r.val := by
                rw [mul_comm]; exact Nat.div_add_mod (t - r.val) p
              have hml := Nat.mod_lt (t - r.val) hp_pos
              omega
          · intro r₁ _ r₂ _ hr
            have hval := congr_arg Fin.val hr
            simp only at hval
            have hmod := congr_arg (· % m) hval
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hmod
            exact Fin.ext hmod
        simpa [Fintype.card_fin] using hsurj
      exact le_antisymm hcard hge
  have hiff := mem_take_sort_iff A S (srptLe rem) m hSA hcard hord hfull j
  change j ∈ (A.sort (srptLe rem)).take m ↔
    uniformStart m p j.val ≤ t ∧ t < uniformStart m p j.val + p
  rw [hiff]
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact remaining processing time of every job at every time step `t` under SRPT on a uniform
instance `uniformInstance m N p` with `0 < m` and `m ≤ p`. -/
theorem srptRem_uniform {m N p : ℕ} (hm : 0 < m) (hmp : m ≤ p) (t : ℕ) (j : Fin N) :
    srptRem (uniformInstance m N p) t j = uniformExpectedRem m p t j.val := by
  induction t generalizing j with
  | zero =>
    simp [srptRem, uniformExpectedRem]
  | succ t ih =>
    have hfun : srptRem (uniformInstance m N p) t =
        fun i : Fin N ↦ uniformExpectedRem m p t i.val := funext ih
    rw [srptRem_succ]
    dsimp only [srptStepRem]
    rw [hfun]
    change (if j ∈ (srptOrderedAvail (uniformInstance m N p) t
          (fun i : Fin N ↦ uniformExpectedRem m p t i.val)).take m then
        uniformExpectedRem m p t j.val - 1
      else
        uniformExpectedRem m p t j.val) = uniformExpectedRem m p (t + 1) j.val
    simp only [mem_take_srptOrderedAvail_uniform hm hmp t j]
    unfold uniformExpectedRem
    split_ifs <;> omega

/-- Exact completion time of job `j` under SRPT on `uniformInstance m N p` (`0 < m`, `m ≤ p`):
`completionTime j = (j / m + 1) * p + j % m`. -/
theorem srptCompletionTime_uniform {m N p : ℕ} (hm : 0 < m) (hmp : m ≤ p) (j : Fin N) :
    (srptSchedule (uniformInstance m N p) hm).completionTime j =
      (j.val / m + 1) * p + j.val % m := by
  have htarget : (j.val / m + 1) * p + j.val % m = uniformStart m p j.val + p := by
    unfold uniformStart
    ring
  rw [htarget]
  apply le_antisymm
  · refine ((srptSchedule (uniformInstance m N p) hm).completionTime_le_iff j _).mpr ?_
    intro t k hassign
    have hmem : j ∈ (srptOrderedAvail (uniformInstance m N p) t
        (srptRem (uniformInstance m N p) t)).take m :=
      (mem_take_iff_exists_getElem? _ _ _).mpr ⟨k, hassign⟩
    have hfun : srptRem (uniformInstance m N p) t =
        fun i : Fin N ↦ uniformExpectedRem m p t i.val := funext (srptRem_uniform hm hmp t)
    rw [hfun, mem_take_srptOrderedAvail_uniform hm hmp t j] at hmem
    omega
  · have hp_pos : 0 < p := lt_of_lt_of_le hm hmp
    set t₀ := uniformStart m p j.val + p - 1
    have ht₀ : uniformStart m p j.val ≤ t₀ ∧ t₀ < uniformStart m p j.val + p := by omega
    have hmem : j ∈ (srptOrderedAvail (uniformInstance m N p) t₀
        (srptRem (uniformInstance m N p) t₀)).take m := by
      have hfun : srptRem (uniformInstance m N p) t₀ =
          fun i : Fin N ↦ uniformExpectedRem m p t₀ i.val := funext (srptRem_uniform hm hmp t₀)
      rw [hfun, mem_take_srptOrderedAvail_uniform hm hmp t₀ j]
      exact ht₀
    rcases (mem_take_iff_exists_getElem? _ _ _).mp hmem with ⟨k, hk⟩
    have hle := (srptSchedule (uniformInstance m N p) hm).succ_le_completionTime_of_assign
      (t := t₀) (k := k) (j := j) hk
    omega

/-- Exact SRPT makespan on any uniform unit-arrival instance `uniformInstance m N p` with
`0 < m`, `0 < N`, and `m ≤ p`: `w_SRPT = ((N - 1) / m + 1) * p + (N - 1) % m`. -/
theorem srptMakespan_uniform {m N p : ℕ} (hm : 0 < m) (hN : 0 < N) (hmp : m ≤ p) :
    srptMakespan (uniformInstance m N p) hm = ((N - 1) / m + 1) * p + (N - 1) % m := by
  unfold srptMakespan
  apply le_antisymm
  · refine ((srptSchedule (uniformInstance m N p) hm).makespan_le_iff_completionTime _).mpr ?_
    intro j
    rw [srptCompletionTime_uniform hm hmp j]
    have hj : j.val ≤ N - 1 := Nat.le_sub_one_of_lt j.isLt
    have hs : uniformStart m p j.val ≤ uniformStart m p (N - 1) :=
      (uniformStart_le_iff hm hmp).mpr hj
    unfold uniformStart at hs
    have h1 : (j.val / m + 1) * p + j.val % m = j.val / m * p + j.val % m + p := by ring
    have h2 : ((N - 1) / m + 1) * p + (N - 1) % m = (N - 1) / m * p + (N - 1) % m + p := by ring
    omega
  · let jlast : Fin N := ⟨N - 1, by omega⟩
    have hle := (srptSchedule (uniformInstance m N p) hm).completionTime_le_makespan jlast
    rwa [srptCompletionTime_uniform hm hmp jlast] at hle

/-- Permuting the job sequence of any uniform equal-processing-time instance preserves its
SRPT competitive ratio (`main.tex:56`). -/
theorem srptCompetitiveRatio_uniform_permuteJobs {m N p : ℕ} (hm : 0 < m)
    (σ : Equiv.Perm (Fin N)) :
    srptCompetitiveRatio ((uniformInstance m N p).permuteJobs σ) hm =
      srptCompetitiveRatio (uniformInstance m N p) hm := by
  simp [uniformInstance_permuteJobs]

end Papers.arxiv_2012_10307
