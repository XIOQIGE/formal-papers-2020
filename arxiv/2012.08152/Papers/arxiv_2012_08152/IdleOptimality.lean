module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Fomin, Boris Goldengorin, "An
   efficient model for the preemptive single machine scheduling of equal-length jobs",
   arXiv:2012.08152, https://arxiv.org/abs/2012.08152. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08152.IdleDecomposition
public import PaperLib.Optimization.Scheduling.Preemptive.EarliestDeadlineFirst
public import PaperLib.Optimization.Scheduling.Preemptive.DiscreteReduction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Idle-Time Decomposition: Bounded EDF Compression & Optimality Equivalence

Formalizes the optimality-decomposition half of the Section 2 Idle-Time Decomposition Remark
(`main.tex` lines 125–128) for Fomin and Goldengorin, *"An efficient model for the preemptive
single machine scheduling of equal-length jobs"* (`arXiv:2012.08152`), under standard Lean axioms:

1. **Bounded optimality decomposition (`idleGapSplit_optimality_decomposition`)**: concatenating
   an optimal `tSplit`-bounded schedule on `A` with an optimal schedule on `J \ A` yields a
   schedule optimal among all split-respecting schedules.
2. **Hall interval-capacity sufficiency for EDF (`hornEdfSucceeds_of_interval_capacity`)**: if all
   deadlines satisfy `D j ≤ H` and every interval `[a, b)` has `∑_{a ≤ r j, D j ≤ b} p j ≤ b - a`,
   then `hornEdfSucceeds r p D ∅ H` holds.
3. **Bounded schedule compression (`exists_bounded_le_of_feasible_nat`)**: whenever subset `A`
   admits some schedule completing by `tBound`, any feasible schedule on `A` compresses into
   `[0, tBound]` without increasing any job's completion time.
4. **Two-way optimality equivalence (`idleGapSplit_optimality_equivalence` and
   `equalLength_idleSplit_optimality_of_not_noForcedIdle`)**: solving the global problem is
   equivalent to independently solving the two subproblems on `A` and `J \ A`.
-/

namespace Papers.arxiv_2012_08152

open scoped BigOperators

public section

/-! ### Part 1: Slot Filtering and Bounded Optimality Decomposition -/

private lemma procTime_zero_forall_ne {J : Type*}
    (S : PreemptiveScheduling.PreemptiveSchedule J) {j : J} (h : S.procTime j = 0) :
    ∀ s ∈ S.slots, s.job ≠ j := by
  classical
  rw [PreemptiveScheduling.PreemptiveSchedule.procTime_def] at h
  intro s hs hjob
  have hnonneg : ∀ x ∈ S.slots.map (fun u : PreemptiveScheduling.PreemptiveSlot J ↦
      if u.job = j then u.duration else 0), 0 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    split_ifs
    · exact u.duration_pos.le
    · exact le_rfl
  have hle : (if s.job = j then s.duration else 0) ≤
      (S.slots.map (fun u : PreemptiveScheduling.PreemptiveSlot J ↦
        if u.job = j then u.duration else 0)).sum :=
    List.single_le_sum hnonneg _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  rw [ite_eq_left hjob] at hle
  linarith [s.duration_pos]

private lemma filter_slots_feas_and_ct {J : Type*} {r p : J → ℝ}
    (hp : ∀ j, 0 < p j) {S : PreemptiveScheduling.PreemptiveSchedule J}
    (hfeas : PreemptiveScheduling.IsPreemptiveFeasible r p S) (P : J → Prop) :
    let S' : PreemptiveScheduling.PreemptiveSchedule J :=
      { slots := S.slots.filter fun s ↦ @decide (P s.job) (Classical.propDecidable _)
        pairwise_disjoint := S.pairwise_disjoint.filter _ }
    (∀ s ∈ S'.slots, s ∈ S.slots ∧ P s.job) ∧
      PreemptiveScheduling.IsPreemptiveFeasible r
        (fun j ↦ @ite ℝ (P j) (Classical.propDecidable _) (p j) 0) S' ∧
      (∀ j, P j → S'.completionTime j = S.completionTime j) := by
  classical
  intro S'
  have hmem : ∀ s ∈ S'.slots, s ∈ S.slots ∧ P s.job := by
    intro s hs
    have hf := List.mem_filter.mp hs
    exact ⟨hf.1, @of_decide_eq_true _ (Classical.propDecidable _) hf.2⟩
  have hproc : ∀ j : J,
      S'.procTime j = @ite ℝ (P j) (Classical.propDecidable _) (p j) 0 := by
    intro j
    by_cases hP : P j
    · rw [@ite_eq_left _ (Classical.propDecidable _) hP]
      suffices heq : S'.procTime j = S.procTime j from heq.trans (hfeas.1 j)
      simp only [PreemptiveScheduling.PreemptiveSchedule.procTime_def, S']
      induction S.slots with
      | nil => simp
      | cons a xs ih =>
        by_cases ha : P a.job
        · have hdec : @decide (P a.job) (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) ha
          simp only [List.filter_cons, hdec, ↓reduceIte, List.map_cons, List.sum_cons]
          linarith
        · have hdec : @decide (P a.job) (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) ha
          have hne : a.job ≠ j := fun heq ↦ ha (heq ▸ hP)
          simp only [List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons, @ite_eq_right _ (Classical.propDecidable _) hne,
            zero_add]
          exact ih
    · rw [@ite_eq_right _ (Classical.propDecidable _) hP]
      rw [PreemptiveScheduling.PreemptiveSchedule.procTime_def]
      refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
      have hne : s.job ≠ j := fun heq ↦ hP (heq ▸ (hmem s hs).2)
      rw [@ite_eq_right _ (Classical.propDecidable _) hne]
  have hfeas' : PreemptiveScheduling.IsPreemptiveFeasible r
      (fun j ↦ @ite ℝ (P j) (Classical.propDecidable _) (p j) 0) S' :=
    ⟨hproc, fun s hs ↦ hfeas.2 s (hmem s hs).1⟩
  have hct : ∀ j, P j → S'.completionTime j = S.completionTime j := by
    intro j hP
    have hpS' : 0 < S'.procTime j := by
      rw [hproc j, @ite_eq_left _ (Classical.propDecidable _) hP]; exact hp j
    have hpS : 0 < S.procTime j := (hfeas.1 j).symm ▸ hp j
    obtain ⟨sl', hsl'_mem, hsl'_job, hsl'_ct, _⟩ := S'.exists_last_slot_of_procTime_pos hpS'
    obtain ⟨sl, hsl_mem, hsl_job, hsl_ct, _⟩ := S.exists_last_slot_of_procTime_pos hpS
    have hle1 : S'.completionTime j ≤ S.completionTime j := by
      rw [hsl'_ct]
      exact S.stop_le_completionTime hpS (hmem sl' hsl'_mem).1 hsl'_job
    have hsl_in_S' : sl ∈ S'.slots := by
      refine List.mem_filter.mpr ⟨hsl_mem, @decide_eq_true _ (Classical.propDecidable _) ?_⟩
      rw [hsl_job]; exact hP
    have hle2 : S.completionTime j ≤ S'.completionTime j := by
      rw [hsl_ct]
      exact S'.stop_le_completionTime hpS' hsl_in_S' hsl_job
    exact le_antisymm hle1 hle2
  exact ⟨hmem, hfeas', hct⟩

/-- **Bounded Optimality Decomposition (`main.tex` lines 125–128)**: if `S₁` is optimal among
schedules for `A` finishing by `tSplit`, `S₂` is optimal among schedules for `Finset.univ \ A`,
and every `j ∉ A` has `tSplit ≤ r j`, then `S₁.slots ++ S₂.slots` is globally optimal among all
feasible schedules completing `A` by `tSplit`. -/
theorem idleGapSplit_optimality_decomposition {J : Type*} [Fintype J] [DecidableEq J]
    {r p : J → ℝ} (hp : ∀ j, 0 < p j) (w : J → ℝ)
    (A : Finset J) (tSplit : ℝ) (hr_notA : ∀ j ∉ A, tSplit ≤ r j)
    {S₁ S₂ : PreemptiveScheduling.PreemptiveSchedule J}
    (hS₁_bound : ∀ s ∈ S₁.slots, s.stop ≤ tSplit)
    (hS₁_feas : PreemptiveScheduling.IsPreemptiveFeasible r
      (fun j ↦ if j ∈ A then p j else 0) S₁)
    (hS₁_opt : ∀ S₁' : PreemptiveScheduling.PreemptiveSchedule J,
      PreemptiveScheduling.IsPreemptiveFeasible r (fun j ↦ if j ∈ A then p j else 0) S₁' →
      (∀ s ∈ S₁'.slots, s.stop ≤ tSplit) →
      (∑ j ∈ A, w j * S₁.completionTime j) ≤ ∑ j ∈ A, w j * S₁'.completionTime j)
    (hS₂_feas : PreemptiveScheduling.IsPreemptiveFeasible r
      (fun j ↦ if j ∉ A then p j else 0) S₂)
    (hS₂_opt : ∀ S₂' : PreemptiveScheduling.PreemptiveSchedule J,
      PreemptiveScheduling.IsPreemptiveFeasible r (fun j ↦ if j ∉ A then p j else 0) S₂' →
      (∑ j ∈ Finset.univ \ A, w j * S₂.completionTime j) ≤
        ∑ j ∈ Finset.univ \ A, w j * S₂'.completionTime j) :
    let S : PreemptiveScheduling.PreemptiveSchedule J :=
      { slots := S₁.slots ++ S₂.slots
        pairwise_disjoint := by
          rw [List.pairwise_append]
          refine ⟨S₁.pairwise_disjoint, S₂.pairwise_disjoint, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
          have hs₂_notA : s₂.job ∉ A := by
            intro hmem
            have h0 : S₂.procTime s₂.job = 0 := by
              have h := hS₂_feas.1 s₂.job
              simp only [hmem, not_true_eq_false, ↓reduceIte] at h
              exact h
            exact procTime_zero_forall_ne S₂ h0 s₂ hs₂ rfl
          exact le_trans (hS₁_bound s₁ hs₁) ((hr_notA s₂.job hs₂_notA).trans (hS₂_feas.2 s₂ hs₂)) }
    PreemptiveScheduling.IsPreemptiveFeasible r p S ∧
      (∑ j : J, w j * S.completionTime j) =
        (∑ j ∈ A, w j * S₁.completionTime j) +
        (∑ j ∈ Finset.univ \ A, w j * S₂.completionTime j) ∧
      ∀ S' : PreemptiveScheduling.PreemptiveSchedule J,
        PreemptiveScheduling.IsPreemptiveFeasible r p S' →
        (∀ s ∈ S'.slots, s.job ∈ A → s.stop ≤ tSplit) →
        (∑ j : J, w j * S.completionTime j) ≤ ∑ j : J, w j * S'.completionTime j := by
  have hS₁_jobs : ∀ s ∈ S₁.slots, s.job ∈ A := by
    intro s hs
    by_contra hnot
    have h0 : S₁.procTime s.job = 0 := by
      have h := hS₁_feas.1 s.job
      simp only [hnot, ↓reduceIte] at h
      exact h
    exact procTime_zero_forall_ne S₁ h0 s hs rfl
  have hS₂_jobs : ∀ s ∈ S₂.slots, s.job ∉ A := by
    intro s hs hmem
    have h0 : S₂.procTime s.job = 0 := by
      have h := hS₂_feas.1 s.job
      simp only [hmem, not_true_eq_false, ↓reduceIte] at h
      exact h
    exact procTime_zero_forall_ne S₂ h0 s hs rfl
  have hS₂_bound : ∀ s ∈ S₂.slots, tSplit ≤ s.start :=
    fun s hs ↦ (hr_notA s.job (hS₂_jobs s hs)).trans (hS₂_feas.2 s hs)
  have hdec := idleGapSplit_decomposition hp w A tSplit hS₁_jobs hS₁_bound hS₁_feas
    hS₂_jobs hS₂_bound hS₂_feas
  refine ⟨hdec.1, hdec.2, fun S' hS'_feas hS'_bound ↦ ?_⟩
  obtain ⟨hmem1, hfeas1, hct1⟩ := filter_slots_feas_and_ct hp hS'_feas (fun j ↦ j ∈ A)
  obtain ⟨_, hfeas2, hct2⟩ := filter_slots_feas_and_ct hp hS'_feas (fun j ↦ j ∉ A)
  have hfeas1' : PreemptiveScheduling.IsPreemptiveFeasible r
      (fun j ↦ if j ∈ A then p j else 0)
      { slots := S'.slots.filter fun s ↦ @decide (s.job ∈ A) (Classical.propDecidable _)
        pairwise_disjoint := S'.pairwise_disjoint.filter _ } := by
    refine ⟨fun j ↦ ?_, hfeas1.2⟩
    have h := hfeas1.1 j
    dsimp only at h
    by_cases hj : j ∈ A
    · simp only [hj, ↓reduceIte]; split_ifs at h; exact h
    · simp only [hj, ↓reduceIte]; split_ifs at h; exact h
  have hfeas2' : PreemptiveScheduling.IsPreemptiveFeasible r
      (fun j ↦ if j ∉ A then p j else 0)
      { slots := S'.slots.filter fun s ↦ @decide (s.job ∉ A) (Classical.propDecidable _)
        pairwise_disjoint := S'.pairwise_disjoint.filter _ } := by
    refine ⟨fun j ↦ ?_, hfeas2.2⟩
    have h := hfeas2.1 j
    dsimp only at h
    by_cases hj : j ∈ A
    · simp only [hj, not_true_eq_false, ↓reduceIte]; split_ifs at h; exact h
    · simp only [hj, not_false_eq_true, ↓reduceIte]; split_ifs at h; exact h
  have hle1 := hS₁_opt _ hfeas1' fun s hs ↦ hS'_bound s (hmem1 s hs).1 (hmem1 s hs).2
  have hle2 := hS₂_opt _ hfeas2'
  have hsplit' : (∑ j : J, w j * S'.completionTime j) =
      (∑ j ∈ A, w j * S'.completionTime j) +
        (∑ j ∈ Finset.univ \ A, w j * S'.completionTime j) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ A), add_comm]
  have heq1 : (∑ j ∈ A, w j *
      ({ slots := S'.slots.filter fun s ↦ @decide (s.job ∈ A) (Classical.propDecidable _)
         pairwise_disjoint := S'.pairwise_disjoint.filter _ } :
          PreemptiveScheduling.PreemptiveSchedule J).completionTime j) =
      ∑ j ∈ A, w j * S'.completionTime j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hct1 j hj]
  have heq2 : (∑ j ∈ Finset.univ \ A, w j *
      ({ slots := S'.slots.filter fun s ↦ @decide (s.job ∉ A) (Classical.propDecidable _)
         pairwise_disjoint := S'.pairwise_disjoint.filter _ } :
          PreemptiveScheduling.PreemptiveSchedule J).completionTime j) =
      ∑ j ∈ Finset.univ \ A, w j * S'.completionTime j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hct2 j (Finset.mem_sdiff.mp hj).2]
  rw [heq1] at hle1
  rw [heq2] at hle2
  rw [hdec.2, hsplit']
  exact add_le_add hle1 hle2

/-! ### Part 2: Hall Interval-Capacity Sufficiency for Horn's EDF -/

private noncomputable def localSlotCount {J : Type*} (u : List (Option J)) (j : J) : ℕ :=
  u.countP (fun x ↦ @decide (x = some j) (Classical.propDecidable _))

private def localEdfSortedJobs {J : Type*} [Fintype J] [LinearOrder J] (D : J → ℕ) : List J :=
  ((Finset.univ.image fun j : J ↦ toLex (D j, j)).sort (· ≤ ·)).map fun p ↦ (ofLex p).2

private noncomputable def localOnlineEdfStep {J : Type*} (r p D : J → ℕ) (L : List J)
    (acc : List (Option J)) (t : ℕ) : Option J :=
  L.find? fun j ↦ @decide (r j ≤ t ∧ t < D j ∧ localSlotCount acc j < p j)
    (Classical.propDecidable _)

private noncomputable def localOnlineEdfAux {J : Type*} (r p D : J → ℕ) (L : List J) :
    ℕ → List (Option J)
  | 0 => []
  | n + 1 =>
    let acc := localOnlineEdfAux r p D L n
    acc ++ [localOnlineEdfStep r p D L acc n]

private noncomputable def localHornEdfSchedule {J : Type*} [Fintype J] [LinearOrder J]
    (r p D : J → ℕ) (H : ℕ) : List (Option J) :=
  localOnlineEdfAux r p D (localEdfSortedJobs D) H

private lemma localOnlineEdfAux_length {J : Type*} (r p D : J → ℕ) (L : List J) (n : ℕ) :
    (localOnlineEdfAux r p D L n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [localOnlineEdfAux, ih]

private lemma localOnlineEdfAux_take {J : Type*} (r p D : J → ℕ) (L : List J) {k n : ℕ}
    (hkn : k ≤ n) :
    (localOnlineEdfAux r p D L n).take k = localOnlineEdfAux r p D L k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkn
    rfl
  | succ n ih =>
    rcases Nat.of_le_succ hkn with hkn' | rfl
    · simp only [localOnlineEdfAux]
      rw [List.take_append_of_le_length (by rw [localOnlineEdfAux_length]; exact hkn'), ih hkn']
    · exact List.take_of_length_le (by rw [localOnlineEdfAux_length])

private lemma localOnlineEdfAux_getElem {J : Type*} (r p D : J → ℕ) (L : List J) {t n : ℕ}
    (ht : t < n) :
    (localOnlineEdfAux r p D L n)[t]'(by rw [localOnlineEdfAux_length]; exact ht) =
      localOnlineEdfStep r p D L (localOnlineEdfAux r p D L t) t := by
  have htake := localOnlineEdfAux_take r p D L (Nat.succ_le_of_lt ht)
  have hget : (localOnlineEdfAux r p D L n)[t]'(by rw [localOnlineEdfAux_length]; exact ht) =
      (localOnlineEdfAux r p D L (t + 1))[t]'(by
        rw [localOnlineEdfAux_length]; exact Nat.lt_succ_self t) := by
    simp only [← htake, List.getElem_take]
  rw [hget]
  simp only [localOnlineEdfAux]
  rw [List.getElem_append_right (by rw [localOnlineEdfAux_length])]
  simp [localOnlineEdfAux_length]

private lemma localEdfSortedJobs_pairwise {J : Type*} [Fintype J] [LinearOrder J] (D : J → ℕ) :
    (localEdfSortedJobs D).Pairwise
      (fun a b ↦ D a < D b ∨ (D a = D b ∧ a < b)) := by
  let s := (Finset.univ.image fun j : J ↦ toLex (D j, j)).sort (· ≤ ·)
  have hle : s.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : s.Nodup := Finset.sort_nodup _ _
  rw [localEdfSortedJobs, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map]
  have hs_le : s[i] ≤ s[j] := (List.pairwise_iff_getElem.mp hle) i j hi hj hij
  have hs_ne : s[i] ≠ s[j] := fun h ↦ hij.ne ((hnd.getElem_inj_iff).mp h)
  have hs_lt : s[i] < s[j] := lt_of_le_of_ne hs_le hs_ne
  have hmem_i : s[i] ∈ Finset.univ.image fun k : J ↦ toLex (D k, k) :=
    (Finset.mem_sort _).mp (List.getElem_mem hi)
  have hmem_j : s[j] ∈ Finset.univ.image fun k : J ↦ toLex (D k, k) :=
    (Finset.mem_sort _).mp (List.getElem_mem hj)
  rcases Finset.mem_image.mp hmem_i with ⟨a, _, ha⟩
  rcases Finset.mem_image.mp hmem_j with ⟨b, _, hb⟩
  rw [← ha, ← hb] at hs_lt ⊢
  exact Prod.Lex.lt_iff.mp hs_lt

private lemma mem_localEdfSortedJobs {J : Type*} [Fintype J] [LinearOrder J] (D : J → ℕ)
    (j : J) : j ∈ localEdfSortedJobs D := by
  unfold localEdfSortedJobs
  rw [List.mem_map]
  refine ⟨toLex (D j, j), ?_, rfl⟩
  rw [Finset.mem_sort]
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

private lemma localHornEdfSchedule_slot_props {J : Type*} [Fintype J] [LinearOrder J]
    (r p D : J → ℕ) (H : ℕ) {t : ℕ} (ht : t < (localHornEdfSchedule r p D H).length) {j : J}
    (hj : (localHornEdfSchedule r p D H)[t] = some j) :
    r j ≤ t ∧ t < D j ∧ localSlotCount ((localHornEdfSchedule r p D H).take t) j < p j := by
  have htH : t < H := by rw [localHornEdfSchedule, localOnlineEdfAux_length] at ht; exact ht
  have hj' : (localOnlineEdfAux r p D (localEdfSortedJobs D) H)[t]'(by
      rw [localOnlineEdfAux_length]; exact htH) = some j := hj
  rw [localOnlineEdfAux_getElem r p D (localEdfSortedJobs D) htH] at hj'
  dsimp only [localOnlineEdfStep] at hj'
  have hprop := @of_decide_eq_true _ (Classical.propDecidable _)
    (List.find?_eq_some_iff_append.mp hj').1
  change r j ≤ t ∧ t < D j ∧
    localSlotCount ((localOnlineEdfAux r p D (localEdfSortedJobs D) H).take t) j < p j
  rw [localOnlineEdfAux_take r p D (localEdfSortedJobs D) htH.le]
  exact hprop

private lemma localHornEdfSchedule_min_deadline {J : Type*} [Fintype J] [LinearOrder J]
    {r p D : J → ℕ} {H t : ℕ} (ht : t < H) {j k : J}
    (hj : (localHornEdfSchedule r p D H)[t]'(by
      rw [localHornEdfSchedule, localOnlineEdfAux_length]; exact ht) = some j)
    (hk_elig : r k ≤ t ∧ t < D k ∧
      localSlotCount ((localHornEdfSchedule r p D H).take t) k < p k) :
    D j ≤ D k := by
  have hj' : (localOnlineEdfAux r p D (localEdfSortedJobs D) H)[t]'(by
      rw [localOnlineEdfAux_length]; exact ht) = some j := hj
  rw [localOnlineEdfAux_getElem r p D (localEdfSortedJobs D) ht] at hj'
  have hk_elig' : r k ≤ t ∧ t < D k ∧
      localSlotCount ((localOnlineEdfAux r p D (localEdfSortedJobs D) H).take t) k < p k := hk_elig
  rw [localOnlineEdfAux_take r p D (localEdfSortedJobs D) ht.le] at hk_elig'
  dsimp only [localOnlineEdfStep] at hj'
  rcases List.find?_eq_some_iff_append.mp hj' with ⟨_, l₁, l₂, hsplit, hbefore⟩
  have hpw := localEdfSortedJobs_pairwise D
  rw [hsplit] at hpw
  by_cases hkj : k = j
  · subst hkj; exact le_rfl
  · have hkmem : k ∈ l₁ ++ j :: l₂ := hsplit ▸ mem_localEdfSortedJobs D k
    simp only [List.mem_append, List.mem_cons, hkj, false_or] at hkmem
    rcases hkmem with hkl₁ | hkl₂
    · exfalso
      have hfalse := hbefore k hkl₁
      simp [hk_elig'] at hfalse
    · have hjk := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 k hkl₂
      rcases hjk with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le

private lemma localOnlineEdfAux_slotCount_le {J : Type*} (r p D : J → ℕ)
    (L : List J) (n : ℕ) (j : J) :
    localSlotCount (localOnlineEdfAux r p D L n) j ≤ p j := by
  induction n with
  | zero => simp [localOnlineEdfAux, localSlotCount]
  | succ n ih =>
    simp only [localOnlineEdfAux, localSlotCount,
      List.countP_append, List.countP_cons, List.countP_nil, zero_add]
    by_cases hstep :
        localOnlineEdfStep r p D L (localOnlineEdfAux r p D L n) n = some j
    · have hprop := hstep
      dsimp only [localOnlineEdfStep] at hprop
      have hlt : localSlotCount (localOnlineEdfAux r p D L n) j < p j :=
        (@of_decide_eq_true _ (Classical.propDecidable _)
          (List.find?_eq_some_iff_append.mp hprop).1).2.2
      rw [@decide_eq_true _ (Classical.propDecidable _) hstep]
      exact hlt
    · rw [@decide_eq_false _ (Classical.propDecidable _) hstep]
      exact ih

/-- **Hall Interval-Capacity Sufficiency for Horn's EDF (`main.tex` Section 2/4.3)**: if all
deadlines satisfy `D j ≤ H` and every interval `[a, b)` (`a ≤ b ≤ H`) has at least enough capacity
to accommodate all jobs whose windows `[r j, D j)` lie inside `[a, b)`, then online EDF with no
blocked slots completes every job (`hornEdfSucceeds r p D ∅ H`). -/
theorem hornEdfSucceeds_of_interval_capacity {J : Type*} [Fintype J] [LinearOrder J]
    (r p D : J → ℕ) (H : ℕ) (hH : ∀ j : J, D j ≤ H)
    (hcap : ∀ a b : ℕ, a ≤ b → b ≤ H →
      (∑ j ∈ Finset.univ.filter (fun j : J ↦ a ≤ r j ∧ D j ≤ b), p j) ≤ b - a) :
    PreemptiveScheduling.hornEdfSucceeds r p D ∅ H := by
  classical
  let u := localHornEdfSchedule r p D H
  have hu_len : u.length = H := localOnlineEdfAux_length r p D (localEdfSortedJobs D) H
  have hu_le : ∀ j : J, localSlotCount u j ≤ p j :=
    fun j ↦ localOnlineEdfAux_slotCount_le r p D (localEdfSortedJobs D) H j
  have hu_cnt : ∀ j : J, localSlotCount u j = p j := by
    by_contra hfail
    push Not at hfail
    obtain ⟨j₀, hj₀_ne⟩ := hfail
    have hj₀_lt : localSlotCount u j₀ < p j₀ := Nat.lt_of_le_of_ne (hu_le j₀) hj₀_ne
    let b := D j₀
    have hbH : b ≤ H := hH j₀
    have hrj₀_lt_b : r j₀ < b := by
      by_contra hge
      rw [not_lt] at hge
      have hmem : j₀ ∈ Finset.univ.filter fun j : J ↦ b ≤ r j ∧ D j ≤ b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hge, le_rfl⟩
      have hsum := hcap b b le_rfl hbH
      have hle_sum : p j₀ ≤ ∑ j ∈ Finset.univ.filter (fun j : J ↦ b ≤ r j ∧ D j ≤ b), p j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    have hslot_none_ne : ∀ (t : ℕ) (ht : t < H),
        r j₀ ≤ t → t < b → u[t]'(by rw [hu_len]; exact ht) ≠ none := by
      intro t ht hrt htb hnone
      have hget : (localOnlineEdfAux r p D (localEdfSortedJobs D) H)[t]'(by
          rw [localOnlineEdfAux_length]; exact ht) = none := hnone
      rw [localOnlineEdfAux_getElem r p D (localEdfSortedJobs D) ht] at hget
      dsimp only [localOnlineEdfStep] at hget
      rw [List.find?_eq_none] at hget
      have hfalse := hget j₀ (mem_localEdfSortedJobs D j₀)
      have hcnt_t : localSlotCount (localOnlineEdfAux r p D (localEdfSortedJobs D) t) j₀ <
          p j₀ := by
        have hsub : localSlotCount (u.take t) j₀ ≤ localSlotCount u j₀ :=
          (List.take_sublist t u).countP_le
        rw [← localOnlineEdfAux_take r p D (localEdfSortedJobs D) ht.le]
        exact lt_of_le_of_lt hsub hj₀_lt
      have htb' : t < D j₀ := htb
      simp [hrt, htb', hcnt_t] at hfalse
    have hslot_deadline_le : ∀ (t : ℕ) (ht : t < H) (k : J),
        r j₀ ≤ t → t < b → u[t]'(by rw [hu_len]; exact ht) = some k → D k ≤ b := by
      intro t ht k hrt htb huk
      have hcnt_t : localSlotCount (u.take t) j₀ < p j₀ :=
        lt_of_le_of_lt (List.take_sublist t u).countP_le hj₀_lt
      exact localHornEdfSchedule_min_deadline ht huk ⟨hrt, htb, hcnt_t⟩
    let badSlots : Finset ℕ := (Finset.range b).filter fun t ↦
      if ht : t < H then
        match u[t]'(by rw [hu_len]; exact ht) with
        | none => True
        | some k => b < D k
      else False
    have hbad_lt_r : ∀ t ∈ badSlots, t < r j₀ := by
      intro t ht_bad
      rw [Finset.mem_filter, Finset.mem_range] at ht_bad
      have ht_lt_b : t < b := ht_bad.1
      have ht_lt_H : t < H := lt_of_lt_of_le ht_lt_b hbH
      have hcond := ht_bad.2
      rw [dite_eq_left ht_lt_H] at hcond
      by_contra hle
      rw [not_lt] at hle
      cases hu_t : u[t]'(by rw [hu_len]; exact ht_lt_H) with
      | none => exact absurd hu_t (hslot_none_ne t ht_lt_H hle ht_lt_b)
      | some k =>
        rw [hu_t] at hcond
        dsimp only at hcond
        have hDk := hslot_deadline_le t ht_lt_H k hle ht_lt_b hu_t
        omega
    let a : ℕ := if h : badSlots.Nonempty then badSlots.max' h + 1 else 0
    have ha_le_r : a ≤ r j₀ := by
      dsimp only [a]
      split_ifs with hne
      · exact hbad_lt_r (badSlots.max' hne) (badSlots.max'_mem hne)
      · exact Nat.zero_le _
    have hab : a ≤ b := le_trans ha_le_r hrj₀_lt_b.le
    have hslot_good : ∀ t ∈ Finset.Ico a b,
        ∃ (ht : t < H) (k : J), u[t]'(by rw [hu_len]; exact ht) = some k ∧ a ≤ r k ∧ D k ≤ b := by
      intro t ht_ico
      rw [Finset.mem_Ico] at ht_ico
      have ht_lt_b : t < b := ht_ico.2
      have ht_lt_H : t < H := lt_of_lt_of_le ht_lt_b hbH
      have hnot_bad : t ∉ badSlots := by
        intro hmem
        dsimp only [a] at ht_ico
        have hne : badSlots.Nonempty := ⟨t, hmem⟩
        rw [dite_eq_left hne] at ht_ico
        have hle := Finset.le_max' badSlots t hmem
        omega
      have hnot_cond : ¬ (match u[t]'(by rw [hu_len]; exact ht_lt_H) with
          | none => True | some k => b < D k) := by
        intro hcond
        apply hnot_bad
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨ht_lt_b, by rw [dite_eq_left ht_lt_H]; exact hcond⟩
      cases hu_t : u[t]'(by rw [hu_len]; exact ht_lt_H) with
      | none =>
        rw [hu_t] at hnot_cond
        exact absurd trivial hnot_cond
      | some k =>
        rw [hu_t] at hnot_cond
        dsimp only at hnot_cond
        have hDk : D k ≤ b := not_lt.mp hnot_cond
        have hrk : a ≤ r k := by
          by_contra hlt_a
          rw [not_le] at hlt_a
          have hne : badSlots.Nonempty := by
            dsimp only [a] at hlt_a
            split_ifs at hlt_a with h
            · exact h
            · omega
          have hlt_max : r k ≤ badSlots.max' hne := by
            dsimp only [a] at hlt_a
            rw [dite_eq_left hne] at hlt_a
            omega
          let t_bad := badSlots.max' hne
          have ht_bad_mem : t_bad ∈ badSlots := badSlots.max'_mem hne
          have ht_bad_lt_b : t_bad < b :=
            Finset.mem_range.mp (Finset.mem_filter.mp ht_bad_mem).1
          have ht_bad_lt_H : t_bad < H := lt_of_lt_of_le ht_bad_lt_b hbH
          have ht_bad_cond := (Finset.mem_filter.mp ht_bad_mem).2
          rw [dite_eq_left ht_bad_lt_H] at ht_bad_cond
          have hk_win :=
            localHornEdfSchedule_slot_props r p D H (by rw [hu_len]; exact ht_lt_H) hu_t
          have ht_bad_lt_t : t_bad < t := by
            dsimp only [a] at ht_ico
            rw [dite_eq_left hne] at ht_ico
            exact ht_ico.1
          have hcnt_bad : localSlotCount (u.take t_bad) k < p k := by
            have hsub : (u.take t_bad).Sublist (u.take t) := by
              have heq : u.take t_bad = (u.take t).take t_bad := by
                rw [List.take_take, Nat.min_eq_left ht_bad_lt_t.le]
              rw [heq]
              exact List.take_sublist _ _
            exact lt_of_le_of_lt hsub.countP_le hk_win.2.2
          have ht_bad_lt_Dk : t_bad < D k := lt_trans ht_bad_lt_t hk_win.2.1
          cases hu_bad : u[t_bad]'(by rw [hu_len]; exact ht_bad_lt_H) with
          | none =>
            have hget : (localOnlineEdfAux r p D (localEdfSortedJobs D) H)[t_bad]'(by
                rw [localOnlineEdfAux_length]; exact ht_bad_lt_H) = none := hu_bad
            rw [localOnlineEdfAux_getElem r p D (localEdfSortedJobs D) ht_bad_lt_H] at hget
            dsimp only [localOnlineEdfStep] at hget
            rw [List.find?_eq_none] at hget
            have hfalse := hget k (mem_localEdfSortedJobs D k)
            have hcnt_bad' : localSlotCount
                (localOnlineEdfAux r p D (localEdfSortedJobs D) t_bad) k < p k := by
              rwa [← localOnlineEdfAux_take r p D (localEdfSortedJobs D) ht_bad_lt_H.le]
            have hle_tb : r k ≤ t_bad := hlt_max
            simp [hle_tb, ht_bad_lt_Dk, hcnt_bad'] at hfalse
          | some k_bad =>
            rw [hu_bad] at ht_bad_cond
            dsimp only at ht_bad_cond
            have hD_le := localHornEdfSchedule_min_deadline ht_bad_lt_H hu_bad
              ⟨hlt_max, ht_bad_lt_Dk, hcnt_bad⟩
            omega
        exact ⟨ht_lt_H, k, hu_t, hrk, hDk⟩
    let S_ab := Finset.univ.filter fun j : J ↦ a ≤ r j ∧ D j ≤ b
    let occ : J → Finset ℕ := fun k ↦
      (Finset.Ico a b).filter fun t ↦ ∃ ht : t < H, u[t]'(by rw [hu_len]; exact ht) = some k
    have hico_eq : Finset.Ico a b = S_ab.biUnion occ := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, occ, S_ab]
      refine ⟨fun ht ↦ ?_, ?_⟩
      · obtain ⟨ht_H, k, huk, hrk, hDk⟩ := hslot_good t ht
        exact ⟨k, ⟨hrk, hDk⟩, ht, ht_H, huk⟩
      · rintro ⟨k, _, ht, _⟩
        exact ht
    have hcard_ico : (Finset.Ico a b).card = ∑ k ∈ S_ab, (occ k).card := by
      rw [hico_eq, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun t h1 h2 ↦ by
        simp only [Finset.mem_filter, occ] at h1 h2
        rcases h1.2 with ⟨ht1, hu1⟩
        rcases h2.2 with ⟨ht2, hu2⟩
        exact hne (Option.some.inj (hu1.symm.trans hu2))
    have hocc_le_cnt : ∀ k : J, (occ k).card ≤ localSlotCount u k := by
      intro k
      have hcard_u : localSlotCount u k =
          (Finset.univ.filter fun t : Fin u.length ↦ u[t.val] = some k).card := by
        have h1 := card_filter_fin_eq_countP u rfl
          (fun x ↦ @decide (x = some k) (Classical.propDecidable _))
        simp only [decide_eq_true_eq] at h1
        exact h1.symm
      have hsub : occ k ⊆ (Finset.univ.filter fun t : Fin u.length ↦ u[t.val] = some k).image
          Fin.val := by
        intro t ht
        simp only [occ, Finset.mem_filter] at ht
        rcases ht.2 with ⟨htH, huk⟩
        refine Finset.mem_image.mpr ⟨⟨t, by rw [hu_len]; exact htH⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact huk
      rw [hcard_u, ← Finset.card_image_of_injective _ Fin.val_injective]
      exact Finset.card_le_card hsub
    have hj₀_mem : j₀ ∈ S_ab :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ha_le_r, le_rfl⟩
    have hstrict : ∑ k ∈ S_ab, (occ k).card < ∑ k ∈ S_ab, p k := by
      refine Finset.sum_lt_sum (fun k _ ↦ (hocc_le_cnt k).trans (hu_le k)) ?_
      exact ⟨j₀, hj₀_mem, (hocc_le_cnt j₀).trans_lt hj₀_lt⟩
    have hcap_ab := hcap a b hab hbH
    change (∑ k ∈ S_ab, p k) ≤ b - a at hcap_ab
    rw [Nat.card_Ico] at hcard_ico
    omega
  have hu_feas : PreemptiveScheduling.IsDeadlineFeasibleAvoiding r p D ∅ u := by
    rw [PreemptiveScheduling.isDeadlineFeasibleAvoiding_iff]
    refine ⟨fun _ _ hmem ↦ absurd hmem (Finset.notMem_empty _), hu_cnt, fun t ht j hj ↦ ?_⟩
    have hp_t := localHornEdfSchedule_slot_props r p D H ht hj
    exact ⟨hp_t.1, hp_t.2.1⟩
  exact (PreemptiveScheduling.horn_edf_iff r p D ∅ H hH).mp ⟨u, hu_feas⟩

/-! ### Part 3: Bounded Schedule Compression and Two-Way Optimality Equivalence -/

private lemma unitSlot_interval_sum_le {J : Type*} {r p D : J → ℕ} {B : Finset ℕ}
    {u : List (Option J)} (hfeas : PreemptiveScheduling.IsDeadlineFeasibleAvoiding r p D B u)
    (a b : ℕ) (A : Finset J) (hA : ∀ j ∈ A, a ≤ r j ∧ D j ≤ b) :
    (∑ j ∈ A, p j) ≤ b - a := by
  classical
  let occ : J → Finset ℕ := fun j ↦
    (Finset.Ico a b).filter fun t ↦ ∃ ht : t < u.length, u[t] = some j
  have hsub_ico : A.biUnion occ ⊆ Finset.Ico a b := fun t ht ↦ by
    rcases Finset.mem_biUnion.mp ht with ⟨j, _, htj⟩
    exact (Finset.mem_filter.mp htj).1
  have hdisj : (A : Set J).PairwiseDisjoint occ := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      simp only [occ, Finset.mem_filter] at h1 h2
      rcases h1.2 with ⟨_, h1'⟩
      rcases h2.2 with ⟨_, h2'⟩
      exact hne (Option.some.inj (h1'.symm.trans h2'))
  have hcard_j : ∀ j ∈ A, (occ j).card = p j := by
    intro j hjA
    have hp_cnt : p j = (Finset.univ.filter fun t : Fin u.length ↦ u[t.val] = some j).card := by
      have h1 := card_filter_fin_eq_countP u rfl
        (fun x ↦ @decide (x = some j) (Classical.propDecidable _))
      simp only [decide_eq_true_eq] at h1
      exact (hfeas.2.1 j).symm.trans h1.symm
    rw [hp_cnt]
    have himg : occ j =
        (Finset.univ.filter fun t : Fin u.length ↦ u[t.val] = some j).image Fin.val := by
      ext t
      simp only [occ, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ht, hut⟩
        exact ⟨⟨t, ht⟩, hut, rfl⟩
      · rintro ⟨t', ht', rfl⟩
        have hwin := hfeas.2.2 t'.val t'.isLt j ht'
        have ha_r := (hA j hjA).1
        have hD_b := (hA j hjA).2
        exact ⟨Finset.mem_Ico.mpr ⟨le_trans ha_r hwin.1, lt_of_lt_of_le hwin.2 hD_b⟩, t'.isLt, ht'⟩
    rw [himg, Finset.card_image_of_injective _ Fin.val_injective]
  calc
    (∑ j ∈ A, p j) = ∑ j ∈ A, (occ j).card := Finset.sum_congr rfl fun j hj ↦ (hcard_j j hj).symm
    _ = (A.biUnion occ).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.Ico a b).card := Finset.card_le_card hsub_ico
    _ = b - a := Nat.card_Ico a b

private def restrictSlots {J : Type*} [DecidableEq J] (A : Finset J) :
    List (PreemptiveScheduling.PreemptiveSlot J) →
      List (PreemptiveScheduling.PreemptiveSlot {j : J // j ∈ A})
  | [] => []
  | s :: xs =>
    if h : s.job ∈ A then
      ⟨s.start, s.stop, ⟨s.job, h⟩, s.lt⟩ :: restrictSlots A xs
    else
      restrictSlots A xs

private lemma restrictSlots_mem {J : Type*} [DecidableEq J] {A : Finset J}
    {L : List (PreemptiveScheduling.PreemptiveSlot J)}
    {s' : PreemptiveScheduling.PreemptiveSlot {j : J // j ∈ A}}
    (hs' : s' ∈ restrictSlots A L) :
    ∃ s ∈ L, s'.start = s.start ∧ s'.stop = s.stop ∧ s'.job.1 = s.job := by
  induction L with
  | nil => simp [restrictSlots] at hs'
  | cons a xs ih =>
    dsimp only [restrictSlots] at hs'
    split_ifs at hs' with h
    · rcases List.mem_cons.mp hs' with rfl | hmem
      · exact ⟨a, List.mem_cons_self, rfl, rfl, rfl⟩
      · rcases ih hmem with ⟨s, hs, h1, h2, h3⟩
        exact ⟨s, List.mem_cons_of_mem a hs, h1, h2, h3⟩
    · rcases ih hs' with ⟨s, hs, h1, h2, h3⟩
      exact ⟨s, List.mem_cons_of_mem a hs, h1, h2, h3⟩

private lemma mem_restrictSlots_of_mem {J : Type*} [DecidableEq J] {A : Finset J}
    {L : List (PreemptiveScheduling.PreemptiveSlot J)}
    {s : PreemptiveScheduling.PreemptiveSlot J} (hs : s ∈ L) (h : s.job ∈ A) :
    (⟨s.start, s.stop, ⟨s.job, h⟩, s.lt⟩ :
      PreemptiveScheduling.PreemptiveSlot {j : J // j ∈ A}) ∈ restrictSlots A L := by
  induction L with
  | nil => simp at hs
  | cons a xs ih =>
    dsimp only [restrictSlots]
    rcases List.mem_cons.mp hs with rfl | hmem
    · rw [dite_eq_left h]; exact List.mem_cons_self
    · split_ifs with ha
      · exact List.mem_cons_of_mem _ (ih hmem)
      · exact ih hmem

private lemma restrictSlots_pairwise {J : Type*} [DecidableEq J] (A : Finset J)
    {L : List (PreemptiveScheduling.PreemptiveSlot J)}
    (hpw : L.Pairwise fun a b ↦ a.stop ≤ b.start) :
    (restrictSlots A L).Pairwise fun a b ↦ a.stop ≤ b.start := by
  induction L with
  | nil => simp [restrictSlots]
  | cons a xs ih =>
    rw [List.pairwise_cons] at hpw
    dsimp only [restrictSlots]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun s' hs' ↦ ?_, ih hpw.2⟩
      obtain ⟨s, hs, h1, _, _⟩ := restrictSlots_mem hs'
      exact h1.symm ▸ hpw.1 s hs
    · exact ih hpw.2

private lemma restrictSlots_procTime {J : Type*} [DecidableEq J] {A : Finset J}
    (L : List (PreemptiveScheduling.PreemptiveSlot J))
    (hL : ∀ s ∈ L, s.job ∈ A) (j : {j : J // j ∈ A}) :
    ((restrictSlots A L).map fun u ↦
        @ite ℝ (u.job = j) (Classical.propDecidable _) u.duration 0).sum =
      (L.map fun u ↦
        @ite ℝ (u.job = j.1) (Classical.propDecidable _) u.duration 0).sum := by
  induction L with
  | nil => simp [restrictSlots]
  | cons a xs ih =>
    have ha : a.job ∈ A := hL a List.mem_cons_self
    have hxs : ∀ s ∈ xs, s.job ∈ A := fun s hs ↦ hL s (List.mem_cons_of_mem a hs)
    dsimp only [restrictSlots]
    rw [dite_eq_left ha, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih hxs]
    have heq : ((⟨a.job, ha⟩ : {j : J // j ∈ A}) = j) ↔ (a.job = j.1) := by
      constructor
      · intro h; exact congrArg Subtype.val h
      · intro h; exact Subtype.ext h
    by_cases hj : a.job = j.1
    · have hj' : (⟨a.job, ha⟩ : {j : J // j ∈ A}) = j := heq.mpr hj
      rw [@ite_eq_left _ (Classical.propDecidable _) hj',
        @ite_eq_left _ (Classical.propDecidable _) hj]
      rfl
    · have hj' : (⟨a.job, ha⟩ : {j : J // j ∈ A}) ≠ j := fun h ↦ hj (heq.mp h)
      rw [@ite_eq_right _ (Classical.propDecidable _) hj',
        @ite_eq_right _ (Classical.propDecidable _) hj]

private lemma restrictSchedule_of_feasible {J : Type*} [DecidableEq J]
    {r p : J → ℕ} (hp : ∀ j, 0 < p j) (A : Finset J)
    {T : PreemptiveScheduling.PreemptiveSchedule J}
    (hT : PreemptiveScheduling.IsPreemptiveFeasible
      (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∈ A then (p j : ℝ) else 0) T) :
    ∃ T_sub : PreemptiveScheduling.PreemptiveSchedule {j : J // j ∈ A},
      PreemptiveScheduling.IsPreemptiveFeasible
        (fun j ↦ (r j.1 : ℝ)) (fun j ↦ (p j.1 : ℝ)) T_sub ∧
      (∀ s' ∈ T_sub.slots, ∃ s ∈ T.slots, s'.start = s.start ∧ s'.stop = s.stop) ∧
      ∀ j : {j : J // j ∈ A}, T_sub.completionTime j = T.completionTime j.1 := by
  have hT_jobs : ∀ s ∈ T.slots, s.job ∈ A := by
    intro s hs
    by_contra hnot
    have h0 : T.procTime s.job = 0 := by
      have h := hT.1 s.job
      simp only [hnot, ↓reduceIte] at h
      exact h
    exact procTime_zero_forall_ne T h0 s hs rfl
  let T_sub : PreemptiveScheduling.PreemptiveSchedule {j : J // j ∈ A} :=
    { slots := restrictSlots A T.slots
      pairwise_disjoint := restrictSlots_pairwise A T.pairwise_disjoint }
  have hproc : ∀ j : {j : J // j ∈ A}, T_sub.procTime j = (p j.1 : ℝ) := by
    intro j
    rw [PreemptiveScheduling.PreemptiveSchedule.procTime_def]
    dsimp only [T_sub]
    rw [restrictSlots_procTime T.slots hT_jobs j]
    have h := hT.1 j.1
    simp only [j.2, ↓reduceIte] at h
    exact h
  have hfeas_sub : PreemptiveScheduling.IsPreemptiveFeasible
      (fun j ↦ (r j.1 : ℝ)) (fun j ↦ (p j.1 : ℝ)) T_sub := by
    refine ⟨hproc, fun s' hs' ↦ ?_⟩
    obtain ⟨s, hs, h1, _, h3⟩ := restrictSlots_mem hs'
    dsimp only
    rw [h1, h3]
    exact hT.2 s hs
  have hct_sub : ∀ j : {j : J // j ∈ A}, T_sub.completionTime j = T.completionTime j.1 := by
    intro j
    have hp1 : 0 < T_sub.procTime j := by rw [hproc j]; exact Nat.cast_pos.mpr (hp j.1)
    have hp2 : 0 < T.procTime j.1 := by
      have h := hT.1 j.1
      simp only [j.2, ↓reduceIte] at h
      rw [h]
      exact Nat.cast_pos.mpr (hp j.1)
    obtain ⟨sl', hsl'_mem, hsl'_job, hsl'_ct, _⟩ := T_sub.exists_last_slot_of_procTime_pos hp1
    obtain ⟨sl, hsl_mem, hsl_job, hsl_ct, _⟩ := T.exists_last_slot_of_procTime_pos hp2
    have hle1 : T_sub.completionTime j ≤ T.completionTime j.1 := by
      obtain ⟨s, hs, _, hstop, hsjob⟩ := restrictSlots_mem hsl'_mem
      rw [hsl'_ct, hstop]
      exact T.stop_le_completionTime hp2 hs (hsjob.symm.trans (congrArg Subtype.val hsl'_job))
    have hle2 : T.completionTime j.1 ≤ T_sub.completionTime j := by
      have hslA : sl.job ∈ A := hsl_job.symm ▸ j.2
      let sl' : PreemptiveScheduling.PreemptiveSlot {j : J // j ∈ A} :=
        ⟨sl.start, sl.stop, ⟨sl.job, hslA⟩, sl.lt⟩
      have hsl'_in : sl' ∈ T_sub.slots := mem_restrictSlots_of_mem hsl_mem hslA
      have hsl'_j : sl'.job = j := Subtype.ext hsl_job
      rw [hsl_ct]
      exact T_sub.stop_le_completionTime hp1 hsl'_in hsl'_j
    exact le_antisymm hle1 hle2
  exact ⟨T_sub, hfeas_sub, fun s' hs' ↦ by
    obtain ⟨s, hs, h1, h2, _⟩ := restrictSlots_mem hs'
    exact ⟨s, hs, h1, h2⟩, hct_sub⟩

/-- **Bounded Schedule Compression (`main.tex` Section 2 Remark)**: if subset `A` admits a
feasible schedule `S₀` completing entirely within `[0, tBound]`, then any feasible schedule `S`
for `A` can be transformed via Horn's EDF into a feasible schedule `S'` for `A` whose slots all
lie inside `[0, tBound]` and satisfy `S'.completionTime j ≤ S.completionTime j` for all `j ∈ A`. -/
theorem exists_bounded_le_of_feasible_nat {J : Type*} [DecidableEq J] {r p : J → ℕ}
    (hp : ∀ j, 0 < p j) (A : Finset J) (tBound : ℕ)
    {S₀ : PreemptiveScheduling.PreemptiveSchedule J}
    (hS₀_bound : ∀ s ∈ S₀.slots, s.stop ≤ (tBound : ℝ))
    (hS₀_feas : PreemptiveScheduling.IsPreemptiveFeasible
      (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∈ A then (p j : ℝ) else 0) S₀)
    {S : PreemptiveScheduling.PreemptiveSchedule J}
    (hS_feas : PreemptiveScheduling.IsPreemptiveFeasible
      (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∈ A then (p j : ℝ) else 0) S) :
    ∃ S' : PreemptiveScheduling.PreemptiveSchedule J,
      (∀ s ∈ S'.slots, s.job ∈ A ∧ s.stop ≤ (tBound : ℝ)) ∧
      PreemptiveScheduling.IsPreemptiveFeasible
        (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∈ A then (p j : ℝ) else 0) S' ∧
      ∀ j ∈ A, S'.completionTime j ≤ S.completionTime j := by
  classical
  let JA := {j : J // j ∈ A}
  let _ : Fintype JA := inferInstance
  let e : JA ≃ Fin (Fintype.card JA) := Fintype.equivFin JA
  let _ : LinearOrder JA := LinearOrder.lift' e e.injective
  let rA : JA → ℕ := fun j ↦ r j.1
  let pA : JA → ℕ := fun j ↦ p j.1
  obtain ⟨S₀_sub, hS₀_sub_feas, hS₀_sub_slots, _⟩ := restrictSchedule_of_feasible hp A hS₀_feas
  obtain ⟨S_sub, hS_sub_feas, _, hS_sub_ct⟩ := restrictSchedule_of_feasible hp A hS_feas
  have hS₀_sub_bound : ∀ s ∈ S₀_sub.slots, s.stop ≤ (tBound : ℝ) := by
    intro s' hs'
    obtain ⟨s, hs, _, hstop⟩ := hS₀_sub_slots s' hs'
    exact hstop.symm ▸ hS₀_bound s hs
  obtain ⟨u₀, hu₀_feas, _, _, hu₀_le⟩ :=
    PreemptiveScheduling.exists_unitList_no_areIntersecting_le S₀_sub hS₀_sub_feas
  obtain ⟨u, hu_feas, _, _, hu_le⟩ :=
    PreemptiveScheduling.exists_unitList_no_areIntersecting_le S_sub hS_sub_feas
  have hu₀_ct_le : ∀ j : JA, PreemptiveScheduling.unitCompletionSlot u₀ j ≤ tBound := by
    intro j
    have hp_pos : 0 < S₀_sub.procTime j := (hS₀_sub_feas.1 j).symm ▸ Nat.cast_pos.mpr (hp j.1)
    obtain ⟨sl, hsl, _, hct, _⟩ := S₀_sub.exists_last_slot_of_procTime_pos hp_pos
    have h1 : (PreemptiveScheduling.unitCompletionSlot u₀ j : ℝ) ≤ (tBound : ℝ) :=
      (hu₀_le j).trans (hct ▸ hS₀_sub_bound sl hsl)
    exact Nat.cast_le.mp h1
  have hu₀_df : PreemptiveScheduling.IsDeadlineFeasibleAvoiding rA pA (fun _ ↦ tBound) ∅ u₀ := by
    refine ⟨fun _ _ ht ↦ absurd ht (Finset.notMem_empty _), fun j ↦ ?_, fun t ht j hget ↦ ?_⟩
    · have h1 : ((u₀.countP fun x ↦ @decide (x = some j) (Classical.propDecidable _)) : ℝ) =
          (pA j : ℝ) := by
        rw [← PreemptiveScheduling.procTime_ofUnitList]
        exact hu₀_feas.1 j
      exact Nat.cast_inj.mp h1
    · let s : PreemptiveScheduling.PreemptiveSlot JA :=
        ⟨(t : ℝ), (t : ℝ) + 1, j, lt_add_one (t : ℝ)⟩
      have hs : s ∈ (PreemptiveScheduling.ofUnitList u₀).slots :=
        (PreemptiveScheduling.ofUnitList_slots_mem_iff u₀ s).mpr ⟨t, ht, j, hget, rfl, rfl, rfl⟩
      have hrel : (rA j : ℝ) ≤ (t : ℝ) := hu₀_feas.2 s hs
      have hp_pos : 0 < (PreemptiveScheduling.ofUnitList u₀).procTime j :=
        (hu₀_feas.1 j).symm ▸ Nat.cast_pos.mpr (hp j.1)
      have hstop_le : (t : ℝ) + 1 ≤ (PreemptiveScheduling.unitCompletionSlot u₀ j : ℝ) := by
        rw [← PreemptiveScheduling.completionTime_ofUnitList]
        exact (PreemptiveScheduling.ofUnitList u₀).stop_le_completionTime hp_pos hs rfl
      have ht_succ : t + 1 ≤ PreemptiveScheduling.unitCompletionSlot u₀ j := by
        exact_mod_cast hstop_le
      exact ⟨Nat.cast_le.mp hrel, lt_of_lt_of_le ht_succ (hu₀_ct_le j)⟩
  have hu_df : PreemptiveScheduling.IsDeadlineFeasibleAvoiding rA pA
      (PreemptiveScheduling.unitCompletionSlot u) ∅ u := by
    refine ⟨fun _ _ ht ↦ absurd ht (Finset.notMem_empty _), fun j ↦ ?_, fun t ht j hget ↦ ?_⟩
    · have h1 : ((u.countP fun x ↦ @decide (x = some j) (Classical.propDecidable _)) : ℝ) =
          (pA j : ℝ) := by
        rw [← PreemptiveScheduling.procTime_ofUnitList]
        exact hu_feas.1 j
      exact Nat.cast_inj.mp h1
    · let s : PreemptiveScheduling.PreemptiveSlot JA :=
        ⟨(t : ℝ), (t : ℝ) + 1, j, lt_add_one (t : ℝ)⟩
      have hs : s ∈ (PreemptiveScheduling.ofUnitList u).slots :=
        (PreemptiveScheduling.ofUnitList_slots_mem_iff u s).mpr ⟨t, ht, j, hget, rfl, rfl, rfl⟩
      have hrel : (rA j : ℝ) ≤ (t : ℝ) := hu_feas.2 s hs
      have hp_pos : 0 < (PreemptiveScheduling.ofUnitList u).procTime j :=
        (hu_feas.1 j).symm ▸ Nat.cast_pos.mpr (hp j.1)
      have hstop_le : (t : ℝ) + 1 ≤ (PreemptiveScheduling.unitCompletionSlot u j : ℝ) := by
        rw [← PreemptiveScheduling.completionTime_ofUnitList]
        exact (PreemptiveScheduling.ofUnitList u).stop_le_completionTime hp_pos hs rfl
      have ht_succ : t + 1 ≤ PreemptiveScheduling.unitCompletionSlot u j := by
        exact_mod_cast hstop_le
      exact ⟨Nat.cast_le.mp hrel, ht_succ⟩
  let D : JA → ℕ := fun j ↦ min tBound (PreemptiveScheduling.unitCompletionSlot u j)
  have hD_le : ∀ j : JA, D j ≤ tBound := fun j ↦ min_le_left _ _
  have hcap : ∀ a b : ℕ, a ≤ b → b ≤ tBound →
      (∑ j ∈ Finset.univ.filter (fun j : JA ↦ a ≤ rA j ∧ D j ≤ b), pA j) ≤ b - a := by
    intro a b _ hb
    let F := Finset.univ.filter fun j : JA ↦ a ≤ rA j ∧ D j ≤ b
    rcases eq_or_lt_of_le hb with rfl | hlt
    · exact unitSlot_interval_sum_le hu₀_df a b F fun j hj ↦
        ⟨(Finset.mem_filter.mp hj).2.1, le_rfl⟩
    · refine unitSlot_interval_sum_le hu_df a b F fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).2
      have hD_lt : PreemptiveScheduling.unitCompletionSlot u j ≤ b := by
        dsimp only [D] at hj'
        rcases min_le_iff.mp hj'.2 with h1 | h2
        · omega
        · exact h2
      exact ⟨hj'.1, hD_lt⟩
  have hedf_succ : PreemptiveScheduling.hornEdfSucceeds rA pA D ∅ tBound :=
    hornEdfSucceeds_of_interval_capacity rA pA D tBound hD_le hcap
  let u_edf := PreemptiveScheduling.hornEdfSchedule rA pA D ∅ tBound
  have hedf_feas := PreemptiveScheduling.horn_edf_sound rA pA D ∅ tBound hedf_succ
  have hedf_len : u_edf.length = tBound :=
    PreemptiveScheduling.hornEdfSchedule_length rA pA D ∅ tBound
  let u' : List (Option J) := u_edf.map (Option.map Subtype.val)
  let S' := PreemptiveScheduling.ofUnitList u'
  have hu'_len : u'.length = tBound := by rw [List.length_map, hedf_len]
  have hS'_slots : ∀ s ∈ S'.slots, s.job ∈ A ∧ s.stop ≤ (tBound : ℝ) := by
    intro s hs
    rcases (PreemptiveScheduling.ofUnitList_slots_mem_iff u' s).mp hs with
      ⟨t, ht, j, hget, _, hstop, hjob⟩
    have ht_edf : t < u_edf.length := by simpa [u'] using ht
    have hget' : Option.map Subtype.val (u_edf[t]'ht_edf) = some j := by
      simpa [u', List.getElem_map] using hget
    cases hu_t : u_edf[t]'ht_edf with
    | none => rw [hu_t] at hget'; simp at hget'
    | some jA =>
      rw [hu_t] at hget'
      simp only [Option.map_some, Option.some.injEq] at hget'
      refine ⟨hjob.symm ▸ hget' ▸ jA.2, ?_⟩
      rw [hstop]
      have ht1 : t + 1 ≤ tBound := by rw [← hedf_len]; exact ht_edf
      exact_mod_cast ht1
  have hS'_feas : PreemptiveScheduling.IsPreemptiveFeasible
      (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∈ A then (p j : ℝ) else 0) S' := by
    refine ⟨fun j ↦ ?_, fun s hs ↦ ?_⟩
    · rw [PreemptiveScheduling.procTime_ofUnitList]
      dsimp only [u']
      rw [List.countP_map]
      by_cases hjA : j ∈ A
      · simp only [hjA, ↓reduceIte]
        let jA : JA := ⟨j, hjA⟩
        have hcongr : u_edf.countP
            (fun x ↦ @decide (x.map Subtype.val = some j) (Classical.propDecidable _)) =
            u_edf.countP (fun x ↦ @decide (x = some jA) (Classical.propDecidable _)) := by
          refine List.countP_congr fun x _ ↦ ?_
          cases x with
          | none => simp
          | some y =>
            have heq : (y.1 = j) ↔ (y = jA) :=
              ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
            simp only [Option.map_some, Option.some.injEq, heq]
        rw [Function.comp_def, hcongr, hedf_feas.2.1 jA]
      · simp only [hjA, ↓reduceIte]
        have hz : u_edf.countP
            (fun x ↦ @decide (x.map Subtype.val = some j) (Classical.propDecidable _)) = 0 := by
          rw [List.countP_eq_zero]
          intro x _ hd
          have hmap := @of_decide_eq_true _ (Classical.propDecidable _) hd
          cases x with
          | none => simp at hmap
          | some y =>
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact hjA (hmap ▸ y.2)
        rw [Function.comp_def, hz, Nat.cast_zero]
    · rcases (PreemptiveScheduling.ofUnitList_slots_mem_iff u' s).mp hs with
        ⟨t, ht, j, hget, hstart, _, hjob⟩
      have ht_edf : t < u_edf.length := by simpa [u'] using ht
      have hget' : Option.map Subtype.val (u_edf[t]'ht_edf) = some j := by
        simpa [u', List.getElem_map] using hget
      cases hu_t : u_edf[t]'ht_edf with
      | none => rw [hu_t] at hget'; simp at hget'
      | some jA =>
        rw [hu_t] at hget'
        simp only [Option.map_some, Option.some.injEq] at hget'
        have hwin := hedf_feas.2.2 t ht_edf jA hu_t
        rw [hstart, hjob, ← hget']
        exact Nat.cast_le.mpr hwin.1
  have hS'_ct : ∀ j ∈ A, S'.completionTime j ≤ S.completionTime j := by
    intro j hjA
    let jA : JA := ⟨j, hjA⟩
    have hpS' : 0 < S'.procTime j := by
      have h := hS'_feas.1 j
      simp only [hjA, ↓reduceIte] at h
      rw [h]
      exact Nat.cast_pos.mpr (hp j)
    obtain ⟨sl, hsl_mem, hsl_job, hsl_ct, _⟩ := S'.exists_last_slot_of_procTime_pos hpS'
    rcases (PreemptiveScheduling.ofUnitList_slots_mem_iff u' sl).mp hsl_mem with
      ⟨t, ht, j', hget, _, hstop, hjb⟩
    have ht_edf : t < u_edf.length := by simpa [u'] using ht
    have hget' : Option.map Subtype.val (u_edf[t]'ht_edf) = some j' := by
      simpa [u', List.getElem_map] using hget
    cases hu_t : u_edf[t]'ht_edf with
    | none => rw [hu_t] at hget'; simp at hget'
    | some y =>
      rw [hu_t] at hget'
      simp only [Option.map_some, Option.some.injEq] at hget'
      have hy_eq : y = jA := Subtype.ext (hget'.trans (hjb.symm.trans hsl_job))
      subst hy_eq
      have hwin := hedf_feas.2.2 t ht_edf jA hu_t
      have hle_D : t + 1 ≤ PreemptiveScheduling.unitCompletionSlot u jA :=
        le_trans hwin.2 (min_le_right _ _)
      calc
        S'.completionTime j = (t : ℝ) + 1 := hsl_ct.trans hstop
        _ ≤ (PreemptiveScheduling.unitCompletionSlot u jA : ℝ) := by exact_mod_cast hle_D
        _ ≤ S_sub.completionTime jA := hu_le jA
        _ = S.completionTime j := hS_sub_ct jA
  exact ⟨S', hS'_slots, hS'_feas, hS'_ct⟩

/-- **Section 2 Two-Way Optimality Equivalence (`main.tex` lines 125–128)**: suppose `(A, tSplit)`
admits at least one `tSplit`-bounded feasible schedule `S₀` for `A`, every `j ∉ A` satisfies
`tSplit ≤ r j`, and weights satisfy `0 ≤ w j`. Then:
1. *(Forward / Subproblem-to-Global)* Given any optimal schedule `S₁` for `A` and any optimal
   schedule `S₂` for `J \ A`, compressing `S₁` into `[0, tSplit]` and concatenating `S₂` yields a
   globally optimal schedule `S` on `J` whose TWCT equals the sum of the subproblem optima.
2. *(Converse / Global-to-Subproblems)* Given any globally optimal schedule `S*` on `J`, its
   filtered subschedules `S*|A` and `S*|(J \ A)` are optimal for the independent subproblems on
   `A` and `J \ A`, and `TWCT(S*) = TWCT_A(S*|A) + TWCT_{J \ A}(S*|(J \ A))`. -/
theorem idleGapSplit_optimality_equivalence {J : Type*} [Fintype J] [DecidableEq J]
    {r p : J → ℕ} (hp : ∀ j, 0 < p j) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (A : Finset J) (tSplit : ℕ) (hr_notA : ∀ j ∉ A, tSplit ≤ r j)
    {S₀ : PreemptiveScheduling.PreemptiveSchedule J}
    (hS₀_bound : ∀ s ∈ S₀.slots, s.stop ≤ (tSplit : ℝ))
    (hS₀_feas : PreemptiveScheduling.IsPreemptiveFeasible
      (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∈ A then (p j : ℝ) else 0) S₀) :
    (∀ S₁ S₂ : PreemptiveScheduling.PreemptiveSchedule J,
      PreemptiveScheduling.IsPreemptiveFeasible
        (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∈ A then (p j : ℝ) else 0) S₁ →
      (∀ S₁' : PreemptiveScheduling.PreemptiveSchedule J,
        PreemptiveScheduling.IsPreemptiveFeasible
          (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∈ A then (p j : ℝ) else 0) S₁' →
        (∑ j ∈ A, w j * S₁.completionTime j) ≤ ∑ j ∈ A, w j * S₁'.completionTime j) →
      PreemptiveScheduling.IsPreemptiveFeasible
        (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∉ A then (p j : ℝ) else 0) S₂ →
      (∀ S₂' : PreemptiveScheduling.PreemptiveSchedule J,
        PreemptiveScheduling.IsPreemptiveFeasible
          (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∉ A then (p j : ℝ) else 0) S₂' →
        (∑ j ∈ Finset.univ \ A, w j * S₂.completionTime j) ≤
          ∑ j ∈ Finset.univ \ A, w j * S₂'.completionTime j) →
      ∃ S : PreemptiveScheduling.PreemptiveSchedule J,
        PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) S ∧
        (∑ j : J, w j * S.completionTime j) =
          (∑ j ∈ A, w j * S₁.completionTime j) +
          (∑ j ∈ Finset.univ \ A, w j * S₂.completionTime j) ∧
        ∀ S' : PreemptiveScheduling.PreemptiveSchedule J,
          PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) S' →
          (∑ j : J, w j * S.completionTime j) ≤ ∑ j : J, w j * S'.completionTime j) ∧
    (∀ S : PreemptiveScheduling.PreemptiveSchedule J,
      PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) S →
      (∀ S' : PreemptiveScheduling.PreemptiveSchedule J,
        PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ (r j : ℝ)) (fun j ↦ (p j : ℝ)) S' →
        (∑ j : J, w j * S.completionTime j) ≤ ∑ j : J, w j * S'.completionTime j) →
      ∃ S₁ S₂ : PreemptiveScheduling.PreemptiveSchedule J,
        PreemptiveScheduling.IsPreemptiveFeasible
          (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∈ A then (p j : ℝ) else 0) S₁ ∧
        (∀ S₁' : PreemptiveScheduling.PreemptiveSchedule J,
          PreemptiveScheduling.IsPreemptiveFeasible
            (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∈ A then (p j : ℝ) else 0) S₁' →
          (∑ j ∈ A, w j * S₁.completionTime j) ≤ ∑ j ∈ A, w j * S₁'.completionTime j) ∧
        PreemptiveScheduling.IsPreemptiveFeasible
          (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∉ A then (p j : ℝ) else 0) S₂ ∧
        (∀ S₂' : PreemptiveScheduling.PreemptiveSchedule J,
          PreemptiveScheduling.IsPreemptiveFeasible
            (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∉ A then (p j : ℝ) else 0) S₂' →
          (∑ j ∈ Finset.univ \ A, w j * S₂.completionTime j) ≤
            ∑ j ∈ Finset.univ \ A, w j * S₂'.completionTime j) ∧
        (∑ j : J, w j * S.completionTime j) =
          (∑ j ∈ A, w j * S₁.completionTime j) +
          (∑ j ∈ Finset.univ \ A, w j * S₂.completionTime j)) := by
  have hp_real : ∀ j : J, 0 < (p j : ℝ) := fun j ↦ Nat.cast_pos.mpr (hp j)
  have hr_real : ∀ j ∉ A, (tSplit : ℝ) ≤ (r j : ℝ) :=
    fun j hj ↦ Nat.cast_le.mpr (hr_notA j hj)
  refine ⟨fun S₁ S₂ hS₁_feas hS₁_opt hS₂_feas hS₂_opt ↦ ?_, fun S hS_feas hS_opt ↦ ?_⟩
  · obtain ⟨S₁', hS₁'_slots, hS₁'_feas, hS₁'_ct⟩ :=
      exists_bounded_le_of_feasible_nat hp A tSplit hS₀_bound hS₀_feas hS₁_feas
    have hS₁'_sum_le : (∑ j ∈ A, w j * S₁'.completionTime j) ≤
        ∑ j ∈ A, w j * S₁.completionTime j :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hS₁'_ct j hj) (hw j)
    have hS₁_sum_le : (∑ j ∈ A, w j * S₁.completionTime j) ≤
        ∑ j ∈ A, w j * S₁'.completionTime j :=
      hS₁_opt S₁' hS₁'_feas
    have hS₁'_eq : (∑ j ∈ A, w j * S₁'.completionTime j) = ∑ j ∈ A, w j * S₁.completionTime j :=
      le_antisymm hS₁'_sum_le hS₁_sum_le
    have hS₂_jobs : ∀ s ∈ S₂.slots, s.job ∉ A := by
      intro s hs hmem
      have h0 : S₂.procTime s.job = 0 := by
        have h := hS₂_feas.1 s.job
        simp only [hmem, not_true_eq_false, ↓reduceIte] at h
        exact h
      exact procTime_zero_forall_ne S₂ h0 s hs rfl
    have hS₂_bound : ∀ s ∈ S₂.slots, (tSplit : ℝ) ≤ s.start :=
      fun s hs ↦ (hr_real s.job (hS₂_jobs s hs)).trans (hS₂_feas.2 s hs)
    have hdec := idleGapSplit_decomposition hp_real w A (tSplit : ℝ)
      (fun s hs ↦ (hS₁'_slots s hs).1) (fun s hs ↦ (hS₁'_slots s hs).2) hS₁'_feas
      hS₂_jobs hS₂_bound hS₂_feas
    refine ⟨_, hdec.1, ?_, fun S' hS'_feas ↦ ?_⟩
    · rw [hdec.2, hS₁'_eq]
    · obtain ⟨_, hfeas1, hct1⟩ := filter_slots_feas_and_ct hp_real hS'_feas (fun j ↦ j ∈ A)
      obtain ⟨_, hfeas2, hct2⟩ := filter_slots_feas_and_ct hp_real hS'_feas (fun j ↦ j ∉ A)
      have hfeas1' : PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ (r j : ℝ))
          (fun j ↦ if j ∈ A then (p j : ℝ) else 0)
          { slots := S'.slots.filter fun s ↦ @decide (s.job ∈ A) (Classical.propDecidable _)
            pairwise_disjoint := S'.pairwise_disjoint.filter _ } := by
        refine ⟨fun j ↦ ?_, hfeas1.2⟩
        have h := hfeas1.1 j
        dsimp only at h
        by_cases hj : j ∈ A
        · simp only [hj, ↓reduceIte]; split_ifs at h; exact h
        · simp only [hj, ↓reduceIte]; split_ifs at h; exact h
      have hfeas2' : PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ (r j : ℝ))
          (fun j ↦ if j ∉ A then (p j : ℝ) else 0)
          { slots := S'.slots.filter fun s ↦ @decide (s.job ∉ A) (Classical.propDecidable _)
            pairwise_disjoint := S'.pairwise_disjoint.filter _ } := by
        refine ⟨fun j ↦ ?_, hfeas2.2⟩
        have h := hfeas2.1 j
        dsimp only at h
        by_cases hj : j ∈ A
        · simp only [hj, not_true_eq_false, ↓reduceIte]; split_ifs at h; exact h
        · simp only [hj, not_false_eq_true, ↓reduceIte]; split_ifs at h; exact h
      have hle1 := hS₁_opt _ hfeas1'
      have hle2 := hS₂_opt _ hfeas2'
      have heq1 : (∑ j ∈ A, w j *
          ({ slots := S'.slots.filter fun s ↦ @decide (s.job ∈ A) (Classical.propDecidable _)
             pairwise_disjoint := S'.pairwise_disjoint.filter _ } :
              PreemptiveScheduling.PreemptiveSchedule J).completionTime j) =
          ∑ j ∈ A, w j * S'.completionTime j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hct1 j hj]
      have heq2 : (∑ j ∈ Finset.univ \ A, w j *
          ({ slots := S'.slots.filter fun s ↦ @decide (s.job ∉ A) (Classical.propDecidable _)
             pairwise_disjoint := S'.pairwise_disjoint.filter _ } :
              PreemptiveScheduling.PreemptiveSchedule J).completionTime j) =
          ∑ j ∈ Finset.univ \ A, w j * S'.completionTime j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hct2 j (Finset.mem_sdiff.mp hj).2]
      rw [heq1] at hle1
      rw [heq2] at hle2
      have hsplit' : (∑ j : J, w j * S'.completionTime j) =
          (∑ j ∈ A, w j * S'.completionTime j) +
            (∑ j ∈ Finset.univ \ A, w j * S'.completionTime j) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ A), add_comm]
      rw [hdec.2, hS₁'_eq, hsplit']
      exact add_le_add hle1 hle2
  · obtain ⟨_, hfeas1, hct1⟩ := filter_slots_feas_and_ct hp_real hS_feas (fun j ↦ j ∈ A)
    obtain ⟨_, hfeas2, hct2⟩ := filter_slots_feas_and_ct hp_real hS_feas (fun j ↦ j ∉ A)
    let S₁ : PreemptiveScheduling.PreemptiveSchedule J :=
      { slots := S.slots.filter fun s ↦ @decide (s.job ∈ A) (Classical.propDecidable _)
        pairwise_disjoint := S.pairwise_disjoint.filter _ }
    let S₂ : PreemptiveScheduling.PreemptiveSchedule J :=
      { slots := S.slots.filter fun s ↦ @decide (s.job ∉ A) (Classical.propDecidable _)
        pairwise_disjoint := S.pairwise_disjoint.filter _ }
    have hS₁_feas : PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ (r j : ℝ))
        (fun j ↦ if j ∈ A then (p j : ℝ) else 0) S₁ := by
      refine ⟨fun j ↦ ?_, hfeas1.2⟩
      have h := hfeas1.1 j
      dsimp only at h
      by_cases hj : j ∈ A
      · simp only [hj, ↓reduceIte]; split_ifs at h; exact h
      · simp only [hj, ↓reduceIte]; split_ifs at h; exact h
    have hS₂_feas : PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ (r j : ℝ))
        (fun j ↦ if j ∉ A then (p j : ℝ) else 0) S₂ := by
      refine ⟨fun j ↦ ?_, hfeas2.2⟩
      have h := hfeas2.1 j
      dsimp only at h
      by_cases hj : j ∈ A
      · simp only [hj, not_true_eq_false, ↓reduceIte]; split_ifs at h; exact h
      · simp only [hj, not_false_eq_true, ↓reduceIte]; split_ifs at h; exact h
    have hS_split : (∑ j : J, w j * S.completionTime j) =
        (∑ j ∈ A, w j * S₁.completionTime j) +
          (∑ j ∈ Finset.univ \ A, w j * S₂.completionTime j) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ A), add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun j hj ↦ by rw [hct1 j hj]
      · exact Finset.sum_congr rfl fun j hj ↦ by rw [hct2 j (Finset.mem_sdiff.mp hj).2]
    have hS₂_jobs : ∀ s ∈ S₂.slots, s.job ∉ A := by
      intro s hs hmem
      have h0 : S₂.procTime s.job = 0 := by
        have h := hS₂_feas.1 s.job
        simp only [hmem, not_true_eq_false, ↓reduceIte] at h
        exact h
      exact procTime_zero_forall_ne S₂ h0 s hs rfl
    have hS₂_bound : ∀ s ∈ S₂.slots, (tSplit : ℝ) ≤ s.start :=
      fun s hs ↦ (hr_real s.job (hS₂_jobs s hs)).trans (hS₂_feas.2 s hs)
    have hS₁_opt : ∀ S₁' : PreemptiveScheduling.PreemptiveSchedule J,
        PreemptiveScheduling.IsPreemptiveFeasible
          (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∈ A then (p j : ℝ) else 0) S₁' →
        (∑ j ∈ A, w j * S₁.completionTime j) ≤ ∑ j ∈ A, w j * S₁'.completionTime j := by
      intro S₁' hS₁'_feas
      obtain ⟨S₁'', hS₁''_slots, hS₁''_feas, hS₁''_ct⟩ :=
        exists_bounded_le_of_feasible_nat hp A tSplit hS₀_bound hS₀_feas hS₁'_feas
      have hcomb := idleGapSplit_decomposition hp_real w A (tSplit : ℝ)
        (fun s hs ↦ (hS₁''_slots s hs).1) (fun s hs ↦ (hS₁''_slots s hs).2) hS₁''_feas
        hS₂_jobs hS₂_bound hS₂_feas
      have hopt := hS_opt _ hcomb.1
      rw [hS_split, hcomb.2] at hopt
      have hle_sum : (∑ j ∈ A, w j * S₁''.completionTime j) ≤
          ∑ j ∈ A, w j * S₁'.completionTime j :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hS₁''_ct j hj) (hw j)
      linarith
    have hS₂_opt : ∀ S₂' : PreemptiveScheduling.PreemptiveSchedule J,
        PreemptiveScheduling.IsPreemptiveFeasible
          (fun j ↦ (r j : ℝ)) (fun j ↦ if j ∉ A then (p j : ℝ) else 0) S₂' →
        (∑ j ∈ Finset.univ \ A, w j * S₂.completionTime j) ≤
          ∑ j ∈ Finset.univ \ A, w j * S₂'.completionTime j := by
      intro S₂' hS₂'_feas
      obtain ⟨S₁'', hS₁''_slots, hS₁''_feas, hS₁''_ct⟩ :=
        exists_bounded_le_of_feasible_nat hp A tSplit hS₀_bound hS₀_feas hS₁_feas
      have hS₂'_jobs : ∀ s ∈ S₂'.slots, s.job ∉ A := by
        intro s hs hmem
        have h0 : S₂'.procTime s.job = 0 := by
          have h := hS₂'_feas.1 s.job
          simp only [hmem, not_true_eq_false, ↓reduceIte] at h
          exact h
        exact procTime_zero_forall_ne S₂' h0 s hs rfl
      have hS₂'_bound : ∀ s ∈ S₂'.slots, (tSplit : ℝ) ≤ s.start :=
        fun s hs ↦ (hr_real s.job (hS₂'_jobs s hs)).trans (hS₂'_feas.2 s hs)
      have hcomb := idleGapSplit_decomposition hp_real w A (tSplit : ℝ)
        (fun s hs ↦ (hS₁''_slots s hs).1) (fun s hs ↦ (hS₁''_slots s hs).2) hS₁''_feas
        hS₂'_jobs hS₂'_bound hS₂'_feas
      have hopt := hS_opt _ hcomb.1
      rw [hS_split, hcomb.2] at hopt
      have hle_sum : (∑ j ∈ A, w j * S₁''.completionTime j) ≤
          ∑ j ∈ A, w j * S₁.completionTime j :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hS₁''_ct j hj) (hw j)
      linarith
    exact ⟨S₁, S₂, hS₁_feas, hS₁_opt, hS₂_feas, hS₂_opt, hS_split⟩

/-- **Equal-Length Forced-Idle Decomposition Theorem (`main.tex` lines 125–128, 471)**:
whenever `¬ NoForcedIdle inst`, there exist a strict subset `A : Finset (Fin inst.n)`
(`A.card < inst.n`) and boundary `tSplit : ℕ` (`A.card * inst.p < tSplit`, with
`tSplit ≤ inst.r j - 1` for all `j ∉ A`) such that solving the continuous-time scheduling problem
for `inst` is completely equivalent (both directions) to independently solving the subproblems
on `A` and `Finset.univ \ A`. -/
theorem equalLength_idleSplit_optimality_of_not_noForcedIdle (inst : EqualLengthInstance)
    (hnot : ¬ NoForcedIdle inst) :
    ∃ (A : Finset (Fin inst.n)) (tSplit : ℕ),
      A.card < inst.n ∧
      A.card * inst.p < tSplit ∧
      (∀ j ∉ A, tSplit ≤ inst.r j - 1) ∧
      ((∀ S₁ S₂ : PreemptiveScheduling.PreemptiveSchedule (Fin inst.n),
        PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
          (fun j ↦ if j ∈ A then (inst.p : ℝ) else 0) S₁ →
        (∀ S₁', PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
            (fun j ↦ if j ∈ A then (inst.p : ℝ) else 0) S₁' →
          (∑ j ∈ A, (inst.w j : ℝ) * S₁.completionTime j) ≤
            ∑ j ∈ A, (inst.w j : ℝ) * S₁'.completionTime j) →
        PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
          (fun j ↦ if j ∉ A then (inst.p : ℝ) else 0) S₂ →
        (∀ S₂', PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
            (fun j ↦ if j ∉ A then (inst.p : ℝ) else 0) S₂' →
          (∑ j ∈ Finset.univ \ A, (inst.w j : ℝ) * S₂.completionTime j) ≤
            ∑ j ∈ Finset.univ \ A, (inst.w j : ℝ) * S₂'.completionTime j) →
        ∃ S : PreemptiveScheduling.PreemptiveSchedule (Fin inst.n),
          PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
            (fun _ ↦ (inst.p : ℝ)) S ∧
          (∑ j : Fin inst.n, (inst.w j : ℝ) * S.completionTime j) =
            (∑ j ∈ A, (inst.w j : ℝ) * S₁.completionTime j) +
            (∑ j ∈ Finset.univ \ A, (inst.w j : ℝ) * S₂.completionTime j) ∧
          ∀ S', PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
              (fun _ ↦ (inst.p : ℝ)) S' →
            (∑ j : Fin inst.n, (inst.w j : ℝ) * S.completionTime j) ≤
              ∑ j : Fin inst.n, (inst.w j : ℝ) * S'.completionTime j) ∧
      (∀ S : PreemptiveScheduling.PreemptiveSchedule (Fin inst.n),
        PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
          (fun _ ↦ (inst.p : ℝ)) S →
        (∀ S', PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
            (fun _ ↦ (inst.p : ℝ)) S' →
          (∑ j : Fin inst.n, (inst.w j : ℝ) * S.completionTime j) ≤
            ∑ j : Fin inst.n, (inst.w j : ℝ) * S'.completionTime j) →
        ∃ S₁ S₂ : PreemptiveScheduling.PreemptiveSchedule (Fin inst.n),
          PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
            (fun j ↦ if j ∈ A then (inst.p : ℝ) else 0) S₁ ∧
          (∀ S₁', PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
              (fun j ↦ if j ∈ A then (inst.p : ℝ) else 0) S₁' →
            (∑ j ∈ A, (inst.w j : ℝ) * S₁.completionTime j) ≤
              ∑ j ∈ A, (inst.w j : ℝ) * S₁'.completionTime j) ∧
          PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
            (fun j ↦ if j ∉ A then (inst.p : ℝ) else 0) S₂ ∧
          (∀ S₂', PreemptiveScheduling.IsPreemptiveFeasible (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
              (fun j ↦ if j ∉ A then (inst.p : ℝ) else 0) S₂' →
            (∑ j ∈ Finset.univ \ A, (inst.w j : ℝ) * S₂.completionTime j) ≤
              ∑ j ∈ Finset.univ \ A, (inst.w j : ℝ) * S₂'.completionTime j) ∧
          (∑ j : Fin inst.n, (inst.w j : ℝ) * S.completionTime j) =
            (∑ j ∈ A, (inst.w j : ℝ) * S₁.completionTime j) +
            (∑ j ∈ Finset.univ \ A, (inst.w j : ℝ) * S₂.completionTime j))) := by
  obtain ⟨A, tSplit, S₀, hA_lt, _, hgap, hS₀_jobs, hS₀_feas, hrel_notA, _⟩ :=
    exists_idleSplit_of_not_noForcedIdle hnot
  have hS₀_bound : ∀ s ∈ S₀.slots, s.stop ≤ (tSplit : ℝ) := by
    intro s hs
    have h1 := (hS₀_jobs s hs).2
    have h2 : ((A.card * inst.p : ℕ) : ℝ) ≤ (tSplit : ℝ) := Nat.cast_le.mpr hgap.le
    exact le_trans (by simpa using h1) h2
  have heq := idleGapSplit_optimality_equivalence (r := fun j ↦ inst.r j - 1)
    (p := fun _ ↦ inst.p) (fun _ ↦ inst.hp) (w := fun j ↦ (inst.w j : ℝ))
    (fun j ↦ Nat.cast_nonneg _) A tSplit hrel_notA hS₀_bound hS₀_feas
  exact ⟨A, tSplit, hA_lt, hgap, hrel_notA, heq.1, heq.2⟩

end

end Papers.arxiv_2012_08152
