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

public import Papers.arxiv_2012_08152.WSRPT

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Idle-Time Decomposition: Separation & Forced-Idle Existence

Formalizes the first half of the Section 2 Idle-Time Decomposition Remark (`main.tex` lines
125–128) for Fomin and Goldengorin, *"An efficient model for the preemptive single machine
scheduling of equal-length jobs"* (`arXiv:2012.08152`), under standard Lean axioms:

1. **Concatenation (`idleGapSplit_decomposition`)**: combining separated feasible schedules on `A`
   and `J \ A` yields a globally feasible schedule with additive TWCT.
2. **Optimal-schedule separation (`idleGapSplit_of_strictMono_optimal`)**: any internal idle
   interval `[a, b)` in an optimal schedule for a strictly increasing objective `F` cleanly
   separates a nonempty completed subset `A` (`s.stop ≤ a`) from `J \ A` (`b ≤ r j`).
3. **Forced-idle existence (`exists_idleSplit_of_not_noForcedIdle`)**: when `¬ NoForcedIdle inst`,
   sorting by release time yields `(A, tSplit, S₁)` with `A.card < inst.n`, `S₁` packed without
   idle time on `[0, A.card * inst.p]`, and `tSplit ≤ inst.r j - 1` for all `j ∉ A`.
-/

namespace Papers.arxiv_2012_08152

open scoped BigOperators

public section

/-! ### Part 1: Concatenation and Optimal-Schedule Idle-Gap Separation -/

/-- **Section 2 Idle-Time Decomposition Remark (`main.tex` lines 125–128)**: if a time boundary
`tSplit : ℝ` separates a subset of jobs `A : Finset J` (processed strictly inside `[0, tSplit]`)
from the complement `Finset.univ \ A` (released at or after `tSplit` and processed in
`[tSplit, ∞)`), then combining a feasible schedule on `A` completing by `tSplit` with a feasible
schedule on `Finset.univ \ A` executing on `[tSplit, ∞)` produces a feasible schedule on `J` whose
Total Weighted Completion Time decomposes additively over `A` and `Finset.univ \ A`. -/
theorem idleGapSplit_decomposition {J : Type*} [Fintype J] [DecidableEq J]
    {r p : J → ℝ} (hp : ∀ j, 0 < p j) (w : J → ℝ)
    (A : Finset J) (tSplit : ℝ)
    {S₁ S₂ : PreemptiveScheduling.PreemptiveSchedule J}
    (hS₁_jobs : ∀ s ∈ S₁.slots, s.job ∈ A)
    (hS₁_bound : ∀ s ∈ S₁.slots, s.stop ≤ tSplit)
    (hS₁_feas : PreemptiveScheduling.IsPreemptiveFeasible r
      (fun j ↦ if j ∈ A then p j else 0) S₁)
    (hS₂_jobs : ∀ s ∈ S₂.slots, s.job ∉ A)
    (hS₂_bound : ∀ s ∈ S₂.slots, tSplit ≤ s.start)
    (hS₂_feas : PreemptiveScheduling.IsPreemptiveFeasible r
      (fun j ↦ if j ∉ A then p j else 0) S₂) :
    let S : PreemptiveScheduling.PreemptiveSchedule J :=
      { slots := S₁.slots ++ S₂.slots
        pairwise_disjoint := by
          rw [List.pairwise_append]
          refine ⟨S₁.pairwise_disjoint, S₂.pairwise_disjoint, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
          exact le_trans (hS₁_bound s₁ hs₁) (hS₂_bound s₂ hs₂) }
    PreemptiveScheduling.IsPreemptiveFeasible r p S ∧
      (∑ j : J, w j * S.completionTime j) =
        (∑ j ∈ A, w j * S₁.completionTime j) +
        (∑ j ∈ Finset.univ \ A, w j * S₂.completionTime j) := by
  intro S
  have hproc_add : ∀ j : J, S.procTime j = S₁.procTime j + S₂.procTime j := by
    intro j
    simp only [PreemptiveScheduling.PreemptiveSchedule.procTime_def, S, List.map_append,
      List.sum_append]
  have hS₁_zero : ∀ j ∉ A, S₁.procTime j = 0 := by
    intro j hjA
    have h := hS₁_feas.1 j
    simp only [hjA, ↓reduceIte] at h
    exact h
  have hS₂_zero : ∀ j ∈ A, S₂.procTime j = 0 := by
    intro j hjA
    have h := hS₂_feas.1 j
    simp only [hjA, not_true_eq_false, ↓reduceIte] at h
    exact h
  have hfeas : PreemptiveScheduling.IsPreemptiveFeasible r p S := by
    refine ⟨fun j ↦ ?_, fun s hs ↦ ?_⟩
    · rw [hproc_add]
      by_cases hjA : j ∈ A
      · have h1 := hS₁_feas.1 j
        simp only [hjA, ↓reduceIte] at h1
        rw [h1, hS₂_zero j hjA, add_zero]
      · have h2 := hS₂_feas.1 j
        simp only [hjA, not_false_eq_true, ↓reduceIte] at h2
        rw [hS₁_zero j hjA, zero_add, h2]
    · rcases List.mem_append.mp hs with hs1 | hs2
      · exact hS₁_feas.2 s hs1
      · exact hS₂_feas.2 s hs2
  have hct_A : ∀ j ∈ A, S.completionTime j = S₁.completionTime j := by
    intro j hjA
    have hpos : 0 < S₁.procTime j := by
      have h1 := hS₁_feas.1 j
      simp only [hjA, ↓reduceIte] at h1
      rw [h1]; exact hp j
    obtain ⟨sl, hsl_mem, hsl_job, hsl_eq, hsl_max⟩ :=
      PreemptiveScheduling.PreemptiveSchedule.exists_last_slot_of_procTime_pos hpos
    have hposS : 0 < S.procTime j := by rw [hproc_add]; linarith [S₂.procTime_nonneg j]
    obtain ⟨slS, hslS_mem, hslS_job, hslS_eq, hslS_max⟩ :=
      PreemptiveScheduling.PreemptiveSchedule.exists_last_slot_of_procTime_pos hposS
    have hle1 : S₁.completionTime j ≤ S.completionTime j := by
      rw [hsl_eq]; exact hslS_max sl (List.mem_append_left _ hsl_mem) hsl_job
    have hle2 : S.completionTime j ≤ S₁.completionTime j := by
      rw [hslS_eq]
      rcases List.mem_append.mp hslS_mem with h1 | h2
      · exact hsl_max slS h1 hslS_job
      · exact absurd (hslS_job ▸ hjA) (hS₂_jobs slS h2)
    exact le_antisymm hle2 hle1
  have hct_notA : ∀ j ∉ A, S.completionTime j = S₂.completionTime j := by
    intro j hjA
    have hpos : 0 < S₂.procTime j := by
      have h2 := hS₂_feas.1 j
      simp only [hjA, not_false_eq_true, ↓reduceIte] at h2
      rw [h2]; exact hp j
    obtain ⟨sl, hsl_mem, hsl_job, hsl_eq, hsl_max⟩ :=
      PreemptiveScheduling.PreemptiveSchedule.exists_last_slot_of_procTime_pos hpos
    have hposS : 0 < S.procTime j := by rw [hproc_add]; linarith [S₁.procTime_nonneg j]
    obtain ⟨slS, hslS_mem, hslS_job, hslS_eq, hslS_max⟩ :=
      PreemptiveScheduling.PreemptiveSchedule.exists_last_slot_of_procTime_pos hposS
    have hle1 : S₂.completionTime j ≤ S.completionTime j := by
      rw [hsl_eq]; exact hslS_max sl (List.mem_append_right _ hsl_mem) hsl_job
    have hle2 : S.completionTime j ≤ S₂.completionTime j := by
      rw [hslS_eq]
      rcases List.mem_append.mp hslS_mem with h1 | h2
      · exact absurd (hslS_job ▸ hS₁_jobs slS h1) hjA
      · exact hsl_max slS h2 hslS_job
    exact le_antisymm hle2 hle1
  refine ⟨hfeas, ?_⟩
  rw [← Finset.sum_sdiff (Finset.subset_univ A), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hct_A j hj]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hct_notA j (Finset.mem_sdiff.mp hj).2]

private lemma perm_filter_split {α : Type*} (L : List α) (P : α → Prop) :
    List.Perm L
      (L.filter (fun x ↦ @decide (P x) (Classical.propDecidable _)) ++
        L.filter (fun x ↦ @decide (¬ P x) (Classical.propDecidable _))) := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    by_cases hP : P a
    · have ht : @decide (P a) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hP
      have hf : @decide (¬ P a) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr hP)
      simp only [List.filter_cons, ht, hf, ↓reduceIte, List.cons_append]
      exact ih.cons a
    · have hf : @decide (P a) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hP
      have ht : @decide (¬ P a) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hP
      simp only [List.filter_cons, hf, ht, ↓reduceIte]
      exact List.Perm.trans (ih.cons a) List.perm_middle.symm

private lemma sum_map_replace_unique {J : Type*} {L : List (PreemptiveScheduling.PreemptiveSlot J)}
    (hnd : L.Nodup) {s₀ s' : PreemptiveScheduling.PreemptiveSlot J} (hs₀ : s₀ ∈ L)
    (g : PreemptiveScheduling.PreemptiveSlot J → ℝ) :
    (L.map fun u ↦ g (@ite _ (u = s₀) (Classical.propDecidable _) s' u)).sum + g s₀ =
      (L.map g).sum + g s' := by
  induction L with
  | nil => simp at hs₀
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons] at hs₀
    rcases hs₀ with rfl | hmem
    · have hmap :
          xs.map (fun u ↦ g (@ite _ (u = s₀) (Classical.propDecidable _) s' u)) = xs.map g := by
        refine List.map_congr_left fun u hu ↦ ?_
        have hne : u ≠ s₀ := fun heq ↦ hnd.1 (heq ▸ hu)
        rw [@ite_eq_right _ (Classical.propDecidable _) hne]
      rw [List.map_cons, @ite_eq_left _ (Classical.propDecidable _) rfl]
      simp only [List.map_cons, List.sum_cons, hmap]
      ring
    · have hne : a ≠ s₀ := fun heq ↦ hnd.1 (heq ▸ hmem)
      simp only [List.map_cons, List.sum_cons, @ite_eq_right _ (Classical.propDecidable _) hne]
      have := ih hnd.2 hmem
      linarith

/-- **Section 2 Idle-Gap Separation (`main.tex` lines 125–128)**: if an optimal continuous-time
schedule `S` for a strictly increasing completion-time objective `F` (`∀ j, 0 < p j`) has an
internal idle interval `[a, b)` (`a < b`) with at least one slot ending at or before `a` and at
least one slot starting at or after `b`, then setting
`A := Finset.univ.filter fun j ↦ S.completionTime j ≤ a` gives a nonempty proper partition of `J`
such that every job in `A` finishes by `a`, no slot of `S` overlaps `(a, b)`, and every job
outside `A` has release time `b ≤ r j`. -/
theorem idleGapSplit_of_strictMono_optimal {J : Type*} [Fintype J] [DecidableEq J]
    {r p : J → ℝ} (hp : ∀ j, 0 < p j) {F : (J → ℝ) → ℝ}
    (hF : PreemptiveScheduling.StrictMonoCoord F)
    {S : PreemptiveScheduling.PreemptiveSchedule J}
    (hopt : PreemptiveScheduling.IsOptimalPreemptiveSchedule r p F S)
    {a b : ℝ} (hab : a < b)
    (hidle : ∀ t ∈ Set.Ico a b, S.activeJob t = none)
    (hbefore : ∃ s ∈ S.slots, s.stop ≤ a)
    (hafter : ∃ s ∈ S.slots, b ≤ s.start) :
    let A := Finset.univ.filter fun j : J ↦ S.completionTime j ≤ a
    A.Nonempty ∧ (Finset.univ \ A).Nonempty ∧
      (∀ s ∈ S.slots, s.stop ≤ a ∨ b ≤ s.start) ∧
      (∀ s ∈ S.slots, s.job ∈ A → s.stop ≤ a) ∧
      (∀ j ∉ A, b ≤ r j) ∧
      (∀ s ∈ S.slots, s.job ∉ A → b ≤ s.start) := by
  intro A
  have hslot_split : ∀ s ∈ S.slots, s.stop ≤ a ∨ b ≤ s.start := by
    intro s hs
    by_contra hnot
    rw [not_or, not_le, not_le] at hnot
    let t := max a s.start
    have ht_ab : t ∈ Set.Ico a b := ⟨le_max_left a s.start, max_lt hab hnot.2⟩
    have ht_s : s.start ≤ t ∧ t < s.stop := ⟨le_max_right a s.start, max_lt hnot.1 s.lt⟩
    have hact : S.activeJob t = some s.job :=
      (S.activeJob_eq_some_iff t s.job).mpr ⟨s, hs, rfl, ht_s⟩
    rw [hidle t ht_ab] at hact
    cases hact
  have hr_ge : ∀ j ∉ A, b ≤ r j := by
    intro j hjA
    have ha_lt : a < S.completionTime j := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjA
      exact hjA
    have hp_pos : 0 < S.procTime j := (hopt.1.1 j).symm ▸ hp j
    obtain ⟨s_last, hsl_mem, hsl_job, hsl_ct, hsl_max⟩ :=
      S.exists_last_slot_of_procTime_pos hp_pos
    have hsl_ge_b : b ≤ s_last.start := by
      rcases hslot_split s_last hsl_mem with hle | hge
      · linarith
      · exact hge
    by_contra hr_lt
    rw [not_le] at hr_lt
    let a₀ := max a (r j)
    have ha₀_lt : a₀ < b := max_lt hab hr_lt
    let δ := min ((b - a₀) / 2) (s_last.duration / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith [s_last.duration_pos])
    have ha₀δ_lt : a₀ + δ < b := by
      have h1 : δ ≤ (b - a₀) / 2 := min_le_left _ _
      linarith
    have hδ_lt_dur : δ < s_last.duration :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self s_last.duration_pos)
    have htrim_lt : s_last.start < s_last.stop - δ := by
      rw [PreemptiveScheduling.PreemptiveSlot.duration_def] at hδ_lt_dur
      linarith
    let newSlot : PreemptiveScheduling.PreemptiveSlot J := ⟨a₀, a₀ + δ, j, by linarith⟩
    let trimSlot : PreemptiveScheduling.PreemptiveSlot J :=
      ⟨s_last.start, s_last.stop - δ, j, htrim_lt⟩
    let L₁ := S.slots.filter fun u ↦ @decide (u.stop ≤ a) (Classical.propDecidable _)
    let L₂_raw := S.slots.filter fun u ↦ @decide (¬ u.stop ≤ a) (Classical.propDecidable _)
    have hL₂_ge : ∀ u ∈ L₂_raw, b ≤ u.start := by
      intro u hu
      rw [List.mem_filter] at hu
      have hnot : ¬ u.stop ≤ a := @of_decide_eq_true _ (Classical.propDecidable _) hu.2
      exact (hslot_split u hu.1).resolve_left hnot
    let rep : PreemptiveScheduling.PreemptiveSlot J → PreemptiveScheduling.PreemptiveSlot J :=
      fun u ↦ @ite _ (u = s_last) (Classical.propDecidable _) trimSlot u
    let L₂ := L₂_raw.map rep
    have hsl_L₂ : s_last ∈ L₂_raw := by
      refine List.mem_filter.mpr ⟨hsl_mem, @decide_eq_true _ (Classical.propDecidable _) ?_⟩
      linarith
    have hrep_bounds : ∀ u : PreemptiveScheduling.PreemptiveSlot J,
        (rep u).start = u.start ∧ (rep u).stop ≤ u.stop ∧ (rep u).job = u.job := by
      intro u
      dsimp only [rep]
      by_cases heq : u = s_last
      · subst heq
        rw [@ite_eq_left _ (Classical.propDecidable _) rfl]
        exact ⟨rfl, by linarith, hsl_job.symm⟩
      · rw [@ite_eq_right _ (Classical.propDecidable _) heq]
        exact ⟨rfl, le_rfl, rfl⟩
    have hL₂_pw : L₂.Pairwise (fun u₁ u₂ ↦ u₁.stop ≤ u₂.start) := by
      dsimp only [L₂]
      rw [List.pairwise_map]
      exact (S.pairwise_disjoint.filter _).imp fun {u₁ u₂} h12 ↦
        (hrep_bounds u₁).2.1.trans (h12.trans (hrep_bounds u₂).1.ge)
    have hS'_pw : (L₁ ++ newSlot :: L₂).Pairwise (fun u₁ u₂ ↦ u₁.stop ≤ u₂.start) := by
      rw [List.pairwise_append]
      refine ⟨S.pairwise_disjoint.filter _, List.pairwise_cons.mpr ⟨fun v hv ↦ ?_, hL₂_pw⟩,
        fun u hu v hv ↦ ?_⟩
      · rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
        exact le_trans ha₀δ_lt.le ((hL₂_ge w hw).trans (hrep_bounds w).1.ge)
      · have hu_le : u.stop ≤ a :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hu).2
        rcases List.mem_cons.mp hv with rfl | hv2
        · exact hu_le.trans (le_max_left a (r j))
        · rcases List.mem_map.mp hv2 with ⟨w, hw, rfl⟩
          exact hu_le.trans (hab.le.trans ((hL₂_ge w hw).trans (hrep_bounds w).1.ge))
    let S' : PreemptiveScheduling.PreemptiveSchedule J :=
      ⟨L₁ ++ newSlot :: L₂, hS'_pw⟩
    have hperm : List.Perm (L₁ ++ L₂_raw) S.slots :=
      (perm_filter_split S.slots (fun u ↦ u.stop ≤ a)).symm
    have hL₂_nd : L₂_raw.Nodup :=
      PreemptiveScheduling.nodup_of_pairwise_slots (S.pairwise_disjoint.filter _)
    have hproc_eq : ∀ ℓ : J, S'.procTime ℓ = S.procTime ℓ := by
      intro ℓ
      let g : PreemptiveScheduling.PreemptiveSlot J → ℝ :=
        fun u ↦ @ite ℝ (u.job = ℓ) (Classical.propDecidable _) u.duration 0
      have hS'_eq : S'.procTime ℓ = (L₁.map g).sum + g newSlot + (L₂_raw.map (g ∘ rep)).sum := by
        simp only [PreemptiveScheduling.PreemptiveSchedule.procTime_def, S', List.map_append,
          List.sum_append, List.map_cons, List.sum_cons, L₂, List.map_map]
        change (L₁.map g).sum + (g newSlot + (L₂_raw.map (g ∘ rep)).sum) = _
        ring
      have hsum_rep :=
        sum_map_replace_unique hL₂_nd hsl_L₂ (s' := trimSlot) g
      have hsum_perm : (L₁.map g).sum + (L₂_raw.map g).sum = S.procTime ℓ := by
        rw [← List.sum_append, ← List.map_append,
          PreemptiveScheduling.PreemptiveSchedule.procTime_def]
        exact (hperm.map g).sum_eq
      have hdur_add : g newSlot + g trimSlot = g s_last := by
        dsimp only [g, newSlot, trimSlot]
        by_cases hℓ : j = ℓ
        · subst hℓ
          simp only [hsl_job, ↓reduceIte, PreemptiveScheduling.PreemptiveSlot.duration_apply]
          ring
        · have hℓ' : s_last.job ≠ ℓ := hsl_job ▸ hℓ
          simp [hℓ, hℓ']
      have hsum_rep' : (L₂_raw.map (g ∘ rep)).sum + g s_last = (L₂_raw.map g).sum + g trimSlot :=
        hsum_rep
      linarith
    have hS'_feas : PreemptiveScheduling.IsPreemptiveFeasible r p S' := by
      refine ⟨fun ℓ ↦ (hproc_eq ℓ).trans (hopt.1.1 ℓ), fun u hu ↦ ?_⟩
      rcases List.mem_append.mp hu with hu1 | hu2
      · exact hopt.1.2 u (List.mem_filter.mp hu1).1
      · rcases List.mem_cons.mp hu2 with rfl | hu3
        · exact le_max_right a (r j)
        · rcases List.mem_map.mp hu3 with ⟨w, hw, rfl⟩
          rw [(hrep_bounds w).2.2, (hrep_bounds w).1]
          exact hopt.1.2 w (List.mem_filter.mp hw).1
    have hct_le : ∀ ℓ : J, S'.completionTime ℓ ≤ S.completionTime ℓ := by
      intro ℓ
      have hpos' : 0 < S'.procTime ℓ := (hS'_feas.1 ℓ).symm ▸ hp ℓ
      obtain ⟨u, hu_mem, hu_job, hu_ct, _⟩ := S'.exists_last_slot_of_procTime_pos hpos'
      rw [hu_ct]
      have hpℓ : 0 < S.procTime ℓ := (hopt.1.1 ℓ).symm ▸ hp ℓ
      rcases List.mem_append.mp hu_mem with hu1 | hu2
      · exact S.stop_le_completionTime hpℓ (List.mem_filter.mp hu1).1 hu_job
      · rcases List.mem_cons.mp hu2 with rfl | hu3
        · subst hu_job
          linarith [ha₀δ_lt, s_last.lt, hsl_ge_b, hsl_ct]
        · rcases List.mem_map.mp hu3 with ⟨w, hw, rfl⟩
          have hw_job : w.job = ℓ := (hrep_bounds w).2.2.symm.trans hu_job
          exact (hrep_bounds w).2.1.trans
            (S.stop_le_completionTime hpℓ (List.mem_filter.mp hw).1 hw_job)
    have hct_lt_j : S'.completionTime j < S.completionTime j := by
      have hpos' : 0 < S'.procTime j := (hS'_feas.1 j).symm ▸ hp j
      obtain ⟨u, hu_mem, hu_job, hu_ct, _⟩ := S'.exists_last_slot_of_procTime_pos hpos'
      rw [hu_ct, hsl_ct]
      suffices hle : u.stop ≤ s_last.stop - δ by linarith
      rcases List.mem_append.mp hu_mem with hu1 | hu2
      · have hu_le : u.stop ≤ a :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hu1).2
        linarith
      · rcases List.mem_cons.mp hu2 with rfl | hu3
        · dsimp only [newSlot]
          linarith
        · rcases List.mem_map.mp hu3 with ⟨w, hw, rfl⟩
          by_cases hws : w = s_last
          · subst hws; dsimp only [rep]
            rw [@ite_eq_left _ (Classical.propDecidable _) rfl]
          · have hw_mem : w ∈ S.slots := (List.mem_filter.mp hw).1
            have hw_job : w.job = j := (hrep_bounds w).2.2.symm.trans hu_job
            have hw_le : w.stop ≤ s_last.stop := hsl_ct ▸ hsl_max w hw_mem hw_job
            rcases PreemptiveScheduling.mem_pairwise_slot_order S.pairwise_disjoint hw_mem hsl_mem
                hws with h1 | h2
            · exact (hrep_bounds w).2.1.trans (h1.trans htrim_lt.le)
            · exfalso; linarith [w.lt]
    have hlt_obj := hF S'.completionTime S.completionTime hct_le ⟨j, hct_lt_j⟩
    have hle_opt := hopt.2 S' hS'_feas
    linarith
  have hA_ne : A.Nonempty := by
    rcases hbefore with ⟨s₁, hs₁, hs₁_stop⟩
    refine ⟨s₁.job, ?_⟩
    by_contra hnotA
    have hr := hr_ge s₁.job hnotA
    have hs := hopt.1.2 s₁ hs₁
    linarith [s₁.lt]
  have hB_ne : (Finset.univ \ A).Nonempty := by
    rcases hafter with ⟨s₂, hs₂, hs₂_start⟩
    refine ⟨s₂.job, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have hp_pos : 0 < S.procTime s₂.job := (hopt.1.1 s₂.job).symm ▸ hp s₂.job
    have hstop := S.stop_le_completionTime hp_pos hs₂ rfl
    linarith [s₂.lt]
  refine ⟨hA_ne, hB_ne, hslot_split, fun s hs hjA ↦ ?_, hr_ge, fun s hs hjA ↦ ?_⟩
  · have hp_pos : 0 < S.procTime s.job := (hopt.1.1 s.job).symm ▸ hp s.job
    have hct_le : S.completionTime s.job ≤ a := (Finset.mem_filter.mp hjA).2
    exact (S.stop_le_completionTime hp_pos hs rfl).trans hct_le
  · exact (hr_ge s.job hjA).trans (hopt.1.2 s hs)

/-! ### Part 2: Forced-Idle Split Existence for Equal-Length Instances -/

private lemma card_toFinset_take_eq {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {k : ℕ} (hk : k ≤ L.length) :
    (L.take k).toFinset.card = k := by
  have hnd_take : (L.take k).Nodup := hnd.sublist (List.take_sublist k L)
  rw [List.toFinset_card_of_nodup hnd_take, List.length_take, Nat.min_eq_left hk]

/-- **Section 2 Forced-Idle Split Existence (`main.tex` lines 125–128, 471)**: whenever an
equal-length instance violates `NoForcedIdle`, sorting jobs by release time finds a split
boundary `tSplit : ℕ` and strict job subset `A : Finset (Fin inst.n)` (`A.card < inst.n`,
nonempty whenever some job is released at `1`) together with a contiguous non-idle schedule `S₁`
for `A` inside `[0, A.card * inst.p]` strictly before `tSplit`, while every `j ∉ A` is
released at or after `tSplit` (`tSplit ≤ inst.r j - 1`). -/
theorem exists_idleSplit_of_not_noForcedIdle {inst : EqualLengthInstance}
    (hnot : ¬ NoForcedIdle inst) :
    ∃ (A : Finset (Fin inst.n)) (tSplit : ℕ)
      (S₁ : PreemptiveScheduling.PreemptiveSchedule (Fin inst.n)),
      A.card < inst.n ∧
      ((∃ j : Fin inst.n, inst.r j = 1) → A.Nonempty) ∧
      A.card * inst.p < tSplit ∧
      (∀ s ∈ S₁.slots, s.job ∈ A ∧ s.stop ≤ (A.card * inst.p : ℝ)) ∧
      PreemptiveScheduling.IsPreemptiveFeasible
        (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
        (fun j ↦ if j ∈ A then (inst.p : ℝ) else 0) S₁ ∧
      (∀ j ∉ A, tSplit ≤ inst.r j - 1) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) ((A.card * inst.p : ℕ) : ℝ), (S₁.activeJob t).isSome := by
  let pairs := (Finset.univ.image fun j : Fin inst.n ↦ toLex (inst.r j, j)).sort (· ≤ ·)
  let L : List (Fin inst.n) := pairs.map fun p ↦ (ofLex p).2
  have hL_nd : L.Nodup := by
    refine (Finset.sort_nodup _ _).map_on fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    rw [Finset.mem_sort, Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, rfl⟩
    rcases hp₂ with ⟨j₂, _, rfl⟩
    dsimp at heq
    subst heq
    rfl
  have hmem_L : ∀ j : Fin inst.n, j ∈ L := by
    intro j
    refine List.mem_map.mpr ⟨toLex (inst.r j, j), ?_, rfl⟩
    rw [Finset.mem_sort]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hL_len : L.length = inst.n := by
    have hset : L.toFinset = Finset.univ := by
      ext j; simp [hmem_L j]
    have h1 := List.toFinset_card_of_nodup hL_nd
    rw [hset, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hL_mono : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j →
      inst.r (L[i]'hi) ≤ inst.r (L[j]'hj) := by
    intro i j hi hj hij
    have hle_pairs : pairs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hi_p : i < pairs.length := by simpa [L] using hi
    have hj_p : j < pairs.length := by simpa [L] using hj
    have hle_lex : pairs[i]'hi_p ≤ pairs[j]'hj_p := by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hle_pairs) i j hi_p hj_p hlt
    have hmem_i := (Finset.mem_sort _).mp (List.getElem_mem hi_p)
    have hmem_j := (Finset.mem_sort _).mp (List.getElem_mem hj_p)
    rcases Finset.mem_image.mp hmem_i with ⟨a, _, ha⟩
    rcases Finset.mem_image.mp hmem_j with ⟨b, _, hb⟩
    have hlex' : toLex (inst.r a, a) ≤ toLex (inst.r b, b) := by rwa [ha, hb]
    have hr_le : inst.r a ≤ inst.r b := by
      rcases Prod.Lex.le_iff.mp hlex' with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    have ha_eq : (ofLex (pairs[i]'hi_p)).2 = a := by rw [← ha]; rfl
    have hb_eq : (ofLex (pairs[j]'hj_p)).2 = b := by rw [← hb]; rfl
    simpa [L, ha_eq, hb_eq] using hr_le
  rw [noForcedIdle_iff] at hnot
  push Not at hnot
  obtain ⟨t₀, ht₀_hor, hB_lt⟩ := hnot
  let B := Finset.univ.filter fun j : Fin inst.n ↦ inst.r j ≤ t₀
  have hB_lt_n : B.card < inst.n := by
    have hT : inst.horizon = inst.n * inst.p := rfl
    have hmul : B.card * inst.p < inst.n * inst.p := lt_of_lt_of_le hB_lt (hT ▸ ht₀_hor)
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hB_gap : B.card * inst.p < inst.r (L[B.card]'(by rw [hL_len]; exact hB_lt_n)) - 1 := by
    change B.card * inst.p < t₀ at hB_lt
    have hr_pos := inst.hr (L[B.card]'(by rw [hL_len]; exact hB_lt_n))
    by_contra hle
    have hr_le_t0 : inst.r (L[B.card]'(by rw [hL_len]; exact hB_lt_n)) ≤ t₀ := by omega
    have hsub : (L.take (B.card + 1)).toFinset ⊆ B := by
      intro j hj
      rw [List.mem_toFinset] at hj
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hj
      have hidx_take : idx < min (B.card + 1) L.length := by simpa [List.length_take] using hidx
      have hidx_le : idx ≤ B.card := by omega
      have hidx_L : idx < L.length := by omega
      have hr_idx := hL_mono hidx_L (by rw [hL_len]; exact hB_lt_n) hidx_le
      simp only [List.getElem_take]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_idx.trans hr_le_t0⟩
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq := card_toFinset_take_eq hL_nd (k := B.card + 1) (by rw [hL_len]; exact hB_lt_n)
    omega
  let bad := Finset.univ.filter fun k : Fin inst.n ↦
    k.val * inst.p < inst.r (L[k.val]'(by rw [hL_len]; exact k.isLt)) - 1
  have hbad_ne : bad.Nonempty := ⟨⟨B.card, hB_lt_n⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hB_gap⟩⟩
  set k₀ := bad.min' hbad_ne
  have hk₀_mem := bad.min'_mem hbad_ne
  rw [Finset.mem_filter] at hk₀_mem
  let k := k₀.val
  let A : Finset (Fin inst.n) := (L.take k).toFinset
  let tSplit := inst.r (L[k]'(by rw [hL_len]; exact k₀.isLt)) - 1
  have hA_card : A.card = k :=
    card_toFinset_take_eq hL_nd (k := k) (by rw [hL_len]; exact k₀.isLt.le)
  have hmin_k : ∀ i : ℕ, (hi : i < k) →
      inst.r (L[i]'(by rw [hL_len]; exact lt_trans hi k₀.isLt)) - 1 ≤ i * inst.p := by
    intro i hi
    have hi_n : i < inst.n := lt_trans hi k₀.isLt
    by_contra hlt
    have hi_mem : (⟨i, hi_n⟩ : Fin inst.n) ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    have hle := bad.min'_le ⟨i, hi_n⟩ hi_mem
    change k ≤ i at hle
    omega
  let mkSlot : Fin k → PreemptiveScheduling.PreemptiveSlot (Fin inst.n) := fun i ↦
    ⟨((i.val * inst.p : ℕ) : ℝ), (((i.val + 1) * inst.p : ℕ) : ℝ),
      L[i.val]'(by rw [hL_len]; exact lt_trans i.isLt k₀.isLt),
      Nat.cast_lt.mpr (by nlinarith [inst.hp] : i.val * inst.p < (i.val + 1) * inst.p)⟩
  let S₁ : PreemptiveScheduling.PreemptiveSchedule (Fin inst.n) :=
    { slots := (List.finRange k).map mkSlot
      pairwise_disjoint := by
        rw [List.pairwise_map]
        refine (List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_)
        simp only [List.length_finRange] at ha hb
        simp only [List.getElem_finRange]
        exact Nat.cast_le.mpr (Nat.mul_le_mul_right inst.p hab) }
  have hS₁_jobs : ∀ s ∈ S₁.slots, s.job ∈ A ∧ s.stop ≤ (A.card * inst.p : ℝ) := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [List.mem_toFinset]
      have hi_take : i.val < (L.take k).length := by
        rw [List.length_take, hL_len, Nat.min_eq_left k₀.isLt.le]; exact i.isLt
      have heq : (L.take k)[i.val] = L[i.val]'(by rw [hL_len]; exact lt_trans i.isLt k₀.isLt) :=
        List.getElem_take
      dsimp only [mkSlot]
      rw [← heq]
      exact List.getElem_mem hi_take
    · dsimp only [mkSlot]
      rw [hA_card, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_right inst.p i.isLt)
  have hS₁_feas : PreemptiveScheduling.IsPreemptiveFeasible
      (fun j ↦ ((inst.r j - 1 : ℕ) : ℝ))
      (fun j ↦ if j ∈ A then (inst.p : ℝ) else 0) S₁ := by
    refine ⟨fun j ↦ ?_, fun s hs ↦ ?_⟩
    · by_cases hjA : j ∈ A
      · simp only [hjA, ↓reduceIte]
        rw [List.mem_toFinset] at hjA
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hjA
        have hidx_k : idx < k := by
          rw [List.length_take, hL_len, Nat.min_eq_left k₀.isLt.le] at hidx; exact hidx
        let i₀ : Fin k := ⟨idx, hidx_k⟩
        have hj_eq : (mkSlot i₀).job = j := by
          dsimp only [mkSlot, i₀]
          simpa using hget
        have hsum_eq :
            S₁.procTime j =
              ((List.finRange k).map fun i : Fin k ↦ if i = i₀ then (inst.p : ℝ) else 0).sum := by
          rw [PreemptiveScheduling.PreemptiveSchedule.procTime_def]
          dsimp only [S₁]
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun i _ ↦ ?_
          dsimp only [Function.comp_apply]
          by_cases hi0 : i = i₀
          · subst hi0
            rw [@ite_eq_left _ (Classical.propDecidable _) hj_eq, ite_eq_left rfl]
            rw [PreemptiveScheduling.PreemptiveSlot.duration_apply]
            dsimp only [mkSlot]
            push_cast
            ring
          · have hne_job : (mkSlot i).job ≠ j := by
              intro hjb
              have heq_val : i.val = i₀.val :=
                (hL_nd.getElem_inj_iff).mp (hjb.trans hj_eq.symm)
              exact hi0 (Fin.ext heq_val)
            rw [@ite_eq_right _ (Classical.propDecidable _) hne_job, ite_eq_right hi0]
        rw [hsum_eq]
        have hfin :
            ((List.finRange k).map fun i : Fin k ↦ if i = i₀ then (inst.p : ℝ) else 0).sum =
              ∑ i : Fin k, (if i = i₀ then (inst.p : ℝ) else 0) := by
          simpa using (Fin.sum_univ_def (fun i : Fin k ↦
            if i = i₀ then (inst.p : ℝ) else 0)).symm
        rw [hfin, Finset.sum_ite_eq']
        simp
      · simp only [hjA, ↓reduceIte]
        rw [PreemptiveScheduling.PreemptiveSchedule.procTime_def]
        refine List.sum_eq_zero fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
        have hsj : s.job ≠ j := fun h ↦ hjA (h ▸ (hS₁_jobs s hs).1)
        rw [@ite_eq_right _ (Classical.propDecidable _) hsj]
    · rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
      exact Nat.cast_le.mpr (hmin_k i.val i.isLt)
  have hrel_notA : ∀ j ∉ A, tSplit ≤ inst.r j - 1 := by
    intro j hjA
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (hmem_L j)
    have hm_ge : k ≤ m := by
      by_contra hlt
      have hm_take : m < (L.take k).length := by
        rw [List.length_take, hL_len, Nat.min_eq_left k₀.isLt.le]; omega
      apply hjA
      rw [List.mem_toFinset]
      have htake_eq : (L.take k)[m] = L[m] := List.getElem_take
      rw [← hget, ← htake_eq]
      exact List.getElem_mem hm_take
    have hle := hL_mono (by rw [hL_len]; exact k₀.isLt) hm hm_ge
    rw [hget] at hle
    exact Nat.sub_le_sub_right hle 1
  have hr1_ne : (∃ j : Fin inst.n, inst.r j = 1) → A.Nonempty := by
    rintro ⟨j, hj1⟩
    by_cases hk0 : k = 0
    · exfalso
      have hbad0 : k * inst.p < inst.r (L[k]'(by rw [hL_len]; exact k₀.isLt)) - 1 := hk₀_mem.2
      have hL_eq : L[k]'(by rw [hL_len]; exact k₀.isLt) = L[0]'(by rw [hL_len]; exact inst.hn) := by
        congr 1
      have hr0 : inst.r (L[0]'(by rw [hL_len]; exact inst.hn)) ≤ inst.r j := by
        obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (hmem_L j)
        have := hL_mono (by rw [hL_len]; exact inst.hn) hm (Nat.zero_le m)
        rwa [hget] at this
      rw [hL_eq, hk0, zero_mul] at hbad0
      omega
    · rw [Finset.nonempty_iff_ne_empty]
      intro hAe
      have hc := hA_card
      rw [hAe, Finset.card_empty] at hc
      exact hk0 hc.symm
  have hcov : ∀ t ∈ Set.Ico (0 : ℝ) ((A.card * inst.p : ℕ) : ℝ), (S₁.activeJob t).isSome := by
    intro t ht
    rw [hA_card] at ht
    have ht_nn : 0 ≤ t := ht.1
    have hfl_lt : ⌊t⌋.toNat < k * inst.p := by
      have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
      have h2 : (⌊t⌋ : ℤ) < (k * inst.p : ℤ) := by
        have hlt_real : (⌊t⌋ : ℝ) < ((k * inst.p : ℕ) : ℝ) := lt_of_le_of_lt h1 ht.2
        exact_mod_cast hlt_real
      have hnn : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht_nn
      omega
    let q := ⌊t⌋.toNat / inst.p
    have hq_lt : q < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    let i : Fin k := ⟨q, hq_lt⟩
    have hdiv_mod := Nat.div_add_mod ⌊t⌋.toNat inst.p
    have hmod_lt := Nat.mod_lt ⌊t⌋.toNat inst.hp
    have hq_mul_le : q * inst.p ≤ ⌊t⌋.toNat := Nat.div_mul_le_self ⌊t⌋.toNat inst.p
    have hlt_succ_mul : ⌊t⌋.toNat < (q + 1) * inst.p := by
      rw [Nat.mul_comm inst.p _] at hdiv_mod
      change q * inst.p + ⌊t⌋.toNat % inst.p = ⌊t⌋.toNat at hdiv_mod
      rw [Nat.add_mul, one_mul]
      omega
    have hle_t : ((i.val * inst.p : ℕ) : ℝ) ≤ t := by
      have h1 : ((q * inst.p : ℕ) : ℝ) ≤ (⌊t⌋.toNat : ℝ) := Nat.cast_le.mpr hq_mul_le
      have h2 : (⌊t⌋.toNat : ℝ) = (⌊t⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht_nn)
      exact h1.trans (h2 ▸ Int.floor_le t)
    have ht_lt : t < (((i.val + 1) * inst.p : ℕ) : ℝ) := by
      have hnn : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht_nn
      have htn : (⌊t⌋.toNat : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg hnn
      have h1 : ⌊t⌋ + 1 ≤ (((q + 1) * inst.p : ℕ) : ℤ) := by
        rw [← htn]
        exact_mod_cast (by omega : ⌊t⌋.toNat + 1 ≤ (q + 1) * inst.p)
      have h2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
      have h3 : (⌊t⌋ : ℝ) + 1 ≤ (((i.val + 1) * inst.p : ℕ) : ℝ) := by exact_mod_cast h1
      exact h2.trans_le h3
    have hact : S₁.activeJob t = some (mkSlot i).job :=
      (S₁.activeJob_eq_some_iff t (mkSlot i).job).mpr
        ⟨mkSlot i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl, hle_t, ht_lt⟩
    simp [hact]
  refine ⟨A, tSplit, S₁, hA_card ▸ k₀.isLt, hr1_ne, hA_card ▸ hk₀_mem.2, hS₁_jobs, hS₁_feas,
    hrel_notA, hcov⟩

end

end Papers.arxiv_2012_08152
