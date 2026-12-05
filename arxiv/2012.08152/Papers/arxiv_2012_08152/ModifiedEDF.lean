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

public import Papers.arxiv_2012_08152.BLP
public import PaperLib.Optimization.Scheduling.Preemptive.EarliestDeadlineFirst

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.3 Modified EDF for Predetermined Completion Times

Formalization of Section 4.3 of Fomin and Goldengorin, *"An efficient model for the preemptive
single machine scheduling of equal-length jobs"* (`arXiv:2012.08152`), under standard Lean axioms:

- `IsValidTargetCompletions`: pairwise distinct 1-indexed target completion times $C_j \in
  [r_j + p - 1, T]$.
- `modifiedEDFBlocked`: reserved completion slots $\{C_j - 1 \mid j\}$ for the final unit of each
  job.
- `modifiedEDFSucceeds`: reduction predicate testing whether Horn's EDF algorithm schedules the
  remaining $p - 1$ units of each job $j$ within $[r_j - 1, C_j - 1)$ avoiding
  `modifiedEDFBlocked`.
- `modifiedEDFSchedule` and `modifiedEDF_correctness`: exact necessary and sufficient condition
  for the existence of a no-idle unit-slot schedule realizing predetermined completion times
  $(C_1, \dots, C_n)$, together with explicit schedule construction.
-/

namespace Papers.arxiv_2012_08152

open scoped BigOperators

@[expose] public section

/-- Predetermined 1-indexed completion times `C : Fin inst.n → ℕ` are valid when they are pairwise
distinct and lie within `[r_j + p - 1, T]` (`main.tex` lines 421–422). -/
def IsValidTargetCompletions (inst : EqualLengthInstance) (C : Fin inst.n → ℕ) : Prop :=
  Function.Injective C ∧ ∀ j : Fin inst.n, inst.r j + inst.p - 1 ≤ C j ∧ C j ≤ inst.horizon

lemma isValidTargetCompletions_def (inst : EqualLengthInstance) (C : Fin inst.n → ℕ) :
    IsValidTargetCompletions inst C =
      (Function.Injective C ∧ ∀ j : Fin inst.n, inst.r j + inst.p - 1 ≤ C j ∧ C j ≤ inst.horizon) :=
  rfl

@[simp]
lemma isValidTargetCompletions_iff (inst : EqualLengthInstance) (C : Fin inst.n → ℕ) :
    IsValidTargetCompletions inst C ↔
      Function.Injective C ∧ ∀ j : Fin inst.n, inst.r j + inst.p - 1 ≤ C j ∧ C j ≤ inst.horizon :=
  Iff.rfl

/-- Set of 0-indexed completion slots `{C j - 1 | j}` reserved for the final part of each job
(`main.tex` line 421). -/
def modifiedEDFBlocked (inst : EqualLengthInstance) (C : Fin inst.n → ℕ) : Finset ℕ :=
  Finset.univ.image fun j : Fin inst.n ↦ C j - 1

/-- Success predicate of Section 4.3 Modified EDF: target completion times are valid and Horn's
EDF algorithm completes the remaining `p - 1` units of every job `j` within `[r_j - 1, C_j - 1)`
avoiding `modifiedEDFBlocked inst C` (`main.tex` lines 421–422). -/
def modifiedEDFSucceeds (inst : EqualLengthInstance) (C : Fin inst.n → ℕ) : Prop :=
  IsValidTargetCompletions inst C ∧
    PreemptiveScheduling.hornEdfSucceeds (fun j ↦ inst.r j - 1) (fun _ ↦ inst.p - 1)
      (fun j ↦ C j - 1) (modifiedEDFBlocked inst C) inst.horizon

lemma modifiedEDFSucceeds_def (inst : EqualLengthInstance) (C : Fin inst.n → ℕ) :
    modifiedEDFSucceeds inst C =
      (IsValidTargetCompletions inst C ∧
        PreemptiveScheduling.hornEdfSucceeds (fun j ↦ inst.r j - 1) (fun _ ↦ inst.p - 1)
          (fun j ↦ C j - 1) (modifiedEDFBlocked inst C) inst.horizon) :=
  rfl

@[simp]
lemma modifiedEDFSucceeds_iff (inst : EqualLengthInstance) (C : Fin inst.n → ℕ) :
    modifiedEDFSucceeds inst C ↔
      IsValidTargetCompletions inst C ∧
        PreemptiveScheduling.hornEdfSucceeds (fun j ↦ inst.r j - 1) (fun _ ↦ inst.p - 1)
          (fun j ↦ C j - 1) (modifiedEDFBlocked inst C) inst.horizon :=
  Iff.rfl

/-- Schedule constructed by Section 4.3 Modified EDF: assigns `some j` at slot `C j - 1` for each
job `j` and runs `PreemptiveScheduling.hornEdfSchedule` on the unblocked slots (`main.tex` line
421). -/
noncomputable def modifiedEDFSchedule (inst : EqualLengthInstance)
    (C : Fin inst.n → ℕ) (t : Fin inst.horizon) : Option (Fin inst.n) := by
  classical
  exact if h : ∃ j : Fin inst.n, C j - 1 = t.val then
    some (Classical.choose h)
  else
    (PreemptiveScheduling.hornEdfSchedule (fun j ↦ inst.r j - 1) (fun _ ↦ inst.p - 1)
      (fun j ↦ C j - 1) (modifiedEDFBlocked inst C) inst.horizon)[t.val]'(by
        rw [PreemptiveScheduling.hornEdfSchedule_length]; exact t.isLt)

/-- **Correctness of Section 4.3 Modified EDF (`main.tex` lines 419–423)**: a no-idle unit-slot
schedule `f : Fin inst.horizon → Fin inst.n` completing each job `j` at predetermined 1-indexed
slot `C j` exists if and only if `modifiedEDFSucceeds inst C`, and whenever `modifiedEDFSucceeds
inst C` holds, `modifiedEDFSchedule inst C` is everywhere `some` and its extracted schedule
achieves exact processing times `inst.p`, respects release dates, and completes each `j` at
`C j`. -/
theorem modifiedEDF_correctness {inst : EqualLengthInstance} (C : Fin inst.n → ℕ) :
    ((∃ f : Fin inst.horizon → Fin inst.n,
        (∀ j : Fin inst.n, (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card = inst.p) ∧
        (∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1) ∧
        (∀ j : Fin inst.n, noIdleCompletionSlot f j = C j)) ↔
      modifiedEDFSucceeds inst C) ∧
    (modifiedEDFSucceeds inst C →
      ∃ hall : ∀ t : Fin inst.horizon, (modifiedEDFSchedule inst C t).isSome,
        let f : Fin inst.horizon → Fin inst.n := fun t ↦ (modifiedEDFSchedule inst C t).get (hall t)
        (∀ j : Fin inst.n, (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card = inst.p) ∧
        (∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1) ∧
        (∀ j : Fin inst.n, noIdleCompletionSlot f j = C j)) := by
  classical
  have hbackward : modifiedEDFSucceeds inst C →
      ∃ hall : ∀ t : Fin inst.horizon, (modifiedEDFSchedule inst C t).isSome,
        let f : Fin inst.horizon → Fin inst.n := fun t ↦ (modifiedEDFSchedule inst C t).get (hall t)
        (∀ j : Fin inst.n, (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card = inst.p) ∧
        (∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1) ∧
        (∀ j : Fin inst.n, noIdleCompletionSlot f j = C j) := by
    rintro ⟨hvalid, hedf⟩
    have hsound := PreemptiveScheduling.horn_edf_sound (fun j ↦ inst.r j - 1) (fun _ ↦ inst.p - 1)
      (fun j ↦ C j - 1) (modifiedEDFBlocked inst C) inst.horizon hedf
    let edfList := PreemptiveScheduling.hornEdfSchedule (fun j ↦ inst.r j - 1)
      (fun _ ↦ inst.p - 1) (fun j ↦ C j - 1) (modifiedEDFBlocked inst C) inst.horizon
    have hedf_len : edfList.length = inst.horizon :=
      PreemptiveScheduling.hornEdfSchedule_length _ _ _ _ _
    have hC_pos : ∀ j : Fin inst.n, 1 ≤ C j := fun j ↦ by
      have := (hvalid.2 j).1; have := inst.hr j; have := inst.hp; omega
    have hC_lt : ∀ j : Fin inst.n, C j - 1 < inst.horizon := fun j ↦ by
      have := (hvalid.2 j).2; have := hC_pos j; omega
    have hmod_at_C : ∀ j : Fin inst.n,
        modifiedEDFSchedule inst C ⟨C j - 1, hC_lt j⟩ = some j := by
      intro j
      dsimp only [modifiedEDFSchedule]
      have hex : ∃ j' : Fin inst.n, C j' - 1 = C j - 1 := ⟨j, rfl⟩
      rw [dite_eq_left hex]; congr 1
      have hspec := Classical.choose_spec hex
      exact hvalid.1 (by have := hC_pos (Classical.choose hex); have := hC_pos j; omega)
    have hmod_unblocked : ∀ (t : Fin inst.horizon),
        t.val ∉ modifiedEDFBlocked inst C →
          modifiedEDFSchedule inst C t = edfList[t.val]'(by rw [hedf_len]; exact t.isLt) := by
      intro t htB
      dsimp only [modifiedEDFSchedule]
      have hno : ¬ ∃ j' : Fin inst.n, C j' - 1 = t.val := fun ⟨j', hj'⟩ ↦ htB
        (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', hj'⟩)
      rw [dite_eq_right hno]
    have hcard_u : ∀ j : Fin inst.n,
        (Finset.univ.filter fun t : Fin inst.horizon ↦ modifiedEDFSchedule inst C t = some j).card =
          inst.p := by
      intro j
      let tC : Fin inst.horizon := ⟨C j - 1, hC_lt j⟩
      let S_edf := Finset.univ.filter fun t : Fin inst.horizon ↦
        edfList[t.val]'(by rw [hedf_len]; exact t.isLt) = some j
      have hS_edf_card : S_edf.card = inst.p - 1 := by
        have hcnt := hsound.2.1 j
        rw [← card_filter_fin_eq_countP edfList hedf_len
          (fun x ↦ @decide (x = some j) (Classical.propDecidable _))] at hcnt
        simpa [S_edf] using hcnt
      have htC_not_edf : tC ∉ S_edf := by
        simp only [S_edf, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnone := hsound.1 tC.val (by rw [hedf_len]; exact tC.isLt)
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        rw [hnone]; simp
      have hset :
          (Finset.univ.filter fun t : Fin inst.horizon ↦ modifiedEDFSchedule inst C t = some j) =
            insert tC S_edf := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S_edf]
        by_cases htB : t.val ∈ modifiedEDFBlocked inst C
        · rcases Finset.mem_image.mp htB with ⟨j', _, hj'⟩
          have ht_eq : t = ⟨C j' - 1, hC_lt j'⟩ := Fin.ext hj'.symm
          rw [ht_eq, hmod_at_C j']
          have hnone := hsound.1 (C j' - 1) (by rw [hedf_len]; exact hC_lt j')
            (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩)
          rw [hnone]; simp only [Option.some.injEq, reduceCtorEq, or_false]
          have hinj : Function.Injective C := hvalid.1
          refine ⟨fun h ↦ by subst h; rfl, fun h ↦ @hinj j' j ?_⟩
          have hv : C j' - 1 = C j - 1 := congrArg Fin.val h
          have := hC_pos j'; have := hC_pos j; omega
        · rw [hmod_unblocked t htB]
          refine ⟨fun h ↦ Or.inr h, fun h ↦ ?_⟩
          rcases h with rfl | h
          · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) htB
          · exact h
      rw [hset, Finset.card_insert_of_notMem htC_not_edf, hS_edf_card]
      exact Nat.sub_add_cancel inst.hp
    have hall : ∀ t : Fin inst.horizon, (modifiedEDFSchedule inst C t).isSome :=
      all_isSome_of_card_eq_p inst (modifiedEDFSchedule inst C) hcard_u
    refine ⟨hall, ?_⟩
    dsimp only
    let f : Fin inst.horizon → Fin inst.n := fun t ↦ (modifiedEDFSchedule inst C t).get (hall t)
    have hf_eq : ∀ (t : Fin inst.horizon) (j : Fin inst.n),
        f t = j ↔ modifiedEDFSchedule inst C t = some j := fun t j ↦
      ⟨fun h ↦ h ▸ (Option.some_get (hall t)).symm, fun h ↦ by simp [f, h]⟩
    refine ⟨fun j ↦ ?_, fun t ↦ ?_, fun j ↦ ?_⟩
    · have hcongr :
          (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j) =
            Finset.univ.filter fun t : Fin inst.horizon ↦
              modifiedEDFSchedule inst C t = some j := by
        ext t; simp [hf_eq]
      rw [hcongr]; exact hcard_u j
    · have hft : modifiedEDFSchedule inst C t = some (f t) := (hf_eq t (f t)).mp rfl
      change inst.r (f t) ≤ t.val + 1
      by_cases htB : t.val ∈ modifiedEDFBlocked inst C
      · rcases Finset.mem_image.mp htB with ⟨j', _, hj'⟩
        have ht_eq : t = ⟨C j' - 1, hC_lt j'⟩ := Fin.ext hj'.symm
        have hft' : modifiedEDFSchedule inst C ⟨C j' - 1, hC_lt j'⟩ = some (f t) :=
          ht_eq ▸ hft
        rw [hmod_at_C j', Option.some.injEq] at hft'
        rw [← hft']
        have h1 := (hvalid.2 j').1; have hp := inst.hp; omega
      · rw [hmod_unblocked t htB] at hft
        have hwin := (hsound.2.2 t.val (by rw [hedf_len]; exact t.isLt) (f t) hft).1
        dsimp only at hwin; omega
    · let tC : Fin inst.horizon := ⟨C j - 1, hC_lt j⟩
      have hftC : f tC = j := (hf_eq tC j).mpr (hmod_at_C j)
      have hmax : ∀ t' : Fin inst.horizon, f t' = j → t' ≤ tC := by
        intro t' hft'
        have hmod' : modifiedEDFSchedule inst C t' = some j := (hf_eq t' j).mp hft'
        by_cases htB : t'.val ∈ modifiedEDFBlocked inst C
        · rcases Finset.mem_image.mp htB with ⟨j', _, hj'⟩
          have ht'_eq : t' = ⟨C j' - 1, hC_lt j'⟩ := Fin.ext hj'.symm
          rw [ht'_eq, hmod_at_C j', Option.some.injEq] at hmod'
          subst j'; rw [ht'_eq]
        · rw [hmod_unblocked t' htB] at hmod'
          have hlt := (hsound.2.2 t'.val (by rw [hedf_len]; exact t'.isLt) j hmod').2
          dsimp only at hlt; exact Nat.le_of_lt hlt
      rw [noIdleCompletionSlot_eq_of_isGreatest hftC hmax]
      dsimp only [tC]; exact Nat.sub_add_cancel (hC_pos j)
  refine ⟨⟨?_, fun hs ↦ ?_⟩, hbackward⟩
  · rintro ⟨f, hcnt, hr, hcomp⟩
    have hlast_prop : ∀ j : Fin inst.n,
        ∃ tLast : Fin inst.horizon, f tLast = j ∧ C j = tLast.val + 1 ∧
          ∀ t' : Fin inst.horizon, f t' = j → t' ≤ tLast := by
      intro j
      let Sj := Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j
      have hne : Sj.Nonempty := Finset.card_pos.mp (by rw [hcnt j]; exact inst.hp)
      let tLast := Sj.max' hne
      have hftLast : f tLast = j := (Finset.mem_filter.mp (Finset.max'_mem Sj hne)).2
      have hmax : ∀ t' : Fin inst.horizon, f t' = j → t' ≤ tLast :=
        fun t' ht' ↦ Finset.le_max' Sj t' (Finset.mem_filter.mpr ⟨Finset.mem_univ t', ht'⟩)
      exact ⟨tLast, hftLast, hcomp j ▸ noIdleCompletionSlot_eq_of_isGreatest hftLast hmax, hmax⟩
    have hvalid : IsValidTargetCompletions inst C := by
      refine ⟨fun j₁ j₂ heq ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨t₁, hf₁, hc₁, _⟩ := hlast_prop j₁
        obtain ⟨t₂, hf₂, hc₂, _⟩ := hlast_prop j₂
        have ht12 : t₁ = t₂ := Fin.ext (by omega)
        rw [← hf₁, ← hf₂, ht12]
      · obtain ⟨tLast, _, hc, hmax⟩ := hlast_prop j
        have hsub :
            (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j) ⊆
              (Finset.Icc (inst.r j - 1) tLast.val).attach.image fun k ↦
                (⟨k.1, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp k.2).2 tLast.isLt⟩ :
                  Fin inst.horizon) := by
          intro t ht
          have hft : f t = j := (Finset.mem_filter.mp ht).2
          have hle_val : t.val ≤ tLast.val := hmax t hft
          have hrt : inst.r j ≤ t.val + 1 := hft ▸ hr t
          simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
          exact ⟨t.val, by omega, trivial, rfl⟩
        have hcard_le := Finset.card_le_card hsub
        rw [hcnt j] at hcard_le
        have himg_le :
            ((Finset.Icc (inst.r j - 1) tLast.val).attach.image fun k ↦
              (⟨k.1, Nat.lt_of_le_of_lt (Finset.mem_Icc.mp k.2).2 tLast.isLt⟩ :
                Fin inst.horizon)).card ≤ tLast.val + 1 - (inst.r j - 1) := by
          calc
            _ ≤ (Finset.Icc (inst.r j - 1) tLast.val).attach.card := Finset.card_image_le
            _ = (Finset.Icc (inst.r j - 1) tLast.val).card := Finset.card_attach
            _ = tLast.val + 1 - (inst.r j - 1) := Nat.card_Icc _ _
        have hlt_T : tLast.val < inst.horizon := tLast.isLt
        have hrj : 1 ≤ inst.r j := inst.hr j
        have hpj : 1 ≤ inst.p := inst.hp
        omega
    refine ⟨hvalid, ?_⟩
    let u : List (Option (Fin inst.n)) :=
      (List.finRange inst.horizon).map fun t : Fin inst.horizon ↦
        if t.val ∈ modifiedEDFBlocked inst C then none else some (f t)
    have hulen : u.length = inst.horizon := by simp [u]
    refine PreemptiveScheduling.horn_edf_complete (fun j ↦ inst.r j - 1) (fun _ ↦ inst.p - 1)
      (fun j ↦ C j - 1) (modifiedEDFBlocked inst C) inst.horizon
      (fun j ↦ Nat.le_trans (Nat.sub_le _ 1) (hvalid.2 j).2) ⟨u, ?_⟩
    refine ⟨fun t ht hB ↦ by simp [u, hB], fun j ↦ ?_, fun t ht j hj ↦ ?_⟩
    · rw [← card_filter_fin_eq_countP u hulen
        (fun x ↦ @decide (x = some j) (Classical.propDecidable _))]
      have hCj_lt : C j - 1 < inst.horizon := by
        have := (hvalid.2 j).2; have := (hvalid.2 j).1; have := inst.hr j; have := inst.hp; omega
      let tC : Fin inst.horizon := ⟨C j - 1, hCj_lt⟩
      have hset :
          (Finset.univ.filter fun t : Fin inst.horizon ↦
            @decide (u[t.val]'(by rw [hulen]; exact t.isLt) = some j)
              (Classical.propDecidable _)) =
            (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).erase tC := by
        ext t
        simp only [u, List.getElem_map, List.getElem_finRange, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_erase]
        split_ifs with hB
        · simp only [false_iff, not_and]
          intro hne hft
          apply hne
          rcases Finset.mem_image.mp hB with ⟨j', _, hj'⟩
          have hj'_eq : j' = j := by
            obtain ⟨tLast', hf', hc', _⟩ := hlast_prop j'
            have hj'_val : C j' - 1 = t.val := hj'
            have ht_eq : tLast' = t := Fin.ext (by omega)
            rw [← hf', ht_eq, hft]
          subst hj'_eq; exact Fin.ext hj'.symm
        · simp only [Option.some.injEq]
          exact ⟨fun hft ↦ ⟨fun heq ↦ hB (Finset.mem_image.mpr
            ⟨j, Finset.mem_univ j, (congrArg Fin.val heq).symm⟩), hft⟩, fun ⟨_, hft⟩ ↦ hft⟩
      rw [hset, Finset.card_erase_of_mem, hcnt j]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨tLast, hf, hc, _⟩ := hlast_prop j
      have ht_eq : tC = tLast := Fin.ext (by dsimp only [tC]; omega)
      rw [ht_eq, hf]
    · simp only [u, List.getElem_map, List.getElem_finRange] at hj
      split_ifs at hj with hB
      simp only [Option.some.injEq] at hj
      have htT : t < inst.horizon := hulen ▸ ht
      have hr_le : inst.r j ≤ t + 1 := hj ▸ hr ⟨t, htT⟩
      obtain ⟨tLast, _, hc, hmax⟩ := hlast_prop j
      have hle_last : t ≤ tLast.val := hmax ⟨t, htT⟩ hj
      have hne_last : t ≠ C j - 1 := fun heq ↦ hB
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
      have hlt_last : t < tLast.val := Nat.lt_of_le_of_ne hle_last (by omega)
      refine ⟨?_, ?_⟩ <;> dsimp only <;> omega
  · obtain ⟨hall, hcnt, hr, hcomp⟩ := hbackward hs
    exact ⟨fun t ↦ (modifiedEDFSchedule inst C t).get (hall t), hcnt, hr, hcomp⟩

end

end Papers.arxiv_2012_08152
