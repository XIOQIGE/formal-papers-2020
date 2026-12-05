module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxHullDCBridge
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Kinetic Movie Merge Loop & Left/Right Batch Phase Lemmas for Chan (2003)

Defines `mergeMoviesLoopM` and proves the Phase 1 (`batchL`) and Phase 2 (`batchR`) execution
lemmas (`mergePhaseL_run`, `mergePhaseR_run`) together with consecutiveness preservation
(`EventConsec`) and candidate-priority selection (`AllBridgeCandsGe`, `pickEarliestCand_eq_*`).

## Main definitions
* `mergeMoviesLoopM`
* `EventConsec`, `AllBridgeCandsGe`

## Main results
* `eventConsec_of_apply_disjoint`, `applyEvent_preserves_elem`, `applyEvent_preserves_adj`
* `allBridgeCandsGe_of_weak_support`, `pickEarliestCand_eq_evL`, `pickEarliestCand_eq_evR`,
  `pickEarliestCand_eq_done`
* `mergePhaseL_run`, `mergePhaseR_run`
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Kinetic movie merge loop (`mergeMoviesLoopM`) -/

/-- Chan's (2003) deterministic kinetic movie-merge loop: repeatedly picks the earliest active
event among `(mL, mR, br1, br2, br3, br4)`, updates the doubly-linked sub-hulls `(prev, next)`
and bridge endpoints `(u, v)`, and prepends merged-hull events onto `acc` (in reverse
chronological order). Each step costs `1` tick. -/
@[expose] noncomputable def mergeMoviesLoopM (R : Array Point2D) :
    ℕ → Array (Option ℕ) → Array (Option ℕ) → ℕ → ℕ →
    List HullMovieEvent → List HullMovieEvent → List HullMovieEvent →
    TimeM ℕ (List HullMovieEvent × Array (Option ℕ) × Array (Option ℕ))
  | 0, prev, next, _, _, _, _, acc => pure (acc, prev, next)
  | fuel + 1, prev, next, u, v, mL, mR, acc => do
    TimeM.tick 1
    match pickEarliestCand R prev next u v mL mR with
    | .done => pure (acc, prev, next)
    | .evL ev =>
      let (prev', next') := applyEventLinks prev next ev
      let acc' := if ev.c ≤ u then ev :: acc else acc
      mergeMoviesLoopM R fuel prev' next' u v mL.tail mR acc'
    | .evR ev =>
      let (prev', next') := applyEventLinks prev next ev
      let acc' := if v ≤ ev.a then ev :: acc else acc
      mergeMoviesLoopM R fuel prev' next' u v mL mR.tail acc'
    | .br1 u' u0 v0 =>
      mergeMoviesLoopM R fuel prev next u' v mL mR (⟨u', u0, v0, true⟩ :: acc)
    | .br2 u0 u' v0 =>
      mergeMoviesLoopM R fuel prev next u' v mL mR (⟨u0, u', v0, false⟩ :: acc)
    | .br3 u0 v' v0 =>
      mergeMoviesLoopM R fuel prev next u v' mL mR (⟨u0, v', v0, false⟩ :: acc)
    | .br4 u0 v0 v' =>
      mergeMoviesLoopM R fuel prev next u v' mL mR (⟨u0, v0, v', true⟩ :: acc)

/-- `mergeMoviesLoopM` with zero fuel returns `(acc, prev, next)`. -/
theorem mergeMoviesLoopM_zero (R : Array Point2D) (prev next : Array (Option ℕ))
    (u v : ℕ) (mL mR acc : List HullMovieEvent) :
    mergeMoviesLoopM R 0 prev next u v mL mR acc = pure (acc, prev, next) := rfl

/-- One step of `mergeMoviesLoopM` at `fuel + 1`. -/
theorem mergeMoviesLoopM_succ (R : Array Point2D) (fuel : ℕ) (prev next : Array (Option ℕ))
    (u v : ℕ) (mL mR acc : List HullMovieEvent) :
    mergeMoviesLoopM R (fuel + 1) prev next u v mL mR acc = (do
      TimeM.tick 1
      match pickEarliestCand R prev next u v mL mR with
      | .done => pure (acc, prev, next)
      | .evL ev =>
        let (prev', next') := applyEventLinks prev next ev
        let acc' := if ev.c ≤ u then ev :: acc else acc
        mergeMoviesLoopM R fuel prev' next' u v mL.tail mR acc'
      | .evR ev =>
        let (prev', next') := applyEventLinks prev next ev
        let acc' := if v ≤ ev.a then ev :: acc else acc
        mergeMoviesLoopM R fuel prev' next' u v mL mR.tail acc'
      | .br1 u' u0 v0 =>
        mergeMoviesLoopM R fuel prev next u' v mL mR (⟨u', u0, v0, true⟩ :: acc)
      | .br2 u0 u' v0 =>
        mergeMoviesLoopM R fuel prev next u' v mL mR (⟨u0, u', v0, false⟩ :: acc)
      | .br3 u0 v' v0 =>
        mergeMoviesLoopM R fuel prev next u v' mL mR (⟨u0, v', v0, false⟩ :: acc)
      | .br4 u0 v0 v' =>
        mergeMoviesLoopM R fuel prev next u v' mL mR (⟨u0, v0, v', true⟩ :: acc)) := rfl

/-! ### Section 2: Consecutiveness & disjoint-interval preservation -/

/-- `EventConsec H ev` states that `ev` is immediately applicable to `H`:
if `ev.isDel = true`, `[ev.a, ev.b, ev.c]` appear consecutively in `H`;
if `ev.isDel = false`, `[ev.a, ev.c]` appear consecutively in `H`. -/
@[expose] def EventConsec (H : List ℕ) (ev : HullMovieEvent) : Prop :=
  if ev.isDel then
    ∃ k, ∃ _hk : k + 2 < H.length, H[k] = ev.a ∧ H[k + 1] = ev.b ∧ H[k + 2] = ev.c
  else
    ∃ k, ∃ _hk : k + 1 < H.length, H[k] = ev.a ∧ H[k + 1] = ev.c

/-- Characterization of `EventConsec H ev`. -/
theorem eventConsec_iff (H : List ℕ) (ev : HullMovieEvent) :
    EventConsec H ev ↔
      if ev.isDel then
        ∃ k, ∃ _hk : k + 2 < H.length, H[k] = ev.a ∧ H[k + 1] = ev.b ∧ H[k + 2] = ev.c
      else ∃ k, ∃ _hk : k + 1 < H.length, H[k] = ev.a ∧ H[k + 1] = ev.c := Iff.rfl

/-- Applying an event `ev₁` on `(ev₁.a, ev₁.c)` preserves `EventConsec` for any event `ev₂` whose
open interval `(ev₂.a, ev₂.c)` is disjoint from `(ev₁.a, ev₁.c)` (`ev₁.c ≤ ev₂.a ∨ ev₂.c ≤ ev₁.a`).
-/
theorem eventConsec_of_apply_disjoint {H : List ℕ} (hpw : H.Pairwise (· < ·))
    {ev₁ ev₂ : HullMovieEvent} (hc1 : EventConsec H ev₁) (hc2 : EventConsec H ev₂)
    (hdisj : ev₁.c ≤ ev₂.a ∨ ev₂.c ≤ ev₁.a) :
    EventConsec (applyEventToList H ev₁) ev₂ := by
  have hinc := List.pairwise_iff_getElem.mp hpw
  cases hd1 : ev₁.isDel <;> simp only [EventConsec, hd1, ↓reduceIte, Bool.false_eq_true] at hc1
  · -- `ev₁` is an insertion between `H[k₁] = ev₁.a` and `H[k₁ + 1] = ev₁.c`:
    obtain ⟨k₁, hk₁, ha1, hc1'⟩ := hc1
    have hH' : applyEventToList H ev₁ = H.take (k₁ + 1) ++ ev₁.b :: H.drop (k₁ + 1) := by
      simp only [applyEventToList_eq, hd1, Bool.false_eq_true, ↓reduceIte, ← ha1]
      exact insertAfter_at_idx hpw (by omega) ev₁.b
    have htlen : (H.take (k₁ + 1)).length = k₁ + 1 := List.length_take_of_le (by omega)
    have hlen' : (applyEventToList H ev₁).length = H.length + 1 := by
      rw [hH', List.length_append, List.length_cons, htlen, List.length_drop]; omega
    have hgetL : ∀ j (hj : j ≤ k₁),
        (applyEventToList H ev₁)[j]'(by omega) = H[j]'(by omega) := fun j hj ↦ by
      simp only [hH', List.getElem_append_left (show j < (H.take (k₁ + 1)).length by omega),
        List.getElem_take]
    have hgetR : ∀ j (hj1 : k₁ + 1 ≤ j) (hj2 : j < H.length),
        (applyEventToList H ev₁)[j + 1]'(by omega) = H[j]'hj2 := fun j hj1 hj2 ↦ by
      simp only [hH', List.getElem_append_right (show (H.take (k₁ + 1)).length ≤ j + 1 by omega),
        htlen]
      have hstep : (ev₁.b :: H.drop (k₁ + 1))[j + 1 - (k₁ + 1)]'(by simp; omega) =
          (ev₁.b :: H.drop (k₁ + 1))[(j - (k₁ + 1)) + 1]'(by simp; omega) := by congr 1; omega
      rw [hstep, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
    cases hd2 : ev₂.isDel <;> simp only [EventConsec, hd2, ↓reduceIte, Bool.false_eq_true] at hc2 ⊢
    · obtain ⟨k₂, hk₂, ha2, hc2'⟩ := hc2
      rcases hdisj with hle | hle
      · have hk : k₁ + 1 ≤ k₂ := by
          by_contra hlt; have := hinc k₂ (k₁ + 1) (by omega) hk₁ (by omega); omega
        exact ⟨k₂ + 1, by omega, by rw [hgetR k₂ hk (by omega), ha2],
          by rw [hgetR (k₂ + 1) (by omega) hk₂, hc2']⟩
      · have hk : k₂ + 1 ≤ k₁ := by
          by_contra hlt; have := hinc k₁ (k₂ + 1) (by omega) hk₂ (by omega); omega
        exact ⟨k₂, by omega, by rw [hgetL k₂ (by omega), ha2],
          by rw [hgetL (k₂ + 1) hk, hc2']⟩
    · obtain ⟨k₂, hk₂, ha2, hb2, hc2'⟩ := hc2
      rcases hdisj with hle | hle
      · have hk : k₁ + 1 ≤ k₂ := by
          by_contra hlt; have := hinc k₂ (k₁ + 1) (by omega) hk₁ (by omega); omega
        exact ⟨k₂ + 1, by omega, by rw [hgetR k₂ hk (by omega), ha2],
          by rw [hgetR (k₂ + 1) (by omega) (by omega), hb2],
          by rw [hgetR (k₂ + 2) (by omega) hk₂, hc2']⟩
      · have hk : k₂ + 2 ≤ k₁ := by
          by_contra hlt; have := hinc k₁ (k₂ + 2) (by omega) hk₂ (by omega); omega
        exact ⟨k₂, by omega, by rw [hgetL k₂ (by omega), ha2],
          by rw [hgetL (k₂ + 1) (by omega), hb2], by rw [hgetL (k₂ + 2) hk, hc2']⟩
  · -- `ev₁` is a deletion of `H[k₁ + 1] = ev₁.b` between `H[k₁] = ev₁.a` and `H[k₁ + 2] = ev₁.c`:
    obtain ⟨k₁, hk₁, ha1, hb1, hc1'⟩ := hc1
    have hH' : applyEventToList H ev₁ = H.take (k₁ + 1) ++ H.drop (k₁ + 2) := by
      simp only [applyEventToList_eq, hd1, ↓reduceIte, ← hb1]
      exact erase_at_consec hpw hk₁
    have htlen : (H.take (k₁ + 1)).length = k₁ + 1 := List.length_take_of_le (by omega)
    have hlen' : (applyEventToList H ev₁).length = H.length - 1 := by
      rw [hH', List.length_append, htlen, List.length_drop]; omega
    have hgetL : ∀ j (hj : j ≤ k₁),
        (applyEventToList H ev₁)[j]'(by omega) = H[j]'(by omega) := fun j hj ↦ by
      simp only [hH', List.getElem_append_left (show j < (H.take (k₁ + 1)).length by omega),
        List.getElem_take]
    have hgetR : ∀ j (hj1 : k₁ + 2 ≤ j) (hj2 : j < H.length),
        (applyEventToList H ev₁)[j - 1]'(by omega) = H[j]'hj2 := fun j hj1 hj2 ↦ by
      simp only [hH', List.getElem_append_right (show (H.take (k₁ + 1)).length ≤ j - 1 by omega),
        htlen, List.getElem_drop]
      congr 1; omega
    cases hd2 : ev₂.isDel <;> simp only [EventConsec, hd2, ↓reduceIte, Bool.false_eq_true] at hc2 ⊢
    · obtain ⟨k₂, hk₂, ha2, hc2'⟩ := hc2
      rcases hdisj with hle | hle
      · have hk : k₁ + 2 ≤ k₂ := by
          by_contra hlt; have := hinc k₂ (k₁ + 2) (by omega) hk₁ (by omega); omega
        refine ⟨k₂ - 1, by omega, by rw [hgetR k₂ hk (by omega), ha2], ?_⟩
        have h1 : (applyEventToList H ev₁)[k₂ - 1 + 1]'(by omega) =
            (applyEventToList H ev₁)[(k₂ + 1) - 1]'(by omega) := by congr 1; omega
        rw [h1, hgetR (k₂ + 1) (by omega) hk₂, hc2']
      · have hk : k₂ + 1 ≤ k₁ := by
          by_contra hlt; have := hinc k₁ (k₂ + 1) (by omega) hk₂ (by omega); omega
        exact ⟨k₂, by omega, by rw [hgetL k₂ (by omega), ha2],
          by rw [hgetL (k₂ + 1) hk, hc2']⟩
    · obtain ⟨k₂, hk₂, ha2, hb2, hc2'⟩ := hc2
      rcases hdisj with hle | hle
      · have hk : k₁ + 2 ≤ k₂ := by
          by_contra hlt; have := hinc k₂ (k₁ + 2) (by omega) hk₁ (by omega); omega
        refine ⟨k₂ - 1, by omega, by rw [hgetR k₂ hk (by omega), ha2], ?_, ?_⟩
        · have h1 : (applyEventToList H ev₁)[k₂ - 1 + 1]'(by omega) =
              (applyEventToList H ev₁)[(k₂ + 1) - 1]'(by omega) := by congr 1; omega
          rw [h1, hgetR (k₂ + 1) (by omega) (by omega), hb2]
        · have h2 : (applyEventToList H ev₁)[k₂ - 1 + 2]'(by omega) =
              (applyEventToList H ev₁)[(k₂ + 2) - 1]'(by omega) := by congr 1; omega
          rw [h2, hgetR (k₂ + 2) (by omega) hk₂, hc2']
      · have hk : k₂ + 2 ≤ k₁ := by
          by_contra hlt; have := hinc k₁ (k₂ + 2) (by omega) hk₂ (by omega); omega
        exact ⟨k₂, by omega, by rw [hgetL k₂ (by omega), ha2],
          by rw [hgetL (k₂ + 1) (by omega), hb2], by rw [hgetL (k₂ + 2) hk, hc2']⟩

/-- Applying a consecutive event `ev` whose middle vertex `ev.b ≠ H[iu]` preserves `H[iu]` at an
updated index `iu'`, and cleanly relates `.take (iu' + 1)` and `.drop iu'` according to whether
`ev.c ≤ H[iu]` or `H[iu] ≤ ev.a`. -/
theorem applyEvent_preserves_elem {H : List ℕ} (hpw : H.Pairwise (· < ·))
    {ev : HullMovieEvent} (hc : EventConsec H ev) {iu : ℕ} (hiu : iu < H.length)
    (hne : H[iu] ≠ ev.b) :
    let H' := applyEventToList H ev
    ∃ iu', ∃ hiu' : iu' < H'.length,
      H'[iu'] = H[iu] ∧
      ((ev.c ≤ H[iu] ∧
          H'.take (iu' + 1) = applyEventToList (H.take (iu + 1)) ev ∧
          H'.drop iu' = H.drop iu) ∨
        (H[iu] ≤ ev.a ∧ ¬(ev.c ≤ H[iu]) ∧
          H'.take (iu' + 1) = H.take (iu + 1) ∧
          H'.drop iu' = applyEventToList (H.drop iu) ev)) := by
  have hinc := List.pairwise_iff_getElem.mp hpw
  cases hd : ev.isDel <;> simp only [EventConsec, hd, ↓reduceIte, Bool.false_eq_true] at hc
  · obtain ⟨k, hk, ha, hc'⟩ := hc
    have hlt_ac : ev.a < ev.c := by rw [← ha, ← hc']; exact hinc k (k + 1) (by omega) hk (by omega)
    by_cases hle : k + 1 ≤ iu
    · have hci : ev.c ≤ H[iu] := by
        rw [← hc']
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (hinc (k + 1) iu hk hiu hlt).le
      have h1 := applyEvent_take_ins_left hpw hle hiu ev.b
      have h2 := applyEvent_drop_ins_left hpw hle hiu ev.b
      refine ⟨iu + 1, ?_, ?_, Or.inl ⟨hci, ?_, ?_⟩⟩
      · simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte, ← ha]; exact h1.1
      · simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte, ← ha]; exact h1.2.1
      · simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte, ← ha]; exact h1.2.2
      · simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte, ← ha]; exact h2.2.2
    · have hle' : iu ≤ k := by omega
      have hia : H[iu] ≤ ev.a := by
        rw [← ha]
        rcases eq_or_lt_of_le hle' with rfl | hlt
        · exact le_rfl
        · exact (hinc iu k hiu (by omega) hlt).le
      have h1 := applyEvent_take_ins_right hpw hle' hk ev.b
      have h2 := applyEvent_drop_ins_right hpw hle' hk ev.b
      refine ⟨iu, ?_, ?_, Or.inr ⟨hia, by omega, ?_, ?_⟩⟩
      · simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte, ← ha]; exact h1.1
      · simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte, ← ha]; exact h1.2.1
      · simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte, ← ha]; exact h1.2.2
      · simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte, ← ha]; exact h2.2.2
  · obtain ⟨k, hk, ha, hb, hc'⟩ := hc
    have hlt_ac : ev.a < ev.c := by rw [← ha, ← hc']; exact hinc k (k + 2) (by omega) hk (by omega)
    have hne_idx : iu ≠ k + 1 := fun h ↦ hne (by subst h; exact hb)
    by_cases hle : k + 2 ≤ iu
    · have hci : ev.c ≤ H[iu] := by
        rw [← hc']
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (hinc (k + 2) iu hk hiu hlt).le
      have h1 := applyEvent_take_del_left hpw hle hiu
      have h2 := applyEvent_drop_del_left hpw hle hiu
      refine ⟨iu - 1, ?_, ?_, Or.inl ⟨hci, ?_, ?_⟩⟩
      · simp only [applyEventToList_eq, hd, ↓reduceIte, ← hb]; exact h1.1
      · simp only [applyEventToList_eq, hd, ↓reduceIte, ← hb]; exact h1.2.1
      · simp only [applyEventToList_eq, hd, ↓reduceIte, ← hb, show iu - 1 + 1 = iu by omega]
        exact h1.2.2
      · simp only [applyEventToList_eq, hd, ↓reduceIte, ← hb]; exact h2.2.2
    · have hle' : iu ≤ k := by omega
      have hia : H[iu] ≤ ev.a := by
        rw [← ha]
        rcases eq_or_lt_of_le hle' with rfl | hlt
        · exact le_rfl
        · exact (hinc iu k hiu (by omega) hlt).le
      have h1 := applyEvent_take_del_right hpw hle' hk
      have h2 := applyEvent_drop_del_right hpw hle' hk
      refine ⟨iu, ?_, ?_, Or.inr ⟨hia, by omega, ?_, ?_⟩⟩
      · simp only [applyEventToList_eq, hd, ↓reduceIte, ← hb]; exact h1.1
      · simp only [applyEventToList_eq, hd, ↓reduceIte, ← hb]; exact h1.2.1
      · simp only [applyEventToList_eq, hd, ↓reduceIte, ← hb]; exact h1.2.2
      · simp only [applyEventToList_eq, hd, ↓reduceIte, ← hb]; exact h2.2.2

/-- Applying a consecutive event `ev` on `H` preserves the immediate left or right neighbor `w`
of `u = H[iu]` whenever `ev` does not delete `u` or `w` and does not insert strictly between `u`
and `w`. -/
theorem applyEvent_preserves_adj {H : List ℕ} (hpw : H.Pairwise (· < ·))
    {ev : HullMovieEvent} (hc : EventConsec H ev)
    {j : ℕ} (hj : j + 1 < H.length)
    (hno_del : ev.isDel = true → ev.b ≠ H[j] ∧ ev.b ≠ H[j + 1])
    (hno_ins : ev.isDel = false → ¬(ev.a = H[j] ∧ ev.c = H[j + 1])) :
    let H' := applyEventToList H ev
    ∃ j', ∃ hj' : j' + 1 < H'.length, H'[j'] = H[j] ∧ H'[j' + 1] = H[j + 1] := by
  have hinc := List.pairwise_iff_getElem.mp hpw
  cases hd : ev.isDel <;> simp only [EventConsec, hd, ↓reduceIte, Bool.false_eq_true] at hc
  · obtain ⟨k, hk, ha, hc'⟩ := hc
    have hkne : k ≠ j := fun h ↦ hno_ins hd ⟨by subst h; exact ha.symm, by subst h; exact hc'.symm⟩
    have hH' : applyEventToList H ev = H.take (k + 1) ++ ev.b :: H.drop (k + 1) := by
      simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte, ← ha]
      exact insertAfter_at_idx hpw (by omega) ev.b
    have htlen : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
    have hlen' : (applyEventToList H ev).length = H.length + 1 := by
      rw [hH', List.length_append, List.length_cons, htlen, List.length_drop]; omega
    by_cases hlt : k < j
    · refine ⟨j + 1, by omega, ?_, ?_⟩
      · simp only [hH', List.getElem_append_right (show (H.take (k + 1)).length ≤ j + 1 by omega),
          htlen]
        have hs : (ev.b :: H.drop (k + 1))[j + 1 - (k + 1)]'(by simp; omega) =
            (ev.b :: H.drop (k + 1))[(j - (k + 1)) + 1]'(by simp; omega) := by congr 1; omega
        rw [hs, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
      · simp only [hH', List.getElem_append_right (show (H.take (k + 1)).length ≤ j + 2 by omega),
          htlen]
        have hs : (ev.b :: H.drop (k + 1))[j + 1 + 1 - (k + 1)]'(by simp; omega) =
            (ev.b :: H.drop (k + 1))[(j + 1 - (k + 1)) + 1]'(by simp; omega) := by congr 1; omega
        rw [hs, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
    · have hj1 : j + 1 ≤ k := by omega
      refine ⟨j, by omega, ?_, ?_⟩
      · simp only [hH', List.getElem_append_left (show j < (H.take (k + 1)).length by omega),
          List.getElem_take]
      · simp only [hH', List.getElem_append_left (show j + 1 < (H.take (k + 1)).length by omega),
          List.getElem_take]
  · obtain ⟨k, hk, ha, hb, hc'⟩ := hc
    have hnd := hno_del hd
    have hne1 : k + 1 ≠ j := fun h ↦ hnd.1 (by subst h; exact hb.symm)
    have hne2 : k + 1 ≠ j + 1 := fun h ↦ hnd.2 (by
      have hkj : k = j := by omega
      subst hkj; exact hb.symm)
    have hH' : applyEventToList H ev = H.take (k + 1) ++ H.drop (k + 2) := by
      simp only [applyEventToList_eq, hd, ↓reduceIte, ← hb]
      exact erase_at_consec hpw hk
    have htlen : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
    have hlen' : (applyEventToList H ev).length = H.length - 1 := by
      rw [hH', List.length_append, htlen, List.length_drop]; omega
    by_cases hlt : k + 1 < j
    · refine ⟨j - 1, by omega, ?_, ?_⟩
      · simp only [hH', List.getElem_append_right (show (H.take (k + 1)).length ≤ j - 1 by omega),
          htlen, List.getElem_drop]; congr 1; omega
      · simp only [hH', List.getElem_append_right (show (H.take (k + 1)).length ≤ j - 1 + 1 by
          omega), htlen, List.getElem_drop]; congr 1; omega
    · have hj1 : j + 1 ≤ k := by omega
      refine ⟨j, by omega, ?_, ?_⟩
      · simp only [hH', List.getElem_append_left (show j < (H.take (k + 1)).length by omega),
          List.getElem_take]
      · simp only [hH', List.getElem_append_left (show j + 1 < (H.take (k + 1)).length by omega),
          List.getElem_take]

/-! ### Section 3: Candidate bounds from weak bridge support & `pickEarliestCand` lemmas -/

/-- All currently active bridge candidates around `(u, v)` in `(prev, next)` are well-ordered
triples inside `R` with `time3 ≥ tstar`. -/
@[expose] def AllBridgeCandsGe (ε₁ ε₂ : ℝ) (R : Array Point2D)
    (prev next : Array (Option ℕ)) (u v : ℕ) (tstar : ℝ) : Prop :=
  (∀ u', prev[u]! = some u' → lexPos2Bool (cross2DMax R[u']! R[u]! R[v]!) = true →
    u' < u ∧ u < v ∧ v < R.size ∧ tstar ≤ time3 ε₁ ε₂ R[u']! R[u]! R[v]!) ∧
  (∀ u', next[u]! = some u' → lexPos2Bool (cross2DMax R[u]! R[u']! R[v]!) = false →
    u < u' ∧ u' < v ∧ v < R.size ∧ tstar ≤ time3 ε₁ ε₂ R[u]! R[u']! R[v]!) ∧
  (∀ v', prev[v]! = some v' → lexPos2Bool (cross2DMax R[u]! R[v']! R[v]!) = false →
    u < v' ∧ v' < v ∧ v < R.size ∧ tstar ≤ time3 ε₁ ε₂ R[u]! R[v']! R[v]!) ∧
  (∀ v', next[v]! = some v' → lexPos2Bool (cross2DMax R[u]! R[v]! R[v']!) = true →
    u < v ∧ v < v' ∧ v' < R.size ∧ tstar ≤ time3 ε₁ ε₂ R[u]! R[v]! R[v']!)

/-- Whenever `(u, v)` weakly supports ALL of `L ∪ S_R` at time `tstar`, EVERY active bridge
candidate around `(u, v)` in ANY linked sub-hulls `H_L ⊆ L`, `H_R ⊆ S_R` automatically has
`time3 ≥ tstar`! -/
theorem allBridgeCandsGe_of_weak_support {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {prev next : Array (Option ℕ)} {lo mid hi : ℕ} {L S_R : Finset ℕ} {H_L H_R : List ℕ}
    {iu iv : ℕ} {tstar : ℝ}
    (hhi : hi ≤ R.size)
    (hL_sub : ∀ x ∈ H_L, x ∈ L) (hR_sub : ∀ x ∈ H_R, x ∈ S_R)
    (hLL : IsLinkedList prev next lo mid H_L) (hLR : IsLinkedList prev next mid hi H_R)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (hiu : iu < H_L.length) (hiv : iv < H_R.length)
    (hweak : ∀ m ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[H_L[iu]]! tstar)
      (projT ε₁ ε₂ R[H_R[iv]]! tstar) (projT ε₁ ε₂ R[m]! tstar)) :
    AllBridgeCandsGe ε₁ ε₂ R prev next H_L[iu] H_R[iv] tstar := by
  set u := H_L[iu]; set v := H_R[iv]
  have hu_bd := hLL.2.2.1 u (List.getElem_mem hiu)
  have hv_bd := hLR.2.2.1 v (List.getElem_mem hiv)
  have huv : u < v := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u' hp hact
    rw [hLL.2.2.2.1 iu hiu] at hp
    split_ifs at hp with h0
    have hu'_eq : H_L[iu - 1] = u' := Option.some.inj hp
    have hu'_lt : u' < u := by
      rw [← hu'_eq]; exact List.pairwise_iff_getElem.mp hLL.1 (iu - 1) iu (by omega) hiu (by omega)
    have hu'_mem : u' ∈ L := hL_sub u' (hu'_eq ▸ List.getElem_mem (by omega))
    have hDpos : 0 < cross2D (dual2DEps ε₁ R[u']!) (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) :=
      (h2D u' u v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.mpr
        ((lexPos2Bool_eq_true _).mp hact)
    have hge := hweak u' (Finset.mem_union_left _ hu'_mem)
    have hcyc : cross2D (projT ε₁ ε₂ R[u']! tstar) (projT ε₁ ε₂ R[u]! tstar)
        (projT ε₁ ε₂ R[v]! tstar) = cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
          (projT ε₁ ε₂ R[u']! tstar) := by simp only [cross2D_eq]; ring
    rw [← hcyc, cross2D_projT] at hge
    exact ⟨hu'_lt, huv, by omega, by rw [time3_eq, le_div_iff₀ hDpos]; linarith⟩
  · intro u' hn hact
    rw [hLL.2.2.2.2 iu hiu] at hn
    split_ifs at hn with h1
    have hu'_eq : H_L[iu + 1] = u' := Option.some.inj hn
    have hu'_gt : u < u' := by
      rw [← hu'_eq]; exact List.pairwise_iff_getElem.mp hLL.1 iu (iu + 1) hiu h1 (by omega)
    have hu'_bd := hLL.2.2.1 u' (hu'_eq ▸ List.getElem_mem h1)
    have hu'_mem : u' ∈ L := hL_sub u' (hu'_eq ▸ List.getElem_mem h1)
    have hD := h2D u u' v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[u']!) (dual2DEps ε₁ R[v]!) < 0 := by
      have hnp : ¬lexPos2 (cross2DMax R[u]! R[u']! R[v]!) := fun h ↦ by
        have := (lexPos2Bool_eq_true _).mpr h; rw [hact] at this; exact Bool.false_ne_true this
      exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
    have hge := hweak u' (Finset.mem_union_left _ hu'_mem)
    have hanti : cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[u']! tstar)
        (projT ε₁ ε₂ R[v]! tstar) = -cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
          (projT ε₁ ε₂ R[u']! tstar) := by simp only [cross2D_eq]; ring
    have hle : cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[u']! tstar)
        (projT ε₁ ε₂ R[v]! tstar) ≤ 0 := by linarith
    rw [cross2D_projT] at hle
    exact ⟨hu'_gt, by omega, by omega, by rw [time3_eq, le_div_iff_of_neg hDneg]; linarith⟩
  · intro v' hp hact
    rw [hLR.2.2.2.1 iv hiv] at hp
    split_ifs at hp with h0
    have hv'_eq : H_R[iv - 1] = v' := Option.some.inj hp
    have hv'_lt : v' < v := by
      rw [← hv'_eq]; exact List.pairwise_iff_getElem.mp hLR.1 (iv - 1) iv (by omega) hiv (by omega)
    have hv'_bd := hLR.2.2.1 v' (hv'_eq ▸ List.getElem_mem (by omega))
    have hv'_mem : v' ∈ S_R := hR_sub v' (hv'_eq ▸ List.getElem_mem (by omega))
    have hD := h2D u v' v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v']!) (dual2DEps ε₁ R[v]!) < 0 := by
      have hnp : ¬lexPos2 (cross2DMax R[u]! R[v']! R[v]!) := fun h ↦ by
        have := (lexPos2Bool_eq_true _).mpr h; rw [hact] at this; exact Bool.false_ne_true this
      exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
    have hge := hweak v' (Finset.mem_union_right _ hv'_mem)
    have hanti : cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v']! tstar)
        (projT ε₁ ε₂ R[v]! tstar) = -cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
          (projT ε₁ ε₂ R[v']! tstar) := by simp only [cross2D_eq]; ring
    have hle : cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v']! tstar)
        (projT ε₁ ε₂ R[v]! tstar) ≤ 0 := by linarith
    rw [cross2D_projT] at hle
    exact ⟨by omega, hv'_lt, by omega, by rw [time3_eq, le_div_iff_of_neg hDneg]; linarith⟩
  · intro v' hn hact
    rw [hLR.2.2.2.2 iv hiv] at hn
    split_ifs at hn with h1
    have hv'_eq : H_R[iv + 1] = v' := Option.some.inj hn
    have hv'_gt : v < v' := by
      rw [← hv'_eq]; exact List.pairwise_iff_getElem.mp hLR.1 iv (iv + 1) hiv h1 (by omega)
    have hv'_bd := hLR.2.2.1 v' (hv'_eq ▸ List.getElem_mem h1)
    have hv'_mem : v' ∈ S_R := hR_sub v' (hv'_eq ▸ List.getElem_mem h1)
    have hDpos : 0 < cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) (dual2DEps ε₁ R[v']!) :=
      (h2D u v v' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.mpr
        ((lexPos2Bool_eq_true _).mp hact)
    have hge := hweak v' (Finset.mem_union_right _ hv'_mem)
    rw [cross2D_projT] at hge
    exact ⟨huv, hv'_gt, by omega, by rw [time3_eq, le_div_iff₀ hDpos]; linarith⟩

/-- Chain reduction for 6-way `betterCand` folds, matching arbitrary `match`-splitter terms in the
goal without syntactic matcher duplication. -/
theorem betterCand_fold6_eq {R : Array Point2D}
    {c0 c1 c2 c3 c4 c5 r1 r2 r3 r4 r5 : Option (MergeAction × (ℕ × ℕ × ℕ))}
    (h1 : betterCand R c0 c1 = r1) (h2 : betterCand R r1 c2 = r2)
    (h3 : betterCand R r2 c3 = r3) (h4 : betterCand R r3 c4 = r4)
    (h5 : betterCand R r4 c5 = r5) :
    betterCand R (betterCand R (betterCand R (betterCand R (betterCand R c0 c1) c2) c3) c4) c5 =
      r5 := by
  rw [h1, h2, h3, h4, h5]

/-- Priority-0 selection: when `mL = ev :: rest` has `time3 = tstar`, the head of `mR` (if any)
has `time3 ≥ tstar`, and all active bridge candidates have `time3 ≥ tstar`, `pickEarliestCand`
selects `.evL ev`. -/
theorem pickEarliestCand_eq_evL {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {prev next : Array (Option ℕ)} {u v : ℕ} {ev : HullMovieEvent}
    {rest mR : List HullMovieEvent} {tstar : ℝ}
    (hTime : ∀ a b c d e f, a < R.size → b < R.size → c < R.size → d < R.size → e < R.size →
      f < R.size → a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      (time3LtBool R a b c d e f = true ↔
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]!))
    (hev_ok : ev.a < ev.b ∧ ev.b < ev.c ∧ ev.c < R.size)
    (hev_t : time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! = tstar)
    (hmR : ∀ e, mR.head? = some e →
      e.a < e.b ∧ e.b < e.c ∧ e.c < R.size ∧ tstar ≤ time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!)
    (hBr : AllBridgeCandsGe ε₁ ε₂ R prev next u v tstar) :
    pickEarliestCand R prev next u v (ev :: rest) mR = .evL ev := by
  obtain ⟨hev1, hev2, hev3⟩ := hev_ok
  rw [pickEarliestCand_eq]
  dsimp only
  have hb : (MergeAction.evL ev, (ev.a, ev.b, ev.c)).2.1 < R.size ∧
      (MergeAction.evL ev, (ev.a, ev.b, ev.c)).2.2.1 < R.size ∧
      (MergeAction.evL ev, (ev.a, ev.b, ev.c)).2.2.2 < R.size ∧
      (MergeAction.evL ev, (ev.a, ev.b, ev.c)).2.1 <
        (MergeAction.evL ev, (ev.a, ev.b, ev.c)).2.2.1 ∧
      (MergeAction.evL ev, (ev.a, ev.b, ev.c)).2.2.1 <
        (MergeAction.evL ev, (ev.a, ev.b, ev.c)).2.2.2 := by
    dsimp only; exact ⟨by omega, by omega, hev3, hev1, hev2⟩
  set w := some (MergeAction.evL ev, (ev.a, ev.b, ev.c))
  rw [betterCand_fold6_eq (r1 := w) (r2 := w) (r3 := w) (r4 := w) (r5 := w)]
  · apply betterCand_keep hTime hb
    intro x hx; cases mR with
    | nil => simp at hx
    | cons e es =>
      simp only [Option.some.injEq] at hx; subst hx
      obtain ⟨h1, h2, h3, h4⟩ := hmR e rfl
      dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [hev_t]; exact h4⟩
  · apply betterCand_keep hTime hb
    intro x hx; cases hp : prev[u]! with
    | none => rw [hp] at hx; simp at hx
    | some u' =>
      rw [hp] at hx; dsimp only at hx; split_ifs at hx with ha
      simp only [Option.some.injEq] at hx; subst hx
      obtain ⟨h1, h2, h3, h4⟩ := hBr.1 u' hp ha
      dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [hev_t]; exact h4⟩
  · apply betterCand_keep hTime hb
    intro x hx; cases hn : next[u]! with
    | none => rw [hn] at hx; simp at hx
    | some u' =>
      rw [hn] at hx; dsimp only at hx; split_ifs at hx with ha
      simp only [Option.some.injEq] at hx; subst hx
      obtain ⟨h1, h2, h3, h4⟩ := hBr.2.1 u' hn (Bool.eq_false_of_not_eq_true (by simpa using ha))
      dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [hev_t]; exact h4⟩
  · apply betterCand_keep hTime hb
    intro x hx; cases hp : prev[v]! with
    | none => rw [hp] at hx; simp at hx
    | some v' =>
      rw [hp] at hx; dsimp only at hx; split_ifs at hx with ha
      simp only [Option.some.injEq] at hx; subst hx
      obtain ⟨h1, h2, h3, h4⟩ := hBr.2.2.1 v' hp (Bool.eq_false_of_not_eq_true (by simpa using ha))
      dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [hev_t]; exact h4⟩
  · apply betterCand_keep hTime hb
    intro x hx; cases hn : next[v]! with
    | none => rw [hn] at hx; simp at hx
    | some v' =>
      rw [hn] at hx; dsimp only at hx; split_ifs at hx with ha
      simp only [Option.some.injEq] at hx; subst hx
      obtain ⟨h1, h2, h3, h4⟩ := hBr.2.2.2 v' hn ha
      dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [hev_t]; exact h4⟩

/-- Priority-1 selection: when the head of `mL` (if any) has `time3 > tstar`, `mR = ev :: rest`
has `time3 = tstar`, and all active bridge candidates have `time3 ≥ tstar`, `pickEarliestCand`
selects `.evR ev`. -/
theorem pickEarliestCand_eq_evR {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {prev next : Array (Option ℕ)} {u v : ℕ} {ev : HullMovieEvent}
    {mL rest : List HullMovieEvent} {tstar : ℝ}
    (hTime : ∀ a b c d e f, a < R.size → b < R.size → c < R.size → d < R.size → e < R.size →
      f < R.size → a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      (time3LtBool R a b c d e f = true ↔
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]!))
    (hmL : ∀ e, mL.head? = some e →
      e.a < e.b ∧ e.b < e.c ∧ e.c < R.size ∧ tstar < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!)
    (hev_ok : ev.a < ev.b ∧ ev.b < ev.c ∧ ev.c < R.size)
    (hev_t : time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! = tstar)
    (hBr : AllBridgeCandsGe ε₁ ε₂ R prev next u v tstar) :
    pickEarliestCand R prev next u v mL (ev :: rest) = .evR ev := by
  obtain ⟨hev1, hev2, hev3⟩ := hev_ok
  rw [pickEarliestCand_eq]
  dsimp only
  have hc : (MergeAction.evR ev, (ev.a, ev.b, ev.c)).2.1 < R.size ∧
      (MergeAction.evR ev, (ev.a, ev.b, ev.c)).2.2.1 < R.size ∧
      (MergeAction.evR ev, (ev.a, ev.b, ev.c)).2.2.2 < R.size ∧
      (MergeAction.evR ev, (ev.a, ev.b, ev.c)).2.1 <
        (MergeAction.evR ev, (ev.a, ev.b, ev.c)).2.2.1 ∧
      (MergeAction.evR ev, (ev.a, ev.b, ev.c)).2.2.1 <
        (MergeAction.evR ev, (ev.a, ev.b, ev.c)).2.2.2 := by
    dsimp only; exact ⟨by omega, by omega, hev3, hev1, hev2⟩
  set w := some (MergeAction.evR ev, (ev.a, ev.b, ev.c))
  rw [betterCand_fold6_eq (r1 := w) (r2 := w) (r3 := w) (r4 := w) (r5 := w)]
  · apply betterCand_take hTime hc
    intro x hx; cases mL with
    | nil => simp at hx
    | cons e es =>
      simp only [Option.some.injEq] at hx; subst hx
      obtain ⟨h1, h2, h3, h4⟩ := hmL e rfl
      dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [hev_t]; exact h4⟩
  · apply betterCand_keep hTime hc
    intro x hx; cases hp : prev[u]! with
    | none => rw [hp] at hx; simp at hx
    | some u' =>
      rw [hp] at hx; dsimp only at hx; split_ifs at hx with ha
      simp only [Option.some.injEq] at hx; subst hx
      obtain ⟨h1, h2, h3, h4⟩ := hBr.1 u' hp ha
      dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [hev_t]; exact h4⟩
  · apply betterCand_keep hTime hc
    intro x hx; cases hn : next[u]! with
    | none => rw [hn] at hx; simp at hx
    | some u' =>
      rw [hn] at hx; dsimp only at hx; split_ifs at hx with ha
      simp only [Option.some.injEq] at hx; subst hx
      obtain ⟨h1, h2, h3, h4⟩ := hBr.2.1 u' hn (Bool.eq_false_of_not_eq_true (by simpa using ha))
      dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [hev_t]; exact h4⟩
  · apply betterCand_keep hTime hc
    intro x hx; cases hp : prev[v]! with
    | none => rw [hp] at hx; simp at hx
    | some v' =>
      rw [hp] at hx; dsimp only at hx; split_ifs at hx with ha
      simp only [Option.some.injEq] at hx; subst hx
      obtain ⟨h1, h2, h3, h4⟩ := hBr.2.2.1 v' hp (Bool.eq_false_of_not_eq_true (by simpa using ha))
      dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [hev_t]; exact h4⟩
  · apply betterCand_keep hTime hc
    intro x hx; cases hn : next[v]! with
    | none => rw [hn] at hx; simp at hx
    | some v' =>
      rw [hn] at hx; dsimp only at hx; split_ifs at hx with ha
      simp only [Option.some.injEq] at hx; subst hx
      obtain ⟨h1, h2, h3, h4⟩ := hBr.2.2.2 v' hn ha
      dsimp only; exact ⟨by omega, by omega, h3, h1, h2, by rw [hev_t]; exact h4⟩

/-- When all 6 candidates are empty (`mL = []`, `mR = []`, and no bridge candidate is active),
`pickEarliestCand` returns `.done`. -/
theorem pickEarliestCand_eq_done {R : Array Point2D} {prev next : Array (Option ℕ)} {u v : ℕ}
    (h1 : ∀ u', prev[u]! = some u' → lexPos2Bool (cross2DMax R[u']! R[u]! R[v]!) = false)
    (h2 : ∀ u', next[u]! = some u' → lexPos2Bool (cross2DMax R[u]! R[u']! R[v]!) = true)
    (h3 : ∀ v', prev[v]! = some v' → lexPos2Bool (cross2DMax R[u]! R[v']! R[v]!) = true)
    (h4 : ∀ v', next[v]! = some v' → lexPos2Bool (cross2DMax R[u]! R[v]! R[v']!) = false) :
    pickEarliestCand R prev next u v [] [] = .done := by
  rw [pickEarliestCand_eq]
  dsimp only
  rw [betterCand_fold6_eq (r1 := none) (r2 := none) (r3 := none) (r4 := none) (r5 := none)]
  · rfl
  · cases hp : prev[u]! with
    | none => rfl
    | some u' => simp [betterCand_eq, h1 u' hp]
  · cases hn : next[u]! with
    | none => rfl
    | some u' => simp [betterCand_eq, h2 u' hn]
  · cases hp : prev[v]! with
    | none => rfl
    | some v' => simp [betterCand_eq, h3 v' hp]
  · cases hn : next[v]! with
    | none => rfl
    | some v' => simp [betterCand_eq, h4 v' hn]

/-! ### Section 4: Phase 1 (`batchL`) and Phase 2 (`batchR`) execution lemmas -/

private theorem isLinkedList_congr {prev next prev' next' : Array (Option ℕ)} {lo hi : ℕ}
    {H : List ℕ} (hLL : IsLinkedList prev next lo hi H)
    (hp : ∀ x, lo ≤ x → x < hi → prev'[x]! = prev[x]!)
    (hn : ∀ x, lo ≤ x → x < hi → next'[x]! = next[x]!) :
    IsLinkedList prev' next' lo hi H :=
  ⟨hLL.1, hLL.2.1, hLL.2.2.1,
    fun i hi' ↦ by
      have hb := hLL.2.2.1 H[i] (List.getElem_mem hi')
      rw [hp H[i] hb.1 hb.2]; exact hLL.2.2.2.1 i hi',
    fun i hi' ↦ by
      have hb := hLL.2.2.1 H[i] (List.getElem_mem hi')
      rw [hn H[i] hb.1 hb.2]; exact hLL.2.2.2.2 i hi'⟩

/-- **Phase 1 (`mergePhaseL_run`)**: Consuming all events `batchL` at time `tstar` from `mL = batchL
++ mL'` consumes `batchL.length` ticks and fuel, updates `H_L` to `batchL.foldl applyEventToList
H_L`, leaves `H_R` and `(u, v)` untouched, preserves every collinear immediate neighbor of `u`, and
emits exactly the events `ev ∈ batchL` with `ev.c ≤ u` (each valid on `L ∪ S_R` with `ev.c < mid`).
-/
theorem mergePhaseL_run {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {lo mid hi : ℕ} {L S_R : Finset ℕ} {tstar : ℝ}
    (hchain : IsMaximalChain R.toList) (hhi : hi ≤ R.size)
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hL_bd : ∀ m ∈ L, lo ≤ m ∧ m < mid) (hR_bd : ∀ m ∈ S_R, mid ≤ m ∧ m < hi)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    (hTime : ∀ a b c d e f, a < R.size → b < R.size → c < R.size → d < R.size → e < R.size →
      f < R.size → a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      (time3LtBool R a b c d e f = true ↔
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]!))
    {H_R : List ℕ} (hR_sub : ∀ x ∈ H_R, x ∈ S_R)
    {iv : ℕ} (hiv : iv < H_R.length)
    {mL' mR : List HullMovieEvent}
    (hmR : ∀ e, mR.head? = some e →
      e.a < e.b ∧ e.b < e.c ∧ e.c < R.size ∧ tstar ≤ time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!)
    {u : ℕ} (huL : u ∈ L)
    (hweak : ∀ m ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[u]! tstar)
      (projT ε₁ ε₂ R[H_R[iv]]! tstar) (projT ε₁ ε₂ R[m]! tstar)) :
    ∀ (batchL : List HullMovieEvent) (fuel : ℕ) (prev next : Array (Option ℕ))
      (H_L : List ℕ) (iu : ℕ) (acc : List HullMovieEvent),
      batchL.length ≤ fuel →
      prev.size = R.size → next.size = R.size →
      IsLinkedList prev next lo mid H_L →
      IsLinkedList prev next mid hi H_R →
      (∀ x ∈ H_L, x ∈ L) →
      (hiu : iu < H_L.length) → H_L[iu] = u →
      (∀ ev ∈ batchL, ValidLowerHullFaceOn R L ev.a ev.b ev.c ∧
        time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! = tstar ∧ EventConsec H_L ev) →
      batchL.Pairwise (fun e₁ e₂ ↦ e₁.c ≤ e₂.a ∨ e₂.c ≤ e₁.a) →
      let emitted := batchL.filter (fun e ↦ decide (e.c ≤ u))
      ∃ prev1 next1,
        prev1.size = R.size ∧ next1.size = R.size ∧
        IsLinkedList prev1 next1 lo mid (batchL.foldl applyEventToList H_L) ∧
        IsLinkedList prev1 next1 mid hi H_R ∧
        (∀ x ∈ batchL.foldl applyEventToList H_L, x ∈ L) ∧
        (∀ x < lo, prev1[x]! = prev[x]! ∧ next1[x]! = next[x]!) ∧
        (∀ x ≥ hi, prev1[x]! = prev[x]! ∧ next1[x]! = next[x]!) ∧
        (∃ iu1, ∃ hiu1 : iu1 < (batchL.foldl applyEventToList H_L).length,
          (batchL.foldl applyEventToList H_L)[iu1] = u ∧
          (batchL.foldl applyEventToList H_L).take (iu1 + 1) ++ H_R.drop iv =
            emitted.foldl applyEventToList (H_L.take (iu + 1) ++ H_R.drop iv)) ∧
        (∀ e ∈ emitted, ValidLowerHullFaceOn R (L ∪ S_R) e.a e.b e.c ∧ e.c < mid) ∧
        (mergeMoviesLoopM R fuel prev next u H_R[iv] (batchL ++ mL') mR acc).time =
          batchL.length +
            (mergeMoviesLoopM R (fuel - batchL.length) prev1 next1 u H_R[iv]
              mL' mR (emitted.reverse ++ acc)).time ∧
        (mergeMoviesLoopM R fuel prev next u H_R[iv] (batchL ++ mL') mR acc).ret =
          (mergeMoviesLoopM R (fuel - batchL.length) prev1 next1 u H_R[iv]
            mL' mR (emitted.reverse ++ acc)).ret := by
  have hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b := fun a ha b hb ↦ by
    have := hL_bd a ha; have := hR_bd b hb; omega
  have hvR : H_R[iv] ∈ S_R := hR_sub _ (List.getElem_mem hiv)
  have hlo_mid : lo < mid := by have := hL_bd u huL; omega
  have hmid_hi : mid < hi := by have := hR_bd _ hvR; omega
  intro batchL; induction batchL with
  | nil =>
    intro fuel prev next H_L iu acc _ hp hn hLL hLR hL_sub hiu hu_eq _ _
    refine ⟨prev, next, hp, hn, hLL, hLR, hL_sub, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
      ⟨iu, hiu, hu_eq, rfl⟩, fun _ h ↦ by simp at h, by simp, by simp⟩
  | cons ev bs ih =>
    intro fuel prev next H_L iu acc hfuel hp hn hLL hLR hL_sub hiu hu_eq hbatch hdisj
    have hpc := List.pairwise_cons.mp hdisj
    obtain ⟨hv_ev, ht_ev, hcon_ev⟩ := hbatch ev List.mem_cons_self
    have hab : ev.a < ev.b := hv_ev.2.2.2.1
    have hbc : ev.b < ev.c := hv_ev.2.2.2.2.1
    have hc_lt : ev.c < R.size := hL_lt ev.c hv_ev.2.2.1
    have hc_mid : ev.c < mid := (hL_bd ev.c hv_ev.2.2.1).2
    have hBrGe : AllBridgeCandsGe ε₁ ε₂ R prev next u H_R[iv] tstar := by
      rw [← hu_eq]
      exact allBridgeCandsGe_of_weak_support hhi hL_sub hR_sub hLL hLR h2D hiu hiv
        (by rw [hu_eq]; exact hweak)
    have hpick : pickEarliestCand R prev next u H_R[iv] (ev :: (bs ++ mL')) mR = .evL ev :=
      pickEarliestCand_eq_evL hTime ⟨hab, hbc, hc_lt⟩ ht_ev hmR hBrGe
    -- `ev.b ≠ u`:
    have hne_u : u ≠ ev.b := by
      intro heq
      have hweak' := hweak
      rw [← ht_ev] at hweak'
      exact no_movie_event_touches_bridge_mid_L hchain hL_lt hR_lt hsep h2D h3D hv_ev.1 hv_ev.2.1
        hv_ev.2.2.1 hab hbc hvR heq.symm (hweak' ev.a (Finset.mem_union_left _ hv_ev.1))
        (hweak' ev.c (Finset.mem_union_left _ hv_ev.2.2.1))
    -- Update `(prev, next)` via `applyEventLinks_del` / `applyEventLinks_ins`:
    set p1 := (applyEventLinks prev next ev).1
    set n1 := (applyEventLinks prev next ev).2
    set H_L1 := applyEventToList H_L ev
    have hlinks : p1.size = R.size ∧ n1.size = R.size ∧
        IsLinkedList p1 n1 lo mid H_L1 ∧
        (∀ x < lo, p1[x]! = prev[x]! ∧ n1[x]! = next[x]!) ∧
        (∀ x ≥ mid, p1[x]! = prev[x]! ∧ n1[x]! = next[x]!) := by
      cases hd : ev.isDel <;> simp only [EventConsec, hd, ↓reduceIte, Bool.false_eq_true] at hcon_ev
      · obtain ⟨k, hk, ha, hc⟩ := hcon_ev
        exact applyEventLinks_ins hp hn (by omega) hLL hd hab hbc hk ha hc
      · obtain ⟨k, hk, ha, hb, hc⟩ := hcon_ev
        exact applyEventLinks_del hp hn (by omega) hLL hd hk ha hb hc
    have hLR1 : IsLinkedList p1 n1 mid hi H_R :=
      isLinkedList_congr hLR (fun x hx _ ↦ (hlinks.2.2.2.2 x hx).1)
        (fun x hx _ ↦ (hlinks.2.2.2.2 x hx).2)
    have hL1_sub : ∀ x ∈ H_L1, x ∈ L := by
      intro x hx
      cases hd : ev.isDel
      · simp only [H_L1, applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte] at hx
        obtain ⟨k, hk, ha, _⟩ := (by simpa [EventConsec, hd] using hcon_ev :
          ∃ k, ∃ _ : k + 1 < H_L.length, H_L[k] = ev.a ∧ H_L[k + 1] = ev.c)
        rw [← ha, insertAfter_at_idx hLL.1 (by omega)] at hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with h1 | rfl | h2
        · exact hL_sub x (List.mem_of_mem_take h1)
        · exact hv_ev.2.1
        · exact hL_sub x (List.mem_of_mem_drop h2)
      · simp only [H_L1, applyEventToList_eq, hd, ↓reduceIte] at hx
        exact hL_sub x (List.mem_of_mem_erase hx)
    -- Update `iu` via `applyEvent_preserves_elem`:
    obtain ⟨iu', hiu', hu'_eq, hcase⟩ := applyEvent_preserves_elem hLL.1 hcon_ev hiu
      (by rw [hu_eq]; exact hne_u)
    rw [hu_eq] at hu'_eq hcase
    -- Unfold 1 step of `mergeMoviesLoopM`:
    have hf_pos : 0 < fuel := by simp only [List.length_cons] at hfuel; omega
    obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf_pos.ne'
    have hstep_eq : mergeMoviesLoopM R (f' + 1) prev next u H_R[iv] ((ev :: bs) ++ mL') mR acc =
        (do
          TimeM.tick 1
          mergeMoviesLoopM R f' p1 n1 u H_R[iv] (bs ++ mL') mR
            (if ev.c ≤ u then ev :: acc else acc)) := by
      simp only [List.cons_append, mergeMoviesLoopM, hpick, List.tail_cons]
      rfl
    -- Apply IH on `bs`:
    have hrec := ih f' p1 n1 H_L1 iu' (if ev.c ≤ u then ev :: acc else acc)
      (by simp only [List.length_cons] at hfuel; omega)
      hlinks.1 hlinks.2.1 hlinks.2.2.1 hLR1 hL1_sub hiu' hu'_eq
      (fun e he ↦ by
        obtain ⟨hve, hte, hce⟩ := hbatch e (List.mem_cons_of_mem _ he)
        exact ⟨hve, hte, eventConsec_of_apply_disjoint hLL.1 hcon_ev hce (hpc.1 e he)⟩)
      hpc.2
    obtain ⟨prev1, next1, hp1, hn1, hLL1, hLR1', hL1_sub', hlo1, hhi1, ⟨iu1, hiu1, hu1_eq, hmer1⟩,
      hemit1, ht1, hr1⟩ := hrec
    refine ⟨prev1, next1, hp1, hn1, hLL1, hLR1', hL1_sub',
      fun x hx ↦ ⟨(hlo1 x hx).1.trans (hlinks.2.2.2.1 x hx).1,
        (hlo1 x hx).2.trans (hlinks.2.2.2.1 x hx).2⟩,
      fun x hx ↦ ⟨(hhi1 x hx).1.trans (hlinks.2.2.2.2 x (by omega)).1,
        (hhi1 x hx).2.trans (hlinks.2.2.2.2 x (by omega)).2⟩,
      ⟨iu1, hiu1, hu1_eq, ?_⟩, ?_, ?_, ?_⟩
    · -- Merged-hull list step:
      simp only [List.filter_cons, List.foldl_cons]
      rcases hcase with ⟨hcu, htk, _⟩ | ⟨_, hncu, htk, _⟩
      · simp only [decide_eq_true hcu, ↓reduceIte, List.foldl_cons]
        rw [hmer1, htk]
        congr 1
        cases hd : ev.isDel
        · simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte]
          have ha_mem : ev.a ∈ H_L.take (iu + 1) := by
            obtain ⟨k, hk, ha, hc⟩ := (by simpa [EventConsec, hd] using hcon_ev :
              ∃ k, ∃ _ : k + 1 < H_L.length, H_L[k] = ev.a ∧ H_L[k + 1] = ev.c)
            have hk_le : k < iu + 1 := by
              by_contra hge
              have := List.pairwise_iff_getElem.mp hLL.1 iu (k + 1) hiu hk (by omega); omega
            have htk_eq : (H_L.take (iu + 1))[k]'(by
                rw [List.length_take_of_le (by omega)]; exact hk_le) = H_L[k]'(by omega) :=
              List.getElem_take
            rw [← ha, ← htk_eq]
            exact List.getElem_mem _
          exact (insertAfter_append_left ha_mem).symm
        · simp only [applyEventToList_eq, hd, ↓reduceIte]
          have hb_mem : ev.b ∈ H_L.take (iu + 1) := by
            obtain ⟨k, hk, _, hb, hc⟩ := (by simpa [EventConsec, hd] using hcon_ev :
              ∃ k, ∃ _ : k + 2 < H_L.length, H_L[k] = ev.a ∧ H_L[k + 1] = ev.b ∧ H_L[k + 2] = ev.c)
            have hk_le : k + 1 < iu + 1 := by
              by_contra hge
              have := List.pairwise_iff_getElem.mp hLL.1 iu (k + 2) hiu hk (by omega); omega
            have htk_eq : (H_L.take (iu + 1))[k + 1]'(by
                rw [List.length_take_of_le (by omega)]; exact hk_le) = H_L[k + 1]'(by omega) :=
              List.getElem_take
            rw [← hb, ← htk_eq]
            exact List.getElem_mem _
          exact (List.erase_append_left _ hb_mem).symm
      · simp only [decide_eq_false hncu, Bool.false_eq_true, ↓reduceIte]
        rw [hmer1, htk]
    · -- Validity of emitted events:
      intro e he
      simp only [List.filter_cons] at he
      by_cases hcu : ev.c ≤ u
      · simp only [decide_eq_true hcu, ↓reduceIte, List.mem_cons] at he
        rcases he with rfl | he'
        · exact ⟨movieL_valid_on_union hchain hL_lt hR_lt hsep h2D h3D hv_ev huL hvR hcu
            (by rw [ht_ev]; exact hweak), hc_mid⟩
        · exact hemit1 e he'
      · simp only [decide_eq_false hcu, Bool.false_eq_true, ↓reduceIte] at he
        exact hemit1 e he
    · -- Time:
      rw [hstep_eq, TimeM.time_bind, TimeM.time_tick, ht1]
      simp only [List.length_cons, List.filter_cons]
      have hsub : f' + 1 - (bs.length + 1) = f' - bs.length := by omega
      rw [hsub]
      by_cases hcu : ev.c ≤ u
      · simp only [hcu, decide_true, ↓reduceIte, List.reverse_cons, List.append_assoc,
          List.singleton_append]; omega
      · simp only [hcu, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · -- Return value:
      rw [hstep_eq, TimeM.ret_bind, hr1]
      simp only [List.length_cons, List.filter_cons]
      have hsub : f' + 1 - (bs.length + 1) = f' - bs.length := by omega
      rw [hsub]
      by_cases hcu : ev.c ≤ u
      · simp only [hcu, decide_true, ↓reduceIte, List.reverse_cons, List.append_assoc,
          List.singleton_append]
      · simp only [hcu, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- **Phase 2 (`mergePhaseR_run`)**: Symmetric to `mergePhaseL_run`. Once `mL'` has `time3 > tstar`,
consuming all events `batchR` at `tstar` from `mR = batchR ++ mR'` runs `batchR.length` steps,
updates `H_R`, leaves `H_L` and `(u, v)` untouched, and emits every `ev ∈ batchR` with `v ≤ ev.a`
(each valid on `L ∪ S_R` with `mid ≤ ev.a`). -/
theorem mergePhaseR_run {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {lo mid hi : ℕ} {L S_R : Finset ℕ} {tstar : ℝ}
    (hchain : IsMaximalChain R.toList) (hhi : hi ≤ R.size)
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hL_bd : ∀ m ∈ L, lo ≤ m ∧ m < mid) (hR_bd : ∀ m ∈ S_R, mid ≤ m ∧ m < hi)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    (hTime : ∀ a b c d e f, a < R.size → b < R.size → c < R.size → d < R.size → e < R.size →
      f < R.size → a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      (time3LtBool R a b c d e f = true ↔
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]!))
    {H_L : List ℕ} (hL_sub : ∀ x ∈ H_L, x ∈ L)
    {iu : ℕ} (hiu : iu < H_L.length)
    {mL' mR' : List HullMovieEvent}
    (hmL' : ∀ e, mL'.head? = some e →
      e.a < e.b ∧ e.b < e.c ∧ e.c < R.size ∧ tstar < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]!)
    {v : ℕ} (hvR : v ∈ S_R)
    (hweak : ∀ m ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[H_L[iu]]! tstar)
      (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar)) :
    ∀ (batchR : List HullMovieEvent) (fuel : ℕ) (prev next : Array (Option ℕ))
      (H_R : List ℕ) (iv : ℕ) (acc : List HullMovieEvent),
      batchR.length ≤ fuel →
      prev.size = R.size → next.size = R.size →
      IsLinkedList prev next lo mid H_L →
      IsLinkedList prev next mid hi H_R →
      (∀ x ∈ H_R, x ∈ S_R) →
      (hiv : iv < H_R.length) → H_R[iv] = v →
      (∀ ev ∈ batchR, ValidLowerHullFaceOn R S_R ev.a ev.b ev.c ∧
        time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! = tstar ∧ EventConsec H_R ev) →
      batchR.Pairwise (fun e₁ e₂ ↦ e₁.c ≤ e₂.a ∨ e₂.c ≤ e₁.a) →
      let emitted := batchR.filter (fun e ↦ decide (v ≤ e.a))
      ∃ prev1 next1,
        prev1.size = R.size ∧ next1.size = R.size ∧
        IsLinkedList prev1 next1 lo mid H_L ∧
        IsLinkedList prev1 next1 mid hi (batchR.foldl applyEventToList H_R) ∧
        (∀ x ∈ batchR.foldl applyEventToList H_R, x ∈ S_R) ∧
        (∀ x < lo, prev1[x]! = prev[x]! ∧ next1[x]! = next[x]!) ∧
        (∀ x ≥ hi, prev1[x]! = prev[x]! ∧ next1[x]! = next[x]!) ∧
        (∃ iv1, ∃ hiv1 : iv1 < (batchR.foldl applyEventToList H_R).length,
          (batchR.foldl applyEventToList H_R)[iv1] = v ∧
          H_L.take (iu + 1) ++ (batchR.foldl applyEventToList H_R).drop iv1 =
            emitted.foldl applyEventToList (H_L.take (iu + 1) ++ H_R.drop iv)) ∧
        (∀ e ∈ emitted, ValidLowerHullFaceOn R (L ∪ S_R) e.a e.b e.c ∧ mid ≤ e.a) ∧
        (mergeMoviesLoopM R fuel prev next H_L[iu] v mL' (batchR ++ mR') acc).time =
          batchR.length +
            (mergeMoviesLoopM R (fuel - batchR.length) prev1 next1 H_L[iu] v
              mL' mR' (emitted.reverse ++ acc)).time ∧
        (mergeMoviesLoopM R fuel prev next H_L[iu] v mL' (batchR ++ mR') acc).ret =
          (mergeMoviesLoopM R (fuel - batchR.length) prev1 next1 H_L[iu] v
            mL' mR' (emitted.reverse ++ acc)).ret := by
  have hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b := fun a ha b hb ↦ by
    have := hL_bd a ha; have := hR_bd b hb; omega
  have huL : H_L[iu] ∈ L := hL_sub _ (List.getElem_mem hiu)
  have hlo_mid : lo < mid := by have := hL_bd _ huL; omega
  have hmid_hi : mid < hi := by have := hR_bd v hvR; omega
  intro batchR; induction batchR with
  | nil =>
    intro fuel prev next H_R iv acc _ hp hn hLL hLR hR_sub hiv hv_eq _ _
    refine ⟨prev, next, hp, hn, hLL, hLR, hR_sub, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
      ⟨iv, hiv, hv_eq, rfl⟩, fun _ h ↦ by simp at h, by simp, by simp⟩
  | cons ev bs ih =>
    intro fuel prev next H_R iv acc hfuel hp hn hLL hLR hR_sub hiv hv_eq hbatch hdisj
    have hpc := List.pairwise_cons.mp hdisj
    obtain ⟨hv_ev, ht_ev, hcon_ev⟩ := hbatch ev List.mem_cons_self
    have hab : ev.a < ev.b := hv_ev.2.2.2.1
    have hbc : ev.b < ev.c := hv_ev.2.2.2.2.1
    have hc_lt : ev.c < R.size := hR_lt ev.c hv_ev.2.2.1
    have ha_mid : mid ≤ ev.a := (hR_bd ev.a hv_ev.1).1
    have hBrGe : AllBridgeCandsGe ε₁ ε₂ R prev next H_L[iu] v tstar := by
      rw [← hv_eq]
      exact allBridgeCandsGe_of_weak_support hhi hL_sub hR_sub hLL hLR h2D hiu hiv
        (by rw [hv_eq]; exact hweak)
    have hpick : pickEarliestCand R prev next H_L[iu] v mL' (ev :: (bs ++ mR')) = .evR ev :=
      pickEarliestCand_eq_evR hTime hmL' ⟨hab, hbc, hc_lt⟩ ht_ev hBrGe
    have hne_v : v ≠ ev.b := by
      intro heq
      have hweak' := hweak
      rw [← ht_ev] at hweak'
      exact no_movie_event_touches_bridge_mid_R hchain hL_lt hR_lt hsep h2D h3D hv_ev.1 hv_ev.2.1
        hv_ev.2.2.1 hab hbc huL heq.symm (hweak' ev.a (Finset.mem_union_right _ hv_ev.1))
        (hweak' ev.c (Finset.mem_union_right _ hv_ev.2.2.1))
    set p1 := (applyEventLinks prev next ev).1
    set n1 := (applyEventLinks prev next ev).2
    set H_R1 := applyEventToList H_R ev
    have hlinks : p1.size = R.size ∧ n1.size = R.size ∧
        IsLinkedList p1 n1 mid hi H_R1 ∧
        (∀ x < mid, p1[x]! = prev[x]! ∧ n1[x]! = next[x]!) ∧
        (∀ x ≥ hi, p1[x]! = prev[x]! ∧ n1[x]! = next[x]!) := by
      cases hd : ev.isDel <;> simp only [EventConsec, hd, ↓reduceIte, Bool.false_eq_true] at hcon_ev
      · obtain ⟨k, hk, ha, hc⟩ := hcon_ev
        exact applyEventLinks_ins hp hn hhi hLR hd hab hbc hk ha hc
      · obtain ⟨k, hk, ha, hb, hc⟩ := hcon_ev
        exact applyEventLinks_del hp hn hhi hLR hd hk ha hb hc
    have hLL1 : IsLinkedList p1 n1 lo mid H_L :=
      isLinkedList_congr hLL (fun x _ hx ↦ (hlinks.2.2.2.1 x hx).1)
        (fun x _ hx ↦ (hlinks.2.2.2.1 x hx).2)
    have hR1_sub : ∀ x ∈ H_R1, x ∈ S_R := by
      intro x hx
      cases hd : ev.isDel
      · simp only [H_R1, applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte] at hx
        obtain ⟨k, hk, ha, _⟩ := (by simpa [EventConsec, hd] using hcon_ev :
          ∃ k, ∃ _ : k + 1 < H_R.length, H_R[k] = ev.a ∧ H_R[k + 1] = ev.c)
        rw [← ha, insertAfter_at_idx hLR.1 (by omega)] at hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with h1 | rfl | h2
        · exact hR_sub x (List.mem_of_mem_take h1)
        · exact hv_ev.2.1
        · exact hR_sub x (List.mem_of_mem_drop h2)
      · simp only [H_R1, applyEventToList_eq, hd, ↓reduceIte] at hx
        exact hR_sub x (List.mem_of_mem_erase hx)
    obtain ⟨iv', hiv', hv'_eq, hcase⟩ := applyEvent_preserves_elem hLR.1 hcon_ev hiv
      (by rw [hv_eq]; exact hne_v)
    rw [hv_eq] at hv'_eq hcase
    have hf_pos : 0 < fuel := by simp only [List.length_cons] at hfuel; omega
    obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf_pos.ne'
    have hstep_eq : mergeMoviesLoopM R (f' + 1) prev next H_L[iu] v mL' ((ev :: bs) ++ mR') acc =
        (do
          TimeM.tick 1
          mergeMoviesLoopM R f' p1 n1 H_L[iu] v mL' (bs ++ mR')
            (if v ≤ ev.a then ev :: acc else acc)) := by
      simp only [List.cons_append, mergeMoviesLoopM, hpick, List.tail_cons]
      rfl
    have hrec := ih f' p1 n1 H_R1 iv' (if v ≤ ev.a then ev :: acc else acc)
      (by simp only [List.length_cons] at hfuel; omega)
      hlinks.1 hlinks.2.1 hLL1 hlinks.2.2.1 hR1_sub hiv' hv'_eq
      (fun e he ↦ by
        obtain ⟨hve, hte, hce⟩ := hbatch e (List.mem_cons_of_mem _ he)
        exact ⟨hve, hte, eventConsec_of_apply_disjoint hLR.1 hcon_ev hce (hpc.1 e he)⟩)
      hpc.2
    obtain ⟨prev1, next1, hp1, hn1, hLL1', hLR1, hR1_sub', hlo1, hhi1, ⟨iv1, hiv1, hv1_eq, hmer1⟩,
      hemit1, ht1, hr1⟩ := hrec
    refine ⟨prev1, next1, hp1, hn1, hLL1', hLR1, hR1_sub',
      fun x hx ↦ ⟨(hlo1 x hx).1.trans (hlinks.2.2.2.1 x (by omega)).1,
        (hlo1 x hx).2.trans (hlinks.2.2.2.1 x (by omega)).2⟩,
      fun x hx ↦ ⟨(hhi1 x hx).1.trans (hlinks.2.2.2.2 x hx).1,
        (hhi1 x hx).2.trans (hlinks.2.2.2.2 x hx).2⟩,
      ⟨iv1, hiv1, hv1_eq, ?_⟩, ?_, ?_, ?_⟩
    · simp only [List.filter_cons, List.foldl_cons]
      rcases hcase with ⟨hcv, _, hdr⟩ | ⟨hva, _, _, hdr⟩
      · have hnva : ¬(v ≤ ev.a) := by omega
        simp only [decide_eq_false hnva, Bool.false_eq_true, ↓reduceIte]
        rw [hmer1, hdr]
      · simp only [decide_eq_true hva, ↓reduceIte, List.foldl_cons]
        rw [hmer1, hdr]
        congr 1
        cases hd : ev.isDel
        · simp only [applyEventToList_eq, hd, Bool.false_eq_true, ↓reduceIte]
          have ha_not : ev.a ∉ H_L.take (iu + 1) := fun hm ↦ by
            have := hL_bd ev.a (hL_sub ev.a (List.mem_of_mem_take hm)); omega
          exact (insertAfter_append_right ha_not).symm
        · simp only [applyEventToList_eq, hd, ↓reduceIte]
          have hb_not : ev.b ∉ H_L.take (iu + 1) := fun hm ↦ by
            have := hL_bd ev.b (hL_sub ev.b (List.mem_of_mem_take hm)); omega
          exact (List.erase_append_right _ hb_not).symm
    · intro e he
      simp only [List.filter_cons] at he
      by_cases hva : v ≤ ev.a
      · simp only [decide_eq_true hva, ↓reduceIte, List.mem_cons] at he
        rcases he with rfl | he'
        · exact ⟨movieR_valid_on_union hchain hL_lt hR_lt hsep h2D h3D hv_ev huL hvR hva
            (by rw [ht_ev]; exact hweak), ha_mid⟩
        · exact hemit1 e he'
      · simp only [decide_eq_false hva, Bool.false_eq_true, ↓reduceIte] at he
        exact hemit1 e he
    · rw [hstep_eq, TimeM.time_bind, TimeM.time_tick, ht1]
      simp only [List.length_cons, List.filter_cons]
      have hsub : f' + 1 - (bs.length + 1) = f' - bs.length := by omega
      rw [hsub]
      by_cases hva : v ≤ ev.a
      · simp only [hva, decide_true, ↓reduceIte, List.reverse_cons, List.append_assoc,
          List.singleton_append]; omega
      · simp only [hva, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · rw [hstep_eq, TimeM.ret_bind, hr1]
      simp only [List.length_cons, List.filter_cons]
      have hsub : f' + 1 - (bs.length + 1) = f' - bs.length := by omega
      rw [hsub]
      by_cases hva : v ≤ ev.a
      · simp only [hva, decide_true, ↓reduceIte, List.reverse_cons, List.append_assoc,
          List.singleton_append]
      · simp only [hva, decide_false, Bool.false_eq_true, ↓reduceIte]


end

end Papers.arxiv_2007_08123
