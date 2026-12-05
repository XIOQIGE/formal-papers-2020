module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxHullDCMovie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bridge-Split List Algebra & Simultaneous-Event Batch Geometry for Chan (2003)

Provides the clean modular lemmas supporting the kinetic movie merge loop in `MaxHullDC.lean`:

1. **List-split identities (`takeUntil`/`dropUntil`)**: applying an event `evL` to `H_L` commutes
   with taking the prefix `H_L.take (iu + 1)` when `evL.c ≤ H_L[iu]` and leaves it invariant when
   `H_L[iu] ≤ evL.a` (and symmetrically for `evR` on `H_R.drop iv`), while the 4 bridge updates
   correspond exactly to `applyEventToList` on `H_L.take (iu + 1) ++ H_R.drop iv`.
2. **Pre-event consecutiveness (`validFace_consec_before_time`)**: at `t* - δ` for tiny `δ > 0`,
   every valid face `ev = (a, b, c)` at time `t*` appears as consecutive `[a, b, c]` (if `isDel`)
   or `[a, c]` (if `!isDel`) in `H(S, t* - δ)`.
3. **Bridge-endpoint non-deletion, uniqueness at `t*`, and merged-hull validity**: proves that no
   sub-hull event can delete the active bridge endpoint `u` or `v`, at most one bridge candidate
   can occur at `t*`, and every emitted sub-hull or bridge event is a valid 3D lower-hull face of
   `L ∪ R`.

## Main results
* `applyEvent_take_left`, `applyEvent_take_right`, `applyEvent_drop_right`, `applyEvent_drop_left`
* `bridge_cand1_list`, `bridge_cand2_list`, `bridge_cand3_list`, `bridge_cand4_list`
* `validFace_consec_before_time`
* `no_movie_event_touches_bridge_mid_L`, `no_movie_event_touches_bridge_mid_R`
* `movieL_valid_on_union`, `movieR_valid_on_union`, `bridge_event_valid_on_union`
* `bridge_cand_time_inj`
-/

namespace Papers.arxiv_2007_08123

public section

/-! ### Section 1: Pure list-split identities for `take`, `drop`, and `applyEventToList` -/

/-- `insertAfter (A ++ B) a b = insertAfter A a b ++ B` whenever `a ∈ A`. -/
theorem insertAfter_append_left {A B : List ℕ} {a b : ℕ} (ha : a ∈ A) :
    insertAfter (A ++ B) a b = insertAfter A a b ++ B := by
  induction A with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.cons_append, insertAfter_cons]
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte, List.cons_append]
    · simp only [hxa, ↓reduceIte, List.cons_append]
      congr 1
      exact ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))

/-- `insertAfter (A ++ B) a b = A ++ insertAfter B a b` whenever `a ∉ A`. -/
theorem insertAfter_append_right {A B : List ℕ} {a b : ℕ} (ha : a ∉ A) :
    insertAfter (A ++ B) a b = A ++ insertAfter B a b := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    have h1 : x ≠ a := fun h ↦ ha (h ▸ List.mem_cons_self)
    have h2 : a ∉ xs := fun h ↦ ha (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, insertAfter_cons, h1, ↓reduceIte]
    congr 1; exact ih h2

/-- Applying a deletion event `(a, b, c)` inside `H.take (iu + 1)` (i.e. `k + 2 ≤ iu`):
`H' := H.erase b` keeps `H'[iu - 1] = H[iu]` and `H'.take iu = (H.take (iu + 1)).erase b`. -/
theorem applyEvent_take_del_left {H : List ℕ} (hpw : H.Pairwise (· < ·))
    {k iu : ℕ} (hk : k + 2 ≤ iu) (hiu : iu < H.length) :
    let H' := H.erase H[k + 1]
    iu - 1 < H'.length ∧ H'[iu - 1]'(by
      dsimp only [H']; rw [erase_at_consec hpw (by omega)]
      simp only [List.length_append, List.length_take, List.length_drop]; omega) =
        H[iu] ∧
    H'.take iu = (H.take (iu + 1)).erase H[k + 1] := by
  have heq := erase_at_consec hpw (show k + 2 < H.length by omega)
  have htake_eq : (H.take (iu + 1)).erase H[k + 1] =
      H.take (k + 1) ++ (H.take (iu + 1)).drop (k + 2) := by
    have hlen : (H.take (iu + 1)).length = iu + 1 := List.length_take_of_le (by omega)
    have hk' : k + 2 < (H.take (iu + 1)).length := by omega
    have hget : (H.take (iu + 1))[k + 1]'(by omega) = H[k + 1] := List.getElem_take
    rw [← hget, erase_at_consec hpw.take hk', List.take_take, Nat.min_eq_left (by omega)]
  have hlen1 : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have hlen' : (H.erase H[k + 1]).length = H.length - 1 := by
    rw [heq, List.length_append, hlen1, List.length_drop]; omega
  refine ⟨by omega, ?_, ?_⟩
  · simp only [heq, List.getElem_append_right (show (H.take (k + 1)).length ≤ iu - 1 by omega),
      List.getElem_drop, hlen1]
    congr 1; omega
  · rw [heq, htake_eq, List.take_append, hlen1, List.take_of_length_le (by omega)]
    congr 1
    rw [List.drop_take]
    congr 1; omega

/-- Applying an insertion event `(a, b, c)` inside `H.take (iu + 1)` (i.e. `k + 1 ≤ iu`):
`H' := insertAfter H H[k] b` keeps `H'[iu + 1] = H[iu]` and
`H'.take (iu + 2) = insertAfter (H.take (iu + 1)) H[k] b`. -/
theorem applyEvent_take_ins_left {H : List ℕ} (hpw : H.Pairwise (· < ·))
    {k iu : ℕ} (hk : k + 1 ≤ iu) (hiu : iu < H.length) (b : ℕ) :
    let H' := insertAfter H H[k] b
    iu + 1 < H'.length ∧ H'[iu + 1]'(by
      dsimp only [H']; rw [insertAfter_at_idx hpw (by omega) b]
      simp only [List.length_append, List.length_cons, List.length_take,
        List.length_drop]; omega) = H[iu] ∧
    H'.take (iu + 2) = insertAfter (H.take (iu + 1)) H[k] b := by
  have heq := insertAfter_at_idx hpw (show k < H.length by omega) b
  have hlen1 : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have htake_eq : insertAfter (H.take (iu + 1)) H[k] b =
      H.take (k + 1) ++ b :: (H.take (iu + 1)).drop (k + 1) := by
    have hlen : (H.take (iu + 1)).length = iu + 1 := List.length_take_of_le (by omega)
    have hget : (H.take (iu + 1))[k]'(by omega) = H[k] := List.getElem_take
    rw [← hget, insertAfter_at_idx hpw.take (by omega) b, List.take_take,
      Nat.min_eq_left (by omega)]
  have hlen' : (insertAfter H H[k] b).length = H.length + 1 := by
    rw [heq, List.length_append, List.length_cons, hlen1, List.length_drop]; omega
  refine ⟨by omega, ?_, ?_⟩
  · simp only [heq, List.getElem_append_right (show (H.take (k + 1)).length ≤ iu + 1 by omega),
      hlen1]
    have hstep : (b :: H.drop (k + 1))[iu + 1 - (k + 1)]'(by simp; omega) =
        (b :: H.drop (k + 1))[(iu - (k + 1)) + 1]'(by simp; omega) := by congr 1; omega
    rw [hstep, List.getElem_cons_succ, List.getElem_drop]
    congr 1; omega
  · rw [heq, htake_eq, List.take_append, hlen1, List.take_of_length_le (by omega)]
    congr 1
    have hsub : iu + 2 - (k + 1) = (iu + 1 - (k + 1)) + 1 := by omega
    rw [hsub, List.take_succ_cons, List.drop_take]

/-- Applying a deletion event strictly right of `iu` (`iu ≤ k`): `H.take (iu + 1)` is UNCHANGED! -/
theorem applyEvent_take_del_right {H : List ℕ} (hpw : H.Pairwise (· < ·))
    {k iu : ℕ} (hk : iu ≤ k) (hk2 : k + 2 < H.length) :
    let H' := H.erase H[k + 1]
    iu < H'.length ∧ H'[iu]'(by
      dsimp only [H']; rw [erase_at_consec hpw hk2]
      simp only [List.length_append, List.length_take, List.length_drop]; omega) =
        H[iu] ∧
    H'.take (iu + 1) = H.take (iu + 1) := by
  have heq := erase_at_consec hpw hk2
  have hlen1 : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have hlen' : (H.erase H[k + 1]).length = H.length - 1 := by
    rw [heq, List.length_append, hlen1, List.length_drop]; omega
  refine ⟨by omega, ?_, ?_⟩
  · simp only [heq, List.getElem_append_left (show iu < (H.take (k + 1)).length by omega),
      List.getElem_take]
  · rw [heq, List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (by omega)]

/-- Applying an insertion event strictly right of `iu` (`iu ≤ k`):
`H.take (iu + 1)` is UNCHANGED! -/
theorem applyEvent_take_ins_right {H : List ℕ} (hpw : H.Pairwise (· < ·))
    {k iu : ℕ} (hk : iu ≤ k) (hk1 : k + 1 < H.length) (b : ℕ) :
    let H' := insertAfter H H[k] b
    iu < H'.length ∧ H'[iu]'(by
      dsimp only [H']; rw [insertAfter_at_idx hpw (by omega) b]
      simp only [List.length_append, List.length_cons, List.length_take,
        List.length_drop]; omega) = H[iu] ∧
    H'.take (iu + 1) = H.take (iu + 1) := by
  have heq := insertAfter_at_idx hpw (show k < H.length by omega) b
  have hlen1 : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have hlen' : (insertAfter H H[k] b).length = H.length + 1 := by
    rw [heq, List.length_append, List.length_cons, hlen1, List.length_drop]; omega
  refine ⟨by omega, ?_, ?_⟩
  · simp only [heq, List.getElem_append_left (show iu < (H.take (k + 1)).length by omega),
      List.getElem_take]
  · rw [heq, List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (by omega)]

/-- Applying a deletion event inside `H.drop iv` (`iv ≤ k`): `H'[iv] = H[iv]` and
`H'.drop iv = (H.drop iv).erase H[k + 1]`. -/
theorem applyEvent_drop_del_right {H : List ℕ} (hpw : H.Pairwise (· < ·))
    {k iv : ℕ} (hk : iv ≤ k) (hk2 : k + 2 < H.length) :
    let H' := H.erase H[k + 1]
    iv < H'.length ∧ H'[iv]'(by
      dsimp only [H']; rw [erase_at_consec hpw hk2]
      simp only [List.length_append, List.length_take, List.length_drop]; omega) =
        H[iv] ∧
    H'.drop iv = (H.drop iv).erase H[k + 1] := by
  have heq := erase_at_consec hpw hk2
  have hlen1 : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have hlen' : (H.erase H[k + 1]).length = H.length - 1 := by
    rw [heq, List.length_append, hlen1, List.length_drop]; omega
  have hdrop_eq : (H.drop iv).erase H[k + 1] =
      (H.take (k + 1)).drop iv ++ H.drop (k + 2) := by
    have hget : (H.drop iv)[k - iv + 1]'(by rw [List.length_drop]; omega) = H[k + 1] := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← hget, erase_at_consec hpw.drop (by rw [List.length_drop]; omega),
      List.drop_take, List.drop_drop,
      show k - iv + 1 = k + 1 - iv by omega, show iv + (k - iv + 2) = k + 2 by omega]
  refine ⟨by omega, ?_, ?_⟩
  · simp only [heq, List.getElem_append_left (show iv < (H.take (k + 1)).length by omega),
      List.getElem_take]
  · rw [heq, hdrop_eq, List.drop_append_of_le_length (by omega)]

/-- Applying an insertion event inside `H.drop iv` (`iv ≤ k`): `H'[iv] = H[iv]` and
`H'.drop iv = insertAfter (H.drop iv) H[k] b`. -/
theorem applyEvent_drop_ins_right {H : List ℕ} (hpw : H.Pairwise (· < ·))
    {k iv : ℕ} (hk : iv ≤ k) (hk1 : k + 1 < H.length) (b : ℕ) :
    let H' := insertAfter H H[k] b
    iv < H'.length ∧ H'[iv]'(by
      dsimp only [H']; rw [insertAfter_at_idx hpw (by omega) b]
      simp only [List.length_append, List.length_cons, List.length_take,
        List.length_drop]; omega) = H[iv] ∧
    H'.drop iv = insertAfter (H.drop iv) H[k] b := by
  have heq := insertAfter_at_idx hpw (show k < H.length by omega) b
  have hlen1 : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have hlen' : (insertAfter H H[k] b).length = H.length + 1 := by
    rw [heq, List.length_append, List.length_cons, hlen1, List.length_drop]; omega
  have hdrop_eq : insertAfter (H.drop iv) H[k] b =
      (H.take (k + 1)).drop iv ++ b :: H.drop (k + 1) := by
    have hget : (H.drop iv)[k - iv]'(by rw [List.length_drop]; omega) = H[k] := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← hget, insertAfter_at_idx hpw.drop (by rw [List.length_drop]; omega) b,
      List.drop_take, List.drop_drop,
      show k - iv + 1 = k + 1 - iv by omega, show iv + (k + 1 - iv) = k + 1 by omega]
  refine ⟨by omega, ?_, ?_⟩
  · simp only [heq, List.getElem_append_left (show iv < (H.take (k + 1)).length by omega),
      List.getElem_take]
  · rw [heq, hdrop_eq, List.drop_append_of_le_length (by omega)]

/-- Applying a deletion event strictly left of `iv` (`k + 2 ≤ iv`): `H'[iv - 1] = H[iv]` and
`H'.drop (iv - 1) = H.drop iv` (UNCHANGED!). -/
theorem applyEvent_drop_del_left {H : List ℕ} (hpw : H.Pairwise (· < ·))
    {k iv : ℕ} (hk : k + 2 ≤ iv) (hiv : iv < H.length) :
    let H' := H.erase H[k + 1]
    iv - 1 < H'.length ∧ H'[iv - 1]'(by
      dsimp only [H']; rw [erase_at_consec hpw (by omega)]
      simp only [List.length_append, List.length_take, List.length_drop]; omega) =
        H[iv] ∧
    H'.drop (iv - 1) = H.drop iv := by
  have heq := erase_at_consec hpw (show k + 2 < H.length by omega)
  have hlen1 : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have hlen' : (H.erase H[k + 1]).length = H.length - 1 := by
    rw [heq, List.length_append, hlen1, List.length_drop]; omega
  refine ⟨by omega, ?_, ?_⟩
  · simp only [heq, List.getElem_append_right (show (H.take (k + 1)).length ≤ iv - 1 by omega),
      List.getElem_drop, hlen1]
    congr 1; omega
  · rw [heq, List.drop_append, hlen1, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.drop_drop]
    congr 1; omega

/-- Applying an insertion event strictly left of `iv` (`k + 1 ≤ iv`): `H'[iv + 1] = H[iv]` and
`H'.drop (iv + 1) = H.drop iv` (UNCHANGED!). -/
theorem applyEvent_drop_ins_left {H : List ℕ} (hpw : H.Pairwise (· < ·))
    {k iv : ℕ} (hk : k + 1 ≤ iv) (hiv : iv < H.length) (b : ℕ) :
    let H' := insertAfter H H[k] b
    iv + 1 < H'.length ∧ H'[iv + 1]'(by
      dsimp only [H']; rw [insertAfter_at_idx hpw (by omega) b]
      simp only [List.length_append, List.length_cons, List.length_take,
        List.length_drop]; omega) = H[iv] ∧
    H'.drop (iv + 1) = H.drop iv := by
  have heq := insertAfter_at_idx hpw (show k < H.length by omega) b
  have hlen1 : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have hlen' : (insertAfter H H[k] b).length = H.length + 1 := by
    rw [heq, List.length_append, List.length_cons, hlen1, List.length_drop]; omega
  refine ⟨by omega, ?_, ?_⟩
  · simp only [heq, List.getElem_append_right (show (H.take (k + 1)).length ≤ iv + 1 by omega),
      hlen1]
    have hstep : (b :: H.drop (k + 1))[iv + 1 - (k + 1)]'(by simp; omega) =
        (b :: H.drop (k + 1))[(iv - (k + 1)) + 1]'(by simp; omega) := by congr 1; omega
    rw [hstep, List.getElem_cons_succ, List.getElem_drop]
    congr 1; omega
  · rw [heq, List.drop_append, hlen1, List.drop_eq_nil_of_le (by omega), List.nil_append]
    have hsub : iv + 1 - (k + 1) = (iv - (k + 1)) + 1 := by omega
    rw [hsub, List.drop_succ_cons, List.drop_drop]
    congr 1; omega

/-- Bridge transition 1 (`cand1`, `iu → iu - 1`): deletes `H_L[iu]` from merged hull. -/
theorem bridge_cand1_list {H_L H_R : List ℕ} (hL : H_L.Pairwise (· < ·))
    {iu iv : ℕ} (h0 : 0 < iu) (hiu : iu < H_L.length) :
    H_L.take iu ++ H_R.drop iv =
      applyEventToList (H_L.take (iu + 1) ++ H_R.drop iv)
        ⟨H_L[iu - 1], H_L[iu], H_R[iv]!, true⟩ := by
  simp only [applyEventToList_eq, ↓reduceIte]
  have hnot : H_L[iu] ∉ H_L.take iu := by
    intro hm
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
    have hj' : j < iu := by rw [List.length_take_of_le (by omega)] at hj; exact hj
    rw [List.getElem_take] at hjeq
    have := List.pairwise_iff_getElem.mp hL j iu (by omega) hiu hj'; omega
  have hsplit : H_L.take (iu + 1) = H_L.take iu ++ [H_L[iu]] := List.take_succ_eq_append_getElem hiu
  rw [hsplit, List.append_assoc, List.singleton_append, List.erase_append_right _ hnot,
    List.erase_cons_head]

/-- Bridge transition 2 (`cand2`, `iu → iu + 1`): inserts `H_L[iu + 1]` right after `H_L[iu]`. -/
theorem bridge_cand2_list {H_L H_R : List ℕ} (hL : H_L.Pairwise (· < ·))
    {iu iv : ℕ} (hiu1 : iu + 1 < H_L.length) :
    H_L.take (iu + 2) ++ H_R.drop iv =
      applyEventToList (H_L.take (iu + 1) ++ H_R.drop iv)
        ⟨H_L[iu], H_L[iu + 1], H_R[iv]!, false⟩ := by
  simp only [applyEventToList_eq, Bool.false_eq_true, ↓reduceIte]
  have hmem : H_L[iu] ∈ H_L.take (iu + 1) := by
    rw [List.take_succ_eq_append_getElem (by omega)]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  rw [insertAfter_append_left hmem]
  have hget : (H_L.take (iu + 1))[iu]'(by rw [List.length_take_of_le (by omega)]; omega) =
    H_L[iu] :=
    List.getElem_take
  have hdrop0 : (H_L.take (iu + 1)).drop (iu + 1) = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_take_of_le (by omega)])
  rw [← hget, insertAfter_at_idx hL.take (by rw [List.length_take_of_le (by omega)]; omega) _,
    List.take_take, Nat.min_eq_left le_rfl, hdrop0,
    List.take_succ_eq_append_getElem hiu1]

/-- Bridge transition 3 (`cand3`, `iv → iv - 1`): inserts `H_R[iv - 1]` right after `H_L[iu]`. -/
theorem bridge_cand3_list {H_L H_R : List ℕ} (hL : H_L.Pairwise (· < ·))
    {iu iv : ℕ} (hiu : iu < H_L.length) (h0 : 0 < iv) (hiv : iv < H_R.length) :
    H_L.take (iu + 1) ++ H_R.drop (iv - 1) =
      applyEventToList (H_L.take (iu + 1) ++ H_R.drop iv)
        ⟨H_L[iu], H_R[iv - 1], H_R[iv], false⟩ := by
  simp only [applyEventToList_eq, Bool.false_eq_true, ↓reduceIte]
  have hmem : H_L[iu] ∈ H_L.take (iu + 1) := by
    rw [List.take_succ_eq_append_getElem hiu]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  rw [insertAfter_append_left hmem]
  have hget : (H_L.take (iu + 1))[iu]'(by rw [List.length_take_of_le (by omega)]; omega) =
    H_L[iu] :=
    List.getElem_take
  have hdrop0 : (H_L.take (iu + 1)).drop (iu + 1) = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_take_of_le (by omega)])
  rw [← hget, insertAfter_at_idx hL.take (by rw [List.length_take_of_le (by omega)]; omega) _,
    List.take_take, Nat.min_eq_left le_rfl, hdrop0,
    List.append_assoc, List.singleton_append]
  congr 1
  have hdrop := List.drop_eq_getElem_cons (l := H_R) (i := iv - 1) (by omega)
  simpa [show iv - 1 + 1 = iv by omega] using hdrop

/-- Bridge transition 4 (`cand4`, `iv → iv + 1`): deletes `H_R[iv]` from merged hull. -/
theorem bridge_cand4_list {H_L H_R : List ℕ} (hsep : ∀ a ∈ H_L, ∀ b ∈ H_R, a < b)
    {iu iv : ℕ} (hiv : iv < H_R.length) :
    H_L.take (iu + 1) ++ H_R.drop (iv + 1) =
      applyEventToList (H_L.take (iu + 1) ++ H_R.drop iv)
        ⟨H_L[iu]!, H_R[iv], H_R[iv + 1]!, true⟩ := by
  simp only [applyEventToList_eq, ↓reduceIte]
  have hnot : H_R[iv] ∉ H_L.take (iu + 1) := fun hm ↦ by
    have := hsep H_R[iv] (List.mem_of_mem_take hm) H_R[iv] (List.getElem_mem hiv); omega
  rw [List.erase_append_right _ hnot, List.drop_eq_getElem_cons hiv, List.erase_cons_head]

/-! ### Section 2: Pre-event consecutiveness & merged-hull geometry at time `t*` -/

/-- **Supporting Edge Consecutiveness (`supporting_edge_consec_in_lowerHull`)**:
If `u < v` in `S` and every other point `m ∈ S \ {u, v}` lies strictly above line `P u → P v`,
then `(u, v)` appears as a consecutive edge `(H[k], H[k + 1])` of `IsLowerHullList P S H`. -/
theorem supporting_edge_consec_in_lowerHull {P : ℕ → Point2D} {S : Finset ℕ} {H : List ℕ}
    (hx : ∀ i ∈ S, ∀ j ∈ S, i < j → (P i).1 < (P j).1)
    (hH : IsLowerHullList P S H) {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) (huv : u < v)
    (hsup : ∀ m ∈ S, m ≠ u → m ≠ v → 0 < cross2D (P u) (P v) (P m)) :
    ∃ k, ∃ hk : k + 1 < H.length, H[k] = u ∧ H[k + 1] = v := by
  have hH_inc := List.pairwise_iff_getElem.mp hH.1
  have hHpos : 0 < H.length := List.length_pos_iff.mpr hH.2.1
  have hHlast : H.length - 1 < H.length := Nat.sub_lt hHpos one_pos
  have hxuv : (P u).1 < (P v).1 := hx u hu v hv huv
  have hge_uv : ∀ m ∈ S, 0 ≤ cross2D (P u) (P v) (P m) := fun m hm ↦ by
    by_cases h : m = u ∨ m = v
    · rcases h with rfl | rfl <;> (simp only [cross2D_eq]; linarith)
    · push Not at h; exact (hsup m hm h.1 h.2).le
  have hmem_of_zero : ∀ w ∈ S, cross2D (P u) (P v) (P w) = 0 → w ∈ H := by
    intro w hw hw0
    by_contra hwH
    have h0lt : H[0] < w := by
      have h0le : H[0] ≤ w := by
        have := (hH.2.2.2.1 w hw).1; rwa [getElem!_pos H 0 hHpos] at this
      exact lt_of_le_of_ne h0le (fun heq ↦ hwH (heq ▸ List.getElem_mem hHpos))
    have hlast_lt : w < H[H.length - 1] := by
      have hle : w ≤ H[H.length - 1] := by
        have := (hH.2.2.2.1 w hw).2; rwa [getElem!_pos H (H.length - 1) hHlast] at this
      exact lt_of_le_of_ne hle (fun heq ↦ hwH (heq ▸ List.getElem_mem hHlast))
    have hex_k : ∃ k, ∃ hk : k + 1 < H.length, H[k] < w ∧ w < H[k + 1] := by
      have hfind : ∀ n (hn : n < H.length), H[n] < w →
          ∃ k, ∃ hk : k + 1 < H.length, H[k] < w ∧ w < H[k + 1] := by
        intro n hn hlt
        induction hrem : H.length - 1 - n generalizing n with
        | zero =>
          have hbn : H[n]'hn = H[H.length - 1]'hHlast := by congr 1; omega
          rw [hbn] at hlt; omega
        | succ r ih =>
          have hn1 : n + 1 < H.length := by omega
          rcases lt_trichotomy w H[n + 1] with hlt' | heq | hgt'
          · exact ⟨n, hn1, hlt, hlt'⟩
          · exact (hwH (heq ▸ List.getElem_mem hn1)).elim
          · exact ih (n + 1) hn1 hgt' (by omega)
      exact hfind 0 hHpos h0lt
    obtain ⟨k, hk, h1, h2⟩ := hex_k
    have hab_w := hH.2.2.2.2.2 k hk w hw h1 h2
    have hge1 := hge_uv H[k] (hH.2.2.1 _ (List.getElem_mem _))
    have hge2 := hge_uv H[k + 1] (hH.2.2.1 _ (List.getElem_mem _))
    have hx1 := hx _ (hH.2.2.1 _ (List.getElem_mem _)) w hw h1
    have hx2 := hx w hw _ (hH.2.2.1 _ (List.getElem_mem _)) h2
    have hident : ((P H[k + 1]).1 - (P H[k]).1) * cross2D (P u) (P v) (P w) =
        ((P H[k + 1]).1 - (P w).1) * cross2D (P u) (P v) (P H[k]) +
        ((P w).1 - (P H[k]).1) * cross2D (P u) (P v) (P H[k + 1]) +
        ((P v).1 - (P u).1) * cross2D (P H[k]) (P H[k + 1]) (P w) := by
      simp only [cross2D_eq]; ring
    rw [hw0, mul_zero] at hident
    nlinarith [mul_nonneg (show 0 ≤ (P H[k + 1]).1 - (P w).1 by linarith) hge1,
      mul_nonneg (show 0 ≤ (P w).1 - (P H[k]).1 by linarith) hge2,
      mul_pos (show 0 < (P v).1 - (P u).1 by linarith) hab_w]
  have huH : u ∈ H := hmem_of_zero u hu (by simp only [cross2D_eq]; ring)
  have hvH : v ∈ H := hmem_of_zero v hv (by simp only [cross2D_eq]; ring)
  obtain ⟨ku, hku, hku_eq⟩ := List.mem_iff_getElem.mp huH
  obtain ⟨kv, hkv, hkv_eq⟩ := List.mem_iff_getElem.mp hvH
  have hklt : ku < kv := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt'
    · omega
    · have := hH_inc kv ku hkv hku hlt'; omega
  have hconsec : ku + 1 = kv := by
    by_contra hne
    have hmid_lt : ku + 1 < kv := by omega
    set m := H[ku + 1]'(by omega)
    have hmS : m ∈ S := hH.2.2.1 _ (List.getElem_mem _)
    have hum : u < m := hku_eq ▸ hH_inc ku (ku + 1) hku (by omega) (by omega)
    have hmv : m < v := hkv_eq ▸ hH_inc (ku + 1) kv (by omega) hkv hmid_lt
    have hab_m := hsup m hmS (by omega) (by omega)
    have hidx : H[ku + 1]'(by omega) = m := rfl
    have hu_ge : 0 ≤ cross2D (P u) (P m) (P u) := by simp only [cross2D_eq]; linarith
    have hv_ge : 0 ≤ cross2D (P u) (P m) (P v) := by
      rw [← hku_eq]
      exact (isLowerHullList_edge_above hx hH (show ku + 1 < H.length by omega) hv
        (by rw [hku_eq]; omega) (by omega)).le
    have hanti : cross2D (P u) (P m) (P v) = -cross2D (P u) (P v) (P m) := by
      simp only [cross2D_eq]; ring
    linarith
  exact ⟨ku, by omega, hku_eq, by simpa [hconsec] using hkv_eq⟩

/-- **Pre-event Consecutiveness (`validFace_consec_before_time`)**:
Suppose `ev = (a, b, c)` is a valid 3D lower-hull face of `S` at time `t*`. If `H` is the exact
2D lower hull of `S` at any time `s < t*` close enough that every `m ∈ S \ {a, b, c}` lies strictly
above `a — b`, `b — c`, and `a — c`, then:
- if `D(a, b, c) > 0` (`isDel = true`), `[a, b, c]` appear consecutively as `H[k], H[k+1], H[k+2]`;
- if `D(a, b, c) < 0` (`isDel = false`), `[a, c]` appear consecutively as `H[k], H[k+1]`. -/
theorem validFace_consec_before_time {ε₁ ε₂ : ℝ} {R : Array Point2D} {S : Finset ℕ}
    (hchain : IsMaximalChain R.toList) (hS_lt : ∀ m ∈ S, m < R.size)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c)
    {s : ℝ} (hs_lt : s < time3 ε₁ ε₂ R[a]! R[b]! R[c]!)
    {H : List ℕ} (hH : IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) S H)
    (habove_ab : ∀ m ∈ S, m ≠ a → m ≠ b → m ≠ c →
      0 < cross2D (projT ε₁ ε₂ R[a]! s) (projT ε₁ ε₂ R[b]! s) (projT ε₁ ε₂ R[m]! s))
    (habove_bc : ∀ m ∈ S, m ≠ a → m ≠ b → m ≠ c →
      0 < cross2D (projT ε₁ ε₂ R[b]! s) (projT ε₁ ε₂ R[c]! s) (projT ε₁ ε₂ R[m]! s))
    (habove_ac : ∀ m ∈ S, m ≠ a → m ≠ b → m ≠ c →
      0 < cross2D (projT ε₁ ε₂ R[a]! s) (projT ε₁ ε₂ R[c]! s) (projT ε₁ ε₂ R[m]! s)) :
    (lexPos2 (cross2DMax R[a]! R[b]! R[c]!) →
      ∃ k, ∃ hk : k + 2 < H.length, H[k] = a ∧ H[k + 1] = b ∧ H[k + 2] = c) ∧
    (¬lexPos2 (cross2DMax R[a]! R[b]! R[c]!) →
      ∃ k, ∃ hk : k + 1 < H.length, H[k] = a ∧ H[k + 1] = c) := by
  let Ps : ℕ → Point2D := fun i ↦ projT ε₁ ε₂ R[i]! s
  have hx : ∀ i ∈ S, ∀ j ∈ S, i < j → (Ps i).1 < (Ps j).1 := fun i hi j hj hij ↦ by
    change R[i]!.1 < R[j]!.1
    rw [getElem!_pos R i (hS_lt i hi), getElem!_pos R j (hS_lt j hj)]
    exact (hchain i j (by simpa using hS_lt i hi) (by simpa using hS_lt j hj) hij).1
  have hD := h2D a b c (hS_lt a ha) (hS_lt b hb) (hS_lt c hc) (by omega) (by omega) (by omega)
  have hcr_eq : cross2D (Ps a) (Ps b) (Ps c) =
      (time3 ε₁ ε₂ R[a]! R[b]! R[c]! - s) *
        cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!) := by
    rw [cross2D_projT, time3_eq]; field_simp [hD.1]
  constructor
  · intro hpos2
    have hcr_pos : 0 < cross2D (Ps a) (Ps b) (Ps c) := by
      rw [hcr_eq]; exact mul_pos (by linarith) (hD.2.mpr hpos2)
    obtain ⟨k1, hk1, h1a, h1b⟩ := supporting_edge_consec_in_lowerHull hx hH ha hb hab
      (fun m hm hma hmb ↦ if hmc : m = c then hmc ▸ hcr_pos else habove_ab m hm hma hmb hmc)
    obtain ⟨k2, hk2, h2b, h2c⟩ := supporting_edge_consec_in_lowerHull hx hH hb hc hbc
      (fun m hm hmb hmc ↦ if hma : m = a then
        by rw [hma, show cross2D (Ps b) (Ps c) (Ps a) = cross2D (Ps a) (Ps b) (Ps c) by
          simp only [cross2D_eq]; ring]; exact hcr_pos
      else habove_bc m hm hma hmb hmc)
    have hk_eq : k1 + 1 = k2 := by
      by_contra hne
      have hinc := List.pairwise_iff_getElem.mp hH.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hinc (k1 + 1) k2 hk1 (by omega) hlt; omega
      · have := hinc k2 (k1 + 1) (by omega) hk1 hgt; omega
    refine ⟨k1, by omega, h1a, h1b, ?_⟩
    rw [show H[k1 + 2]'(by omega) = H[k2 + 1]'hk2 by congr 1; omega]; exact h2c
  · intro hneg2
    have hDneg : cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!) < 0 :=
      lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hneg2)) hD.1
    have hcr_neg : cross2D (Ps a) (Ps b) (Ps c) < 0 := by
      rw [hcr_eq]; exact mul_neg_of_pos_of_neg (by linarith) hDneg
    exact supporting_edge_consec_in_lowerHull hx hH ha hc (by omega) (fun m hm hma hmc ↦
      if hmb : m = b then by
        rw [hmb, show cross2D (Ps a) (Ps c) (Ps b) = -cross2D (Ps a) (Ps b) (Ps c) by
          simp only [cross2D_eq]; ring]; linarith
      else habove_ac m hm hma hmb hmc)

/-- **Bridge Endpoint Non-Deletion (Left)**: no valid face `(a, b, c)` of `L` at time `t*` can have
middle vertex `b = u` when `(u, v)` is the bridge between `L` and `R` on `(t* - δ, t*)`. -/
theorem no_movie_event_touches_bridge_mid_L {ε₁ ε₂ : ℝ} {R : Array Point2D} {L S_R : Finset ℕ}
    (hchain : IsMaximalChain R.toList)
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b)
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
    {a b c u v : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hab : a < b) (hbc : b < c)
    (hv : v ∈ S_R) (hbu : b = u)
    (hge_a : 0 ≤ cross2D (projT ε₁ ε₂ R[u]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[v]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[a]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!)))
    (hge_c : 0 ≤ cross2D (projT ε₁ ε₂ R[u]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[v]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[c]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))) : False := by
  subst hbu
  set t0 := time3 ε₁ ε₂ R[a]! R[b]! R[c]!
  let P0 : ℕ → Point2D := fun i ↦ projT ε₁ ε₂ R[i]! t0
  have ha' := hL_lt a ha; have hb' := hL_lt b hb; have hc' := hL_lt c hc; have hv' := hR_lt v hv
  have hbv : b < v := hsep b hb v hv
  have hcv : c < v := hsep c hc v hv
  have hD := h2D a b c ha' hb' hc' (by omega) (by omega) (by omega)
  have hcol : cross2D (P0 a) (P0 b) (P0 c) = 0 := cross2D_projT_self_at_time3 hD.1
  have hdet_ne := (h3D a b c v ha' hb' hc' hv' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).1
  have hxab : R[a]!.1 < R[b]!.1 := by
    rw [getElem!_pos R a ha', getElem!_pos R b hb']
    exact (hchain a b (by simpa using ha') (by simpa using hb') hab).1
  have hxbc : R[b]!.1 < R[c]!.1 := by
    rw [getElem!_pos R b hb', getElem!_pos R c hc']
    exact (hchain b c (by simpa using hb') (by simpa using hc') hbc).1
  have hxbv : R[b]!.1 < R[v]!.1 := by
    rw [getElem!_pos R b hb', getElem!_pos R v hv']
    exact (hchain b v (by simpa using hb') (by simpa using hv') hbv).1
  have hlin : (R[c]!.1 - R[b]!.1) * cross2D (P0 b) (P0 v) (P0 a) +
      (R[b]!.1 - R[a]!.1) * cross2D (P0 b) (P0 v) (P0 c) =
      (R[v]!.1 - R[b]!.1) * cross2D (P0 a) (P0 b) (P0 c) := by
    simp only [P0, projT_eq, cross2D_eq]; ring
  rw [hcol, mul_zero] at hlin
  have ha0 : cross2D (P0 b) (P0 v) (P0 a) = 0 := by
    nlinarith [mul_nonneg (show 0 ≤ R[c]!.1 - R[b]!.1 by linarith) hge_a,
      mul_nonneg (show 0 ≤ R[b]!.1 - R[a]!.1 by linarith) hge_c]
  have habv0 : cross2D (P0 a) (P0 b) (P0 v) = 0 := by
    have : cross2D (P0 a) (P0 b) (P0 v) = cross2D (P0 b) (P0 v) (P0 a) := by
      simp only [cross2D_eq]; ring
    rw [this, ha0]
  have hbridge := cross2D_projT_at_time3 (ε₂ := ε₂) hD.1 R[v]!
  change cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!) *
    cross2D (P0 a) (P0 b) (P0 v) = _ at hbridge
  rw [habv0, mul_zero] at hbridge
  have hnz : (R[b]!.1 - R[a]!.1) * det4Pt (lift3DEps ε₁ ε₂ R[a]!) (lift3DEps ε₁ ε₂ R[b]!)
      (lift3DEps ε₁ ε₂ R[c]!) (lift3DEps ε₁ ε₂ R[v]!) ≠ 0 :=
    mul_ne_zero (by linarith) hdet_ne
  exact hnz hbridge.symm

/-- **Bridge Endpoint Non-Deletion (Right)**: symmetric to `no_movie_event_touches_bridge_mid_L`. -/
theorem no_movie_event_touches_bridge_mid_R {ε₁ ε₂ : ℝ} {R : Array Point2D} {L S_R : Finset ℕ}
    (hchain : IsMaximalChain R.toList)
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b)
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
    {a b c u v : ℕ} (ha : a ∈ S_R) (hb : b ∈ S_R) (hc : c ∈ S_R) (hab : a < b) (hbc : b < c)
    (hu : u ∈ L) (hbv : b = v)
    (hge_a : 0 ≤ cross2D (projT ε₁ ε₂ R[u]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[v]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[a]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!)))
    (hge_c : 0 ≤ cross2D (projT ε₁ ε₂ R[u]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[v]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[c]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))) : False := by
  subst hbv
  set t0 := time3 ε₁ ε₂ R[a]! R[b]! R[c]!
  let P0 : ℕ → Point2D := fun i ↦ projT ε₁ ε₂ R[i]! t0
  have ha' := hR_lt a ha; have hb' := hR_lt b hb; have hc' := hR_lt c hc; have hu' := hL_lt u hu
  have hua : u < a := hsep u hu a ha
  have hub : u < b := hsep u hu b hb
  have hD := h2D a b c ha' hb' hc' (by omega) (by omega) (by omega)
  have hcol : cross2D (P0 a) (P0 b) (P0 c) = 0 := cross2D_projT_self_at_time3 hD.1
  have hdet_ne := (h3D a b c u ha' hb' hc' hu' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).1
  have hxab : R[a]!.1 < R[b]!.1 := by
    rw [getElem!_pos R a ha', getElem!_pos R b hb']
    exact (hchain a b (by simpa using ha') (by simpa using hb') hab).1
  have hxbc : R[b]!.1 < R[c]!.1 := by
    rw [getElem!_pos R b hb', getElem!_pos R c hc']
    exact (hchain b c (by simpa using hb') (by simpa using hc') hbc).1
  have hxub : R[u]!.1 < R[b]!.1 := by
    rw [getElem!_pos R u hu', getElem!_pos R b hb']
    exact (hchain u b (by simpa using hu') (by simpa using hb') hub).1
  have hlin : (R[c]!.1 - R[b]!.1) * cross2D (P0 u) (P0 b) (P0 a) +
      (R[b]!.1 - R[a]!.1) * cross2D (P0 u) (P0 b) (P0 c) =
      (R[b]!.1 - R[u]!.1) * cross2D (P0 a) (P0 b) (P0 c) := by
    simp only [P0, projT_eq, cross2D_eq]; ring
  rw [hcol, mul_zero] at hlin
  have ha0 : cross2D (P0 u) (P0 b) (P0 a) = 0 := by
    nlinarith [mul_nonneg (show 0 ≤ R[c]!.1 - R[b]!.1 by linarith) hge_a,
      mul_nonneg (show 0 ≤ R[b]!.1 - R[a]!.1 by linarith) hge_c]
  have habu0 : cross2D (P0 a) (P0 b) (P0 u) = 0 := by
    have : cross2D (P0 a) (P0 b) (P0 u) = -cross2D (P0 u) (P0 b) (P0 a) := by
      simp only [cross2D_eq]; ring
    rw [this, ha0, neg_zero]
  have hbridge := cross2D_projT_at_time3 (ε₂ := ε₂) hD.1 R[u]!
  change cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!) *
    cross2D (P0 a) (P0 b) (P0 u) = _ at hbridge
  rw [habu0, mul_zero] at hbridge
  have hnz : (R[b]!.1 - R[a]!.1) * det4Pt (lift3DEps ε₁ ε₂ R[a]!) (lift3DEps ε₁ ε₂ R[b]!)
      (lift3DEps ε₁ ε₂ R[c]!) (lift3DEps ε₁ ε₂ R[u]!) ≠ 0 :=
    mul_ne_zero (by linarith) hdet_ne
  exact hnz hbridge.symm

/-- **Uniqueness of Shared-Edge Event Time (`bridge_cand_time_inj`)**:
If two triples share two distinct vertices `u, v` (`{u, v, x}` and `{u, v, y}` with `x ≠ y`),
they CANNOT have equal `time3` (else all 4 lifted points are coplanar, contradicting `h3D`). -/
theorem bridge_cand_time_inj {ε₁ ε₂ : ℝ} {R : Array Point2D}
    (hchain : IsMaximalChain R.toList)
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
    {u v x y : ℕ} (hu : u < R.size) (hv : v < R.size) (hx : x < R.size) (hy : y < R.size)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (ht : time3 ε₁ ε₂ R[u]! R[v]! R[x]! = time3 ε₁ ε₂ R[u]! R[v]! R[y]!) : False := by
  have hD1 := (h2D u v x hu hv hx huv hvx hux.symm).1
  have hD2 := (h2D u v y hu hv hy huv hvy huy.symm).1
  have hcol2 : cross2D (projT ε₁ ε₂ R[u]! (time3 ε₁ ε₂ R[u]! R[v]! R[x]!))
      (projT ε₁ ε₂ R[v]! (time3 ε₁ ε₂ R[u]! R[v]! R[x]!))
      (projT ε₁ ε₂ R[y]! (time3 ε₁ ε₂ R[u]! R[v]! R[x]!)) = 0 := by
    rw [ht]; exact cross2D_projT_self_at_time3 hD2
  have hbr := cross2D_projT_at_time3 (ε₂ := ε₂) hD1 R[y]!
  rw [hcol2, mul_zero] at hbr
  have hxuv : R[v]!.1 - R[u]!.1 ≠ 0 := sub_ne_zero.mpr
    (maximalChain_x_inj hchain hv hu huv.symm)
  have hdet := (h3D u v x y hu hv hx hy huv hux huy hvx hvy hxy).1
  exact mul_ne_zero hxuv hdet hbr.symm

/-- Symmetry of `time3` under cyclic/transposition permutations of `(a, b, c)`. -/
theorem time3_perm_eq (ε₁ ε₂ : ℝ) (a b c : Point2D) :
    time3 ε₁ ε₂ a c b = time3 ε₁ ε₂ a b c ∧
    time3 ε₁ ε₂ b a c = time3 ε₁ ε₂ a b c ∧
    time3 ε₁ ε₂ b c a = time3 ε₁ ε₂ a b c ∧
    time3 ε₁ ε₂ c a b = time3 ε₁ ε₂ a b c ∧
    time3 ε₁ ε₂ c b a = time3 ε₁ ε₂ a b c := by
  have h23 := time3_swap23 ε₁ ε₂
  have h12 : ∀ p q r : Point2D, time3 ε₁ ε₂ q p r = time3 ε₁ ε₂ p q r := fun p q r ↦ by
    simp only [time3_eq, crossUZ_eq, cross2D_eq, dual2DEps_eq]
    have h1 : (p.1 - q.1) * (-r.1 * r.2 + ε₂ * r.1 ^ 3 - (-q.1 * q.2 + ε₂ * q.1 ^ 3)) -
        (-p.1 * p.2 + ε₂ * p.1 ^ 3 - (-q.1 * q.2 + ε₂ * q.1 ^ 3)) * (r.1 - q.1) =
        -((q.1 - p.1) * (-r.1 * r.2 + ε₂ * r.1 ^ 3 - (-p.1 * p.2 + ε₂ * p.1 ^ 3)) -
          (-q.1 * q.2 + ε₂ * q.1 ^ 3 - (-p.1 * p.2 + ε₂ * p.1 ^ 3)) * (r.1 - p.1)) := by ring
    have h2 : (-p.2 + ε₁ * p.1 ^ 2 - (-q.2 + ε₁ * q.1 ^ 2)) * (-r.1 - -q.1) -
        (-p.1 - -q.1) * (-r.2 + ε₁ * r.1 ^ 2 - (-q.2 + ε₁ * q.1 ^ 2)) =
        -((-q.2 + ε₁ * q.1 ^ 2 - (-p.2 + ε₁ * p.1 ^ 2)) * (-r.1 - -p.1) -
          (-q.1 - -p.1) * (-r.2 + ε₁ * r.1 ^ 2 - (-p.2 + ε₁ * p.1 ^ 2))) := by ring
    rw [h1, h2, neg_div_neg_eq]
  refine ⟨h23 a b c, h12 a b c, ?_, ?_, ?_⟩
  · rw [h23 b a c, h12 a b c]
  · rw [h12 a c b, h23 a b c]
  · rw [h23 c a b, h12 a c b, h23 a b c]

/-- **Left Sub-Hull Event Validity on `L ∪ S_R` (`movieL_valid_on_union`)**:
If `(a, b, c)` is a valid 3D lower-hull face of `L` at time `t0` with `c ≤ u`, and `(u, v)`
supports all of `L ∪ S_R` weakly at `t0` (`∀ m ∈ L ∪ S_R, 0 ≤ cross2D (P0 u) (P0 v) (P0 m)`),
then `(a, b, c)` is a valid 3D lower-hull face of `L ∪ S_R`. -/
theorem movieL_valid_on_union {ε₁ ε₂ : ℝ} {R : Array Point2D} {L S_R : Finset ℕ}
    (hchain : IsMaximalChain R.toList)
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b)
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
    {a b c u v : ℕ} (hvL : ValidLowerHullFaceOn R L a b c)
    (hu : u ∈ L) (hv : v ∈ S_R) (hcu : c ≤ u)
    (hbr_ge : ∀ m ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[u]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[v]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[m]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))) :
    ValidLowerHullFaceOn R (L ∪ S_R) a b c := by
  have hab : a < b := hvL.2.2.2.1; have hbc : b < c := hvL.2.2.2.2.1
  have hU_lt : ∀ m ∈ L ∪ S_R, m < R.size := fun m hm ↦
    (Finset.mem_union.mp hm).elim (hL_lt m) (hR_lt m)
  rw [validLowerHullFaceOn_iff_collinear_above hchain hU_lt h2D h3D
    (Finset.mem_union_left _ hvL.1) (Finset.mem_union_left _ hvL.2.1)
    (Finset.mem_union_left _ hvL.2.2.1) hab hbc]
  have habL := (validLowerHullFaceOn_iff_collinear_above hchain hL_lt h2D h3D
    hvL.1 hvL.2.1 hvL.2.2.1 hab hbc).mp hvL
  set t0 := time3 ε₁ ε₂ R[a]! R[b]! R[c]!
  let P0 : ℕ → Point2D := fun i ↦ projT ε₁ ε₂ R[i]! t0
  have hx : ∀ i ∈ L ∪ S_R, ∀ j ∈ L ∪ S_R, i < j → (P0 i).1 < (P0 j).1 := fun i hi j hj hij ↦ by
    change R[i]!.1 < R[j]!.1
    rw [getElem!_pos R i (hU_lt i hi), getElem!_pos R j (hU_lt j hj)]
    exact (hchain i j (by simpa using hU_lt i hi) (by simpa using hU_lt j hj) hij).1
  intro m hm hma hmb hmc
  rcases Finset.mem_union.mp hm with hmL | hmR
  · exact habL m hmL hma hmb hmc
  · -- `m ∈ S_R`, so `a < c ≤ u < m`, `u < v`. First show `0 ≤ cross2D (P0 a) (P0 c) (P0 m)`,
    -- then strictness follows from `h3D`!
    have hD := (h2D a b c (hL_lt _ hvL.1) (hL_lt _ hvL.2.1) (hL_lt _ hvL.2.2.1)
      (by omega) (by omega) (by omega)).1
    have hne0 : cross2D (P0 a) (P0 c) (P0 m) ≠ 0 := by
      intro h0
      have hbr := cross2D_projT_ac_at_time3 (ε₂ := ε₂) hD R[m]!
      change cross2D _ _ _ * cross2D (P0 a) (P0 c) (P0 m) = _ at hbr
      rw [h0, mul_zero] at hbr
      have hxac : R[c]!.1 - R[a]!.1 ≠ 0 :=
        ne_of_gt (sub_pos.mpr (hx a (Finset.mem_union_left _ hvL.1) c
          (Finset.mem_union_left _ hvL.2.2.1) (by omega)))
      have hdet := (h3D a b c m (hL_lt _ hvL.1) (hL_lt _ hvL.2.1) (hL_lt _ hvL.2.2.1) (hR_lt m hmR)
        (by omega) (by omega) hma.symm (by omega) hmb.symm hmc.symm).1
      exact mul_ne_zero hxac hdet hbr.symm
    suffices hge : 0 ≤ cross2D (P0 a) (P0 c) (P0 m) from lt_of_le_of_ne hge hne0.symm
    have ha_br := hbr_ge a (Finset.mem_union_left _ hvL.1)
    have hm_br := hbr_ge m (Finset.mem_union_right _ hmR)
    have hu_ac : 0 ≤ cross2D (P0 a) (P0 c) (P0 u) := by
      by_cases heq : u = c
      · rw [heq]; simp only [cross2D_eq]; linarith
      · exact (habL u hu (by omega) (by omega) heq).le
    have hxac := hx a (Finset.mem_union_left _ hvL.1) c (Finset.mem_union_left _ hvL.2.2.1)
      (by omega)
    have hxau := hx a (Finset.mem_union_left _ hvL.1) u (Finset.mem_union_left _ hu) (by omega)
    have hxuv := hx u (Finset.mem_union_left _ hu) v (Finset.mem_union_right _ hv) (hsep u hu v hv)
    have hxum := hx u (Finset.mem_union_left _ hu) m (Finset.mem_union_right _ hmR)
      (hsep u hu m hmR)
    -- Express `((P0 u).1 - (P0 a).1) * ((P0 v).1 - (P0 u).1) * cross2D (P0 a) (P0 c) (P0 m)`!
    -- Wait: use `cross2D (P0 a) (P0 u) (P0 m) ≥ 0` first from `ha_br, hm_br`, then combine with
    -- `hu_ac ≥ 0`!
    have haum : 0 ≤ cross2D (P0 a) (P0 u) (P0 m) := by
      have hid : ((P0 v).1 - (P0 u).1) * cross2D (P0 a) (P0 u) (P0 m) =
          ((P0 m).1 - (P0 u).1) * cross2D (P0 u) (P0 v) (P0 a) +
          ((P0 u).1 - (P0 a).1) * cross2D (P0 u) (P0 v) (P0 m) := by
        simp only [cross2D_eq]; ring
      nlinarith [mul_nonneg (show 0 ≤ (P0 m).1 - (P0 u).1 by linarith) ha_br,
        mul_nonneg (show 0 ≤ (P0 u).1 - (P0 a).1 by linarith) hm_br]
    have hid2 : ((P0 u).1 - (P0 a).1) * cross2D (P0 a) (P0 c) (P0 m) =
        ((P0 m).1 - (P0 a).1) * cross2D (P0 a) (P0 c) (P0 u) +
        ((P0 c).1 - (P0 a).1) * cross2D (P0 a) (P0 u) (P0 m) := by
      simp only [cross2D_eq]; ring
    nlinarith [mul_nonneg (show 0 ≤ (P0 m).1 - (P0 a).1 by linarith) hu_ac,
      mul_nonneg (show 0 ≤ (P0 c).1 - (P0 a).1 by linarith) haum]

/-- **Right Sub-Hull Event Validity on `L ∪ S_R` (`movieR_valid_on_union`)**: symmetric to
`movieL_valid_on_union`. -/
theorem movieR_valid_on_union {ε₁ ε₂ : ℝ} {R : Array Point2D} {L S_R : Finset ℕ}
    (hchain : IsMaximalChain R.toList)
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b)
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
    {a b c u v : ℕ} (hvR : ValidLowerHullFaceOn R S_R a b c)
    (hu : u ∈ L) (hv : v ∈ S_R) (hva : v ≤ a)
    (hbr_ge : ∀ m ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[u]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[v]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[m]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))) :
    ValidLowerHullFaceOn R (L ∪ S_R) a b c := by
  have hab : a < b := hvR.2.2.2.1; have hbc : b < c := hvR.2.2.2.2.1
  have hU_lt : ∀ m ∈ L ∪ S_R, m < R.size := fun m hm ↦
    (Finset.mem_union.mp hm).elim (hL_lt m) (hR_lt m)
  rw [validLowerHullFaceOn_iff_collinear_above hchain hU_lt h2D h3D
    (Finset.mem_union_right _ hvR.1) (Finset.mem_union_right _ hvR.2.1)
    (Finset.mem_union_right _ hvR.2.2.1) hab hbc]
  have habR := (validLowerHullFaceOn_iff_collinear_above hchain hR_lt h2D h3D
    hvR.1 hvR.2.1 hvR.2.2.1 hab hbc).mp hvR
  set t0 := time3 ε₁ ε₂ R[a]! R[b]! R[c]!
  let P0 : ℕ → Point2D := fun i ↦ projT ε₁ ε₂ R[i]! t0
  have hx : ∀ i ∈ L ∪ S_R, ∀ j ∈ L ∪ S_R, i < j → (P0 i).1 < (P0 j).1 := fun i hi j hj hij ↦ by
    change R[i]!.1 < R[j]!.1
    rw [getElem!_pos R i (hU_lt i hi), getElem!_pos R j (hU_lt j hj)]
    exact (hchain i j (by simpa using hU_lt i hi) (by simpa using hU_lt j hj) hij).1
  intro m hm hma hmb hmc
  rcases Finset.mem_union.mp hm with hmL | hmR
  · have hD := (h2D a b c (hR_lt _ hvR.1) (hR_lt _ hvR.2.1) (hR_lt _ hvR.2.2.1)
      (by omega) (by omega) (by omega)).1
    have hne0 : cross2D (P0 a) (P0 c) (P0 m) ≠ 0 := by
      intro h0
      have hbr := cross2D_projT_ac_at_time3 (ε₂ := ε₂) hD R[m]!
      change cross2D _ _ _ * cross2D (P0 a) (P0 c) (P0 m) = _ at hbr
      rw [h0, mul_zero] at hbr
      have hxac : R[c]!.1 - R[a]!.1 ≠ 0 :=
        ne_of_gt (sub_pos.mpr (hx a (Finset.mem_union_right _ hvR.1) c
          (Finset.mem_union_right _ hvR.2.2.1) (by omega)))
      have hdet := (h3D a b c m (hR_lt _ hvR.1) (hR_lt _ hvR.2.1) (hR_lt _ hvR.2.2.1) (hL_lt m hmL)
        (by omega) (by omega) hma.symm (by omega) hmb.symm hmc.symm).1
      exact mul_ne_zero hxac hdet hbr.symm
    suffices hge : 0 ≤ cross2D (P0 a) (P0 c) (P0 m) from lt_of_le_of_ne hge hne0.symm
    have hc_br := hbr_ge c (Finset.mem_union_right _ hvR.2.2.1)
    have hm_br := hbr_ge m (Finset.mem_union_left _ hmL)
    have hv_ac : 0 ≤ cross2D (P0 a) (P0 c) (P0 v) := by
      by_cases heq : v = a
      · rw [heq]; simp only [cross2D_eq]; linarith
      · exact (habR v hv heq (by omega) (by omega)).le
    have hxac := hx a (Finset.mem_union_right _ hvR.1) c (Finset.mem_union_right _ hvR.2.2.1)
      (by omega)
    have hxvc := hx v (Finset.mem_union_right _ hv) c (Finset.mem_union_right _ hvR.2.2.1)
      (by omega)
    have hxuv := hx u (Finset.mem_union_left _ hu) v (Finset.mem_union_right _ hv) (hsep u hu v hv)
    have hxmv := hx m (Finset.mem_union_left _ hmL) v (Finset.mem_union_right _ hv)
      (hsep m hmL v hv)
    have hmvc : 0 ≤ cross2D (P0 v) (P0 c) (P0 m) := by
      have hid : ((P0 v).1 - (P0 u).1) * cross2D (P0 v) (P0 c) (P0 m) =
          ((P0 v).1 - (P0 m).1) * cross2D (P0 u) (P0 v) (P0 c) +
          ((P0 c).1 - (P0 v).1) * cross2D (P0 u) (P0 v) (P0 m) := by
        simp only [cross2D_eq]; ring
      nlinarith [mul_nonneg (show 0 ≤ (P0 v).1 - (P0 m).1 by linarith) hc_br,
        mul_nonneg (show 0 ≤ (P0 c).1 - (P0 v).1 by linarith) hm_br]
    have hid2 : ((P0 c).1 - (P0 v).1) * cross2D (P0 a) (P0 c) (P0 m) =
        ((P0 c).1 - (P0 m).1) * cross2D (P0 a) (P0 c) (P0 v) +
        ((P0 c).1 - (P0 a).1) * cross2D (P0 v) (P0 c) (P0 m) := by
      simp only [cross2D_eq]; ring
    nlinarith [mul_nonneg (show 0 ≤ (P0 c).1 - (P0 m).1 by linarith) hv_ac,
      mul_nonneg (show 0 ≤ (P0 c).1 - (P0 a).1 by linarith) hmvc]
  · exact habR m hmR hma hmb hmc

/-- **Bridge Event Validity on `L ∪ S_R` (`bridge_event_valid_on_union`)**:
If `a < b < c` in `L ∪ S_R` become collinear at `t0 = time3 a b c`, and at `t0` some pair
`{x, y} ⊆ {a, b, c}` (`x < y`) weakly supports ALL of `L ∪ S_R`
(`∀ m, 0 ≤ cross2D (P0 x) (P0 y) (P0 m)`),
then `(a, b, c)` is a valid 3D lower-hull face of `L ∪ S_R`. -/
theorem bridge_event_valid_on_union {ε₁ ε₂ : ℝ} {R : Array Point2D} {S : Finset ℕ}
    (hchain : IsMaximalChain R.toList) (hS_lt : ∀ m ∈ S, m < R.size)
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
    {a b c x y : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c)
    (hx_mem : x = a ∨ x = b ∨ x = c) (hy_mem : y = a ∨ y = b ∨ y = c) (hxy : x < y)
    (hsup : ∀ m ∈ S, 0 ≤ cross2D (projT ε₁ ε₂ R[x]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[y]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))
      (projT ε₁ ε₂ R[m]! (time3 ε₁ ε₂ R[a]! R[b]! R[c]!))) :
    ValidLowerHullFaceOn R S a b c := by
  rw [validLowerHullFaceOn_iff_collinear_above hchain hS_lt h2D h3D ha hb hc hab hbc]
  set t0 := time3 ε₁ ε₂ R[a]! R[b]! R[c]!
  let P0 : ℕ → Point2D := fun i ↦ projT ε₁ ε₂ R[i]! t0
  have hD := (h2D a b c (hS_lt a ha) (hS_lt b hb) (hS_lt c hc)
    (by omega) (by omega) (by omega)).1
  have hcol : cross2D (P0 a) (P0 b) (P0 c) = 0 := cross2D_projT_self_at_time3 hD
  have hx_lt : ∀ i ∈ S, ∀ j ∈ S, i < j → (P0 i).1 < (P0 j).1 := fun i hi j hj hij ↦ by
    change R[i]!.1 < R[j]!.1
    rw [getElem!_pos R i (hS_lt i hi), getElem!_pos R j (hS_lt j hj)]
    exact (hchain i j (by simpa using hS_lt i hi) (by simpa using hS_lt j hj) hij).1
  intro m hm hma hmb hmc
  have hne0 : cross2D (P0 a) (P0 c) (P0 m) ≠ 0 := by
    intro h0
    have hbr := cross2D_projT_ac_at_time3 (ε₂ := ε₂) hD R[m]!
    change cross2D _ _ _ * cross2D (P0 a) (P0 c) (P0 m) = _ at hbr
    rw [h0, mul_zero] at hbr
    have hxac : R[c]!.1 - R[a]!.1 ≠ 0 := ne_of_gt (sub_pos.mpr (hx_lt a ha c hc (by omega)))
    have hdet := (h3D a b c m (hS_lt a ha) (hS_lt b hb) (hS_lt c hc) (hS_lt m hm)
      (by omega) (by omega) hma.symm (by omega) hmb.symm hmc.symm).1
    exact mul_ne_zero hxac hdet hbr.symm
  suffices hge : 0 ≤ cross2D (P0 a) (P0 c) (P0 m) from lt_of_le_of_ne hge hne0.symm
  have hm_xy := hsup m hm
  have hxab := hx_lt a ha b hb hab
  have hxbc := hx_lt b hb c hc hbc
  have hxac := lt_trans hxab hxbc
  -- Since `a, b, c` are collinear on `P0`, `cross2D (P0 x) (P0 y) (P0 m)` is a positive scalar
  -- multiple of `cross2D (P0 a) (P0 c) (P0 m)`!
  rcases hx_mem with hx_eq | hx_eq | hx_eq <;> rcases hy_mem with hy_eq | hy_eq | hy_eq
  all_goals try omega
  · rw [hx_eq, hy_eq] at hm_xy
    have hid : ((P0 b).1 - (P0 a).1) * cross2D (P0 a) (P0 c) (P0 m) =
        ((P0 c).1 - (P0 a).1) * cross2D (P0 a) (P0 b) (P0 m) +
        ((P0 m).1 - (P0 a).1) * cross2D (P0 a) (P0 c) (P0 b) := by
      simp only [cross2D_eq]; ring
    have hcol' : cross2D (P0 a) (P0 c) (P0 b) = 0 := by
      have : cross2D (P0 a) (P0 c) (P0 b) = -cross2D (P0 a) (P0 b) (P0 c) := by
        simp only [cross2D_eq]; ring
      rw [this, hcol, neg_zero]
    rw [hcol', mul_zero, add_zero] at hid
    nlinarith [mul_nonneg (show 0 ≤ (P0 c).1 - (P0 a).1 by linarith) hm_xy]
  · rw [hx_eq, hy_eq] at hm_xy
    exact hm_xy
  · rw [hx_eq, hy_eq] at hm_xy
    have hid : ((P0 c).1 - (P0 b).1) * cross2D (P0 a) (P0 c) (P0 m) =
        ((P0 c).1 - (P0 a).1) * cross2D (P0 b) (P0 c) (P0 m) -
        ((P0 c).1 - (P0 m).1) * cross2D (P0 a) (P0 b) (P0 c) := by
      simp only [cross2D_eq]; ring
    rw [hcol, mul_zero, sub_zero] at hid
    nlinarith [mul_nonneg (show 0 ≤ (P0 c).1 - (P0 a).1 by linarith) hm_xy]

end

end Papers.arxiv_2007_08123

