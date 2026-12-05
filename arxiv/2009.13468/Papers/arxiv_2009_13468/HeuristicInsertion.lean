module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Samitha Samaranayake,
   "Shareability Network Based Decomposition Approach for Solving Large-scale Single School
   Routing Problems", arXiv:2009.13468v2, https://arxiv.org/abs/2009.13468, DOI:
   https://doi.org/10.1016/j.trc.2022.103691. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_13468.RoadNetwork

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Appendix A: Heuristic Insertion Path-TSP Solver (Algorithm 3)

Formalization of Algorithm 3 (`HeuristicFeasibilityCheck`) from Appendix A for the Single School
Routing Problem (SSRP):

1. **List insertion and exact incremental delta**: `insertAt`, `insertionDelta`,
   `openRouteCost_insertAt_eq`, and `insertionDelta_nonneg` under nonnegativity and the triangle
   inequality.
2. **Linear-scan greedy insertion and soundness**: `bestInsertionStep`, `bestInsertionFold`,
   `bestInsertionIndex`, `bestInsertionRoute`, `bestInsertionCost`, `heuristicFeasibilityCheck`,
   and `heuristicFeasibilityCheck_sound` (showing that acceptance by Algorithm 3 implies true
   path-TSP feasibility of `insert s τ`).
3. **Strict suboptimality witness**: `suboptRoadNetwork` on a strongly connected asymmetric
   `Fin 4` road network showing `minOpenRouteCost < bestInsertionCost`
   (`exists_heuristicInsert_strictly_suboptimal`).

## Main declarations

- `insertAt`, `insertAt_perm`, `map_insertAt`, `insertionDelta`, `openRouteCost_insertAt_eq`,
  `insertionDelta_nonneg`.
- `bestInsertionStep`, `bestInsertionFold`, `bestInsertionIndex`, `bestInsertionRoute`,
  `bestInsertionCost`, `bestInsertionCost_eq_openRouteCost`, `heuristicFeasibilityCheck`,
  `heuristicFeasibilityCheck_sound`.
- `suboptRoadQuiver`, `suboptRoadNetwork`, `isStronglyConnected_suboptRoadQuiver`,
  `suboptRoadNetwork_roadTime`, `exists_heuristicInsert_strictly_suboptimal`.

## Source correspondence

- `appendix.tex` (`arXiv:2009.13468v2`, Appendix A,
  `\label{apend:tsp}`, Algorithm 3 `\label{alg3}`, lines 1–53).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2009_13468

section HeuristicInsertion

/-- Insert element `x` at index `i` of `r : List β` (`r.take i ++ [x] ++ r.drop i`). -/
def insertAt {β : Type*} (x : β) (i : ℕ) (r : List β) : List β := r.take i ++ [x] ++ r.drop i

lemma insertAt_def {β : Type*} (x : β) (i : ℕ) (r : List β) :
    insertAt x i r = r.take i ++ [x] ++ r.drop i := rfl

@[simp, grind =]
lemma insertAt_zero {β : Type*} (x : β) (r : List β) : insertAt x 0 r = x :: r := rfl

/-- `insertAt x i r` is always a permutation of `x :: r`. -/
theorem insertAt_perm {β : Type*} (x : β) (i : ℕ) (r : List β) :
    List.Perm (insertAt x i r) (x :: r) := by
  rw [insertAt_def, List.append_assoc, List.singleton_append]
  have hperm := @List.perm_middle _ x (r.take i) (r.drop i)
  rw [List.take_append_drop] at hperm; exact hperm

/-- `insertAt` commutes with `List.map`. -/
@[simp, grind =]
theorem map_insertAt {β V : Type*} (f : β → V) (x : β) (i : ℕ) (r : List β) :
    (insertAt x i r).map f = insertAt (f x) i (r.map f) := by
  simp [insertAt_def, List.map_take, List.map_drop]

/-- Incremental travel-time change (Algorithm 3 lines 20–35) from inserting student `s` at position
`i ∈ {0, …, r.length}` of route `r`. -/
def insertionDelta {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (r : List β) (s : β) (i : ℕ) : ℝ :=
  if i = 0 then match r with | [] => w (loc s) dest | a :: _ => w (loc s) (loc a)
  else if i = r.length then match r.getLast? with
    | none => 0 | some a => w (loc a) (loc s) + w (loc s) dest - w (loc a) dest
  else match r.drop (i - 1) with
    | a :: b :: _ => w (loc a) (loc s) + w (loc s) (loc b) - w (loc a) (loc b) | _ => 0

lemma insertionDelta_def {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (r : List β) (s : β) (i : ℕ) :
    insertionDelta w loc dest r s i =
      (if i = 0 then match r with | [] => w (loc s) dest | a :: _ => w (loc s) (loc a)
      else if i = r.length then match r.getLast? with
        | none => 0 | some a => w (loc a) (loc s) + w (loc s) dest - w (loc a) dest
      else match r.drop (i - 1) with
        | a :: b :: _ => w (loc a) (loc s) + w (loc s) (loc b) - w (loc a) (loc b) | _ => 0) := rfl

private lemma openRouteCost_append_singleton {V : Type*} (w : V → V → ℝ) (dest x : V) :
    ∀ (r : List V), r ≠ [] →
      openRouteCost w dest (r ++ [x]) = openRouteCost w dest r +
        match r.getLast? with | none => 0 | some a => w a x + w x dest - w a dest
  | [], h => (h rfl).elim
  | [a], _ => by simp only [List.singleton_append, openRouteCost_cons_cons,
      openRouteCost_singleton, List.getLast?_singleton]; ring
  | a :: b :: r, _ => by
    have ih := openRouteCost_append_singleton w dest x (b :: r) (List.cons_ne_nil b r)
    rw [List.cons_append] at ih
    rw [List.cons_append, List.cons_append, openRouteCost_cons_cons, ih, openRouteCost_cons_cons,
      List.getLast?_cons_cons]; ring

private lemma openRouteCost_insertAt_succ {V : Type*} (w : V → V → ℝ) (dest x : V) :
    ∀ (k : ℕ) (r : List V), k + 1 < r.length →
      openRouteCost w dest (insertAt x (k + 1) r) = openRouteCost w dest r +
        match r.drop k with | a :: b :: _ => w a x + w x b - w a b | _ => 0
  | 0, a :: b :: r, _ => by
    simp only [insertAt_def, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.cons_append, List.nil_append, openRouteCost_cons_cons]; ring
  | 0, [_], hk | 0, [], hk | _ + 1, [_], hk | _ + 1, [], hk => by simp at hk
  | k + 1, a :: b :: r, hk => by
    have ih := openRouteCost_insertAt_succ w dest x k (b :: r) (by simpa using hk)
    have hhead : insertAt x (k + 1) (b :: r) = b :: (r.take k ++ [x] ++ r.drop k) := by
      simp [insertAt_def]
    rw [show k + 1 + 1 = k + 2 from rfl] at hk ⊢
    calc openRouteCost w dest (insertAt x (k + 2) (a :: b :: r))
        = openRouteCost w dest (a :: insertAt x (k + 1) (b :: r)) := by simp [insertAt_def]
      _ = w a b + openRouteCost w dest (insertAt x (k + 1) (b :: r)) := by
            rw [hhead, openRouteCost_cons_cons, ← hhead]
      _ = openRouteCost w dest (a :: b :: r) + match (a :: b :: r).drop (k + 1) with
            | u :: v :: _ => w u x + w x v - w u v | _ => 0 := by
            rw [ih, openRouteCost_cons_cons, List.drop_succ_cons]; ring

/-- Exact incremental cost identity for Algorithm 3 on nonempty routes `r` with `i ≤ r.length`. -/
theorem openRouteCost_insertAt_eq {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    {r : List β} (hr : r ≠ []) (s : β) {i : ℕ} (hi : i ≤ r.length) :
    openRouteCost w dest ((insertAt s i r).map loc) =
      openRouteCost w dest (r.map loc) + insertionDelta w loc dest r s i := by
  rw [insertionDelta_def, map_insertAt]
  split_ifs with hi0 hilen
  · subst hi0; cases r with
    | nil => exact (hr rfl).elim
    | cons _ _ => simp only [insertAt_zero, List.map_cons, openRouteCost_cons_cons]; ring
  · subst hilen
    have hins : insertAt (loc s) r.length (r.map loc) = r.map loc ++ [loc s] := by
      rw [insertAt_def, ← show (r.map loc).length = r.length by simp,
        List.take_length, List.drop_length, List.append_nil]
    rw [hins, openRouteCost_append_singleton w dest (loc s) (r.map loc)
      (mt List.map_eq_nil_iff.mp hr), List.getLast?_map]
    cases r.getLast? <;> simp
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 :=
      ⟨i - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hi0)).symm⟩
    rw [openRouteCost_insertAt_succ w dest (loc s) k (r.map loc)
      (by simpa using Nat.lt_of_le_of_ne hi hilen), Nat.add_sub_cancel, ← List.map_drop]
    cases r.drop k with
    | nil => simp
    | cons _ rest => cases rest with | nil => simp | cons _ _ => simp

/-- Under nonnegativity and the triangle inequality for `w`, `insertionDelta` is nonnegative. -/
theorem insertionDelta_nonneg {V β : Type*} {w : V → V → ℝ}
    (hw_nonneg : ∀ u v, 0 ≤ w u v) (hw_tri : ∀ u k v, w u v ≤ w u k + w k v)
    (loc : β → V) (dest : V) (r : List β) (s : β) (i : ℕ) :
    0 ≤ insertionDelta w loc dest r s i := by
  rw [insertionDelta_def]; split_ifs
  · cases r with | nil => exact hw_nonneg (loc s) dest | cons a _ => exact hw_nonneg (loc s) (loc a)
  · cases r.getLast? with | none => exact le_rfl | some a => linarith [hw_tri (loc a) (loc s) dest]
  · cases r.drop (i - 1) with
    | nil => exact le_rfl
    | cons a rest =>
      cases rest with | nil => exact le_rfl | cons b _ => linarith [hw_tri (loc a) (loc s) (loc b)]

/-- Single linear-scan update step for Algorithm 3's best insertion index and delta. -/
noncomputable def bestInsertionStep {V β : Type*} (w : V → V → ℝ) (loc : β → V)
    (dest : V) (r : List β) (s : β) (best : ℕ × ℝ) (i : ℕ) : ℕ × ℝ := by
  classical let d := insertionDelta w loc dest r s i; exact if d < best.2 then (i, d) else best

private lemma foldl_bestInsertionStep_spec {V β : Type*} (w : V → V → ℝ) (loc : β → V)
    (dest : V) (r : List β) (s : β) (P : ℕ → Prop) :
    ∀ (l : List ℕ) (acc : ℕ × ℝ),
      P acc.1 → acc.2 = insertionDelta w loc dest r s acc.1 → (∀ j ∈ l, P j) →
      let res := l.foldl (bestInsertionStep w loc dest r s) acc
      P res.1 ∧ res.2 = insertionDelta w loc dest r s res.1 ∧
        res.2 ≤ acc.2 ∧ ∀ j ∈ l, res.2 ≤ insertionDelta w loc dest r s j
  | [], acc, hP, heq, _ => ⟨hP, heq, le_rfl, fun _ hj ↦ (List.not_mem_nil hj).elim⟩
  | i :: ls, acc, hP, heq, hl => by
    classical
    have hPi : P i := hl i List.mem_cons_self
    let acc' := bestInsertionStep w loc dest r s acc i
    have hstep : P acc'.1 ∧ acc'.2 = insertionDelta w loc dest r s acc'.1 ∧
        acc'.2 ≤ acc.2 ∧ acc'.2 ≤ insertionDelta w loc dest r s i := by
      dsimp [acc', bestInsertionStep]; split_ifs with hlt
      · exact ⟨hPi, rfl, le_of_lt hlt, le_rfl⟩
      · exact ⟨hP, heq, le_rfl, le_of_not_gt hlt⟩
    obtain ⟨h1, h2, h3, h4⟩ := foldl_bestInsertionStep_spec w loc dest r s P ls acc'
      hstep.1 hstep.2.1 fun j hj ↦ hl j (List.mem_cons_of_mem i hj)
    exact ⟨h1, h2, h3.trans hstep.2.2.1, fun j hj ↦
      (List.mem_cons.mp hj).elim (fun hji ↦ hji.symm ▸ h3.trans hstep.2.2.2) (h4 j)⟩

/-- Result `(bestIdx, bestDelta)` of Algorithm 3's scan over `0, …, r.length`. -/
noncomputable def bestInsertionFold {V β : Type*} (w : V → V → ℝ) (loc : β → V)
    (dest : V) (r : List β) (s : β) : ℕ × ℝ :=
  (List.range (r.length + 1)).foldl (bestInsertionStep w loc dest r s)
    (0, insertionDelta w loc dest r s 0)

/-- Insertion position `i ∈ {0, …, r.length}` selected by Algorithm 3. -/
noncomputable def bestInsertionIndex {V β : Type*} (w : V → V → ℝ) (loc : β → V)
    (dest : V) (r : List β) (s : β) : ℕ := (bestInsertionFold w loc dest r s).1

lemma bestInsertionIndex_def {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (r : List β) (s : β) :
    bestInsertionIndex w loc dest r s = (bestInsertionFold w loc dest r s).1 := rfl

/-- Route returned by Algorithm 3's greedy best insertion of `s` into `r`. -/
noncomputable def bestInsertionRoute {V β : Type*} (w : V → V → ℝ) (loc : β → V)
    (dest : V) (r : List β) (s : β) : List β := insertAt s (bestInsertionIndex w loc dest r s) r

lemma bestInsertionRoute_def {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (r : List β) (s : β) :
    bestInsertionRoute w loc dest r s = insertAt s (bestInsertionIndex w loc dest r s) r := rfl

/-- Travel time `t*` computed by Algorithm 3 when inserting `s` into `r`. -/
noncomputable def bestInsertionCost {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (r : List β) (tPrev : ℝ) (s : β) : ℝ := tPrev + (bestInsertionFold w loc dest r s).2

lemma bestInsertionCost_def {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (r : List β) (tPrev : ℝ) (s : β) :
    bestInsertionCost w loc dest r tPrev s = tPrev + (bestInsertionFold w loc dest r s).2 := rfl

private lemma bestInsertionFold_spec {V β : Type*} (w : V → V → ℝ) (loc : β → V)
    (dest : V) (r : List β) (s : β) :
    (bestInsertionFold w loc dest r s).1 ≤ r.length ∧
      (bestInsertionFold w loc dest r s).2 =
        insertionDelta w loc dest r s (bestInsertionFold w loc dest r s).1 ∧
      ∀ i ≤ r.length, (bestInsertionFold w loc dest r s).2 ≤ insertionDelta w loc dest r s i := by
  have h := foldl_bestInsertionStep_spec w loc dest r s (fun i ↦ i ≤ r.length)
    (List.range (r.length + 1)) (0, insertionDelta w loc dest r s 0) (Nat.zero_le _) rfl
    fun j hj ↦ Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  exact ⟨h.1, h.2.1, fun i hi ↦ h.2.2.2 i (List.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

/-- The chosen insertion index always lies in `{0, …, r.length}`. -/
theorem bestInsertionIndex_le {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (r : List β) (s : β) : bestInsertionIndex w loc dest r s ≤ r.length :=
  (bestInsertionFold_spec w loc dest r s).1

/-- `bestInsertionCost` equals `tPrev` plus `insertionDelta` at `bestInsertionIndex`. -/
theorem bestInsertionCost_eq_insertionDelta {V β : Type*} (w : V → V → ℝ) (loc : β → V)
    (dest : V) (r : List β) (tPrev : ℝ) (s : β) :
    bestInsertionCost w loc dest r tPrev s =
      tPrev + insertionDelta w loc dest r s (bestInsertionIndex w loc dest r s) := by
  rw [bestInsertionCost_def, bestInsertionIndex_def, (bestInsertionFold_spec w loc dest r s).2.1]

/-- `bestInsertionCost` upper-bounds every insertion position `i ≤ r.length`. -/
theorem bestInsertionCost_le {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (r : List β) (tPrev : ℝ) (s : β) {i : ℕ} (hi : i ≤ r.length) :
    bestInsertionCost w loc dest r tPrev s ≤ tPrev + insertionDelta w loc dest r s i := by
  rw [bestInsertionCost_def]
  exact add_le_add_right ((bestInsertionFold_spec w loc dest r s).2.2 i hi) tPrev

/-- `bestInsertionRoute` is a permutation of `s :: r`. -/
theorem bestInsertionRoute_perm {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (r : List β) (s : β) : List.Perm (bestInsertionRoute w loc dest r s) (s :: r) :=
  insertAt_perm s _ r

/-- For nonempty `r` with `tPrev = openRouteCost w dest (r.map loc)`, `bestInsertionCost` equals
the `openRouteCost` of `bestInsertionRoute`. -/
theorem bestInsertionCost_eq_openRouteCost {V β : Type*} (w : V → V → ℝ) (loc : β → V)
    (dest : V) {r : List β} (hr : r ≠ []) {tPrev : ℝ}
    (ht : tPrev = openRouteCost w dest (r.map loc)) (s : β) :
    bestInsertionCost w loc dest r tPrev s =
      openRouteCost w dest ((bestInsertionRoute w loc dest r s).map loc) := by
  rw [bestInsertionCost_eq_insertionDelta, ht, bestInsertionRoute_def,
    openRouteCost_insertAt_eq w loc dest hr s (bestInsertionIndex_le w loc dest r s)]

/-- Appendix A Algorithm 3 `HeuristicFeasibilityCheck`. -/
noncomputable def heuristicFeasibilityCheck {V β : Type*} (w : V → V → ℝ) (loc : β → V)
    (dest : V) (τ : Finset β) (r : List β) (tPrev : ℝ) (s : β) (tMax : ℝ) (cap : ℕ) : Bool := by
  classical exact decide (bestInsertionCost w loc dest r tPrev s ≤ tMax ∧ τ.card + 1 ≤ cap)

lemma heuristicFeasibilityCheck_def {V β : Type*} (w : V → V → ℝ) (loc : β → V) (dest : V)
    (τ : Finset β) (r : List β) (tPrev : ℝ) (s : β) (tMax : ℝ) (cap : ℕ) :
    heuristicFeasibilityCheck w loc dest τ r tPrev s tMax cap = (by classical
      exact decide (bestInsertionCost w loc dest r tPrev s ≤ tMax ∧ τ.card + 1 ≤ cap)) := rfl

@[simp, grind =]
theorem heuristicFeasibilityCheck_eq_true_iff {V β : Type*} (w : V → V → ℝ) (loc : β → V)
    (dest : V) (τ : Finset β) (r : List β) (tPrev : ℝ) (s : β) (tMax : ℝ) (cap : ℕ) :
    heuristicFeasibilityCheck w loc dest τ r tPrev s tMax cap = true ↔
      bestInsertionCost w loc dest r tPrev s ≤ tMax ∧ τ.card + 1 ≤ cap := by
  classical rw [heuristicFeasibilityCheck_def, decide_eq_true_iff]

/-- **Soundness of Algorithm 3 (`heuristicFeasibilityCheck_sound`)**: if Algorithm 3 accepts
inserting `s ∉ τ` into a route `r` representing `τ`, then `insert s τ` has true minimum open-route
cost at most `tMax` and cardinality at most `cap`. -/
theorem heuristicFeasibilityCheck_sound {V β : Type*} [DecidableEq β] (w : V → V → ℝ)
    (loc : β → V) (dest : V) {τ : Finset β} {r : List β} (hr_nodup : r.Nodup)
    (hr_mem : ∀ b : β, b ∈ r ↔ b ∈ τ) {s : β} (hs : s ∉ τ) {tPrev : ℝ}
    (ht : tPrev = openRouteCost w dest (r.map loc)) (tMax : ℝ) (cap : ℕ)
    (hchk : heuristicFeasibilityCheck w loc dest τ r tPrev s tMax cap = true) :
    minOpenRouteCost w loc dest (insert s τ) ≤ tMax ∧ (insert s τ).card ≤ cap := by
  rw [heuristicFeasibilityCheck_eq_true_iff] at hchk
  have hcard : (insert s τ).card ≤ cap := (Finset.card_insert_of_notMem hs).symm ▸ hchk.2
  have hperm_ins : List.Perm (bestInsertionRoute w loc dest r s) (insert s τ).toList := by
    have hperm_sr := bestInsertionRoute_perm w loc dest r s
    exact perm_toList_iff.mpr ⟨hperm_sr.nodup_iff.mpr
      (List.nodup_cons.mpr ⟨fun hmem ↦ hs ((hr_mem s).mp hmem), hr_nodup⟩), fun b ↦ by
      rw [hperm_sr.mem_iff, List.mem_cons, hr_mem b, Finset.mem_insert]⟩
  have hmin_le : minOpenRouteCost w loc dest (insert s τ) ≤
      bestInsertionCost w loc dest r tPrev s := by
    by_cases hr_ne : r = []
    · subst hr_ne
      have hτ : τ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
        simpa using (hr_mem b).mpr hb
      have hcost : bestInsertionCost w loc dest [] tPrev s = w (loc s) dest := by
        rw [bestInsertionCost_eq_insertionDelta, ht,
          Nat.eq_zero_of_le_zero (bestInsertionIndex_le w loc dest [] s)]
        simp [insertionDelta_def]
      rw [hτ, show insert s (∅ : Finset β) = {s} from rfl, minOpenRouteCost_singleton, hcost]
    · rw [bestInsertionCost_eq_openRouteCost w loc dest hr_ne ht s]
      exact minOpenRouteCost_le_openRouteCost w loc dest hperm_ins
  exact ⟨hmin_le.trans hchk.1, hcard⟩

end HeuristicInsertion

/-! ### Strict suboptimality witness on a `Fin 4` strongly connected road network -/

section SuboptimalityWitness

/-- Complete loopless `Fin 4` quiver for the 3-student strict suboptimality witness. -/
@[instance_reducible]
def suboptRoadQuiver : Quiver (Fin 4) where Hom u v := PLift (u ≠ v)

section SuboptInstance

attribute [local instance] suboptRoadQuiver

/-- Every hom type in `suboptRoadQuiver` is finite. -/
scoped instance instFiniteHomSuboptRoadQuiver (u v : Fin 4) : Finite (u ⟶ v) := by
  change Finite (PLift (u ≠ v)); infer_instance

/-- Asymmetric metric travel-time table on `Fin 4` (`0, 1, 2` students, `3` school). -/
def suboptTimeTable (u v : Fin 4) : ℝ :=
  match u.1, v.1 with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 3
  | 1, 0 => 3 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 3
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 4
  | 3, 0 => 4 | 3, 1 => 4 | 3, 2 => 4 | 3, 3 => 0
  | _, _ => 0

/-- Strongly connected asymmetric 4-node `RoadNetwork` witness (`suboptRoadNetwork`). -/
def suboptRoadNetwork : RoadNetwork (Fin 4) where
  arcDist {u v} _ := suboptTimeTable u v; arcTime {u v} _ := suboptTimeTable u v
  arcDist_nonneg {u v} _ := by fin_cases u <;> fin_cases v <;> norm_num [suboptTimeTable]
  arcTime_nonneg {u v} _ := by fin_cases u <;> fin_cases v <;> norm_num [suboptTimeTable]

/-- `suboptRoadQuiver` is strongly connected. -/
theorem isStronglyConnected_suboptRoadQuiver : Quiver.IsStronglyConnected (Fin 4) := fun i j ↦
  if h : i = j then h ▸ ⟨Quiver.Path.nil⟩ else ⟨Quiver.Hom.toPath (⟨h⟩ : i ⟶ j)⟩

private lemma suboptTimeTable_triangle (i k j : Fin 4) :
    suboptTimeTable i j ≤ suboptTimeTable i k + suboptTimeTable k j := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> norm_num [suboptTimeTable]

/-- Exact all-pairs shortest-path travel-time matrix of `suboptRoadNetwork`. -/
theorem suboptRoadNetwork_roadTime (u v : Fin 4) :
    suboptRoadNetwork.roadTime isStronglyConnected_suboptRoadQuiver u v = suboptTimeTable u v := by
  refine le_antisymm ?_ ?_
  · by_cases h : u = v
    · subst h; rw [suboptRoadNetwork.roadTime_self]; fin_cases u <;> norm_num [suboptTimeTable]
    · simpa [Quiver.Hom.toPath, suboptRoadNetwork] using
        suboptRoadNetwork.roadTime_le_addWeight isStronglyConnected_suboptRoadQuiver
          (Quiver.Hom.toPath (⟨h⟩ : u ⟶ v))
  · have hlow := suboptRoadNetwork.sub_le_roadTime_of_isFeasiblePotential
      isStronglyConnected_suboptRoadQuiver
      (fun a b _ ↦ sub_le_iff_le_add'.mpr (suboptTimeTable_triangle u a b)) u v
    have hself : suboptTimeTable u u = 0 := by fin_cases u <;> norm_num [suboptTimeTable]
    simpa [hself] using hlow

private lemma perm_fin3_pair_cases {l : List (Fin 3)}
    (hl : List.Perm l ({0, 1} : Finset (Fin 3)).toList) : l = [0, 1] ∨ l = [1, 0] := by
  have hnd : l.Nodup := hl.nodup_iff.mpr ({0, 1} : Finset (Fin 3)).nodup_toList
  have hlen : l.length = 2 := by rw [hl.length_eq, Finset.length_toList]; decide
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> try (simp at hlen; done)
  have ha : a ∈ ({0, 1} : Finset (Fin 3)) :=
    Finset.mem_toList.mp (hl.mem_iff.mp List.mem_cons_self)
  have hb : b ∈ ({0, 1} : Finset (Fin 3)) :=
    Finset.mem_toList.mp (hl.mem_iff.mp (List.mem_cons_of_mem a List.mem_cons_self))
  have hab : a ≠ b := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_singleton_self b)
  fin_cases a <;> fin_cases b <;> simp at ha hb hab ⊢

/-- **3-student strict suboptimality witness (`exists_heuristicInsert_strictly_suboptimal`)**:
on `suboptRoadNetwork`, the optimal 2-student route `[0, 1]` (cost `5`) yields
`bestInsertionCost = 7` when inserting `2`, whereas `[1, 2, 0]` attains `minOpenRouteCost = 6`. -/
theorem exists_heuristicInsert_strictly_suboptimal :
    ∃ (loc : Fin 3 → Fin 4) (dest : Fin 4) (r : List (Fin 3)) (s : Fin 3),
      let w := suboptRoadNetwork.roadTime isStronglyConnected_suboptRoadQuiver
      r.Nodup ∧ (∀ b, b ∈ r ↔ b ∈ ({0, 1} : Finset (Fin 3))) ∧
      s ∉ ({0, 1} : Finset (Fin 3)) ∧
      minOpenRouteCost w loc dest {0, 1} = openRouteCost w dest (r.map loc) ∧
      openRouteCost w dest ([1, 2, 0].map loc) <
        bestInsertionCost w loc dest r (openRouteCost w dest (r.map loc)) s ∧
      minOpenRouteCost w loc dest {0, 1, 2} <
        bestInsertionCost w loc dest r (openRouteCost w dest (r.map loc)) s := by
  let w := suboptRoadNetwork.roadTime isStronglyConnected_suboptRoadQuiver
  have hw : ∀ u v, w u v = suboptTimeTable u v := suboptRoadNetwork_roadTime
  let loc : Fin 3 → Fin 4 := Fin.castSucc
  have hr01 : openRouteCost w 3 ([0, 1].map loc) = 5 := by
    simp only [List.map_cons, List.map_nil, openRouteCost_cons_cons, openRouteCost_singleton,
      hw, loc]; norm_num [suboptTimeTable]
  have h120 : openRouteCost w 3 ([1, 2, 0].map loc) = 6 := by
    simp only [List.map_cons, List.map_nil, openRouteCost_cons_cons, openRouteCost_singleton,
      hw, loc]; norm_num [suboptTimeTable]
  have hlt_best : openRouteCost w 3 ([1, 2, 0].map loc) <
      bestInsertionCost w loc 3 [0, 1] (openRouteCost w 3 ([0, 1].map loc)) 2 := by
    have hidx := bestInsertionIndex_le w loc 3 [0, 1] 2
    rw [bestInsertionCost_eq_insertionDelta, hr01, h120]
    have hcases : bestInsertionIndex w loc 3 [0, 1] 2 = 0 ∨
        bestInsertionIndex w loc 3 [0, 1] 2 = 1 ∨
        bestInsertionIndex w loc 3 [0, 1] 2 = 2 := by
      have : ([0, 1] : List (Fin 3)).length = 2 := rfl; omega
    rcases hcases with h | h | h <;> rw [h] <;> simp only [insertionDelta_def,
      List.getLast?_cons_cons, List.getLast?_singleton, hw, loc] <;> norm_num [suboptTimeTable]
  have hmin2 : minOpenRouteCost w loc 3 {0, 1} = openRouteCost w 3 ([0, 1].map loc) := by
    refine le_antisymm (minOpenRouteCost_le_openRouteCost w loc 3
      (perm_toList_iff.mpr ⟨by decide, fun b ↦ by fin_cases b <;> decide⟩)) ?_
    rw [le_minOpenRouteCost_iff]; intro l hl
    rcases perm_fin3_pair_cases hl with rfl | rfl
    · exact le_rfl
    · rw [hr01]; simp only [List.map_cons, List.map_nil, openRouteCost_cons_cons,
        openRouteCost_singleton, hw, loc]; norm_num [suboptTimeTable]
  exact ⟨loc, 3, [0, 1], 2, by decide, fun b ↦ by fin_cases b <;> decide, by decide,
    hmin2, hlt_best, (minOpenRouteCost_le_openRouteCost w loc 3
      (perm_toList_iff.mpr ⟨by decide, fun b ↦ by fin_cases b <;> decide⟩)).trans_lt hlt_best⟩

end SuboptInstance

end SuboptimalityWitness

end Papers.arxiv_2009_13468
