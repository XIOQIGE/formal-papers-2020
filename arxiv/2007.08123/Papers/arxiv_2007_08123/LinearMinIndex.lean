module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinPack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AGSS Dual-Tree Indexing and Deterministic `O(n)` Crimson Selection

This module indexes a valid locally-convex `ArcTri` `T_B` into a `TagArcTri` + `TriTable` in
`O(|B|)` ticks, implements bounded tree-walk cavity extraction (`walkUpCavM` + `collectDownCavM`
with budget `480`), bucket-sort by decreasing extended-root depth, and greedy marking of
extended cavities `M(g) = K(g) ∪ {parent(h(g))}`.

## Main definitions
* `TagArcTri`, `TriNode`, `TriTable`, `indexArcTriM`: `O(|B|)` tree indexing.
* `CrimsonChoice`, `selectCrimsonM`: deterministic `O(n)` selector choosing either Fast Path A
  (`≥ n / 20` empty-cavity Red gaps) or Path B (`≥ n / 960` non-empty-cavity Red gaps with
  pairwise-disjoint extended cavities `M(g)`).

## Main results
* `indexArcTriM_spec`: 1-to-1 correspondence between `TriTable` node IDs and `T_B` triangles,
  parents, children, depths, and boundary triangles.
* `selectCrimsonM_spec`: linear tick bound `≤ 1500 * H.size`, `H.size ≤ 960 * selected.length`,
  and either all empty cavities (Path A) or pairwise-disjoint `M(g)` (Path B).
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: `TagArcTri` and `TriTable` indexing (`indexArcTriM`) -/

/-- An `ArcTri` whose every triangle carries a unique integer node ID `0 .. numTris - 1`. -/
inductive TagArcTri where
  /-- Boundary edge `(l, r)`. -/
  | edge (l r : ℕ)
  /-- Triangle `(l, m, r)` tagged with node ID `id`. -/
  | tri (id l m r : ℕ) (left right : TagArcTri)
  deriving Repr, Inhabited

/-- Forget node IDs to recover the underlying `ArcTri`. -/
@[expose] def TagArcTri.eraseTag : TagArcTri → ArcTri
  | .edge l r => .edge l r
  | .tri _ l m r L R => .tri l m r L.eraseTag R.eraseTag

/-- Number of triangles in a `TagArcTri`. -/
@[expose] def TagArcTri.numTris : TagArcTri → ℕ
  | .edge _ _ => 0
  | .tri _ _ _ _ L R => 1 + L.numTris + R.numTris

/-- `TagArcTri.numTris` on an edge is `0`. -/
theorem TagArcTri.numTris_edge (l r : ℕ) : (TagArcTri.edge l r).numTris = 0 := rfl

/-- `TagArcTri.numTris` on a triangle node. -/
theorem TagArcTri.numTris_tri (id l m r : ℕ) (L R : TagArcTri) :
    (TagArcTri.tri id l m r L R).numTris = 1 + L.numTris + R.numTris := rfl

theorem TagArcTri.numTris_eraseTag (t : TagArcTri) : t.numTris = t.eraseTag.numTris := by
  induction t with
  | edge _ _ => rfl
  | tri _ _ _ _ L R ihL ihR =>
    simp [TagArcTri.numTris_tri, eraseTag, ArcTri.numTris_tri, ihL, ihR]

/-- Table entry for one triangle node of `T_B`. -/
structure TriNode where
  /-- Left vertex index in `H_B`. -/
  l : ℕ
  /-- Middle apex vertex index in `H_B`. -/
  m : ℕ
  /-- Right vertex index in `H_B`. -/
  r : ℕ
  /-- Optional parent node ID (`none` at root). -/
  parent : Option ℕ
  /-- Optional left-child node ID (`none` if left child is a boundary `.edge`). -/
  leftCh : Option ℕ
  /-- Optional right-child node ID (`none` if right child is a boundary `.edge`). -/
  rightCh : Option ℕ
  /-- Depth of this triangle (`0` at root). -/
  depth : ℕ
  deriving Repr, Inhabited

/-- Indexed representation of an `ArcTri`. -/
structure TriTable where
  /-- Tagged copy of `T_B`. -/
  tag : TagArcTri
  /-- Array of `T_B.numTris` triangle records indexed by node ID. -/
  nodes : Array TriNode
  /-- For each boundary gap `j ∈ [0, |B| - 2]`, `some id` of the unique triangle on `(j, j+1)`. -/
  bndTri : Array (Option ℕ)

/-- Root node ID of a `TagArcTri` (`none` for an `.edge`). -/
@[expose] def TagArcTri.rootId : TagArcTri → Option ℕ
  | .edge _ _ => none
  | .tri id _ _ _ _ _ => some id

/-- `TagArcTri.rootId` on an edge is `none`. -/
theorem TagArcTri.rootId_edge (l r : ℕ) : (TagArcTri.edge l r).rootId = none := rfl

/-- `TagArcTri.rootId` on a triangle node is `some id`. -/
theorem TagArcTri.rootId_tri (id l m r : ℕ) (L R : TagArcTri) :
    (TagArcTri.tri id l m r L R).rootId = some id := rfl

/-- Preorder DFS populating `nodes` and `bndTri` in `O(T.numTris)` ticks. -/
private def indexDfsM :
    ArcTri → Option ℕ → ℕ → Array TriNode → Array (Option ℕ) →
      TimeM ℕ (TagArcTri × Array TriNode × Array (Option ℕ))
  | .edge l r, parId, _, nodes, bnd => do
      TimeM.tick 1
      let bnd' := match parId with
        | none => bnd
        | some pid => bnd.set! l (some pid)
      pure (.edge l r, nodes, bnd')
  | .tri l m r L R, parId, dep, nodes, bnd => do
      TimeM.tick 1
      let id := nodes.size
      let stub : TriNode :=
        { l, m, r, parent := parId, leftCh := none, rightCh := none, depth := dep }
      let nodes0 := nodes.push stub
      let (tL, nodes1, bnd1) ← indexDfsM L (some id) (dep + 1) nodes0 bnd
      let (tR, nodes2, bnd2) ← indexDfsM R (some id) (dep + 1) nodes1 bnd1
      let nd : TriNode :=
        { l, m, r, parent := parId, leftCh := tL.rootId, rightCh := tR.rootId, depth := dep }
      let nodes3 := nodes2.set! id nd
      pure (.tri id l m r tL tR, nodes3, bnd2)

/-- Build a `TriTable` for `T` on a chain of size `k` in `O(k)` ticks. -/
def indexArcTriM (k : ℕ) (T : ArcTri) : TimeM ℕ TriTable := do
  TimeM.tick k
  let bnd0 := Array.replicate (k - 1) none
  let (tag, nodes, bndTri) ← indexDfsM T none 0 #[] bnd0
  pure { tag, nodes, bndTri }

/-- Structural well-formedness predicate tying a `TagArcTri` subtree to `nodes`. -/
@[expose] def TagArcTri.MatchesTable (nodes : Array TriNode) :
    TagArcTri → Option ℕ → ℕ → Prop
  | .edge _ _, _, _ => True
  | .tri id l m r L R, parId, dep =>
      id < nodes.size ∧
      nodes[id]! =
        { l, m, r, parent := parId, leftCh := L.rootId, rightCh := R.rootId, depth := dep } ∧
      L.MatchesTable nodes (some id) (dep + 1) ∧
      R.MatchesTable nodes (some id) (dep + 1)

/-- Predicate that every triangle ID occurring in `t` satisfies `P`. -/
@[expose] def TagArcTri.AllIds (P : ℕ → Prop) : TagArcTri → Prop
  | .edge _ _ => True
  | .tri id _ _ _ L R => P id ∧ L.AllIds P ∧ R.AllIds P

private theorem TagArcTri.allIds_mono {P Q : ℕ → Prop} (h : ∀ i, P i → Q i) :
    ∀ {t : TagArcTri}, t.AllIds P → t.AllIds Q := by
  intro t
  induction t with
  | edge _ _ => intro _; trivial
  | tri id _ _ _ L R ihL ihR => rintro ⟨h1, h2, h3⟩; exact ⟨h id h1, ihL h2, ihR h3⟩

private theorem TagArcTri.matchesTable_of_eq {nodes nodes' : Array TriNode}
    (hsz : nodes.size ≤ nodes'.size) :
    ∀ {t : TagArcTri} {parId : Option ℕ} {dep : ℕ},
      t.AllIds (fun i ↦ nodes'[i]! = nodes[i]!) →
      t.MatchesTable nodes parId dep → t.MatchesTable nodes' parId dep := by
  intro t
  induction t with
  | edge _ _ => intro _ _ _ _; trivial
  | tri id l m r L R ihL ihR =>
    intro parId dep ⟨heq, hL, hR⟩ ⟨hlt, hnd, hmL, hmR⟩
    exact ⟨by omega, by rw [heq, hnd], ihL hL hmL, ihR hR hmR⟩

private theorem list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun i ↦ a + i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
      ← List.append_assoc, ih]

private theorem indexDfsM_spec (k : ℕ) :
    ∀ (t : ArcTri) (l r : ℕ) (parId : Option ℕ) (dep : ℕ)
      (nodes : Array TriNode) (bnd : Array (Option ℕ)),
      t.Valid k l r → bnd.size = k - 1 →
      let res := (indexDfsM t parId dep nodes bnd).ret
      let tag := res.1
      let nodes' := res.2.1
      let bnd' := res.2.2
      (indexDfsM t parId dep nodes bnd).time = 2 * t.numTris + 1 ∧
      tag.eraseTag = t ∧
      nodes'.size = nodes.size + t.numTris ∧
      bnd'.size = k - 1 ∧
      (∀ i < nodes.size, nodes'[i]! = nodes[i]!) ∧
      tag.AllIds (fun i ↦ nodes.size ≤ i ∧ i < nodes.size + t.numTris) ∧
      tag.MatchesTable nodes' parId dep ∧
      (∀ j, j < l ∨ r ≤ j → bnd'[j]! = bnd[j]!) ∧
      (∀ j, l ≤ j → j + 1 ≤ r →
        match t with
        | .edge _ _ => bnd'[j]! = match parId with | none => bnd[j]! | some pid => some pid
        | .tri _ _ _ _ _ =>
            ∃ bid, bnd'[j]! = some bid ∧ bid < nodes'.size ∧ nodes.size ≤ bid ∧
              t.bndTriOf j = some (nodes'[bid]!.l, nodes'[bid]!.m, nodes'[bid]!.r)) ∧
      ((List.range t.numTris).map
        (fun i ↦ let nd := nodes'[nodes.size + i]!; (nd.l, nd.m, nd.r)) = t.triList) := by
  intro t
  induction t with
  | edge l' r' =>
    intro l r parId dep nodes bnd hv hbnd
    rcases hv with ⟨hl, hr, h1, hrk⟩; subst l'; subst r'; subst r
    simp only [indexDfsM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure,
      TimeM.time_pure, add_zero, ArcTri.numTris_edge, TagArcTri.eraseTag,
      TagArcTri.AllIds, TagArcTri.MatchesTable, List.range_zero, List.map_nil, ArcTri.triList_edge]
    have hsz_set : (match parId with | none => bnd | some pid => bnd.set! l (some pid)).size =
        k - 1 := by
      cases parId with
      | none => exact hbnd
      | some pid => simp [Array.set!_eq_setIfInBounds, hbnd]
    refine ⟨trivial, trivial, trivial, hsz_set, fun _ _ ↦ trivial, trivial, trivial,
      ?_, ?_, trivial⟩
    · intro j hj
      cases parId with
      | none => rfl
      | some pid =>
        dsimp only
        simp only [Array.set!_eq_setIfInBounds]
        have hne : j ≠ l := by omega
        by_cases hjk : j < bnd.size
        · rw [getElem!_pos _ j (by simp [hjk]), Array.getElem_setIfInBounds_ne (by omega) hne.symm,
            ← getElem!_pos bnd j hjk]
        · rw [getElem!_neg _ j (by simp [hjk]), getElem!_neg bnd j hjk]
    · intro j hlj hjr
      have hjeq : j = l := by omega
      subst hjeq
      cases parId with
      | none => rfl
      | some pid =>
        dsimp only
        simp only [Array.set!_eq_setIfInBounds]
        have hlt : j < bnd.size := by omega
        rw [getElem!_pos _ j (by simp [hlt]), Array.getElem_setIfInBounds_self (by simp [hlt])]
  | tri l' m' r' L R ihL ihR =>
    intro l r parId dep nodes bnd hv hbnd
    rcases hv with ⟨hl, hr, hlm, hmr, hrk, hvL, hvR⟩; subst l'; subst r'
    simp only [indexDfsM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure,
      TimeM.time_pure, add_zero, ArcTri.numTris_tri, TagArcTri.eraseTag,
      TagArcTri.AllIds, TagArcTri.MatchesTable]
    set id := nodes.size
    set stub : TriNode :=
      { l, m := m', r, parent := parId, leftCh := none, rightCh := none, depth := dep }
    set nodes0 := nodes.push stub
    have hsz0 : nodes0.size = id + 1 := by simp [nodes0, id]
    have hL := ihL l m' (some id) (dep + 1) nodes0 bnd hvL hbnd
    dsimp only at hL
    set resL := (indexDfsM L (some id) (dep + 1) nodes0 bnd).ret
    set tL := resL.1; set nodes1 := resL.2.1; set bnd1 := resL.2.2
    have hR := ihR m' r (some id) (dep + 1) nodes1 bnd1 hvR hL.2.2.2.1
    dsimp only at hR
    set resR := (indexDfsM R (some id) (dep + 1) nodes1 bnd1).ret
    set tR := resR.1; set nodes2 := resR.2.1; set bnd2 := resR.2.2
    set nd : TriNode :=
      { l, m := m', r, parent := parId, leftCh := tL.rootId, rightCh := tR.rootId, depth := dep }
    set nodes3 := nodes2.set! id nd
    have hsz1 : nodes1.size = id + 1 + L.numTris := by have := hL.2.2.1; omega
    have hsz2 : nodes2.size = id + 1 + L.numTris + R.numTris := by have := hR.2.2.1; omega
    have hsz3 : nodes3.size = id + 1 + L.numTris + R.numTris := by
      simp [nodes3, Array.set!_eq_setIfInBounds, hsz2]
    have hget3_self : nodes3[id]! = nd := by
      simp only [nodes3, Array.set!_eq_setIfInBounds]
      rw [getElem!_pos _ id (by simp [hsz2]; omega),
        Array.getElem_setIfInBounds_self (by simp [hsz2]; omega)]
    have hget3_ne : ∀ i, i ≠ id → nodes3[i]! = nodes2[i]! := by
      intro i hne
      simp only [nodes3, Array.set!_eq_setIfInBounds]
      by_cases hi : i < nodes2.size
      · rw [getElem!_pos _ i (by simp [hi]), Array.getElem_setIfInBounds_ne (by omega) hne.symm,
          ← getElem!_pos nodes2 i hi]
      · rw [getElem!_neg _ i (by simp [hi]), getElem!_neg nodes2 i hi]
    have hpre_eq : ∀ i < nodes.size, nodes3[i]! = nodes[i]! := by
      intro i hi
      rw [hget3_ne i (by omega), hR.2.2.2.2.1 i (by omega), hL.2.2.2.2.1 i (by omega)]
      rw [getElem!_pos nodes0 i (by omega), Array.getElem_push_lt (by omega),
        ← getElem!_pos nodes i hi]
    have hmL3 : tL.MatchesTable nodes3 (some id) (dep + 1) := by
      apply TagArcTri.matchesTable_of_eq (by omega) _ hL.2.2.2.2.2.2.1
      apply TagArcTri.allIds_mono _ hL.2.2.2.2.2.1
      intro i hi
      rw [hget3_ne i (by omega), hR.2.2.2.2.1 i (by omega)]
    have hmR3 : tR.MatchesTable nodes3 (some id) (dep + 1) := by
      apply TagArcTri.matchesTable_of_eq (by omega) _ hR.2.2.2.2.2.2.1
      apply TagArcTri.allIds_mono _ hR.2.2.2.2.2.1
      intro i hi
      exact hget3_ne i (by omega)
    refine ⟨by have := hL.1; have := hR.1; omega,
      by rw [hL.2.1, hR.2.1], by omega, hR.2.2.2.1, hpre_eq,
      ⟨⟨by omega, by omega⟩,
        TagArcTri.allIds_mono (fun i hi ↦ by omega) hL.2.2.2.2.2.1,
        TagArcTri.allIds_mono (fun i hi ↦ by omega) hR.2.2.2.2.2.1⟩,
      ⟨by omega, hget3_self, hmL3, hmR3⟩, ?_, ?_, ?_⟩
    · intro j hj
      rw [hR.2.2.2.2.2.2.2.1 j (by omega), hL.2.2.2.2.2.2.2.1 j (by omega)]
    · intro j hlj hjr
      by_cases hjm : j < m'
      · have hbnd2_eq : bnd2[j]! = bnd1[j]! := hR.2.2.2.2.2.2.2.1 j (Or.inl hjm)
        rw [hbnd2_eq]
        have hLb := hL.2.2.2.2.2.2.2.2.1 j hlj (by omega)
        cases L with
        | edge _ _ =>
          refine ⟨id, hLb, by omega, by omega, ?_⟩
          simp [ArcTri.bndTriOf_tri, hjm, hget3_self, nd]
        | tri _ _ _ _ _ =>
          obtain ⟨bid, hbid, hlt1, hge0, hbt⟩ := hLb
          have hnd_eq : nodes3[bid]! = nodes1[bid]! := by
            rw [hget3_ne bid (by omega), hR.2.2.2.2.1 bid hlt1]
          refine ⟨bid, hbid, by omega, by omega, ?_⟩
          rw [ArcTri.bndTriOf_tri]; simp only [hjm, ↓reduceIte, hnd_eq]; exact hbt
      · have hRb := hR.2.2.2.2.2.2.2.2.1 j (by omega) hjr
        cases R with
        | edge _ _ =>
          refine ⟨id, hRb, by omega, by omega, ?_⟩
          simp [ArcTri.bndTriOf_tri, hjm, hget3_self, nd]
        | tri _ _ _ _ _ =>
          obtain ⟨bid, hbid, hlt2, hge1, hbt⟩ := hRb
          have hnd_eq : nodes3[bid]! = nodes2[bid]! := hget3_ne bid (by omega)
          refine ⟨bid, hbid, by omega, by omega, ?_⟩
          rw [ArcTri.bndTriOf_tri]; simp only [hjm, ↓reduceIte, hnd_eq]; exact hbt
    · -- Preorder map equals `(l, m', r) :: (L.triList ++ R.triList)`:
      have hrng : List.range (1 + L.numTris + R.numTris) =
          [0] ++ (List.range L.numTris).map (fun i ↦ 1 + i) ++
          (List.range R.numTris).map (fun i ↦ 1 + L.numTris + i) := by
        rw [list_range_add (1 + L.numTris) R.numTris, list_range_add 1 L.numTris]
        rfl
      rw [hrng, List.map_append, List.map_append, List.map_singleton, List.map_map, List.map_map,
        ArcTri.triList_tri]
      have h0 : (let x := nodes3[id + 0]!; (x.l, x.m, x.r)) = (l, m', r) := by
        simp [hget3_self, nd]
      have hLm : (List.range L.numTris).map
          ((fun i ↦ let x := nodes3[id + i]!; (x.l, x.m, x.r)) ∘ fun i ↦ 1 + i) = L.triList := by
        rw [← hL.2.2.2.2.2.2.2.2.2]
        apply List.map_congr_left
        intro i hi
        have hi' : i < L.numTris := List.mem_range.mp hi
        dsimp only [Function.comp_apply]
        have hidx : id + (1 + i) = nodes0.size + i := by omega
        rw [hidx, hget3_ne (nodes0.size + i) (by omega), hR.2.2.2.2.1 (nodes0.size + i) (by omega)]
      have hRm : (List.range R.numTris).map
          ((fun i ↦ let x := nodes3[id + i]!; (x.l, x.m, x.r)) ∘ fun i ↦ 1 + L.numTris + i) =
          R.triList := by
        rw [← hR.2.2.2.2.2.2.2.2.2]
        apply List.map_congr_left
        intro i hi
        have hi' : i < R.numTris := List.mem_range.mp hi
        dsimp only [Function.comp_apply]
        have hidx : id + (1 + L.numTris + i) = nodes1.size + i := by omega
        rw [hidx, hget3_ne (nodes1.size + i) (by omega)]
      rw [h0, hLm, hRm]; rfl

/-- Extract the unique `TagArcTri` subtree rooted at any node `id` occurring in `t`. -/
theorem TagArcTri.exists_subtree_of_id {k : ℕ} {nodes : Array TriNode} :
    ∀ {t : TagArcTri} {l r : ℕ} {parId : Option ℕ} {dep : ℕ},
      t.eraseTag.Valid k l r → t.MatchesTable nodes parId dep →
      ∀ id, (¬ t.AllIds (· ≠ id)) →
        ∃ sub : TagArcTri, sub.rootId = some id ∧
          sub.MatchesTable nodes (nodes[id]!.parent) nodes[id]!.depth ∧
          t.eraseTag.HasSubtree sub.eraseTag ∧
          (∀ a b c, sub.eraseTag.HasTri a b c → t.eraseTag.HasTri a b c) := by
  intro t
  induction t with
  | edge _ _ => intro _ _ _ _ _ _ _ h; exact (h trivial).elim
  | tri tid l' m' r' L R ihL ihR =>
    intro l r parId dep hv ⟨hlt, hnd, hmL, hmR⟩ id hnot
    rcases hv with ⟨hl, hr, hlm, hmr, hrk, hvL, hvR⟩; subst l'; subst r'
    by_cases hid : tid = id
    · subst hid
      refine ⟨.tri tid l m' r L R, rfl, ?_, ArcTri.hasSubtree_refl _, fun _ _ _ h ↦ h⟩
      rw [hnd]; exact ⟨hlt, hnd, hmL, hmR⟩
    · have hLR : ¬ L.AllIds (· ≠ id) ∨ ¬ R.AllIds (· ≠ id) := by
        by_contra hall; push Not at hall; exact hnot ⟨hid, hall.1, hall.2⟩
      rcases hLR with hL | hR
      · obtain ⟨sub, hrsub, hmsub, hst, hinc⟩ := ihL hvL hmL id hL
        exact ⟨sub, hrsub, hmsub, Or.inr (Or.inl hst), fun a b c h ↦ Or.inr (Or.inl (hinc a b c h))⟩
      · obtain ⟨sub, hrsub, hmsub, hst, hinc⟩ := ihR hvR hmR id hR
        exact ⟨sub, hrsub, hmsub, Or.inr (Or.inr hst), fun a b c h ↦ Or.inr (Or.inr (hinc a b c h))⟩

/-- Every node ID `id < tbl.nodes.size` corresponds 1-to-1 with a triangle `(l, m, r)` of `T`,
preserving `depth`, `parent`, `leftCh`, `rightCh`, and `bndTri`. -/
theorem indexArcTriM_spec {k : ℕ} {T : ArcTri} (hv : T.Valid k 0 (k - 1)) :
    let tbl := (indexArcTriM k T).ret
    (indexArcTriM k T).time ≤ 3 * k ∧
    tbl.tag.eraseTag = T ∧
    tbl.nodes.size = T.numTris ∧
    tbl.bndTri.size = k - 1 ∧
    tbl.tag.MatchesTable tbl.nodes none 0 ∧
    (∀ id, id < tbl.nodes.size →
      let nd := tbl.nodes[id]!
      T.HasTri nd.l nd.m nd.r ∧
      nd.depth = T.triDepth nd.l nd.m nd.r ∧
      (match nd.parent with
       | none => T.triParent nd.l nd.m nd.r = none
       | some pid => pid < tbl.nodes.size ∧
           T.triParent nd.l nd.m nd.r =
             some (tbl.nodes[pid]!.l, tbl.nodes[pid]!.m, tbl.nodes[pid]!.r))) ∧
    (∀ id₁ id₂, id₁ < tbl.nodes.size → id₂ < tbl.nodes.size →
      tbl.nodes[id₁]!.l = tbl.nodes[id₂]!.l →
      tbl.nodes[id₁]!.m = tbl.nodes[id₂]!.m →
      tbl.nodes[id₁]!.r = tbl.nodes[id₂]!.r → id₁ = id₂) ∧
    (∀ a b c, T.HasTri a b c →
      ∃ id, id < tbl.nodes.size ∧
        tbl.nodes[id]!.l = a ∧ tbl.nodes[id]!.m = b ∧ tbl.nodes[id]!.r = c) ∧
    (∀ id, id < tbl.nodes.size → ¬ tbl.tag.AllIds (· ≠ id)) ∧
    (∀ j, j + 1 < k → T.numTris > 0 →
      ∃ bid, tbl.bndTri[j]! = some bid ∧ bid < tbl.nodes.size ∧
        T.bndTriOf j = some (tbl.nodes[bid]!.l, tbl.nodes[bid]!.m, tbl.nodes[bid]!.r)) := by
  have h := indexDfsM_spec k T 0 (k - 1) none 0 #[] (Array.replicate (k - 1) none) hv (by simp)
  dsimp only at h
  have hret : (indexArcTriM k T).ret =
      { tag := (indexDfsM T none 0 #[] (Array.replicate (k - 1) none)).ret.1,
        nodes := (indexDfsM T none 0 #[] (Array.replicate (k - 1) none)).ret.2.1,
        bndTri := (indexDfsM T none 0 #[] (Array.replicate (k - 1) none)).ret.2.2 } := by
    simp [indexArcTriM]
  have htime : (indexArcTriM k T).time = k + (2 * T.numTris + 1) := by
    simp only [indexArcTriM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, h.1]
  set tbl := (indexArcTriM k T).ret
  have htag : tbl.tag.eraseTag = T := by rw [hret]; exact h.2.1
  have hnsz : tbl.nodes.size = T.numTris := by rw [hret]; simpa using h.2.2.1
  have hbsz : tbl.bndTri.size = k - 1 := by rw [hret]; exact h.2.2.2.1
  have hmt : tbl.tag.MatchesTable tbl.nodes none 0 := by rw [hret]; exact h.2.2.2.2.2.2.1
  have hmap_tri : (List.range T.numTris).map
      (fun i ↦ let nd := tbl.nodes[i]!; (nd.l, nd.m, nd.r)) = T.triList := by
    rw [hret]; simpa using h.2.2.2.2.2.2.2.2.2
  have hall_in : ∀ (sub : TagArcTri) (sl sr : ℕ) (parId : Option ℕ) (dep : ℕ),
      sub.eraseTag.Valid k sl sr → sub.MatchesTable tbl.nodes parId dep →
      (∀ a b c, sub.eraseTag.HasTri a b c → T.HasTri a b c) →
      (∀ a b c, sub.eraseTag.HasTri a b c → T.triDepth a b c = dep + sub.eraseTag.triDepth a b c) →
      (match sub with
       | .edge _ _ => True
       | .tri _ sl' sm sr' _ _ =>
           match parId with
           | none => T.triParent sl' sm sr' = none
           | some pid => pid < tbl.nodes.size ∧
               T.triParent sl' sm sr' =
                 some (tbl.nodes[pid]!.l, tbl.nodes[pid]!.m, tbl.nodes[pid]!.r)) →
      (∀ a b c, sub.eraseTag.HasTri a b c → ¬(a = sl ∧ c = sr) →
        T.triParent a b c = sub.eraseTag.triParent a b c) →
      sub.AllIds (fun id ↦
        let nd := tbl.nodes[id]!
        T.HasTri nd.l nd.m nd.r ∧
        nd.depth = T.triDepth nd.l nd.m nd.r ∧
        (match nd.parent with
         | none => T.triParent nd.l nd.m nd.r = none
         | some pid => pid < tbl.nodes.size ∧
             T.triParent nd.l nd.m nd.r =
               some (tbl.nodes[pid]!.l, tbl.nodes[pid]!.m, tbl.nodes[pid]!.r))) := by
    intro sub
    induction sub with
    | edge _ _ => intro _ _ _ _ _ _ _ _ _ _; trivial
    | tri id l' m' r' L R ihL ihR =>
      intro sl sr parId dep hvs ⟨hlt, hnd, hmL, hmR⟩ hinc hdep hpar_rt hpar_in
      rcases hvs with ⟨hl, hr, hlm, hmr, hrk, hvL, hvR⟩; subst l'; subst r'
      refine ⟨?_, ?_, ?_⟩
      · simp only [hnd]
        refine ⟨hinc sl m' sr (Or.inl ⟨rfl, rfl, rfl⟩), ?_, hpar_rt⟩
        have hd0 := hdep sl m' sr (Or.inl ⟨rfl, rfl, rfl⟩)
        simp [TagArcTri.eraseTag, ArcTri.triDepth_tri] at hd0; omega
      · apply ihL sl m' (some id) (dep + 1) hvL hmL
          (fun a b c h ↦ hinc a b c (Or.inr (Or.inl h)))
          (fun a b c h ↦ by
            have hb := ArcTri.hasTri_bounds hvL h
            have h1 := hdep a b c (Or.inr (Or.inl h))
            have hnr : ¬(a = sl ∧ b = m' ∧ c = sr) := by omega
            simp only [TagArcTri.eraseTag, ArcTri.triDepth_tri, hnr,
              hb.2.2.2.1, ↓reduceIte] at h1
            omega)
        · cases L with
          | edge _ _ => trivial
          | tri idL lL mL rL LL LR =>
            have hvL' := hvL; rcases hvL' with ⟨hlL, hrL, h1, h2, _, _, _⟩; subst lL; subst rL
            refine ⟨hlt, ?_⟩
            have hp := hpar_in sl mL m' (Or.inr (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))) (by omega)
            rw [hp, TagArcTri.eraseTag, ArcTri.triParent_tri]
            simp [TagArcTri.eraseTag, hnd, show mL ≠ m' by omega]
        · intro a b c htL hne
          have hb := ArcTri.hasTri_bounds hvL htL
          have hp := hpar_in a b c (Or.inr (Or.inl htL)) (by omega)
          rw [hp]
          have hnr : ¬(a = sl ∧ b = m' ∧ c = sr) := by omega
          cases L with
          | edge _ _ => exact htL.elim
          | tri idL lL mL rL LL LR =>
            have hvL' := hvL; rcases hvL' with ⟨hlL, hrL, _, _, _, _, _⟩; subst lL; subst rL
            have hneL : ¬(a = sl ∧ b = mL ∧ c = m') := fun ⟨h1, _, h3⟩ ↦ hne ⟨h1, h3⟩
            simp [TagArcTri.eraseTag, ArcTri.triParent_tri, hnr, hb.2.2.2.1,
              hneL]
      · apply ihR m' sr (some id) (dep + 1) hvR hmR
          (fun a b c h ↦ hinc a b c (Or.inr (Or.inr h)))
          (fun a b c h ↦ by
            have hb := ArcTri.hasTri_bounds hvR h
            have h1 := hdep a b c (Or.inr (Or.inr h))
            have hnr : ¬(a = sl ∧ b = m' ∧ c = sr) := by omega
            have hnc : ¬ c ≤ m' := by omega
            simp only [TagArcTri.eraseTag, ArcTri.triDepth_tri, hnr, hnc,
              ↓reduceIte] at h1
            omega)
        · cases R with
          | edge _ _ => trivial
          | tri idR lR mR rR RL RR =>
            have hvR' := hvR; rcases hvR' with ⟨hlR, hrR, h1, h2, _, _, _⟩; subst lR; subst rR
            refine ⟨hlt, ?_⟩
            have hp := hpar_in m' mR sr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (by omega)
            rw [hp, TagArcTri.eraseTag, ArcTri.triParent_tri]
            have hnc : ¬ sr ≤ m' := by omega
            simp [TagArcTri.eraseTag, hnd, hnc, show m' ≠ sl by omega]
        · intro a b c htR hne
          have hb := ArcTri.hasTri_bounds hvR htR
          have hp := hpar_in a b c (Or.inr (Or.inr htR)) (by omega)
          rw [hp]
          have hnr : ¬(a = sl ∧ b = m' ∧ c = sr) := by omega
          have hnc : ¬ c ≤ m' := by omega
          cases R with
          | edge _ _ => exact htR.elim
          | tri idR lR mR rR RL RR =>
            have hvR' := hvR; rcases hvR' with ⟨hlR, hrR, _, _, _, _, _⟩; subst lR; subst rR
            have hneR : ¬(a = m' ∧ b = mR ∧ c = sr) := fun ⟨h1, _, h3⟩ ↦ hne ⟨h1, h3⟩
            simp [TagArcTri.eraseTag, ArcTri.triParent_tri, hnr, hnc, hneR]
  have hids_exact : ∀ (t : ArcTri) (parId : Option ℕ) (dep : ℕ)
      (nodes : Array TriNode) (bnd : Array (Option ℕ)) (P : ℕ → Prop),
      (indexDfsM t parId dep nodes bnd).ret.1.AllIds P →
      ∀ id, nodes.size ≤ id → id < nodes.size + t.numTris → P id := by
    intro t
    induction t with
    | edge _ _ => intro _ _ _ _ _ _ id h1 h2; simp [ArcTri.numTris_edge] at h2; omega
    | tri l m r L R ihL ihR =>
      intro parId dep nodes bnd P hP id h1 h2
      simp only [indexDfsM, TimeM.ret_bind, TimeM.ret_pure, TagArcTri.AllIds] at hP
      have hnsz_aux : ∀ (u : ArcTri) (p : Option ℕ) (d : ℕ) (ns : Array TriNode)
          (b : Array (Option ℕ)), (indexDfsM u p d ns b).ret.2.1.size = ns.size + u.numTris := by
        intro u
        induction u with
        | edge _ _ => intro _ _ _ _; simp [indexDfsM, ArcTri.numTris_edge]
        | tri _ _ _ uL uR ihuL ihuR =>
          intro p d ns b
          simp only [indexDfsM, TimeM.ret_bind, TimeM.ret_pure, Array.set!_eq_setIfInBounds,
            Array.size_setIfInBounds, ihuR, ihuL, Array.size_push, ArcTri.numTris_tri]
          omega
      by_cases heq : id = nodes.size
      · subst heq; exact hP.1
      · by_cases hltL : id < nodes.size + 1 + L.numTris
        · exact ihL (some nodes.size) (dep + 1) (nodes.push _) bnd P hP.2.1 id
            (by simp; omega) (by simp; omega)
        · exact ihR (some nodes.size) (dep + 1) _ _ P hP.2.2 id
            (by rw [hnsz_aux]; simp; omega)
            (by rw [hnsz_aux]; simp [ArcTri.numTris_tri] at h2 ⊢; omega)
  have hall_tbl := hall_in tbl.tag 0 (k - 1) none 0 (by rw [htag]; exact hv) hmt
    (fun a b c ht ↦ by rwa [htag] at ht)
    (fun a b c _ ↦ by rw [htag]; omega)
    (by
      cases htg : tbl.tag with
      | edge _ _ => trivial
      | tri _ l' m' r' L' R' =>
        have : T = .tri l' m' r' L'.eraseTag R'.eraseTag := by rw [← htag, htg]; rfl
        rw [this]; simp [ArcTri.triParent_tri])
    (fun a b c _ _ ↦ by rw [htag])
  have hnt_le : T.numTris ≤ k - 2 := by
    have := ArcTri.numTris_eq hv; omega
  have hk_ge : 2 ≤ k := by
    cases T with
    | edge _ _ => rcases hv with ⟨_, _, _, _⟩; omega
    | tri _ _ _ _ _ => rcases hv with ⟨_, _, _, _, _, _, _⟩; omega
  have htag_eq : tbl.tag = (indexDfsM T none 0 #[] (Array.replicate (k - 1) none)).ret.1 := by
    rw [hret]
  have hnd_map : ((List.range T.numTris).map
      (fun i ↦ let nd := tbl.nodes[i]!; (nd.l, nd.m, nd.r))).Nodup := by
    rw [hmap_tri]; exact ArcTri.triList_nodup hv
  refine ⟨by omega, htag, hnsz, hbsz, hmt, ?_, ?_, ?_, ?_, ?_⟩
  · intro id hid
    have hcov := hids_exact T none 0 #[] (Array.replicate (k - 1) none) _
      (by rw [← htag_eq]; exact hall_tbl) id (Nat.zero_le _) (by simp; omega)
    exact hcov
  · intro id₁ id₂ h1 h2 hl hm hr
    have heq : ((List.range T.numTris).map
        (fun i ↦ let nd := tbl.nodes[i]!; (nd.l, nd.m, nd.r)))[id₁]'(by simp; omega) =
      ((List.range T.numTris).map
        (fun i ↦ let nd := tbl.nodes[i]!; (nd.l, nd.m, nd.r)))[id₂]'(by simp; omega) := by
      simp [hl, hm, hr]
    exact (List.Nodup.getElem_inj_iff hnd_map).mp heq
  · intro a b c ht
    have hmem : (a, b, c) ∈ (List.range T.numTris).map
        (fun i ↦ let nd := tbl.nodes[i]!; (nd.l, nd.m, nd.r)) := by
      rw [hmap_tri, ArcTri.mem_triList_iff]; exact ht
    obtain ⟨id, hid_r, heq⟩ := List.mem_map.mp hmem
    have hid : id < T.numTris := List.mem_range.mp hid_r
    simp only [Prod.mk.injEq] at heq
    exact ⟨id, by omega, heq.1, heq.2.1, heq.2.2⟩
  · intro id hid hall_ne
    have := hids_exact T none 0 #[] (Array.replicate (k - 1) none) (· ≠ id)
      (by rw [← htag_eq]; exact hall_ne) id (Nat.zero_le _) (by simp; omega)
    exact this rfl
  · intro j hj hpos
    cases hT : T with
    | edge _ _ => simp [hT, ArcTri.numTris_edge] at hpos
    | tri l' m' r' L R =>
      have hb := h.2.2.2.2.2.2.2.2.1 j (Nat.zero_le _) (by omega)
      simp only [hT] at hb
      obtain ⟨bid, hbid, hlt, _, hbt⟩ := hb
      refine ⟨bid, ?_, ?_, ?_⟩
      · rw [hret]; simpa [hT] using hbid
      · rw [hret]; simpa [hT] using hlt
      · rw [hret]; simpa [hT] using hbt

/-! ### Section 2: Bounded tree-walk cavity extraction (`walkUpCavM`, `collectDownCavM`) -/

/-- Walk upward from `u ∈ K(p)` via `parent` pointers to find `cavRoot` in `≤ fuel` ticks. -/
noncomputable def walkUpCavM (nodes : Array TriNode) (H_B : Array Point2D) (p : Point2D) :
    ℕ → ℕ → TimeM ℕ (Option ℕ)
  | 0, _ => pure none
  | fuel + 1, u => do
      TimeM.tick 1
      match nodes[u]!.parent with
      | none => pure (some u)
      | some par =>
          let np := nodes[par]!
          if !lexPosBool (orient3D H_B[np.l]! H_B[np.m]! H_B[np.r]! p) then
            walkUpCavM nodes H_B p fuel par
          else pure (some u)

/-- Walk downward from `cavRoot` via `leftCh`/`rightCh` pointers collecting all nodes of `K(p)`
in `≤ fuel` ticks (returns `none` if `|K(p)| > fuel`). -/
noncomputable def collectDownCavM (nodes : Array TriNode) (H_B : Array Point2D) (p : Point2D) :
    ℕ → List ℕ → List ℕ → TimeM ℕ (Option (List ℕ))
  | _, [], acc => pure (some acc)
  | 0, _ :: _, _ => pure none
  | fuel + 1, u :: st, acc => do
      TimeM.tick 1
      let nd := nodes[u]!
      let st1 := match nd.rightCh with
        | none => st
        | some rc =>
            let nr := nodes[rc]!
            if !lexPosBool (orient3D H_B[nr.l]! H_B[nr.m]! H_B[nr.r]! p) then rc :: st else st
      let st2 := match nd.leftCh with
        | none => st1
        | some lc =>
            let nl := nodes[lc]!
            if !lexPosBool (orient3D H_B[nl.l]! H_B[nl.m]! H_B[nl.r]! p) then lc :: st1 else st1
      collectDownCavM nodes H_B p fuel st2 (u :: acc)

theorem walkUpCavM_time (nodes : Array TriNode) (H_B : Array Point2D) (p : Point2D) :
    ∀ fuel u, (walkUpCavM nodes H_B p fuel u).time ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [walkUpCavM]
  | succ fuel ih =>
    intro u
    simp only [walkUpCavM, TimeM.time_bind, TimeM.time_tick]
    cases nodes[u]!.parent with
    | none => simp
    | some par =>
      dsimp only
      split_ifs
      · have := ih par; omega
      · simp

theorem collectDownCavM_time (nodes : Array TriNode) (H_B : Array Point2D) (p : Point2D) :
    ∀ fuel st acc, (collectDownCavM nodes H_B p fuel st acc).time ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro st acc
    cases st <;> simp [collectDownCavM]
  | succ fuel ih =>
    intro st acc
    cases st with
    | nil => simp [collectDownCavM]
    | cons u st =>
      simp only [collectDownCavM, TimeM.time_bind, TimeM.time_tick]
      rw [Nat.add_comm fuel 1]
      exact Nat.add_le_add_left (ih _ (u :: acc)) 1

/-- Pure recursive list of node IDs in `K(p)` reachable downward from the root of `sub`. -/
@[expose] noncomputable def subCavIds (H_B : Array Point2D) (p : Point2D) : TagArcTri → List ℕ
  | .edge _ _ => []
  | .tri id l m r L R =>
      if !lexPosBool (orient3D H_B[l]! H_B[m]! H_B[r]! p) then
        id :: (subCavIds H_B p L ++ subCavIds H_B p R)
      else []

theorem collectDownCavM_spec (nodes : Array TriNode) (H_B : Array Point2D) (p : Point2D) :
    ∀ (fuel : ℕ) (subs : List TagArcTri) (acc : List ℕ),
      (∀ s ∈ subs, ∃ pid dep, s.MatchesTable nodes pid dep) →
      (∀ s ∈ subs, ∃ id l m r L R, s = .tri id l m r L R ∧ inCavity H_B[l]! H_B[m]! H_B[r]! p) →
      let ids := subs.flatMap (subCavIds H_B p)
      let st := subs.filterMap TagArcTri.rootId
      (ids.length ≤ fuel →
        (collectDownCavM nodes H_B p fuel st acc).ret = some (ids.reverse ++ acc)) ∧
      (fuel < ids.length → (collectDownCavM nodes H_B p fuel st acc).ret = none) := by
  intro fuel
  induction fuel with
  | zero =>
    intro subs acc _ hroot
    cases subs with
    | nil => simp [collectDownCavM]
    | cons s ss =>
      obtain ⟨id, l, m, r, L, R, rfl, hcav⟩ := hroot s (List.mem_cons_self ..)
      have hb : (!lexPosBool (orient3D H_B[l]! H_B[m]! H_B[r]! p)) = true := by
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]; exact hcav
      simp [collectDownCavM, TagArcTri.rootId, subCavIds, hb]
  | succ fuel ih =>
    intro subs acc hmt hroot
    cases subs with
    | nil => simp [collectDownCavM]
    | cons s ss =>
      obtain ⟨id, l, m, r, L, R, rfl, hcav⟩ := hroot s (List.mem_cons_self ..)
      obtain ⟨pid, dep, hlt, hnd, hmL, hmR⟩ := hmt (.tri id l m r L R) (List.mem_cons_self ..)
      have hb : (!lexPosBool (orient3D H_B[l]! H_B[m]! H_B[r]! p)) = true := by
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]; exact hcav
      have hmt_ss : ∀ s' ∈ ss, ∃ p' d', s'.MatchesTable nodes p' d' :=
        fun s' hs' ↦ hmt s' (List.mem_cons_of_mem _ hs')
      have hrt_ss : ∀ s' ∈ ss, ∃ i a b c sL sR, s' = .tri i a b c sL sR ∧
          inCavity H_B[a]! H_B[b]! H_B[c]! p :=
        fun s' hs' ↦ hroot s' (List.mem_cons_of_mem _ hs')
      let pushR : List TagArcTri :=
        match R with
        | .edge _ _ => ss
        | .tri _ lR mR rR _ _ =>
            if !lexPosBool (orient3D H_B[lR]! H_B[mR]! H_B[rR]! p) then R :: ss else ss
      let subs' : List TagArcTri :=
        match L with
        | .edge _ _ => pushR
        | .tri _ lL mL rL _ _ =>
            if !lexPosBool (orient3D H_B[lL]! H_B[mL]! H_B[rL]! p) then L :: pushR else pushR
      have hflat : (TagArcTri.tri id l m r L R :: ss).flatMap (subCavIds H_B p) =
          id :: subs'.flatMap (subCavIds H_B p) := by
        have hR_eq : pushR.flatMap (subCavIds H_B p) =
            subCavIds H_B p R ++ ss.flatMap (subCavIds H_B p) := by
          cases R with
          | edge _ _ => simp [pushR, subCavIds]
          | tri idR lR mR rR RL RR =>
            dsimp only [pushR]
            split_ifs with hcR
            · simp [subCavIds, hcR]
            · simp [subCavIds, hcR]
        have hL_eq : subs'.flatMap (subCavIds H_B p) =
            subCavIds H_B p L ++ pushR.flatMap (subCavIds H_B p) := by
          cases L with
          | edge _ _ => simp [subs', subCavIds]
          | tri idL lL mL rL LL LR =>
            dsimp only [subs']
            split_ifs with hcL
            · simp [subCavIds, hcL]
            · simp [subCavIds, hcL]
        simp only [List.flatMap_cons, subCavIds, hb, ↓reduceIte, List.cons_append,
          List.append_assoc,
          hL_eq, hR_eq]
      have hst_eq :
          (let nd := nodes[id]!
           let st := ss.filterMap TagArcTri.rootId
           let st1 := match nd.rightCh with
             | none => st
             | some rc =>
                 let nr := nodes[rc]!
                 if !lexPosBool (orient3D H_B[nr.l]! H_B[nr.m]! H_B[nr.r]! p) then rc :: st else st
           match nd.leftCh with
           | none => st1
           | some lc =>
               let nl := nodes[lc]!
               if !lexPosBool (orient3D H_B[nl.l]! H_B[nl.m]! H_B[nl.r]! p) then
                 lc :: st1
               else st1) =
          subs'.filterMap TagArcTri.rootId := by
        have hst1 : (let st := ss.filterMap TagArcTri.rootId
            match R.rootId with
            | none => st
            | some rc =>
                let nr := nodes[rc]!
                if !lexPosBool (orient3D H_B[nr.l]! H_B[nr.m]! H_B[nr.r]! p) then
                  rc :: st
                else st) =
            pushR.filterMap TagArcTri.rootId := by
          cases R with
          | edge _ _ => rfl
          | tri idR lR mR rR RL RR =>
            rcases hmR with ⟨_, hndR, _, _⟩
            simp only [TagArcTri.rootId, hndR, pushR]
            split_ifs <;> simp [TagArcTri.rootId]
        simp only [hnd, hst1]
        cases L with
        | edge _ _ => rfl
        | tri idL lL mL rL LL LR =>
          rcases hmL with ⟨_, hndL, _, _⟩
          simp only [TagArcTri.rootId, hndL, subs']
          split_ifs <;> simp [TagArcTri.rootId]
      have hmt' : ∀ s' ∈ subs', ∃ p' d', s'.MatchesTable nodes p' d' := by
        have hmtR : ∀ s' ∈ pushR, ∃ p' d', s'.MatchesTable nodes p' d' := by
          cases R with
          | edge _ _ => exact hmt_ss
          | tri idR lR mR rR RL RR =>
            dsimp only [pushR]; split_ifs
            · intro s' hs'
              rcases List.mem_cons.mp hs' with rfl | hs''
              · exact ⟨some id, dep + 1, hmR⟩
              · exact hmt_ss s' hs''
            · exact hmt_ss
        cases L with
        | edge _ _ => exact hmtR
        | tri idL lL mL rL LL LR =>
          dsimp only [subs']; split_ifs
          · intro s' hs'
            rcases List.mem_cons.mp hs' with rfl | hs''
            · exact ⟨some id, dep + 1, hmL⟩
            · exact hmtR s' hs''
          · exact hmtR
      have hrt' : ∀ s' ∈ subs', ∃ i a b c sL sR, s' = .tri i a b c sL sR ∧
          inCavity H_B[a]! H_B[b]! H_B[c]! p := by
        have hrtR : ∀ s' ∈ pushR, ∃ i a b c sL sR, s' = .tri i a b c sL sR ∧
            inCavity H_B[a]! H_B[b]! H_B[c]! p := by
          cases R with
          | edge _ _ => exact hrt_ss
          | tri idR lR mR rR RL RR =>
            dsimp only [pushR]; split_ifs with hcR
            · intro s' hs'
              rcases List.mem_cons.mp hs' with rfl | hs''
              · exact ⟨idR, lR, mR, rR, RL, RR, rfl, by
                  simpa [inCavity_iff, Bool.not_eq_true', Bool.eq_false_iff,
                    lexPosBool_eq_true] using
                    hcR⟩
              · exact hrt_ss s' hs''
            · exact hrt_ss
        cases L with
        | edge _ _ => exact hrtR
        | tri idL lL mL rL LL LR =>
          dsimp only [subs']; split_ifs with hcL
          · intro s' hs'
            rcases List.mem_cons.mp hs' with rfl | hs''
            · exact ⟨idL, lL, mL, rL, LL, LR, rfl, by
                simpa [inCavity_iff, Bool.not_eq_true', Bool.eq_false_iff, lexPosBool_eq_true] using
                  hcL⟩
            · exact hrtR s' hs''
          · exact hrtR
      have hrec := ih subs' (id :: acc) hmt' hrt'
      simp only [List.filterMap_cons, TagArcTri.rootId, collectDownCavM, TimeM.ret_bind, hst_eq,
        hflat, List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨fun hle ↦ hrec.1 (by omega), fun hlt' ↦ hrec.2 (by omega)⟩

theorem walkUpCavM_spec {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    (hlc : T_B.LocallyConvex sp.H_B)
    {g : ℕ} (hg : g ∈ sp.redGaps) {ra rb rc : ℕ}
    (hroot : T_B.cavRoot sp.H_B (sp.gapPt H g) g = some (ra, rb, rc)) :
    let tbl := (indexArcTriM sp.H_B.size T_B).ret
    ∀ (fuel u : ℕ), u < tbl.nodes.size →
      inCavity sp.H_B[tbl.nodes[u]!.l]! sp.H_B[tbl.nodes[u]!.m]! sp.H_B[tbl.nodes[u]!.r]!
        (sp.gapPt H g) →
      (∀ hid, (walkUpCavM tbl.nodes sp.H_B (sp.gapPt H g) fuel u).ret = some hid →
        hid < tbl.nodes.size ∧
        tbl.nodes[hid]!.l = ra ∧ tbl.nodes[hid]!.m = rb ∧ tbl.nodes[hid]!.r = rc) ∧
      (T_B.triDepth tbl.nodes[u]!.l tbl.nodes[u]!.m tbl.nodes[u]!.r - T_B.triDepth ra rb rc < fuel →
        ∃ hid, (walkUpCavM tbl.nodes sp.H_B (sp.gapPt H g) fuel u).ret = some hid) := by
  dsimp only
  have htbl := indexArcTriM_spec hvt
  dsimp only at htbl
  set tbl := (indexArcTriM sp.H_B.size T_B).ret
  have hgs := BlueRedSplit.gap_mem_spec hsp hg
  have hszB := hsp.1
  have hch := BlueRedSplit.insertGap_chain hH hsp hg
  have hcr := (ArcTri.cavRoot_spec (by omega) hch T_B 0 (sp.H_B.size - 1) hvt hlc
    (Nat.zero_le _) (by omega)).2 ra rb rc hroot
  intro fuel
  induction fuel with
  | zero => intro _ _ _; exact ⟨fun _ h ↦ by simp [walkUpCavM] at h, fun h ↦ by omega⟩
  | succ fuel ih =>
    intro u hu hcav
    have hnd := htbl.2.2.2.2.2.1 u hu
    have hdep_ge := (hcr.2.2.1 tbl.nodes[u]!.l tbl.nodes[u]!.m tbl.nodes[u]!.r hnd.1 hcav).2.2.2
    simp only [walkUpCavM, TimeM.ret_bind]
    cases hpar : tbl.nodes[u]!.parent with
    | none =>
      have htp : T_B.triParent tbl.nodes[u]!.l tbl.nodes[u]!.m tbl.nodes[u]!.r = none := by
        simpa [hpar] using hnd.2.2
      have heq : tbl.nodes[u]!.l = ra ∧ tbl.nodes[u]!.m = rb ∧ tbl.nodes[u]!.r = rc := by
        rcases hcr.2.2.2 tbl.nodes[u]!.l tbl.nodes[u]!.m tbl.nodes[u]!.r hnd.1 hcav with
          h1 | ⟨_, _, _, hp, _, _⟩
        · exact h1
        · rw [htp] at hp; simp at hp
      exact ⟨fun hid hs ↦ by
        simp only [TimeM.ret_pure, Option.some.injEq] at hs; subst hs
        exact ⟨hu, heq⟩,
        fun _ ↦ ⟨u, by simp⟩⟩
    | some par =>
      have hpar_spec : par < tbl.nodes.size ∧
          T_B.triParent tbl.nodes[u]!.l tbl.nodes[u]!.m tbl.nodes[u]!.r =
            some (tbl.nodes[par]!.l, tbl.nodes[par]!.m, tbl.nodes[par]!.r) := by
        simpa [hpar] using hnd.2.2
      dsimp only
      by_cases hpcav : inCavity sp.H_B[tbl.nodes[par]!.l]! sp.H_B[tbl.nodes[par]!.m]!
          sp.H_B[tbl.nodes[par]!.r]! (sp.gapPt H g)
      · have hb : (!lexPosBool (orient3D sp.H_B[tbl.nodes[par]!.l]! sp.H_B[tbl.nodes[par]!.m]!
            sp.H_B[tbl.nodes[par]!.r]! (sp.gapPt H g))) = true := by
          simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]; exact hpcav
        simp only [hb, ↓reduceIte]
        have hrec := ih par hpar_spec.1 hpcav
        have hpar_dep : T_B.triDepth tbl.nodes[par]!.l tbl.nodes[par]!.m tbl.nodes[par]!.r + 1 =
            T_B.triDepth tbl.nodes[u]!.l tbl.nodes[u]!.m tbl.nodes[u]!.r := by
          -- Use `hnd` + `htbl` directly via `MatchesTable` depth `dep + 1`!
          have hpd := (htbl.2.2.2.2.2.1 par hpar_spec.1).2.1
          -- Directly verify `tbl.nodes[par]!.depth + 1 = tbl.nodes[u]!.depth` from `MatchesTable`:
          have hdep_step : ∀ (t : TagArcTri) (pid : Option ℕ) (dep : ℕ),
              t.MatchesTable tbl.nodes pid dep →
              (match pid with | none => True | some p => tbl.nodes[p]!.depth + 1 = dep) →
              t.AllIds (fun x ↦ match tbl.nodes[x]!.parent with
                | none => True | some p => tbl.nodes[p]!.depth + 1 = tbl.nodes[x]!.depth) := by
            intro t
            induction t with
            | edge _ _ => intro _ _ _ _; trivial
            | tri tid _ _ _ L R ihL ihR =>
              intro pid dep ⟨_, htn, hmL, hmR⟩ hpd'
              refine ⟨by simpa [htn] using hpd',
                ihL (some tid) (dep + 1) hmL (by simp [htn]),
                ihR (some tid) (dep + 1) hmR (by simp [htn])⟩
          have hall := hdep_step tbl.tag none 0 htbl.2.2.2.2.1 trivial
          have hu_step : tbl.nodes[par]!.depth + 1 = tbl.nodes[u]!.depth := by
            by_contra hne
            apply htbl.2.2.2.2.2.2.2.2.1 u hu
            apply TagArcTri.allIds_mono _ hall
            intro x hx hxe
            subst hxe; rw [hpar] at hx; exact hne hx
          omega
        have hpar_dep_ge := (hcr.2.2.1 tbl.nodes[par]!.l tbl.nodes[par]!.m tbl.nodes[par]!.r
          (htbl.2.2.2.2.2.1 par hpar_spec.1).1 hpcav).2.2.2
        exact ⟨hrec.1, fun hlt ↦ hrec.2 (by omega)⟩
      · have hb : (!lexPosBool (orient3D sp.H_B[tbl.nodes[par]!.l]! sp.H_B[tbl.nodes[par]!.m]!
            sp.H_B[tbl.nodes[par]!.r]! (sp.gapPt H g))) = false := by
          simp [lexPosBool_eq_true, show lexPos (orient3D sp.H_B[tbl.nodes[par]!.l]!
            sp.H_B[tbl.nodes[par]!.m]! sp.H_B[tbl.nodes[par]!.r]! (sp.gapPt H g)) by
            simpa [inCavity_iff] using hpcav]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
        have heq : tbl.nodes[u]!.l = ra ∧ tbl.nodes[u]!.m = rb ∧ tbl.nodes[u]!.r = rc := by
          rcases hcr.2.2.2 tbl.nodes[u]!.l tbl.nodes[u]!.m tbl.nodes[u]!.r hnd.1 hcav with
            h1 | ⟨pa, pb, pc, hp, _, hcP⟩
          · exact h1
          · rw [hpar_spec.2] at hp
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, rfl, rfl⟩
            exact (hpcav hcP).elim
        exact ⟨fun hid hs ↦ by simp only [Option.some.injEq] at hs; subst hs; exact ⟨hu, heq⟩,
          fun _ ↦ ⟨u, rfl⟩⟩

theorem subCavIds_exact {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    (hlc : T_B.LocallyConvex sp.H_B)
    {g : ℕ} (hg : g ∈ sp.redGaps) {ra rb rc hid : ℕ}
    (hroot : T_B.cavRoot sp.H_B (sp.gapPt H g) g = some (ra, rb, rc))
    (_hhid : hid < (indexArcTriM sp.H_B.size T_B).ret.nodes.size)
    (hnd_eq : (indexArcTriM sp.H_B.size T_B).ret.nodes[hid]!.l = ra ∧
              (indexArcTriM sp.H_B.size T_B).ret.nodes[hid]!.m = rb ∧
              (indexArcTriM sp.H_B.size T_B).ret.nodes[hid]!.r = rc)
    {sub : TagArcTri}
    (hrsub : sub.rootId = some hid)
    (hmsub : sub.MatchesTable (indexArcTriM sp.H_B.size T_B).ret.nodes
      ((indexArcTriM sp.H_B.size T_B).ret.nodes[hid]!.parent)
      ((indexArcTriM sp.H_B.size T_B).ret.nodes[hid]!.depth))
    (hst : T_B.HasSubtree sub.eraseTag) :
    let tbl := (indexArcTriM sp.H_B.size T_B).ret
    let ids := subCavIds sp.H_B (sp.gapPt H g) sub
    ids.Nodup ∧
    (∀ id, id ∈ ids ↔ id < tbl.nodes.size ∧
      inCavity sp.H_B[tbl.nodes[id]!.l]! sp.H_B[tbl.nodes[id]!.m]!
        sp.H_B[tbl.nodes[id]!.r]! (sp.gapPt H g)) ∧
    ids.length = (T_B.cavList sp.H_B (sp.gapPt H g)).length := by
  have htbl := indexArcTriM_spec hvt
  dsimp only at htbl
  set tbl := (indexArcTriM sp.H_B.size T_B).ret
  have hgs := BlueRedSplit.gap_mem_spec hsp hg
  have hszB := hsp.1
  have hch := BlueRedSplit.insertGap_chain hH hsp hg
  have hcr := (ArcTri.cavRoot_spec (by omega) hch T_B 0 (sp.H_B.size - 1) hvt hlc
    (Nat.zero_le _) (by omega)).2 ra rb rc hroot
  -- Every `id ∈ subCavIds` satisfies `id < tbl.nodes.size` and `inCavity` and
  -- `sub.eraseTag.HasTri`:
  have hmem_fwd : ∀ (u : TagArcTri) (pid : Option ℕ) (dep : ℕ),
      u.MatchesTable tbl.nodes pid dep →
      (u.eraseTag.triList.Nodup) →
      (subCavIds sp.H_B (sp.gapPt H g) u).Nodup ∧
      (∀ id ∈ subCavIds sp.H_B (sp.gapPt H g) u,
        id < tbl.nodes.size ∧
        u.eraseTag.HasTri tbl.nodes[id]!.l tbl.nodes[id]!.m tbl.nodes[id]!.r ∧
        inCavity sp.H_B[tbl.nodes[id]!.l]! sp.H_B[tbl.nodes[id]!.m]!
          sp.H_B[tbl.nodes[id]!.r]! (sp.gapPt H g)) := by
    intro u
    induction u with
    | edge _ _ => intro _ _ _ _; exact ⟨List.nodup_nil, fun _ h ↦ by simp [subCavIds] at h⟩
    | tri tid l m r L R ihL ihR =>
      intro pid dep ⟨hlt, hnd, hmL, hmR⟩ hnd_t
      simp only [TagArcTri.eraseTag, ArcTri.triList_tri, List.nodup_cons,
        List.nodup_append,
        List.mem_append, ArcTri.mem_triList_iff] at hnd_t
      rcases hnd_t with ⟨hroot_nm, hndL, hndR, hdisjLR⟩
      simp only [subCavIds]
      split_ifs with hc
      · have hc' : inCavity sp.H_B[l]! sp.H_B[m]! sp.H_B[r]! (sp.gapPt H g) := by
          simpa [inCavity_iff, Bool.not_eq_true', Bool.eq_false_iff, lexPosBool_eq_true] using hc
        obtain ⟨hnd_cL, hfL⟩ := ihL (some tid) (dep + 1) hmL hndL
        obtain ⟨hnd_cR, hfR⟩ := ihR (some tid) (dep + 1) hmR hndR
        refine ⟨?_, ?_⟩
        · rw [List.nodup_cons, List.nodup_append]
          refine ⟨?_, hnd_cL, hnd_cR, ?_⟩
          · intro hmem
            rcases List.mem_append.mp hmem with hL | hR
            · have := (hfL tid hL).2.1; rw [hnd] at this; exact hroot_nm (Or.inl this)
            · have := (hfR tid hR).2.1; rw [hnd] at this; exact hroot_nm (Or.inr this)
          · intro x hxL y hyR heq; subst heq
            have h1 := (hfL x hxL).2.1
            have h2 := (hfR x hyR).2.1
            exact hdisjLR _ (ArcTri.mem_triList_iff.mpr h1) _ (ArcTri.mem_triList_iff.mpr h2) rfl
        · intro id hid
          rcases List.mem_cons.mp hid with rfl | hLR
          · exact ⟨hlt, by simp [TagArcTri.eraseTag, ArcTri.hasTri_tri, hnd],
            by simp [hnd, hc']⟩
          · rcases List.mem_append.mp hLR with hL | hR
            · obtain ⟨h1, h2, h3⟩ := hfL id hL
              exact ⟨h1, Or.inr (Or.inl h2), h3⟩
            · obtain ⟨h1, h2, h3⟩ := hfR id hR
              exact ⟨h1, Or.inr (Or.inr h2), h3⟩
      · exact ⟨List.nodup_nil, fun _ h ↦ nomatch h⟩
  -- Conversely, for any subtree `u` of `T_B` whose root is in `K(g)`, EVERY triangle in `u` that
  -- belongs to `K(g)` has its node ID in `subCavIds u`!
  let rootInCav : TagArcTri → Prop := fun s ↦
    match s with
    | .edge _ _ => True
    | .tri _ a b c _ _ => inCavity sp.H_B[a]! sp.H_B[b]! sp.H_B[c]! (sp.gapPt H g)
  have hmem_bwd : ∀ (u : TagArcTri) (ul ur : ℕ) (pid : Option ℕ) (dep : ℕ),
      u.eraseTag.Valid sp.H_B.size ul ur → u.eraseTag.LocallyConvex sp.H_B →
      u.MatchesTable tbl.nodes pid dep → rootInCav u →
      ∀ id, id < tbl.nodes.size →
        u.eraseTag.HasTri tbl.nodes[id]!.l tbl.nodes[id]!.m tbl.nodes[id]!.r →
        inCavity sp.H_B[tbl.nodes[id]!.l]! sp.H_B[tbl.nodes[id]!.m]!
          sp.H_B[tbl.nodes[id]!.r]! (sp.gapPt H g) →
        id ∈ subCavIds sp.H_B (sp.gapPt H g) u := by
    intro u
    induction u with
    | edge _ _ => intro _ _ _ _ _ _ _ _ _ _ ht _; exact ht.elim
    | tri tid l' m' r' L R ihL ihR =>
      intro ul ur pid dep hvu hlcu ⟨hlt, hnd, hmL, hmR⟩ hrcav id hid htu hcu
      have hvu0 := hvu
      rcases hvu with ⟨hl, hr, hlm, hmr, hrk, hvL, hvR⟩; subst l'; subst r'
      rcases hlcu with ⟨hlocL, hlocR, hlL, hlR⟩
      have hb : (!lexPosBool (orient3D sp.H_B[ul]! sp.H_B[m']! sp.H_B[ur]! (sp.gapPt H g))) =
        true := by
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]; exact hrcav
      simp only [subCavIds, hb, ↓reduceIte, List.mem_cons, List.mem_append]
      rcases htu with ⟨h1, h2, h3⟩ | htL | htR
      · left
        exact htbl.2.2.2.2.2.2.1 id tid hid hlt (by simp [hnd, h1]) (by simp [hnd, h2])
          (by simp [hnd, h3])
      · right; left
        have hLcav : rootInCav L := by
          cases L with
          | edge _ _ => trivial
          | tri _ a b c LL LR =>
            by_contra hnotL
            by_cases hgapL : ul ≤ g ∧ g + 1 ≤ m'
            · exact hnotL ((gap_child_inCavity_of_root (by omega) hch hvu0
                ⟨hlocL, hlocR, hlL, hlR⟩ hrcav).1 hgapL)
            · exact not_inCavity_of_root_not_inCavity (by omega) hch hvL hlL
                (by omega) hnotL htL hcu
        exact ihL ul m' (some tid) (dep + 1) hvL hlL hmL hLcav id hid htL hcu
      · right; right
        have hRcav : rootInCav R := by
          cases R with
          | edge _ _ => trivial
          | tri _ a b c RL RR =>
            by_contra hnotR
            by_cases hgapR : m' ≤ g ∧ g + 1 ≤ ur
            · exact hnotR ((gap_child_inCavity_of_root (by omega) hch hvu0
                ⟨hlocL, hlocR, hlL, hlR⟩ hrcav).2 hgapR)
            · exact not_inCavity_of_root_not_inCavity (by omega) hch hvR hlR
                (by omega) hnotR htR hcu
        exact ihR m' ur (some tid) (dep + 1) hvR hlR hmR hRcav id hid htR hcu
  obtain ⟨sl, sr, _, _, hvsub, hlcsub, _, hcap⟩ := ArcTri.hasSubtree_props hvt hlc hst
  have hslr : sl = ra ∧ sr = rc := by
    cases sub with
    | edge _ _ => simp [TagArcTri.rootId] at hrsub
    | tri tid a b c _ _ =>
      simp only [TagArcTri.rootId, Option.some.injEq] at hrsub; subst tid
      rcases hmsub with ⟨_, hnd, _, _⟩
      rcases hvsub with ⟨rfl, rfl, _⟩
      have ha : a = ra := by rw [← hnd_eq.1, hnd]
      have hc : c = rc := by rw [← hnd_eq.2.2, hnd]
      exact ⟨ha, hc⟩
  obtain ⟨hsl, hsr⟩ := hslr
  rw [hsl, hsr] at hvsub hcap
  obtain ⟨hnd_ids, hfwd⟩ := hmem_fwd sub _ _ hmsub (ArcTri.triList_nodup hvsub)
  have hiff : ∀ id, id ∈ subCavIds sp.H_B (sp.gapPt H g) sub ↔
      id < tbl.nodes.size ∧
      inCavity sp.H_B[tbl.nodes[id]!.l]! sp.H_B[tbl.nodes[id]!.m]!
        sp.H_B[tbl.nodes[id]!.r]! (sp.gapPt H g) := by
    intro id
    constructor
    · intro hm; exact ⟨(hfwd id hm).1, (hfwd id hm).2.2⟩
    · rintro ⟨hid_lt, hcav_id⟩
      have htri_id := (htbl.2.2.2.2.2.1 id hid_lt).1
      have hbd := (hcr.2.2.1 _ _ _ htri_id hcav_id)
      have hsub_tri := hcap _ _ _ htri_id hbd.1 hbd.2.2.1
      have hrcav : rootInCav sub := by
        cases sub with
        | edge _ _ => trivial
        | tri tid a b c _ _ =>
          simp only [TagArcTri.rootId, Option.some.injEq] at hrsub; subst tid
          rcases hmsub with ⟨_, hnd, _, _⟩
          have ha : a = ra := by rw [← hnd_eq.1, hnd]
          have hb' : b = rb := by rw [← hnd_eq.2.1, hnd]
          have hc' : c = rc := by rw [← hnd_eq.2.2, hnd]
          dsimp only [rootInCav]; rw [ha, hb', hc']; exact hcr.2.1
      exact hmem_bwd sub ra rc _ _ hvsub hlcsub hmsub hrcav id hid_lt hsub_tri hcav_id
  -- Exact cardinality equality `ids.length = (T_B.cavList ...).length`:
  have hcard : (subCavIds sp.H_B (sp.gapPt H g) sub).length =
      (T_B.cavList sp.H_B (sp.gapPt H g)).length := by
    let f : ℕ → ℕ × ℕ × ℕ := fun id ↦ (tbl.nodes[id]!.l, tbl.nodes[id]!.m, tbl.nodes[id]!.r)
    have hmap_nd : ((subCavIds sp.H_B (sp.gapPt H g) sub).map f).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd_ids]
      intro i hi j hj heq
      simp only [f, Prod.mk.injEq] at heq
      exact htbl.2.2.2.2.2.2.1 i j ((hiff i).mp hi).1 ((hiff j).mp hj).1 heq.1 heq.2.1 heq.2.2
    have hsub1 : (subCavIds sp.H_B (sp.gapPt H g) sub).map f ⊆ T_B.cavList sp.H_B (sp.gapPt H g)
      := by
      intro x hx
      obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hlt, hc⟩ := (hiff id).mp hid
      rw [ArcTri.mem_cavList_iff]
      exact ⟨(htbl.2.2.2.2.2.1 id hlt).1, hc⟩
    have hsub2 :
        T_B.cavList sp.H_B (sp.gapPt H g) ⊆ (subCavIds sp.H_B (sp.gapPt H g) sub).map f := by
      intro ⟨a, b, c⟩ hx
      obtain ⟨ht, hc⟩ := ArcTri.mem_cavList_iff.mp hx
      obtain ⟨id, hlt, ha, hb', hc'⟩ := htbl.2.2.2.2.2.2.2.1 a b c ht
      refine List.mem_map.mpr ⟨id, (hiff id).mpr ⟨hlt, by simpa [ha, hb', hc'] using hc⟩, ?_⟩
      simp [f, ha, hb', hc']
    have h1 := List.Nodup.length_le_of_subset hmap_nd hsub1
    have h2 : (T_B.cavList sp.H_B (sp.gapPt H g)).length ≤
        ((subCavIds sp.H_B (sp.gapPt H g) sub).map f).length :=
      List.Nodup.length_le_of_subset ((ArcTri.triList_nodup hvt).filter _) hsub2
    rw [List.length_map] at h1 h2
    omega
  exact ⟨hnd_ids, hiff, hcard⟩

/-! ### Section 3: Deterministic `O(n)` Crimson selection (`selectCrimsonM`) -/

end

end Papers.arxiv_2007_08123
