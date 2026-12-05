module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinMergeGeom
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Initialization & 2-Pass Bucket Sort for AGSS Hull Merge

This module builds the half-edge graph and singly-linked adjacency lists for the deterministic
`O(n)` AGSS convex-hull merge (`mergeConvexHullsM`).

* `extractArcTriM` walks `T₁` and `T₂` in one DFS each (`O(n)` ticks), recording every ascending
  edge `(l, r)` with its initial triangle `(apex, leftE, rightE)` and emitting both directed
  half-edges `(l → r)` and `(r → l)`.
* `buildAdjListsM` performs a 2-pass bucket sort (`O(n)` ticks) placing every `P₁` vertex's
  outgoing half-edges in strictly increasing `ccwRank n u ·` order and every `P₂` vertex's
  outgoing half-edges in strictly increasing `cwRank n v ·` order.

## Main definitions
* `MergeGraph`, `MergeState`, `chainAux`, `rankOf`: half-edge graph and singly-linked adjacency
  list state.
* `buildMergeInitM`: `O(n)` initialization of `MergeGraph`, `MergeState`, and the root edge ID.

## Main results
* `buildMergeInitM_spec`: `≤ 25 * n` ticks, strict rank-sorted singly-linked lists containing every
  monochromatic half-edge of `T₁` and `T₂`, and exact ascending-edge/triangle table correspondence.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Data structures & chain semantics -/

/-- Immutable half-edge metadata extracted from `T₁` and `T₂`. -/
structure MergeGraph where
  /-- Number of vertices `n = H.size`. -/
  n : ℕ
  /-- Original source vertex of each half-edge `h`. -/
  src : Array ℕ
  /-- Original destination vertex of each half-edge `h`. -/
  dst : Array ℕ
  /-- Twin half-edge ID: `twin[2*k] = 2*k+1`, `twin[2*k+1] = 2*k`. -/
  twin : Array ℕ
  /-- Ascending-edge table ID shared by both twins of an undirected edge. -/
  ascId : Array ℕ
  /-- `true` if `src[h] ∈ P₁`, `false` if `src[h] ∈ P₂`. -/
  isP1 : Array Bool

/-- Mutable state during corridor tracing: singly-linked adjacency lists + ascending-edge table. -/
structure MergeState where
  /-- Head half-edge ID of each vertex's singly-linked adjacency list (`size = n`). -/
  head : Array (Option ℕ)
  /-- Next half-edge pointer for each half-edge `h < numHE`. -/
  next : Array (Option ℕ)
  /-- Lower endpoint `l` of ascending edge `e`. -/
  edgeL : Array ℕ
  /-- Upper endpoint `r` (`l < r`) of ascending edge `e`. -/
  edgeR : Array ℕ
  /-- Apex `m` (`l < m < r`) of the triangle below `(l, r)`, or `none` for boundary edges. -/
  apex : Array (Option ℕ)
  /-- Left child ascending-edge ID `(l, m)`. -/
  leftE : Array ℕ
  /-- Right child ascending-edge ID `(m, r)`. -/
  rightE : Array ℕ

/-- Unified angular rank of neighbor `x` around `u`: `ccwRank` for `P₁`, `cwRank` for `P₂`. -/
@[expose] def rankOf (n : ℕ) (isP1 : Bool) (u x : ℕ) : ℕ :=
  if isP1 then ccwRank n u x else cwRank n u x

/-- Fuel-bounded chain of half-edges starting at `cur` following `next`. -/
@[expose] def chainAux (next : Array (Option ℕ)) : ℕ → Option ℕ → List ℕ
  | 0, _ => []
  | _, none => []
  | fuel + 1, some h => h :: chainAux next fuel next[h]!

/-- Return the half-edge immediately following `anchor` in `u`'s singly-linked list. -/
@[expose] def getAfter (st : MergeState) (u : ℕ) (anchor : Option ℕ) : Option ℕ :=
  match anchor with
  | none => st.head[u]!
  | some a => st.next[a]!

/-- Delete half-edge `c` immediately following `anchor` in `u`'s singly-linked list. -/
@[expose] def deleteAfter (st : MergeState) (u : ℕ) (anchor : Option ℕ) (c : ℕ) : MergeState :=
  match anchor with
  | none => { st with head := st.head.set! u st.next[c]! }
  | some a => { st with next := st.next.set! a st.next[c]! }

/-- Append a new ascending boundary/bichromatic edge `(l, r)` with `apex = none`. -/
@[expose] def addAscEdge (st : MergeState) (l r : ℕ) : MergeState × ℕ :=
  let e := st.edgeL.size
  ({ st with
    edgeL := st.edgeL.push l
    edgeR := st.edgeR.push r
    apex := st.apex.push none
    leftE := st.leftE.push 0
    rightE := st.rightE.push 0 }, e)

/-- Record triangle `(l, m, r)` with children `(eL, eR)` on ascending edge `e`. -/
@[expose] def setAscTri (st : MergeState) (e m eL eR : ℕ) : MergeState :=
  { st with
    apex := st.apex.set! e (some m)
    leftE := st.leftE.set! e eL
    rightE := st.rightE.set! e eR }

/-- Formula for `rankOf n isP1 u x`. -/
theorem rankOf_eq (n : ℕ) (isP1 : Bool) (u x : ℕ) :
    rankOf n isP1 u x = if isP1 then ccwRank n u x else cwRank n u x := rfl

/-- `chainAux` with zero fuel returns `[]`. -/
theorem chainAux_zero (next : Array (Option ℕ)) (cur : Option ℕ) :
    chainAux next 0 cur = [] := rfl

/-- `chainAux` at `none` returns `[]`. -/
theorem chainAux_none (next : Array (Option ℕ)) (fuel : ℕ) :
    chainAux next fuel none = [] := by cases fuel <;> rfl

/-- `chainAux` at `fuel + 1` and `some h`. -/
theorem chainAux_succ_some (next : Array (Option ℕ)) (fuel h : ℕ) :
    chainAux next (fuel + 1) (some h) = h :: chainAux next fuel next[h]! := rfl

/-- Formula for `getAfter st u anchor`. -/
theorem getAfter_eq (st : MergeState) (u : ℕ) (anchor : Option ℕ) :
    getAfter st u anchor = match anchor with | none => st.head[u]! | some a => st.next[a]! := rfl

/-- Formula for `deleteAfter st u anchor c`. -/
theorem deleteAfter_eq (st : MergeState) (u : ℕ) (anchor : Option ℕ) (c : ℕ) :
    deleteAfter st u anchor c = match anchor with
      | none => { st with head := st.head.set! u st.next[c]! }
      | some a => { st with next := st.next.set! a st.next[c]! } := rfl

/-- Formula for `addAscEdge st l r`. -/
theorem addAscEdge_eq (st : MergeState) (l r : ℕ) :
    addAscEdge st l r =
      let e := st.edgeL.size
      ({ st with
          edgeL := st.edgeL.push l
          edgeR := st.edgeR.push r
          apex := st.apex.push none
          leftE := st.leftE.push 0
          rightE := st.rightE.push 0 }, e) := rfl

/-- Formula for `setAscTri st e m eL eR`. -/
theorem setAscTri_eq (st : MergeState) (e m eL eR : ℕ) :
    setAscTri st e m eL eR =
      { st with
        apex := st.apex.set! e (some m)
        leftE := st.leftE.set! e eL
        rightE := st.rightE.set! e eR } := rfl

/-- Chain invariance when updating `next` at an index `h` not present in the chain. -/
theorem chainAux_set_of_not_mem (next : Array (Option ℕ)) (h : ℕ) (v : Option ℕ) :
    ∀ (fuel : ℕ) (cur : Option ℕ), h ∉ chainAux next fuel cur →
      chainAux (next.set! h v) fuel cur = chainAux next fuel cur := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro cur hnm
    cases cur with
    | none => rfl
    | some c =>
      simp only [chainAux, List.mem_cons, not_or] at hnm ⊢
      have hne : h ≠ c := hnm.1
      have hget : (next.set! h v)[c]! = next[c]! := by
        simp only [Array.set!_eq_setIfInBounds]
        by_cases hc : c < next.size
        · rw [getElem!_pos _ _ (by simp only [Array.size_setIfInBounds]; exact hc),
            getElem!_pos next c hc, Array.getElem_setIfInBounds_ne hc hne]
        · rw [getElem!_neg _ _ (by simp only [Array.size_setIfInBounds]; omega),
            getElem!_neg next c (by omega)]
      rw [hget, ih next[c]! hnm.2]

/-- Clean fuel independence when every visited node satisfies `key c < bound` and `next` strictly
increases `key`. -/
theorem chainAux_eq_of_strict_key (next : Array (Option ℕ)) (key : ℕ → ℕ) (bound : ℕ)
    (hstep : ∀ c c' : ℕ, next[c]! = some c' → key c < key c')
    (hbnd : ∀ c c' : ℕ, next[c]! = some c' → key c' < bound) :
    ∀ (fuel : ℕ) (cur : Option ℕ),
      (∀ c, cur = some c → key c < bound ∧ bound ≤ key c + fuel) →
      chainAux next (fuel + 1) cur = chainAux next fuel cur := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur h
    cases cur with
    | none => rfl
    | some c => have := h c rfl; omega
  | succ f ih =>
    intro cur h
    cases cur with
    | none => rfl
    | some c =>
      simp only [chainAux]
      congr 1
      apply ih next[c]!
      intro c' hc'
      have h1 := hstep c c' hc'
      have h2 := hbnd c c' hc'
      have h3 := h c rfl
      exact ⟨h2, by omega⟩

/-- Under strict `< bound` key growth,
`chainAux next (bound + 1) cur = chainAux next bound cur`. -/
theorem chainAux_succ_bound (next : Array (Option ℕ)) (key : ℕ → ℕ) (bound : ℕ)
    (hstep : ∀ c c' : ℕ, next[c]! = some c' → key c < key c')
    (hbnd : ∀ c c' : ℕ, next[c]! = some c' → key c' < bound)
    {cur : Option ℕ} (hcur : ∀ c, cur = some c → key c < bound) :
    chainAux next (bound + 1) cur = chainAux next bound cur :=
  chainAux_eq_of_strict_key next key bound hstep hbnd bound cur fun c hc ↦
    ⟨hcur c hc, by omega⟩

/-- Every element in `chainAux next fuel cur` satisfies a predicate preserved by `next`. -/
theorem mem_chainAux_of_step {next : Array (Option ℕ)} {P : ℕ → Prop}
    (hstep : ∀ c c' : ℕ, P c → next[c]! = some c' → P c') :
    ∀ (fuel : ℕ) (cur : Option ℕ), (∀ c, cur = some c → P c) →
      ∀ h ∈ chainAux next fuel cur, P h := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hm; simp [chainAux] at hm
  | succ f ih =>
    intro cur hcur h hm
    cases cur with
    | none => simp [chainAux] at hm
    | some c =>
      simp only [chainAux, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hcur h rfl
      · exact ih next[c]! (fun c' hc' ↦ hstep c c' (hcur c rfl) hc') h hm'

/-- Strictly increasing keys along `next` imply `Pairwise (key · < key ·)` on `chainAux`. -/
theorem pairwise_chainAux_of_step (next : Array (Option ℕ)) (key : ℕ → ℕ)
    (hstep : ∀ c c' : ℕ, next[c]! = some c' → key c < key c') :
    ∀ (fuel : ℕ) (cur : Option ℕ),
      (chainAux next fuel cur).Pairwise (fun a b ↦ key a < key b) := by
  intro fuel
  induction fuel with
  | zero => intro _; exact List.Pairwise.nil
  | succ f ih =>
    intro cur
    cases cur with
    | none => exact List.Pairwise.nil
    | some c =>
      simp only [chainAux, List.pairwise_cons]
      refine ⟨fun b hb ↦ ?_, ih next[c]!⟩
      exact mem_chainAux_of_step (P := fun x ↦ key c < key x)
        (fun x y hx hxy ↦ lt_trans hx (hstep x y hxy)) f next[c]!
        (fun c' hc' ↦ hstep c c' hc') b hb

/-- Length of `chainAux` with strictly increasing keys `< bound` is at most `bound`. -/
theorem length_chainAux_le (next : Array (Option ℕ)) (key : ℕ → ℕ) (bound : ℕ)
    (hstep : ∀ c c' : ℕ, next[c]! = some c' → key c < key c')
    (hbnd : ∀ c c' : ℕ, next[c]! = some c' → key c' < bound) :
    ∀ (fuel : ℕ) (cur : Option ℕ), (∀ c, cur = some c → key c < bound) →
      (chainAux next fuel cur).length ≤ bound := by
  intro fuel cur hcur
  have hpw := pairwise_chainAux_of_step next key hstep fuel cur
  have hsub : (chainAux next fuel cur).map key ⊆ List.range bound := by
    intro k hk
    obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hk
    rw [List.mem_range]
    exact mem_chainAux_of_step (P := fun x ↦ key x < bound)
      (fun _ y _ hxy ↦ hbnd _ y hxy) fuel cur hcur h hm
  have hnd : ((chainAux next fuel cur).map key).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact (List.pairwise_map.mpr (hpw.imp fun h ↦ ne_of_lt h))
  have hlen := List.Nodup.length_le_of_subset hnd hsub
  simpa using hlen

/-! ### Section 2: DFS extraction of `T₁` and `T₂` (`extractArcTriM`) -/

/-- Accumulator for `extractArcTriM`. -/
structure ExtractAcc where
  /-- Source vertices of extracted half-edges. -/
  src : Array ℕ
  /-- Destination vertices of extracted half-edges. -/
  dst : Array ℕ
  /-- Twin half-edge IDs. -/
  twin : Array ℕ
  /-- Ascending edge IDs for each half-edge. -/
  ascId : Array ℕ
  /-- Partition bit (`true` = `P₁`, `false` = `P₂`). -/
  isP1 : Array Bool
  /-- Lower endpoint `l` of each ascending edge. -/
  edgeL : Array ℕ
  /-- Upper endpoint `r` of each ascending edge. -/
  edgeR : Array ℕ
  /-- Triangle apex `m` below each ascending edge. -/
  apex : Array (Option ℕ)
  /-- Left child ascending-edge ID. -/
  leftE : Array ℕ
  /-- Right child ascending-edge ID. -/
  rightE : Array ℕ

/-- Empty extraction accumulator. -/
@[expose] def ExtractAcc.empty : ExtractAcc :=
  { src := #[], dst := #[], twin := #[], ascId := #[], isP1 := #[],
    edgeL := #[], edgeR := #[], apex := #[], leftE := #[], rightE := #[] }

/-- Field formula for `ExtractAcc.empty`. -/
theorem ExtractAcc.empty_eq :
    ExtractAcc.empty =
      { src := #[], dst := #[], twin := #[], ascId := #[], isP1 := #[],
        edgeL := #[], edgeR := #[], apex := #[], leftE := #[], rightE := #[] } := rfl

/-- Append one ascending edge `(ul, ur)` (with triangle data `ap, eL, eR`) and its two directed
half-edges `(ul → ur)` and `(ur → ul)`. -/
@[expose] def ExtractAcc.pushEdge (acc : ExtractAcc) (flagP1 : Bool) (ul ur : ℕ)
    (ap : Option ℕ) (eL eR : ℕ) : ExtractAcc × ℕ :=
  let e := acc.edgeL.size
  let h := acc.src.size
  ({ src := (acc.src.push ul).push ur
     dst := (acc.dst.push ur).push ul
     twin := (acc.twin.push (h + 1)).push h
     ascId := (acc.ascId.push e).push e
     isP1 := (acc.isP1.push flagP1).push flagP1
     edgeL := acc.edgeL.push ul
     edgeR := acc.edgeR.push ur
     apex := acc.apex.push ap
     leftE := acc.leftE.push eL
     rightE := acc.rightE.push eR }, e)

/-- Single-DFS extraction of all ascending edges, triangles, and twin half-edges from `ArcTri`. -/
def extractArcTriM (orig : Array ℕ) (flagP1 : Bool) :
    ArcTri → ExtractAcc → TimeM ℕ (ℕ × ExtractAcc)
  | .edge l r, acc => do
      TimeM.tick 1
      let (acc', e) := acc.pushEdge flagP1 orig[l]! orig[r]! none 0 0
      pure (e, acc')
  | .tri l m r L R, acc => do
      TimeM.tick 1
      let (eL, acc1) ← extractArcTriM orig flagP1 L acc
      let (eR, acc2) ← extractArcTriM orig flagP1 R acc1
      let (acc3, e) := acc2.pushEdge flagP1 orig[l]! orig[r]! (some orig[m]!) eL eR
      pure (e, acc3)

/-- Append-only extension relation between two `ExtractAcc` snapshots. -/
@[expose] def ExtractAcc.Extends (a b : ExtractAcc) : Prop :=
  a.src.size ≤ b.src.size ∧
  a.edgeL.size ≤ b.edgeL.size ∧
  (∀ h < a.src.size,
    b.src[h]! = a.src[h]! ∧ b.dst[h]! = a.dst[h]! ∧ b.twin[h]! = a.twin[h]! ∧
    b.ascId[h]! = a.ascId[h]! ∧ b.isP1[h]! = a.isP1[h]!) ∧
  (∀ e < a.edgeL.size,
    b.edgeL[e]! = a.edgeL[e]! ∧ b.edgeR[e]! = a.edgeR[e]! ∧ b.apex[e]! = a.apex[e]! ∧
    b.leftE[e]! = a.leftE[e]! ∧ b.rightE[e]! = a.rightE[e]!)

/-- Size consistency of an `ExtractAcc`. -/
@[expose] def ExtractAcc.SizeOk (a : ExtractAcc) : Prop :=
  a.dst.size = a.src.size ∧ a.twin.size = a.src.size ∧ a.ascId.size = a.src.size ∧
  a.isP1.size = a.src.size ∧ a.src.size = 2 * a.edgeL.size ∧
  a.edgeR.size = a.edgeL.size ∧ a.apex.size = a.edgeL.size ∧
  a.leftE.size = a.edgeL.size ∧ a.rightE.size = a.edgeL.size

/-- Characterization of `ExtractAcc.SizeOk a`. -/
theorem ExtractAcc.sizeOk_iff (a : ExtractAcc) :
    a.SizeOk ↔
      a.dst.size = a.src.size ∧ a.twin.size = a.src.size ∧ a.ascId.size = a.src.size ∧
      a.isP1.size = a.src.size ∧ a.src.size = 2 * a.edgeL.size ∧
      a.edgeR.size = a.edgeL.size ∧ a.apex.size = a.edgeL.size ∧
      a.leftE.size = a.edgeL.size ∧ a.rightE.size = a.edgeL.size := Iff.rfl

private theorem ExtractAcc.extends_trans {a b c : ExtractAcc}
    (h1 : a.Extends b) (h2 : b.Extends c) : a.Extends c := by
  refine ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1, fun h hh ↦ ?_, fun e he ↦ ?_⟩
  · have x := h1.2.2.1 h hh; have y := h2.2.2.1 h (lt_of_lt_of_le hh h1.1)
    exact ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1,
      y.2.2.2.1.trans x.2.2.2.1, y.2.2.2.2.trans x.2.2.2.2⟩
  · have x := h1.2.2.2 e he; have y := h2.2.2.2 e (lt_of_lt_of_le he h1.2.1)
    exact ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1,
      y.2.2.2.1.trans x.2.2.2.1, y.2.2.2.2.trans x.2.2.2.2⟩

private theorem array_push_getElem!_lt {α : Type*} [Inhabited α] (a : Array α) (x : α)
    {i : ℕ} (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_push_lt hi, ← getElem!_pos a i hi]

private theorem array_push_getElem!_eq {α : Type*} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq]

private theorem array_push2_getElem!_lt {α : Type*} [Inhabited α] (a : Array α) (x y : α)
    {i : ℕ} (hi : i < a.size) : ((a.push x).push y)[i]! = a[i]! := by
  rw [array_push_getElem!_lt _ _ (by simp; omega), array_push_getElem!_lt _ _ hi]

private theorem array_push2_getElem!_fst {α : Type*} [Inhabited α] (a : Array α) (x y : α) :
    ((a.push x).push y)[a.size]! = x := by
  rw [array_push_getElem!_lt _ _ (by simp), array_push_getElem!_eq]

private theorem array_push2_getElem!_snd {α : Type*} [Inhabited α] (a : Array α) (x y : α) :
    ((a.push x).push y)[a.size + 1]! = y := by
  have h : (a.push x).size = a.size + 1 := by simp
  rw [← h, array_push_getElem!_eq]

private theorem ExtractAcc.pushEdge_spec (acc : ExtractAcc) (hsz : acc.SizeOk)
    (flagP1 : Bool) (ul ur : ℕ) (ap : Option ℕ) (eL eR : ℕ) :
    let r := acc.pushEdge flagP1 ul ur ap eL eR
    let a' := r.1
    let e := r.2
    e = acc.edgeL.size ∧
    a'.SizeOk ∧
    a'.edgeL.size = acc.edgeL.size + 1 ∧
    a'.src.size = acc.src.size + 2 ∧
    acc.Extends a' ∧
    a'.edgeL[e]! = ul ∧ a'.edgeR[e]! = ur ∧ a'.apex[e]! = ap ∧
    a'.leftE[e]! = eL ∧ a'.rightE[e]! = eR ∧
    a'.src[acc.src.size]! = ul ∧ a'.dst[acc.src.size]! = ur ∧
    a'.twin[acc.src.size]! = acc.src.size + 1 ∧ a'.ascId[acc.src.size]! = e ∧
    a'.isP1[acc.src.size]! = flagP1 ∧
    a'.src[acc.src.size + 1]! = ur ∧ a'.dst[acc.src.size + 1]! = ul ∧
    a'.twin[acc.src.size + 1]! = acc.src.size ∧ a'.ascId[acc.src.size + 1]! = e ∧
    a'.isP1[acc.src.size + 1]! = flagP1 := by
  rcases hsz with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  simp only [ExtractAcc.pushEdge, ExtractAcc.SizeOk, ExtractAcc.Extends, Array.size_push]
  refine ⟨trivial, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩, trivial, trivial, ⟨by omega, by omega, fun h hh ↦ ?_, fun e' he' ↦ ?_⟩,
    array_push_getElem!_eq _ _, by rw [← h6]; exact array_push_getElem!_eq _ _,
    by rw [← h7]; exact array_push_getElem!_eq _ _, by rw [← h8]; exact array_push_getElem!_eq _ _,
    by rw [← h9]; exact array_push_getElem!_eq _ _,
    array_push2_getElem!_fst _ _ _, by rw [← h1]; exact array_push2_getElem!_fst _ _ _,
    by rw [← h2]; exact array_push2_getElem!_fst _ _ _,
    by rw [← h3]; exact array_push2_getElem!_fst _ _ _,
    by rw [← h4]; exact array_push2_getElem!_fst _ _ _,
    array_push2_getElem!_snd _ _ _, by rw [← h1]; exact array_push2_getElem!_snd _ _ _,
    by rw [← h2]; exact array_push2_getElem!_snd _ _ _,
    by rw [← h3]; exact array_push2_getElem!_snd _ _ _,
    by rw [← h4]; exact array_push2_getElem!_snd _ _ _⟩
  · exact ⟨array_push2_getElem!_lt _ _ _ hh,
      array_push2_getElem!_lt _ _ _ (by omega),
      array_push2_getElem!_lt _ _ _ (by omega),
      array_push2_getElem!_lt _ _ _ (by omega),
      array_push2_getElem!_lt _ _ _ (by omega)⟩
  · exact ⟨array_push_getElem!_lt _ _ he',
      array_push_getElem!_lt _ _ (by omega),
      array_push_getElem!_lt _ _ (by omega),
      array_push_getElem!_lt _ _ (by omega),
      array_push_getElem!_lt _ _ (by omega)⟩

/-- Specification of `extractArcTriM`: runs in `2 * t.numTris + 1` ticks, produces exact ascending
edge/triangle entries for every node of `t`, and emits both directed half-edges of every edge of `t`
without duplicates. -/
theorem extractArcTriM_spec {n : ℕ} {orig : Array ℕ} (flagP1 : Bool)
    (hbnd : ∀ k < orig.size, orig[k]! < n)
    (hmono : ∀ a b, a < b → b < orig.size → orig[a]! < orig[b]!) :
    ∀ (t : ArcTri) (l r : ℕ) (acc : ExtractAcc),
      t.Valid orig.size l r → acc.SizeOk →
      let res := (extractArcTriM orig flagP1 t acc).ret
      let eRoot := res.1
      let a' := res.2
      (extractArcTriM orig flagP1 t acc).time = 2 * t.numTris + 1 ∧
      a'.SizeOk ∧
      a'.edgeL.size = acc.edgeL.size + (2 * t.numTris + 1) ∧
      acc.Extends a' ∧
      eRoot < a'.edgeL.size ∧ acc.edgeL.size ≤ eRoot ∧
      a'.edgeL[eRoot]! = orig[l]! ∧ a'.edgeR[eRoot]! = orig[r]! ∧
      -- Every newly added ascending edge `e ∈ [acc.edgeL.size, a'.edgeL.size)` is an edge of `t`:
      (∀ e, acc.edgeL.size ≤ e → e < a'.edgeL.size →
        ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧ t.HasEdge a b ∧
          a'.edgeL[e]! = orig[a]! ∧ a'.edgeR[e]! = orig[b]! ∧
          match a'.apex[e]! with
          | none => b = a + 1
          | some um => ∃ m, a < m ∧ m < b ∧ um = orig[m]! ∧ t.HasTri a m b ∧
              acc.edgeL.size ≤ a'.leftE[e]! ∧ a'.leftE[e]! < a'.edgeL.size ∧
              a'.edgeL[a'.leftE[e]!]! = orig[a]! ∧ a'.edgeR[a'.leftE[e]!]! = orig[m]! ∧
              acc.edgeL.size ≤ a'.rightE[e]! ∧ a'.rightE[e]! < a'.edgeL.size ∧
              a'.edgeL[a'.rightE[e]!]! = orig[m]! ∧ a'.edgeR[a'.rightE[e]!]! = orig[b]!) ∧
      -- Uniqueness of newly added ascending edges (no duplicate `(edgeL, edgeR)`):
      (∀ e₁ e₂, acc.edgeL.size ≤ e₁ → e₁ < a'.edgeL.size →
        acc.edgeL.size ≤ e₂ → e₂ < a'.edgeL.size →
        a'.edgeL[e₁]! = a'.edgeL[e₂]! → a'.edgeR[e₁]! = a'.edgeR[e₂]! → e₁ = e₂) ∧
      -- Completeness: every edge `(a, b)` of `t` has a new ascending edge `e`:
      (∀ a b, t.HasEdge a b →
        ∃ e, acc.edgeL.size ≤ e ∧ e < a'.edgeL.size ∧
          a'.edgeL[e]! = orig[a]! ∧ a'.edgeR[e]! = orig[b]!) ∧
      -- Half-edge invariant for all newly added `h ∈ [acc.src.size, a'.src.size)`:
      (∀ h, acc.src.size ≤ h → h < a'.src.size →
        a'.isP1[h]! = flagP1 ∧ a'.src[h]! < n ∧ a'.dst[h]! < n ∧ a'.src[h]! ≠ a'.dst[h]! ∧
        a'.twin[h]! < a'.src.size ∧ acc.src.size ≤ a'.twin[h]! ∧
        a'.twin[a'.twin[h]!]! = h ∧ a'.src[a'.twin[h]!]! = a'.dst[h]! ∧
        a'.dst[a'.twin[h]!]! = a'.src[h]! ∧ a'.ascId[a'.twin[h]!]! = a'.ascId[h]! ∧
        acc.edgeL.size ≤ a'.ascId[h]! ∧ a'.ascId[h]! < a'.edgeL.size ∧
        ((a'.src[h]! = a'.edgeL[a'.ascId[h]!]! ∧ a'.dst[h]! = a'.edgeR[a'.ascId[h]!]!) ∨
         (a'.src[h]! = a'.edgeR[a'.ascId[h]!]! ∧ a'.dst[h]! = a'.edgeL[a'.ascId[h]!]!))) ∧
      -- Completeness of half-edges: every new ascending edge `e` has both directions:
      (∀ e, acc.edgeL.size ≤ e → e < a'.edgeL.size →
        (∃ h, acc.src.size ≤ h ∧ h < a'.src.size ∧ a'.ascId[h]! = e ∧
          a'.src[h]! = a'.edgeL[e]! ∧ a'.dst[h]! = a'.edgeR[e]!) ∧
        (∃ h, acc.src.size ≤ h ∧ h < a'.src.size ∧ a'.ascId[h]! = e ∧
          a'.src[h]! = a'.edgeR[e]! ∧ a'.dst[h]! = a'.edgeL[e]!)) := by
  intro t
  induction t with
  | edge l' r' =>
    intro l r acc hv hsz
    rcases hv with ⟨hl, hr, h1, hrk⟩; subst l'; subst r'
    simp only [extractArcTriM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure,
      TimeM.time_pure, ArcTri.numTris_edge]
    obtain ⟨he_eq, hsz', hesz', hssz', hext, heL, heR, hap, hlE, hrE,
      hs0, hd0, ht0, ha0, hp0, hs1, hd1, ht1, ha1, hp1⟩ :=
      ExtractAcc.pushEdge_spec acc hsz flagP1 orig[l]! orig[r]! none 0 0
    have hlt_lr : orig[l]! < orig[r]! := hmono l r (by omega) hrk
    have hbl : orig[l]! < n := hbnd l (by omega)
    have hbr : orig[r]! < n := hbnd r hrk
    have hsrc_eq : acc.src.size = 2 * acc.edgeL.size := hsz.2.2.2.2.1
    refine ⟨by omega, hsz', by omega, hext, by omega, by omega, heL, heR, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he1 he2
      have heq : e = acc.edgeL.size := by omega
      subst heq
      refine ⟨l, r, le_rfl, by omega, le_rfl, ⟨rfl, rfl⟩, by rwa [← he_eq], by rwa [← he_eq], ?_⟩
      rw [← he_eq, hap]; omega
    · intro e₁ e₂ h1 h2 h3 h4 _ _; omega
    · rintro a b ⟨rfl, rfl⟩
      exact ⟨acc.edgeL.size, le_rfl, by omega, by rwa [← he_eq], by rwa [← he_eq]⟩
    · intro h hh1 hh2
      have hcases : h = acc.src.size ∨ h = acc.src.size + 1 := by omega
      rcases hcases with rfl | rfl
      · refine ⟨hp0, by rw [hs0]; exact hbl, by rw [hd0]; exact hbr, by rw [hs0, hd0]; omega,
          by rw [ht0]; omega, by rw [ht0]; omega, by rw [ht0, ht1],
          by rw [ht0, hs1, hd0], by rw [ht0, hd1, hs0], by rw [ht0, ha1, ha0],
          by rw [ha0, he_eq], by rw [ha0]; omega,
          Or.inl ⟨by rw [hs0, ha0, heL], by rw [hd0, ha0, heR]⟩⟩
      · refine ⟨hp1, by rw [hs1]; exact hbr, by rw [hd1]; exact hbl, by rw [hs1, hd1]; omega,
          by rw [ht1]; omega, by rw [ht1], by rw [ht1, ht0],
          by rw [ht1, hs0, hd1], by rw [ht1, hd0, hs1], by rw [ht1, ha0, ha1],
          by rw [ha1, he_eq], by rw [ha1]; omega,
          Or.inr ⟨by rw [hs1, ha1, heR], by rw [hd1, ha1, heL]⟩⟩
    · intro e he1 he2
      have heq : e = acc.edgeL.size := by omega
      subst heq
      exact ⟨⟨acc.src.size, le_rfl, by omega, by rw [ha0, he_eq],
        by rw [hs0, ← he_eq, heL], by rw [hd0, ← he_eq, heR]⟩,
        ⟨acc.src.size + 1, by omega, by omega, by rw [ha1, he_eq],
        by rw [hs1, ← he_eq, heR], by rw [hd1, ← he_eq, heL]⟩⟩
  | tri l' m' r' L R ihL ihR =>
    intro l r acc hv hsz
    rcases hv with ⟨hl, hr, hlm, hmr, hrk, hvL, hvR⟩; subst l'; subst r'
    simp only [extractArcTriM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure,
      TimeM.time_pure, ArcTri.numTris_tri]
    have hL := ihL l m' acc hvL hsz
    dsimp only at hL
    set eL := (extractArcTriM orig flagP1 L acc).ret.1
    set acc1 := (extractArcTriM orig flagP1 L acc).ret.2
    have hR := ihR m' r acc1 hvR hL.2.1
    dsimp only at hR
    set eR := (extractArcTriM orig flagP1 R acc1).ret.1
    set acc2 := (extractArcTriM orig flagP1 R acc1).ret.2
    set acc3 := (acc2.pushEdge flagP1 orig[l]! orig[r]! (some orig[m']!) eL eR).1
    set eRoot := (acc2.pushEdge flagP1 orig[l]! orig[r]! (some orig[m']!) eL eR).2
    obtain ⟨he_eq, hsz', hesz', hssz', hext_p, heL, heR, hap, hlE, hrE,
      hs0, hd0, ht0, ha0, hp0, hs1, hd1, ht1, ha1, hp1⟩ :=
      ExtractAcc.pushEdge_spec acc2 hR.2.1 flagP1 orig[l]! orig[r]! (some orig[m']!) eL eR
    change eRoot = acc2.edgeL.size at he_eq
    change acc3.SizeOk at hsz'
    change acc3.edgeL.size = acc2.edgeL.size + 1 at hesz'
    change acc3.src.size = acc2.src.size + 2 at hssz'
    change acc2.Extends acc3 at hext_p
    change acc3.edgeL[eRoot]! = orig[l]! at heL
    change acc3.edgeR[eRoot]! = orig[r]! at heR
    change acc3.apex[eRoot]! = some orig[m']! at hap
    change acc3.leftE[eRoot]! = eL at hlE
    change acc3.rightE[eRoot]! = eR at hrE
    change acc3.src[acc2.src.size]! = orig[l]! at hs0
    change acc3.dst[acc2.src.size]! = orig[r]! at hd0
    change acc3.twin[acc2.src.size]! = acc2.src.size + 1 at ht0
    change acc3.ascId[acc2.src.size]! = eRoot at ha0
    change acc3.isP1[acc2.src.size]! = flagP1 at hp0
    change acc3.src[acc2.src.size + 1]! = orig[r]! at hs1
    change acc3.dst[acc2.src.size + 1]! = orig[l]! at hd1
    change acc3.twin[acc2.src.size + 1]! = acc2.src.size at ht1
    change acc3.ascId[acc2.src.size + 1]! = eRoot at ha1
    change acc3.isP1[acc2.src.size + 1]! = flagP1 at hp1
    have hext12 : acc.Extends acc2 := ExtractAcc.extends_trans hL.2.2.2.1 hR.2.2.2.1
    have hext13 : acc.Extends acc3 := ExtractAcc.extends_trans hext12 hext_p
    have hext23 : acc1.Extends acc3 := ExtractAcc.extends_trans hR.2.2.2.1 hext_p
    have hlt_lr : orig[l]! < orig[r]! := hmono l r (by omega) hrk
    have hbl : orig[l]! < n := hbnd l (by omega)
    have hbr : orig[r]! < n := hbnd r hrk
    -- `orig` injectivity via strict monotonicity:
    have horig_inj : ∀ a b, a < orig.size → b < orig.size → orig[a]! = orig[b]! → a = b := by
      intro a b ha hb heq
      rcases lt_trichotomy a b with h1 | rfl | h1
      · exact absurd heq (ne_of_lt (hmono a b h1 hb))
      · rfl
      · exact absurd heq.symm (ne_of_lt (hmono b a h1 ha))
    refine ⟨by omega, hsz', by omega, hext13, by omega, by omega, heL, heR, ?_, ?_, ?_, ?_, ?_⟩
    · -- Every new edge `e`:
      intro e he1 he2
      by_cases h1 : e < acc1.edgeL.size
      · obtain ⟨a, b, ha, hab, hb, hE, heL1, heR1, hap1⟩ := hL.2.2.2.2.2.2.2.2.1 e he1 h1
        have hpr := hext23.2.2.2 e h1
        refine ⟨a, b, ha, hab, by omega, Or.inr (Or.inl hE), hpr.1.trans heL1, hpr.2.1.trans heR1,
          ?_⟩
        rw [hpr.2.2.1]
        cases hval : acc1.apex[e]! with
        | none => rw [hval] at hap1; exact hap1
        | some um =>
          rw [hval] at hap1
          obtain ⟨m, hm1, hm2, hum, htr, hle1, hle2, hll, hlr, hre1, hre2, hrl, hrr⟩ := hap1
          have hprL := hext23.2.2.2 acc1.leftE[e]! hle2
          have hprR := hext23.2.2.2 acc1.rightE[e]! hre2
          refine ⟨m, hm1, hm2, hum, Or.inr (Or.inl htr), by omega, by omega, ?_, ?_, by omega,
            by omega, ?_, ?_⟩
          · rw [hpr.2.2.2.1, hprL.1, hll]
          · rw [hpr.2.2.2.1, hprL.2.1, hlr]
          · rw [hpr.2.2.2.2, hprR.1, hrl]
          · rw [hpr.2.2.2.2, hprR.2.1, hrr]
      · by_cases h2 : e < acc2.edgeL.size
        · obtain ⟨a, b, ha, hab, hb, hE, heL2, heR2, hap2⟩ :=
            hR.2.2.2.2.2.2.2.2.1 e (by omega) h2
          have hpr := hext_p.2.2.2 e h2
          refine ⟨a, b, by omega, hab, hb, Or.inr (Or.inr hE), hpr.1.trans heL2, hpr.2.1.trans heR2,
            ?_⟩
          rw [hpr.2.2.1]
          cases hval : acc2.apex[e]! with
          | none => rw [hval] at hap2; exact hap2
          | some um =>
            rw [hval] at hap2
            obtain ⟨m, hm1, hm2, hum, htr, hle1, hle2, hll, hlr, hre1, hre2, hrl, hrr⟩ := hap2
            have hprL := hext_p.2.2.2 acc2.leftE[e]! hle2
            have hprR := hext_p.2.2.2 acc2.rightE[e]! hre2
            refine ⟨m, hm1, hm2, hum, Or.inr (Or.inr htr), by omega, by omega, ?_, ?_, by omega,
              by omega, ?_, ?_⟩
            · rw [hpr.2.2.2.1, hprL.1, hll]
            · rw [hpr.2.2.2.1, hprL.2.1, hlr]
            · rw [hpr.2.2.2.2, hprR.1, hrl]
            · rw [hpr.2.2.2.2, hprR.2.1, hrr]
        · have heq : e = eRoot := by omega
          subst heq
          have hprL := hext23.2.2.2 eL hL.2.2.2.2.1
          have hprR := hext_p.2.2.2 eR hR.2.2.2.2.1
          refine ⟨l, r, le_rfl, by omega, le_rfl, Or.inl ⟨rfl, rfl⟩, heL, heR, ?_⟩
          rw [hap]
          refine ⟨m', hlm, hmr, rfl, Or.inl ⟨rfl, rfl, rfl⟩, by omega, by omega, ?_, ?_,
            by omega, by omega, ?_, ?_⟩
          · rw [hlE, hprL.1, hL.2.2.2.2.2.2.1]
          · rw [hlE, hprL.2.1, hL.2.2.2.2.2.2.2.1]
          · rw [hrE, hprR.1, hR.2.2.2.2.2.2.1]
          · rw [hrE, hprR.2.1, hR.2.2.2.2.2.2.2.1]
    · -- Uniqueness of `(edgeL, edgeR)` across `L`, `R`, and root `(l, r)`:
      intro e₁ e₂ h1a h1b h2a h2b hEqL hEqR
      have hInfo : ∀ e, acc.edgeL.size ≤ e → e < acc3.edgeL.size →
          (e < acc1.edgeL.size → ∃ a b, l ≤ a ∧ a < b ∧ b ≤ m' ∧
            acc3.edgeL[e]! = orig[a]! ∧ acc3.edgeR[e]! = orig[b]!) ∧
          (acc1.edgeL.size ≤ e → e < acc2.edgeL.size → ∃ a b, m' ≤ a ∧ a < b ∧ b ≤ r ∧
            acc3.edgeL[e]! = orig[a]! ∧ acc3.edgeR[e]! = orig[b]!) ∧
          (e = eRoot → acc3.edgeL[e]! = orig[l]! ∧ acc3.edgeR[e]! = orig[r]!) := by
        intro e he1 he2
        refine ⟨fun h1 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 ↦ by subst h1; exact ⟨heL, heR⟩⟩
        · obtain ⟨a, b, ha, hab, hb, _, hEL, hER, _⟩ := hL.2.2.2.2.2.2.2.2.1 e he1 h1
          have hpr := hext23.2.2.2 e h1
          exact ⟨a, b, ha, hab, hb, hpr.1.trans hEL, hpr.2.1.trans hER⟩
        · obtain ⟨a, b, ha, hab, hb, _, hEL, hER, _⟩ := hR.2.2.2.2.2.2.2.2.1 e h1 h2
          have hpr := hext_p.2.2.2 e h2
          exact ⟨a, b, ha, hab, hb, hpr.1.trans hEL, hpr.2.1.trans hER⟩
      by_cases c1 : e₁ < acc1.edgeL.size <;> by_cases c2 : e₂ < acc1.edgeL.size
      · have p1 := hext23.2.2.2 e₁ c1; have p2 := hext23.2.2.2 e₂ c2
        exact hL.2.2.2.2.2.2.2.2.2.1 e₁ e₂ h1a c1 h2a c2
          (by rw [← p1.1, ← p2.1, hEqL]) (by rw [← p1.2.1, ← p2.2.1, hEqR])
      · obtain ⟨a1, b1, _, _, hb1, hL1, hR1⟩ := (hInfo e₁ h1a h1b).1 c1
        by_cases c2' : e₂ < acc2.edgeL.size
        · obtain ⟨a2, b2, ha2, hab2, hb2, hL2, hR2⟩ := (hInfo e₂ h2a h2b).2.1 (by omega) c2'
          have := horig_inj a1 a2 (by omega) (by omega) (hL1.symm.trans (hEqL.trans hL2))
          have := horig_inj b1 b2 (by omega) (by omega) (hR1.symm.trans (hEqR.trans hR2))
          omega
        · obtain ⟨hL2, hR2⟩ := (hInfo e₂ h2a h2b).2.2 (by omega)
          have := horig_inj b1 r (by omega) hrk (hR1.symm.trans (hEqR.trans hR2))
          omega
      · obtain ⟨a2, b2, _, _, hb2, hL2, hR2⟩ := (hInfo e₂ h2a h2b).1 c2
        by_cases c1' : e₁ < acc2.edgeL.size
        · obtain ⟨a1, b1, ha1, hab1, hb1, hL1, hR1⟩ := (hInfo e₁ h1a h1b).2.1 (by omega) c1'
          have := horig_inj a1 a2 (by omega) (by omega) (hL1.symm.trans (hEqL.trans hL2))
          have := horig_inj b1 b2 (by omega) (by omega) (hR1.symm.trans (hEqR.trans hR2))
          omega
        · obtain ⟨hL1, hR1⟩ := (hInfo e₁ h1a h1b).2.2 (by omega)
          have := horig_inj r b2 hrk (by omega) (hR1.symm.trans (hEqR.trans hR2))
          omega
      · by_cases c1' : e₁ < acc2.edgeL.size <;> by_cases c2' : e₂ < acc2.edgeL.size
        · have p1 := hext_p.2.2.2 e₁ c1'; have p2 := hext_p.2.2.2 e₂ c2'
          exact hR.2.2.2.2.2.2.2.2.2.1 e₁ e₂ (by omega) c1' (by omega) c2'
            (by rw [← p1.1, ← p2.1, hEqL]) (by rw [← p1.2.1, ← p2.2.1, hEqR])
        · obtain ⟨a1, b1, ha1, _, _, hL1, _⟩ := (hInfo e₁ h1a h1b).2.1 (by omega) c1'
          obtain ⟨hL2, _⟩ := (hInfo e₂ h2a h2b).2.2 (by omega)
          have := horig_inj a1 l (by omega) (by omega) (hL1.symm.trans (hEqL.trans hL2))
          omega
        · obtain ⟨hL1, _⟩ := (hInfo e₁ h1a h1b).2.2 (by omega)
          obtain ⟨a2, b2, ha2, _, _, hL2, _⟩ := (hInfo e₂ h2a h2b).2.1 (by omega) c2'
          have := horig_inj l a2 (by omega) (by omega) (hL1.symm.trans (hEqL.trans hL2))
          omega
        · omega
    · -- Completeness of edges:
      rintro a b (⟨rfl, rfl⟩ | hEL | hER)
      · exact ⟨eRoot, by omega, by omega, heL, heR⟩
      · obtain ⟨e, he1, he2, h1, h2⟩ := hL.2.2.2.2.2.2.2.2.2.2.1 a b hEL
        have hpr := hext23.2.2.2 e he2
        exact ⟨e, he1, by omega, hpr.1.trans h1, hpr.2.1.trans h2⟩
      · obtain ⟨e, he1, he2, h1, h2⟩ := hR.2.2.2.2.2.2.2.2.2.2.1 a b hER
        have hpr := hext_p.2.2.2 e he2
        exact ⟨e, by omega, by omega, hpr.1.trans h1, hpr.2.1.trans h2⟩
    · -- Half-edges invariant:
      intro h hh1 hh2
      by_cases h1 : h < acc1.src.size
      · have ihh := hL.2.2.2.2.2.2.2.2.2.2.2.1 h hh1 h1
        have hp1' := hext23.2.2.1 h h1
        have hpt := hext23.2.2.1 acc1.twin[h]! ihh.2.2.2.2.1
        have hpe := hext23.2.2.2 acc1.ascId[h]! ihh.2.2.2.2.2.2.2.2.2.2.2.1
        refine ⟨hp1'.2.2.2.2.trans ihh.1, by rw [hp1'.1]; exact ihh.2.1,
          by rw [hp1'.2.1]; exact ihh.2.2.1, by rw [hp1'.1, hp1'.2.1]; exact ihh.2.2.2.1,
          by rw [hp1'.2.2.1]; have := hext23.1; omega, by rw [hp1'.2.2.1]; exact ihh.2.2.2.2.2.1,
          by rw [hp1'.2.2.1, hpt.2.2.1, ihh.2.2.2.2.2.2.1],
          by rw [hp1'.2.2.1, hpt.1, hp1'.2.1, ihh.2.2.2.2.2.2.2.1],
          by rw [hp1'.2.2.1, hpt.2.1, hp1'.1, ihh.2.2.2.2.2.2.2.2.1],
          by rw [hp1'.2.2.1, hpt.2.2.2.1, hp1'.2.2.2.1, ihh.2.2.2.2.2.2.2.2.2.1],
          by rw [hp1'.2.2.2.1]; exact ihh.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hp1'.2.2.2.1]; have := hext23.2.1; omega, ?_⟩
        rw [hp1'.1, hp1'.2.1, hp1'.2.2.2.1, hpe.1, hpe.2.1]; exact ihh.2.2.2.2.2.2.2.2.2.2.2.2
      · by_cases h2 : h < acc2.src.size
        · have ihh := hR.2.2.2.2.2.2.2.2.2.2.2.1 h (by omega) h2
          have hp1' := hext_p.2.2.1 h h2
          have hpt := hext_p.2.2.1 acc2.twin[h]! ihh.2.2.2.2.1
          have hpe := hext_p.2.2.2 acc2.ascId[h]! ihh.2.2.2.2.2.2.2.2.2.2.2.1
          refine ⟨hp1'.2.2.2.2.trans ihh.1, by rw [hp1'.1]; exact ihh.2.1,
            by rw [hp1'.2.1]; exact ihh.2.2.1, by rw [hp1'.1, hp1'.2.1]; exact ihh.2.2.2.1,
            by rw [hp1'.2.2.1]; have := hext_p.1; omega,
            by rw [hp1'.2.2.1]; have := hL.2.2.2.1.1; omega,
            by rw [hp1'.2.2.1, hpt.2.2.1, ihh.2.2.2.2.2.2.1],
            by rw [hp1'.2.2.1, hpt.1, hp1'.2.1, ihh.2.2.2.2.2.2.2.1],
            by rw [hp1'.2.2.1, hpt.2.1, hp1'.1, ihh.2.2.2.2.2.2.2.2.1],
            by rw [hp1'.2.2.1, hpt.2.2.2.1, hp1'.2.2.2.1, ihh.2.2.2.2.2.2.2.2.2.1],
            by rw [hp1'.2.2.2.1]; have := hL.2.2.2.1.2.1; omega,
            by rw [hp1'.2.2.2.1]; have := hext_p.2.1; omega, ?_⟩
          rw [hp1'.1, hp1'.2.1, hp1'.2.2.2.1, hpe.1, hpe.2.1]; exact ihh.2.2.2.2.2.2.2.2.2.2.2.2
        · have hcases : h = acc2.src.size ∨ h = acc2.src.size + 1 := by omega
          rcases hcases with rfl | rfl
          · refine ⟨hp0, by rw [hs0]; exact hbl, by rw [hd0]; exact hbr, by rw [hs0, hd0]; omega,
              by rw [ht0]; omega, by have := hext12.1; rw [ht0]; omega, by rw [ht0, ht1],
              by rw [ht0, hs1, hd0], by rw [ht0, hd1, hs0], by rw [ht0, ha1, ha0],
              by rw [ha0]; omega, by rw [ha0]; omega,
              Or.inl ⟨by rw [hs0, ha0, heL], by rw [hd0, ha0, heR]⟩⟩
          · refine ⟨hp1, by rw [hs1]; exact hbr, by rw [hd1]; exact hbl, by rw [hs1, hd1]; omega,
              by rw [ht1]; omega, by have := hext12.1; rw [ht1]; omega, by rw [ht1, ht0],
              by rw [ht1, hs0, hd1], by rw [ht1, hd0, hs1], by rw [ht1, ha0, ha1],
              by rw [ha1]; omega, by rw [ha1]; omega,
              Or.inr ⟨by rw [hs1, ha1, heR], by rw [hd1, ha1, heL]⟩⟩
    · -- Completeness of half-edges:
      intro e he1 he2
      by_cases h1 : e < acc1.edgeL.size
      · obtain ⟨⟨hL1, h1a, h1b, h1c, h1d, h1e⟩, ⟨hL2, h2a, h2b, h2c, h2d, h2e⟩⟩ :=
          hL.2.2.2.2.2.2.2.2.2.2.2.2 e he1 h1
        have p1 := hext23.2.2.1 hL1 h1b; have p2 := hext23.2.2.1 hL2 h2b
        have pe := hext23.2.2.2 e h1
        exact ⟨⟨hL1, h1a, by have := hext23.1; omega, p1.2.2.2.1.trans h1c,
          by rw [p1.1, pe.1, h1d], by rw [p1.2.1, pe.2.1, h1e]⟩,
          ⟨hL2, h2a, by have := hext23.1; omega, p2.2.2.2.1.trans h2c,
          by rw [p2.1, pe.2.1, h2d], by rw [p2.2.1, pe.1, h2e]⟩⟩
      · by_cases h2 : e < acc2.edgeL.size
        · obtain ⟨⟨hR1, h1a, h1b, h1c, h1d, h1e⟩, ⟨hR2, h2a, h2b, h2c, h2d, h2e⟩⟩ :=
            hR.2.2.2.2.2.2.2.2.2.2.2.2 e (by omega) h2
          have p1 := hext_p.2.2.1 hR1 h1b; have p2 := hext_p.2.2.1 hR2 h2b
          have pe := hext_p.2.2.2 e h2
          exact ⟨⟨hR1, by have := hL.2.2.2.1.1; omega, by have := hext_p.1; omega,
            p1.2.2.2.1.trans h1c, by rw [p1.1, pe.1, h1d], by rw [p1.2.1, pe.2.1, h1e]⟩,
            ⟨hR2, by have := hL.2.2.2.1.1; omega, by have := hext_p.1; omega,
            p2.2.2.2.1.trans h2c, by rw [p2.1, pe.2.1, h2d], by rw [p2.2.1, pe.1, h2e]⟩⟩
        · have heq : e = eRoot := by omega
          subst heq
          exact ⟨⟨acc2.src.size, by have := hext12.1; omega, by omega, ha0,
            by rw [hs0, heL], by rw [hd0, heR]⟩,
            ⟨acc2.src.size + 1, by have := hext12.1; omega, by omega, ha1,
            by rw [hs1, heR], by rw [hd1, heL]⟩⟩

end

end Papers.arxiv_2007_08123
