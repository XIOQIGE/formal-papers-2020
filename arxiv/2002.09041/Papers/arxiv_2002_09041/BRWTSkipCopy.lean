module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Quijada-Fuentes, Miguel R. Penabad,
   Susana Ladra, Gilberto Gutiérrez, "Compressed Data Structures for Binary Relations in
   Practice", arXiv:2002.09041, https://arxiv.org/abs/2002.09041, DOI:
   https://doi.org/10.1109/ACCESS.2020.2970983. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09041.BRWTUnion

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Algorithm 4 (`Skip`), `Copy`, and Heap-Subtree Invariants for BRWTs

This module formalizes the pointer-based depth-first helper primitives from Section 3.2
(`main.tex:317-484`), together with the heap-subtree prefix invariants used to verify the
depth-first set operations in `BRWTDepthFirst.lean`:

## Main definitions

- `Ptrs`, `initPointersBRWT`, `emptyHeapBRWT`, `readBit`, `incNodePtrs`, `appendNodeBits`:
  cursor pointer arrays and output accumulator over heap-indexed BRWT node bitmaps.
- `skipAux`, `skipBRWTLiteral`, `skipBRWT`, `skipVisitsAux`, `skipVisits`: Algorithm 4 (`Skip`,
  `main.tex:446-467`), both the literal pseudocode (line 460 calling `idCh_left`) and the repaired
  version (`idCh_right`), plus its node-visit counter (`main.tex:353-355`).
- `copyAux`, `copyBRWT`: `Copy(X, pX, R, idNode)` (`main.tex:478-479`).
- `InSubtree`, `prefixCols`, `activeCount`, `prefixLeftBits`, `prefixRightBits`: binary-heap
  subtree membership and column-prefix projections for BRWT bitmaps.

## Main results

- `skipBRWTLiteral_corrupts_pointers`: concrete compiling counterexample to the literal line 460
  pseudocode discrepancy in Algorithm 4 (`Skip`), documented in `README.md`
  `## Formalization Notes`.
- `skipVisits_le_numNodes`, `exists_skipVisits_eq_numNodes`: worst-case node-visit bound
  (`numNodes d = 2^(d+1) - 1`) and tightness witness for `Skip` (`main.tex:353-355`).
- `skipAux_spec`, `copyAux_spec`: exact pointer-advancement and output-construction invariants
  of repaired `Skip` and `Copy` over `toHeapBitmaps (buildBRWT M)`.
-/

public section

namespace Papers.arxiv_2002_09041

/-! ### Pointer Arrays, Output Accumulator, and Heap-Index Helpers -/

/-- Cursor pointer array `pX` indexing the current read position in each of the `2 * (2^(d+1) - 1)`
node bitmaps (`main.tex:345-350`). -/
abbrev Ptrs (d : ℕ) : Type := Fin (numBitmaps d) → ℕ

/-- `initPointersBRWT`: initializes every bitmap cursor to `0` (`main.tex:365-366`). -/
@[expose] def initPointersBRWT (d : ℕ) : Ptrs d := fun _ ↦ 0

/-- Empty output heap-indexed BRWT accumulator `R`. -/
@[expose] def emptyHeapBRWT (d : ℕ) : HeapBRWT d := fun _ ↦ []

/-- Read the bit at bitmap `id` and current cursor `p id` (defaulting to `false` if out of
bounds). -/
@[expose] def readBit {d : ℕ} (X : HeapBRWT d) (p : Ptrs d) (id : ℕ) : Bool :=
  if h : id < numBitmaps d then
    (X ⟨id, h⟩).getD (p ⟨id, h⟩) false
  else false

/-- Increment the cursor pointers at `idNode` and `idNode + 1` by `1`. -/
@[expose] def incNodePtrs {d : ℕ} (p : Ptrs d) (idNode : ℕ) : Ptrs d := fun idx ↦
  if idx.1 = idNode ∨ idx.1 = idNode + 1 then p idx + 1 else p idx

/-- Append `kl` to `R[idNode]` and `kr` to `R[idNode + 1]`. -/
@[expose] def appendNodeBits {d : ℕ} (R : HeapBRWT d) (idNode : ℕ) (kl kr : Bool) : HeapBRWT d :=
  fun idx ↦
    if idx.1 = idNode then R idx ++ [kl]
    else if idx.1 = idNode + 1 then R idx ++ [kr]
    else R idx

/-- Every cursor in `initPointersBRWT d` starts at `0`. -/
@[simp] theorem initPointersBRWT_apply (d : ℕ) (idx : Fin (numBitmaps d)) :
    initPointersBRWT d idx = 0 := by rfl

/-- Every bitmap in `emptyHeapBRWT d` starts empty. -/
@[simp] theorem emptyHeapBRWT_apply (d : ℕ) (idx : Fin (numBitmaps d)) :
    emptyHeapBRWT d idx = [] := by rfl

/-- Incrementing pointers at node `u` advances its `b_l` cursor `2 * u` by `1`. -/
theorem incNodePtrs_left {d u : ℕ} (p : Ptrs d) (hu : u < numNodes d) :
    incNodePtrs p (2 * u) ⟨2 * u, two_mul_lt_numBitmaps hu⟩ =
      p ⟨2 * u, two_mul_lt_numBitmaps hu⟩ + 1 := by
  simp [incNodePtrs]

/-- Incrementing pointers at node `u` advances its `b_r` cursor `2 * u + 1` by `1`. -/
theorem incNodePtrs_right {d u : ℕ} (p : Ptrs d) (hu : u < numNodes d) :
    incNodePtrs p (2 * u) ⟨2 * u + 1, two_mul_add_one_lt_numBitmaps hu⟩ =
      p ⟨2 * u + 1, two_mul_add_one_lt_numBitmaps hu⟩ + 1 := by
  simp [incNodePtrs]

/-- Incrementing pointers at node `u` leaves every cursor belonging to a node `≠ u` unchanged. -/
theorem incNodePtrs_ne {d u : ℕ} (p : Ptrs d) (idx : Fin (numBitmaps d)) (hne : idx.1 / 2 ≠ u) :
    incNodePtrs p (2 * u) idx = p idx := by
  simp only [incNodePtrs]
  split_ifs with hc
  · omega
  · rfl

/-- Appending `(kl, kr)` at node `u` appends `kl` to bitmap `2 * u`. -/
theorem appendNodeBits_left {d u : ℕ} (R : HeapBRWT d) (kl kr : Bool) (hu : u < numNodes d) :
    appendNodeBits R (2 * u) kl kr ⟨2 * u, two_mul_lt_numBitmaps hu⟩ =
      R ⟨2 * u, two_mul_lt_numBitmaps hu⟩ ++ [kl] := by
  simp [appendNodeBits]

/-- Appending `(kl, kr)` at node `u` appends `kr` to bitmap `2 * u + 1`. -/
theorem appendNodeBits_right {d u : ℕ} (R : HeapBRWT d) (kl kr : Bool) (hu : u < numNodes d) :
    appendNodeBits R (2 * u) kl kr ⟨2 * u + 1, two_mul_add_one_lt_numBitmaps hu⟩ =
      R ⟨2 * u + 1, two_mul_add_one_lt_numBitmaps hu⟩ ++ [kr] := by
  simp [appendNodeBits]

/-- Appending bits at node `u` leaves every bitmap belonging to a node `≠ u` unchanged. -/
theorem appendNodeBits_ne {d u : ℕ} (R : HeapBRWT d) (kl kr : Bool) (idx : Fin (numBitmaps d))
    (hne : idx.1 / 2 ≠ u) : appendNodeBits R (2 * u) kl kr idx = R idx := by
  simp only [appendNodeBits]
  split_ifs with hc1 hc2
  · omega
  · omega
  · rfl

/-! ### Algorithm 4 (`Skip`) and `Copy` -/

/-- Helper executing Algorithm 4 (`Skip`, `main.tex:446-467`) with recursion fuel `h`. When
`useRightChildBug = true`, the `bX_2` branch reproduces the literal line 460 typo calling
`idCh_left` instead of `idCh_right`. -/
@[expose] def skipAux (useRightChildBug : Bool) (d : ℕ) (X : HeapBRWT d) :
    ℕ → Ptrs d → ℕ → Ptrs d
  | 0, pX, idNode => incNodePtrs pX idNode
  | h + 1, pX, idNode =>
      let pX' :=
        if !isLeafNode d idNode then
          let bX1 := readBit X pX idNode
          let idChLeft := leftChildId idNode
          let pX1 := if bX1 then skipAux useRightChildBug d X h pX idChLeft else pX
          let bX2 := readBit X pX1 (idNode + 1)
          let idChRight := rightChildId idNode
          if bX2 then
            skipAux useRightChildBug d X h pX1
              (if useRightChildBug then idChLeft else idChRight)
          else pX1
        else pX
      incNodePtrs pX' idNode

/-- Literal Algorithm 4 (`Skip`, `main.tex:446-467`) reproducing line 460 (`Skip(X, pX, idCh_left)`
in the `bX_2` branch). -/
@[expose] def skipBRWTLiteral (d : ℕ) (X : HeapBRWT d) (pX : Ptrs d) (idNode : ℕ) : Ptrs d :=
  skipAux true d X d pX idNode

/-- Repaired Algorithm 4 (`Skip`, `main.tex:446-467`) recursing on `idCh_right` in the `bX_2`
branch. -/
@[expose] def skipBRWT (d : ℕ) (X : HeapBRWT d) (pX : Ptrs d) (idNode : ℕ) : Ptrs d :=
  skipAux false d X d pX idNode

/-- Number of BRWT nodes visited during `skipAux false`. -/
def skipVisitsAux (d : ℕ) (X : HeapBRWT d) : ℕ → Ptrs d → ℕ → ℕ × Ptrs d
  | 0, pX, idNode => (1, incNodePtrs pX idNode)
  | h + 1, pX, idNode =>
      if !isLeafNode d idNode then
        let bX1 := readBit X pX idNode
        let (v1, pX1) :=
          if bX1 then skipVisitsAux d X h pX (leftChildId idNode) else (0, pX)
        let bX2 := readBit X pX1 (idNode + 1)
        let (v2, pX2) :=
          if bX2 then skipVisitsAux d X h pX1 (rightChildId idNode) else (0, pX1)
        (1 + v1 + v2, incNodePtrs pX2 idNode)
      else
        (1, incNodePtrs pX idNode)

/-- Node-visit count of repaired `Skip` starting at `idNode`. -/
def skipVisits (d : ℕ) (X : HeapBRWT d) (pX : Ptrs d) (idNode : ℕ) : ℕ :=
  (skipVisitsAux d X d pX idNode).1

/-- `Copy(X, pX, R, idNode)` (`main.tex:478-479`): copies the column subtree at `idNode` from `X`
into `R` and advances `pX` across all visited nodes. -/
@[expose] def copyAux (d : ℕ) (X : HeapBRWT d) :
    ℕ → Ptrs d → HeapBRWT d → ℕ → Ptrs d × HeapBRWT d
  | 0, pX, R, idNode =>
      let bX1 := readBit X pX idNode
      let bX2 := readBit X pX (idNode + 1)
      (incNodePtrs pX idNode, appendNodeBits R idNode bX1 bX2)
  | h + 1, pX, R, idNode =>
      let bX1 := readBit X pX idNode
      let bX2 := readBit X pX (idNode + 1)
      let (pX', R') :=
        if !isLeafNode d idNode then
          let (pX1, R1) := if bX1 then copyAux d X h pX R (leftChildId idNode) else (pX, R)
          if bX2 then copyAux d X h pX1 R1 (rightChildId idNode) else (pX1, R1)
        else (pX, R)
      (incNodePtrs pX' idNode, appendNodeBits R' idNode bX1 bX2)

/-- Top-level `Copy(X, pX, R, idNode)`. -/
@[expose] def copyBRWT (d : ℕ) (X : HeapBRWT d) (pX : Ptrs d) (R : HeapBRWT d) (idNode : ℕ) :
    Ptrs d × HeapBRWT d :=
  copyAux d X d pX R idNode

/-! ### Explicit Height-1 Heap Evaluation and Algorithm 4 Counterexample -/

/-- Explicit evaluation of `toHeapBitmaps` on a height-1 `BRWTTree 1`. -/
theorem toHeapBitmaps_height1 (bl br l1 l2 r1 r2 : List Bool) :
    toHeapBitmaps (BRWTTree.node bl br (.leaf l1 l2) (.leaf r1 r2)) =
      fun idx : Fin 6 ↦
        match idx.1 with
        | 0 => bl
        | 1 => br
        | 2 => l1
        | 3 => l2
        | 4 => r1
        | _ => r2 := by
  funext idx
  have hbfs : bfsNodes (BRWTTree.node bl br (.leaf l1 l2) (.leaf r1 r2)) =
      [(bl, br), (l1, l2), (r1, r2)] := by
    simp [bfsNodes_eq_flatMap, List.range_succ, levelNodes_zero, levelNodes_node_succ]
  rcases idx with ⟨k, hk⟩
  have hk6 : k < 6 := hk
  interval_cases k
  · rw [show (⟨0, hk⟩ : Fin (numBitmaps 1)) = ⟨2 * 0, by decide⟩ from rfl,
      toHeapBitmaps_even _ (by decide)]
    simp only [hbfs]; rfl
  · rw [show (⟨1, hk⟩ : Fin (numBitmaps 1)) = ⟨2 * 0 + 1, by decide⟩ from rfl,
      toHeapBitmaps_odd _ (by decide)]
    simp only [hbfs]; rfl
  · rw [show (⟨2, hk⟩ : Fin (numBitmaps 1)) = ⟨2 * 1, by decide⟩ from rfl,
      toHeapBitmaps_even _ (by decide)]
    simp only [hbfs]; rfl
  · rw [show (⟨3, hk⟩ : Fin (numBitmaps 1)) = ⟨2 * 1 + 1, by decide⟩ from rfl,
      toHeapBitmaps_odd _ (by decide)]
    simp only [hbfs]; rfl
  · rw [show (⟨4, hk⟩ : Fin (numBitmaps 1)) = ⟨2 * 2, by decide⟩ from rfl,
      toHeapBitmaps_even _ (by decide)]
    simp only [hbfs]; rfl
  · rw [show (⟨5, hk⟩ : Fin (numBitmaps 1)) = ⟨2 * 2 + 1, by decide⟩ from rfl,
      toHeapBitmaps_odd _ (by decide)]
    simp only [hbfs]; rfl

/-- Counterexample to Algorithm 4 (`Skip`, `main.tex:460`): calling `Skip(X, pX, idCh_left)` in the
`bX_2` branch advances the left-child pointer past an empty left leaf while leaving the right-child
pointer unadvanced on a valid height-1 BRWT. -/
theorem skipBRWTLiteral_corrupts_pointers :
    ∃ (t : BRWTTree 1), t.IsValid ∧ t.width = 1 ∧
      let p := skipBRWTLiteral 1 (toHeapBitmaps t) (initPointersBRWT 1) 0
      p ⟨2, by decide⟩ = 1 ∧ p ⟨4, by decide⟩ = 0 ∧
      (toHeapBitmaps t ⟨2, by decide⟩).length = 0 ∧
      (toHeapBitmaps t ⟨4, by decide⟩).length = 1 := by
  let t : BRWTTree 1 := .node [false] [true] (.leaf [] []) (.leaf [true] [false])
  have ht : t.IsValid := by
    rw [BRWTTree.isValid_node_iff]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by simp at hj⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by
        have : j = 0 := by simp at hj; omega
        subst this; rfl⟩
  refine ⟨t, ht, rfl, ?_⟩
  rw [toHeapBitmaps_height1]
  decide

/-! ### Subtree Structure and Worst-Case Node-Visit Bound for `Skip` (`main.tex:353-355`) -/

/-- Node `v` lies in the subtree rooted at node `u` in the full binary heap tree. -/
def InSubtree (u v : ℕ) : Prop :=
  bfsDepth u ≤ bfsDepth v ∧ bfsOffset v / 2 ^ (bfsDepth v - bfsDepth u) = bfsOffset u

/-- Every node belongs to its own subtree. -/
theorem inSubtree_self (u : ℕ) : InSubtree u u := by
  simp [InSubtree]

/-- The root node (`u = 0`) has depth `0`. -/
@[simp] theorem bfsDepth_zero : bfsDepth 0 = 0 := by
  have h1 := (bfsDepth_spec 0).1
  by_contra hne
  have hpos : 1 ≤ bfsDepth 0 := by omega
  have hpow : 2 ≤ 2 ^ bfsDepth 0 := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ bfsDepth 0 := Nat.pow_le_pow_right (by omega) hpos
  omega

/-- The root node (`u = 0`) has level offset `0`. -/
@[simp] theorem bfsOffset_zero : bfsOffset 0 = 0 := by
  have h := bfsIndex_eq 0
  rw [bfsDepth_zero] at h
  omega

/-- Every node lies in the root's (`u = 0`) subtree. -/
theorem inSubtree_root (v : ℕ) : InSubtree 0 v := by
  refine ⟨by rw [bfsDepth_zero]; exact Nat.zero_le _, ?_⟩
  rw [bfsDepth_zero, bfsOffset_zero, Nat.sub_zero]
  exact Nat.div_eq_of_lt (bfsOffset_lt v)

/-- Proper descendants of `u` partition into the subtrees of `2 * u + 1` and `2 * u + 2`. -/
theorem inSubtree_iff_eq_or_children (u v : ℕ) :
    InSubtree u v ↔ v = u ∨ InSubtree (2 * u + 1) v ∨ InSubtree (2 * u + 2) v := by
  constructor
  · rintro ⟨hd, hoff⟩
    by_cases heq : bfsDepth u = bfsDepth v
    · left
      have hsub : bfsDepth v - bfsDepth u = 0 := by omega
      rw [hsub, pow_zero, Nat.div_one] at hoff
      have hu := bfsIndex_eq u
      have hv := bfsIndex_eq v
      rw [← heq, hoff] at hv
      omega
    · right
      have hdlt : bfsDepth u + 1 ≤ bfsDepth v := by omega
      have hsub : bfsDepth v - bfsDepth u = (bfsDepth v - (bfsDepth u + 1)) + 1 := by omega
      have hpow : 2 ^ (bfsDepth v - bfsDepth u) = 2 ^ (bfsDepth v - (bfsDepth u + 1)) * 2 := by
        rw [hsub, Nat.pow_succ]
      rw [hpow, ← Nat.div_div_eq_div_mul] at hoff
      set q := bfsOffset v / 2 ^ (bfsDepth v - (bfsDepth u + 1))
      have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · left
        refine ⟨by rw [bfsDepth_left]; omega, ?_⟩
        rw [bfsDepth_left, bfsOffset_left]
        omega
      · right
        refine ⟨by rw [bfsDepth_right]; omega, ?_⟩
        rw [bfsDepth_right, bfsOffset_right]
        omega
  · rintro (rfl | ⟨hd, hoff⟩ | ⟨hd, hoff⟩)
    · exact inSubtree_self v
    · rw [bfsDepth_left] at hd hoff
      rw [bfsOffset_left] at hoff
      refine ⟨by omega, ?_⟩
      have hsub : bfsDepth v - bfsDepth u = (bfsDepth v - (bfsDepth u + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, ← Nat.div_div_eq_div_mul, hoff]
      omega
    · rw [bfsDepth_right] at hd hoff
      rw [bfsOffset_right] at hoff
      refine ⟨by omega, ?_⟩
      have hsub : bfsDepth v - bfsDepth u = (bfsDepth v - (bfsDepth u + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ, ← Nat.div_div_eq_div_mul, hoff]
      omega

/-- The left-child and right-child subtrees of `u` are disjoint. -/
theorem not_inSubtree_left_and_right (u v : ℕ) :
    ¬ (InSubtree (2 * u + 1) v ∧ InSubtree (2 * u + 2) v) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  rw [bfsDepth_left, bfsOffset_left] at h1
  rw [bfsDepth_right, bfsOffset_right] at h2
  omega

/-- Node `u` does not lie in either child's subtree. -/
theorem not_inSubtree_child_self (u : ℕ) :
    ¬ InSubtree (2 * u + 1) u ∧ ¬ InSubtree (2 * u + 2) u := by
  constructor
  · rintro ⟨hd, _⟩; rw [bfsDepth_left] at hd; omega
  · rintro ⟨hd, _⟩; rw [bfsDepth_right] at hd; omega

/-- A node at leaf depth `d` has only itself in its subtree within `numNodes d`. -/
theorem eq_of_inSubtree_of_depth_eq {d u v : ℕ} (hv : v < numNodes d) (hd : bfsDepth u = d)
    (hsub : InSubtree u v) : v = u := by
  have hdv : bfsDepth v ≤ d := bfsDepth_le hv
  have heq : bfsDepth v = bfsDepth u := by have := hsub.1; omega
  have hoff := hsub.2
  rw [show bfsDepth v - bfsDepth u = 0 by omega, pow_zero, Nat.div_one] at hoff
  have h1 := bfsIndex_eq u
  have h2 := bfsIndex_eq v
  rw [heq, hoff] at h2
  omega

private theorem skipVisitsAux_le_pow (d : ℕ) (X : HeapBRWT d) :
    ∀ (h : ℕ) (pX : Ptrs d) (idNode : ℕ), (skipVisitsAux d X h pX idNode).1 ≤ 2 ^ (h + 1) - 1
  | 0, _, _ => by simp [skipVisitsAux]
  | h + 1, pX, idNode => by
      unfold skipVisitsAux
      split_ifs with hnl
      · dsimp only
        have hv1 : (if readBit X pX idNode = true then
            skipVisitsAux d X h pX (leftChildId idNode) else (0, pX)).1 ≤ 2 ^ (h + 1) - 1 := by
          cases readBit X pX idNode with
          | false => simp
          | true => exact skipVisitsAux_le_pow d X h pX (leftChildId idNode)
        set pX1 := (if readBit X pX idNode = true then
            skipVisitsAux d X h pX (leftChildId idNode) else (0, pX)).2
        have hv2 : (if readBit X pX1 (idNode + 1) = true then
            skipVisitsAux d X h pX1 (rightChildId idNode) else (0, pX1)).1 ≤ 2 ^ (h + 1) - 1 := by
          cases readBit X pX1 (idNode + 1) with
          | false => simp
          | true => exact skipVisitsAux_le_pow d X h pX1 (rightChildId idNode)
        have hpow : 2 ^ (h + 2) = 2 ^ (h + 1) * 2 := Nat.pow_succ 2 (h + 1)
        have hpos : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
        omega
      · have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
        dsimp only
        omega

/-- Worst-case complexity bound for Algorithm 4 (`Skip`, `main.tex:353-355`): `Skip` visits at most
`numNodes d = 2^(d+1) - 1` nodes (all nodes of the BRWT). -/
theorem skipVisits_le_numNodes (d : ℕ) (X : HeapBRWT d) (pX : Ptrs d) (idNode : ℕ) :
    skipVisits d X pX idNode ≤ numNodes d :=
  skipVisitsAux_le_pow d X d pX idNode

/-- Tightness of the worst-case `Skip` bound (`main.tex:353-355`): on an all-`1` column of a
height-`d` BRWT, `Skip` starting at the root visits all `numNodes d = 2^(d+1) - 1` nodes. -/
theorem exists_skipVisits_eq_numNodes (d : ℕ) :
    ∃ (X : HeapBRWT d), skipVisits d X (initPointersBRWT d) 0 = numNodes d := by
  let X : HeapBRWT d := fun _ ↦ [true]
  refine ⟨X, ?_⟩
  have haux : ∀ (h u : ℕ), bfsDepth u + h = d → ∀ (p : Ptrs d),
      (∀ idx : Fin (numBitmaps d), InSubtree u (idx.1 / 2) → p idx = 0) →
      (skipVisitsAux d X h p (2 * u)).1 = 2 ^ (h + 1) - 1 ∧
      ∀ idx : Fin (numBitmaps d), ¬ InSubtree u (idx.1 / 2) →
        (skipVisitsAux d X h p (2 * u)).2 idx = p idx := by
    intro h
    induction h with
    | zero =>
      intro u _ p _
      refine ⟨by simp [skipVisitsAux], fun idx hnot ↦ ?_⟩
      simp only [skipVisitsAux, incNodePtrs]
      split_ifs with hc
      · exfalso; apply hnot
        have : idx.1 / 2 = u := by omega
        rw [this]; exact inSubtree_self u
      · rfl
    | succ h ih =>
      intro u hu p hp
      have hu_lt : u < 2 ^ d - 1 := by
        have h2 := (bfsDepth_spec u).2
        have hle : 2 ^ (bfsDepth u + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hnotleaf : isLeafNode d (2 * u) = false := isLeafNode_two_mul_eq_false hu_lt
      have hu_nodes : u < numNodes d := by
        have hnn := numNodes_succ_eq d
        have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        omega
      have h2u_lt : 2 * u < numBitmaps d := two_mul_lt_numBitmaps hu_nodes
      have h2u1_lt : 2 * u + 1 < numBitmaps d := two_mul_add_one_lt_numBitmaps hu_nodes
      have hp0L : p ⟨2 * u, h2u_lt⟩ = 0 := hp ⟨2 * u, h2u_lt⟩ (by simp [inSubtree_self])
      have hp0R : p ⟨2 * u + 1, h2u1_lt⟩ = 0 :=
        hp ⟨2 * u + 1, h2u1_lt⟩ (by simp [show (2 * u + 1) / 2 = u by omega, inSubtree_self])
      have hread1 : readBit X p (2 * u) = true := by simp [readBit, X, h2u_lt, hp0L]
      have hrec1 := ih (2 * u + 1) (by rw [bfsDepth_left]; omega) p
        (fun idx hsub ↦ hp idx ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inl hsub))))
      set p1 := (skipVisitsAux d X h p (2 * (2 * u + 1))).2
      have hp1R : p1 ⟨2 * u + 1, h2u1_lt⟩ = 0 := by
        rw [hrec1.2 _ (by simp [show (2 * u + 1) / 2 = u by omega, (not_inSubtree_child_self u).1])]
        exact hp0R
      have hread2 : readBit X p1 (2 * u + 1) = true := by simp [readBit, X, h2u1_lt, hp1R]
      have hrec2 := ih (2 * u + 2) (by rw [bfsDepth_right]; omega) p1
        (fun idx hsub ↦ by
          have hnotL : ¬ InSubtree (2 * u + 1) (idx.1 / 2) := fun hL ↦
            not_inSubtree_left_and_right u _ ⟨hL, hsub⟩
          rw [hrec1.2 idx hnotL]
          exact hp idx ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inr hsub))))
      have hstep : skipVisitsAux d X (h + 1) p (2 * u) =
          (1 + (skipVisitsAux d X h p (2 * (2 * u + 1))).1 +
               (skipVisitsAux d X h p1 (2 * (2 * u + 2))).1,
           incNodePtrs (skipVisitsAux d X h p1 (2 * (2 * u + 2))).2 (2 * u)) := by
        simp [skipVisitsAux, hnotleaf, hread1, leftChildId_two_mul, p1, hread2,
          rightChildId_two_mul]
      rw [hstep]
      constructor
      · dsimp only
        rw [hrec1.1, hrec2.1]
        have hpow : 2 ^ (h + 2) = 2 ^ (h + 1) * 2 := Nat.pow_succ 2 (h + 1)
        have hpos : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
        omega
      · intro idx hnot
        have hne : idx.1 / 2 ≠ u := fun heq ↦ hnot (heq ▸ inSubtree_self u)
        have hnotL : ¬ InSubtree (2 * u + 1) (idx.1 / 2) := fun hL ↦
          hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inl hL)))
        have hnotR : ¬ InSubtree (2 * u + 2) (idx.1 / 2) := fun hR ↦
          hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inr hR)))
        simp only [incNodePtrs]
        split_ifs with hc
        · omega
        · rw [hrec2.2 idx hnotR, hrec1.2 idx hnotL]
  exact (haux d 0 (by rw [bfsDepth_zero]; omega) (initPointersBRWT d) (fun _ _ ↦ rfl)).1

/-! ### Column-Prefix Projections and Row-Block Lemmas -/

/-- Prefix of the first `m` columns `0 ..< m` of `Fin n`. -/
def prefixCols (n m : ℕ) : List (Fin n) :=
  (List.finRange n).take m

/-- The length-0 column prefix is empty. -/
@[simp] theorem prefixCols_zero (n : ℕ) : prefixCols n 0 = [] := by rfl

/-- Taking all `n` columns recovers `List.finRange n`. -/
@[simp] theorem prefixCols_self (n : ℕ) : prefixCols n n = List.finRange n := by
  simp [prefixCols]

/-- Extending the column prefix across column `c` appends `[c]`. -/
theorem prefixCols_succ {n : ℕ} (c : Fin n) :
    prefixCols n (c.1 + 1) = prefixCols n c.1 ++ [c] := by
  simp only [prefixCols]
  rw [List.take_succ_eq_append_getElem (by simp [c.2])]
  simp

/-- Number of columns `< m` active at node `v` in `M`. -/
def activeCount {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (v m : ℕ) : ℕ :=
  ((prefixCols n m).filter (nodeActive M (bfsDepth v) (bfsOffset v))).length

/-- Prefix of `b_l` bits of node `v` from columns `< m`. -/
def prefixLeftBits {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (v m : ℕ) : List Bool :=
  ((prefixCols n m).filter (nodeActive M (bfsDepth v) (bfsOffset v))).map
    (nodeLeftBit M (bfsDepth v) (bfsOffset v))

/-- Prefix of `b_r` bits of node `v` from columns `< m`. -/
def prefixRightBits {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (v m : ℕ) : List Bool :=
  ((prefixCols n m).filter (nodeActive M (bfsDepth v) (bfsOffset v))).map
    (nodeRightBit M (bfsDepth v) (bfsOffset v))

/-- Zero columns yield `activeCount = 0`. -/
@[simp] theorem activeCount_zero {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (v : ℕ) :
    activeCount M v 0 = 0 := by
  simp [activeCount]

/-- Zero columns yield an empty `prefixLeftBits`. -/
@[simp] theorem prefixLeftBits_zero {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (v : ℕ) :
    prefixLeftBits M v 0 = [] := by
  simp [prefixLeftBits]

/-- Zero columns yield an empty `prefixRightBits`. -/
@[simp] theorem prefixRightBits_zero {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (v : ℕ) :
    prefixRightBits M v 0 = [] := by
  simp [prefixRightBits]

/-- Full `n`-column prefix of `b_l` bits at node `v`. -/
theorem prefixLeftBits_self {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (v : ℕ) :
    prefixLeftBits M v n =
      ((List.finRange n).filter (nodeActive M (bfsDepth v) (bfsOffset v))).map
        (nodeLeftBit M (bfsDepth v) (bfsOffset v)) := by
  simp [prefixLeftBits]

/-- Full `n`-column prefix of `b_r` bits at node `v`. -/
theorem prefixRightBits_self {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (v : ℕ) :
    prefixRightBits M v n =
      ((List.finRange n).filter (nodeActive M (bfsDepth v) (bfsOffset v))).map
        (nodeRightBit M (bfsDepth v) (bfsOffset v)) := by
  simp [prefixRightBits]

/-- Recurrence for `activeCount` upon advancing past column `c`. -/
theorem activeCount_succ {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (v : ℕ) (c : Fin n) :
    activeCount M v (c.1 + 1) =
      activeCount M v c.1 + if nodeActive M (bfsDepth v) (bfsOffset v) c then 1 else 0 := by
  simp only [activeCount, prefixCols_succ, List.filter_append, List.length_append]
  cases h : nodeActive M (bfsDepth v) (bfsOffset v) c <;> simp [h]

/-- Recurrence for `prefixLeftBits` upon advancing past column `c`. -/
theorem prefixLeftBits_succ {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (v : ℕ) (c : Fin n) :
    prefixLeftBits M v (c.1 + 1) =
      prefixLeftBits M v c.1 ++
        if nodeActive M (bfsDepth v) (bfsOffset v) c then
          [nodeLeftBit M (bfsDepth v) (bfsOffset v) c]
        else [] := by
  simp only [prefixLeftBits, prefixCols_succ, List.filter_append, List.map_append]
  cases h : nodeActive M (bfsDepth v) (bfsOffset v) c <;> simp [h]

/-- Recurrence for `prefixRightBits` upon advancing past column `c`. -/
theorem prefixRightBits_succ {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (v : ℕ) (c : Fin n) :
    prefixRightBits M v (c.1 + 1) =
      prefixRightBits M v c.1 ++
        if nodeActive M (bfsDepth v) (bfsOffset v) c then
          [nodeRightBit M (bfsDepth v) (bfsOffset v) c]
        else [] := by
  simp only [prefixRightBits, prefixCols_succ, List.filter_append, List.map_append]
  cases h : nodeActive M (bfsDepth v) (bfsOffset v) c <;> simp [h]

/-- Reading `toHeapBitmaps (buildBRWT M)` at cursor `activeCount M u c.1` recovers `nodeLeftBit`
and `nodeRightBit` of active column `c` at node `u`. -/
theorem readBit_buildBRWT {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    {u : ℕ} (hu : u < numNodes d) (c : Fin n)
    (hact : nodeActive M (bfsDepth u) (bfsOffset u) c = true)
    (p : Ptrs d)
    (hpL : p ⟨2 * u, two_mul_lt_numBitmaps hu⟩ = activeCount M u c.1)
    (hpR : p ⟨2 * u + 1, two_mul_add_one_lt_numBitmaps hu⟩ = activeCount M u c.1) :
    readBit (toHeapBitmaps (buildBRWT M)) p (2 * u) = nodeLeftBit M (bfsDepth u) (bfsOffset u) c ∧
    readBit (toHeapBitmaps (buildBRWT M)) p (2 * u + 1) =
      nodeRightBit M (bfsDepth u) (bfsOffset u) c := by
  have h2u : 2 * u < numBitmaps d := two_mul_lt_numBitmaps hu
  have h2u1 : 2 * u + 1 < numBitmaps d := two_mul_add_one_lt_numBitmaps hu
  have hsplit : List.finRange n =
      prefixCols n c.1 ++ c :: (List.finRange n).drop (c.1 + 1) := by
    have h1 := List.take_append_drop (c.1 + 1) (List.finRange n)
    rw [show (List.finRange n).take (c.1 + 1) =
      prefixCols n c.1 ++ [c] from prefixCols_succ c] at h1
    simpa [List.append_assoc] using h1.symm
  have hfilt : (List.finRange n).filter (nodeActive M (bfsDepth u) (bfsOffset u)) =
      (prefixCols n c.1).filter (nodeActive M (bfsDepth u) (bfsOffset u)) ++
        c :: ((List.finRange n).drop (c.1 + 1)).filter
          (nodeActive M (bfsDepth u) (bfsOffset u)) := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_cons, hact]
    simp
  have hnode := bfsNodes_getElem_eq_levelNodes (buildBRWT M) hu
  rw [levelNodes_buildBRWT_getElem M (bfsDepth_le hu) (bfsOffset_lt u)] at hnode
  constructor
  · simp only [readBit, h2u, ↓reduceDIte, hpL, toHeapBitmaps_even _ hu, hnode]
    rw [hfilt, List.map_append, List.map_cons]
    have hlen : (((prefixCols n c.1).filter (nodeActive M (bfsDepth u) (bfsOffset u))).map
        (nodeLeftBit M (bfsDepth u) (bfsOffset u))).length = activeCount M u c.1 := by
      simp [activeCount]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  · simp only [readBit, h2u1, ↓reduceDIte, hpR, toHeapBitmaps_odd _ hu, hnode]
    rw [hfilt, List.map_append, List.map_cons]
    have hlen : (((prefixCols n c.1).filter (nodeActive M (bfsDepth u) (bfsOffset u))).map
        (nodeRightBit M (bfsDepth u) (bfsOffset u))).length = activeCount M u c.1 := by
      simp [activeCount]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl

/-- Every row in descendant `v`'s row block belongs to ancestor `u`'s row block. -/
theorem rowBlock_of_inSubtree {d u v : ℕ} (hsub : InSubtree u v) (hv : v < numNodes d)
    {r : ℕ} (hr : r / 2 ^ (d - bfsDepth v + 1) = bfsOffset v) :
    r / 2 ^ (d - bfsDepth u + 1) = bfsOffset u := by
  have hdv : bfsDepth v ≤ d := bfsDepth_le hv
  have hdu : bfsDepth u ≤ bfsDepth v := hsub.1
  have hpow : 2 ^ (d - bfsDepth u + 1) =
      2 ^ (d - bfsDepth v + 1) * 2 ^ (bfsDepth v - bfsDepth u) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, hr]
  exact hsub.2

/-- Every row in descendant `v`'s left half-block belongs to ancestor `u`'s row block. -/
theorem rowBlock_left_of_inSubtree {d u v : ℕ} (hsub : InSubtree u v) (hv : v < numNodes d)
    {r : ℕ} (hr : r / 2 ^ (d - bfsDepth v) = 2 * bfsOffset v) :
    r / 2 ^ (d - bfsDepth u + 1) = bfsOffset u := by
  have hr' : r / 2 ^ (d - bfsDepth v + 1) = bfsOffset v := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hr]; omega
  exact rowBlock_of_inSubtree hsub hv hr'

/-- Every row in descendant `v`'s right half-block belongs to ancestor `u`'s row block. -/
theorem rowBlock_right_of_inSubtree {d u v : ℕ} (hsub : InSubtree u v) (hv : v < numNodes d)
    {r : ℕ} (hr : r / 2 ^ (d - bfsDepth v) = 2 * bfsOffset v + 1) :
    r / 2 ^ (d - bfsDepth u + 1) = bfsOffset u := by
  have hr' : r / 2 ^ (d - bfsDepth v + 1) = bfsOffset v := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hr]; omega
  exact rowBlock_of_inSubtree hsub hv hr'

/-- If column `c` is inactive at ancestor `u`, it is inactive at every descendant `v`. -/
theorem nodeActive_false_of_ancestor_false {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    {u v : ℕ} (hsub : InSubtree u v) (hv : v < numNodes d) (c : Fin n)
    (hfalse : nodeActive M (bfsDepth u) (bfsOffset u) c = false) :
    nodeActive M (bfsDepth v) (bfsOffset v) c = false := by
  have hdu_pos : 0 < bfsDepth u := by
    cases h : bfsDepth u with
    | zero => rw [h] at hfalse; simp at hfalse
    | succ _ => omega
  have hdv_pos : 0 < bfsDepth v := by have := hsub.1; omega
  obtain ⟨ℓu, hℓu⟩ : ∃ ℓu, bfsDepth u = ℓu + 1 := ⟨bfsDepth u - 1, by omega⟩
  obtain ⟨ℓv, hℓv⟩ : ∃ ℓv, bfsDepth v = ℓv + 1 := ⟨bfsDepth v - 1, by omega⟩
  by_contra hne
  have htrue : nodeActive M (bfsDepth v) (bfsOffset v) c = true := by
    cases h : nodeActive M (bfsDepth v) (bfsOffset v) c <;> simp [h] at hne ⊢
  rw [hℓv, nodeActive_succ_eq_true_iff] at htrue
  rcases htrue with ⟨r, hrdiv, hrc⟩
  have hrdiv' : r.1 / 2 ^ (d - bfsDepth v + 1) = bfsOffset v := by rw [hℓv]; exact hrdiv
  have hru := rowBlock_of_inSubtree hsub hv hrdiv'
  have hactu : nodeActive M (bfsDepth u) (bfsOffset u) c = true := by
    rw [hℓu, nodeActive_succ_eq_true_iff]
    exact ⟨r, by rw [← hℓu]; exact hru, hrc⟩
  rw [hactu] at hfalse
  exact Bool.noConfusion hfalse

/-- If column `c` is inactive at non-root node `u`, every matrix entry in `u`'s row block is
`false`. -/
theorem mat_false_on_rowBlock {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    {u : ℕ} (hu_pos : 0 < bfsDepth u) (c : Fin n)
    (hfalse : nodeActive M (bfsDepth u) (bfsOffset u) c = false)
    (r : Fin (2 ^ (d + 1))) (hr : r.1 / 2 ^ (d - bfsDepth u + 1) = bfsOffset u) :
    M r c = false := by
  obtain ⟨ℓu, hℓu⟩ : ∃ ℓu, bfsDepth u = ℓu + 1 := ⟨bfsDepth u - 1, by omega⟩
  by_contra hne
  have htrue : M r c = true := by cases h : M r c <;> simp [h] at hne ⊢
  have hact : nodeActive M (bfsDepth u) (bfsOffset u) c = true := by
    rw [hℓu, nodeActive_succ_eq_true_iff]
    exact ⟨r, by rw [← hℓu]; exact hr, htrue⟩
  rw [hact] at hfalse
  exact Bool.noConfusion hfalse

/-! ### Exact Specifications of `Skip` and `Copy` -/

/-- Pointer-advancement invariant of repaired Algorithm 4 (`skipAux false`): advancing pointers in
the subtree rooted at `u` moves every node `v` in `u`'s subtree from column prefix `c` to `c + 1`,
leaving all pointers outside `u`'s subtree unchanged. -/
theorem skipAux_spec {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) :
    ∀ (h u : ℕ), u < numNodes d → bfsDepth u + h = d → ∀ (c : Fin n),
      nodeActive M (bfsDepth u) (bfsOffset u) c = true → ∀ (p : Ptrs d),
      (∀ v (hv : v < numNodes d), InSubtree u v →
        p ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M v c.1 ∧
        p ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M v c.1) →
      let p' := skipAux false d (toHeapBitmaps (buildBRWT M)) h p (2 * u)
      (∀ v (hv : v < numNodes d), InSubtree u v →
        p' ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1) ∧
        p' ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1)) ∧
      (∀ idx : Fin (numBitmaps d), ¬ InSubtree u (idx.1 / 2) → p' idx = p idx) := by
  intro h
  induction h with
  | zero =>
    intro u hu hh c hact p hp
    dsimp only [skipAux]
    constructor
    · intro v hv hsub
      have hvu := eq_of_inSubtree_of_depth_eq hv (by omega) hsub
      subst hvu
      have hpu := hp v hv (inSubtree_self v)
      simp only [incNodePtrs, activeCount_succ, hact, ↓reduceIte]
      exact ⟨by simp [hpu.1], by simp [hpu.2]⟩
    · intro idx hnot
      simp only [incNodePtrs]
      split_ifs with hc
      · exfalso
        apply hnot
        have : idx.1 / 2 = u := by omega
        rw [this]
        exact inSubtree_self u
      · rfl
  | succ h ih =>
    intro u hu hh c hact p hp
    have hu_int : u < 2 ^ d - 1 := by
      have h2 := (bfsDepth_spec u).2
      have hle : 2 ^ (bfsDepth u + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hnotleaf : isLeafNode d (2 * u) = false := isLeafNode_two_mul_eq_false hu_int
    have hL_lt : 2 * u + 1 < numNodes d := left_child_lt_numNodes hu_int
    have hR_lt : 2 * u + 2 < numNodes d := right_child_lt_numNodes hu_int
    have hpu := hp u hu (inSubtree_self u)
    have ⟨hrL, hrR⟩ := readBit_buildBRWT M hu c hact p hpu.1 hpu.2
    have hℓ_lt : bfsDepth u < d := by omega
    have hactL_eq : nodeLeftBit M (bfsDepth u) (bfsOffset u) c =
        nodeActive M (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c := by
      rw [bfsDepth_left, bfsOffset_left]; exact nodeLeftBit_eq_nodeActive_left M hℓ_lt _ c
    have hactR_eq : nodeRightBit M (bfsDepth u) (bfsOffset u) c =
        nodeActive M (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c := by
      rw [bfsDepth_right, bfsOffset_right]; exact nodeRightBit_eq_nodeActive_right M hℓ_lt _ c
    set X := toHeapBitmaps (buildBRWT M)
    set p1 := if readBit X p (2 * u) = true then
      skipAux false d X h p (leftChildId (2 * u)) else p
    have hp1_spec :
        (∀ v (hv : v < numNodes d), InSubtree (2 * u + 1) v →
          p1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1) ∧
          p1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1)) ∧
        (∀ idx : Fin (numBitmaps d), ¬ InSubtree (2 * u + 1) (idx.1 / 2) → p1 idx = p idx) := by
      cases hb1 : readBit X p (2 * u) with
      | false =>
        have hfl : nodeActive M (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c = false := by
          rw [← hactL_eq, ← hrL]; exact hb1
        refine ⟨fun v hv hsub ↦ ?_, fun _ _ ↦ by simp [p1, hb1]⟩
        have hfv := nodeActive_false_of_ancestor_false M hsub hv c hfl
        have hpv := hp v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inl hsub)))
        simp [p1, hb1, activeCount_succ, hfv, hpv.1, hpv.2]
      | true =>
        have htl : nodeActive M (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c = true := by
          rw [← hactL_eq, ← hrL]; exact hb1
        have hrec := ih (2 * u + 1) hL_lt (by rw [bfsDepth_left]; omega) c htl p
          (fun v hv hsub ↦ hp v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inl hsub))))
        simpa [p1, hb1, leftChildId_two_mul] using hrec
    have hp1_u : p1 ⟨2 * u, two_mul_lt_numBitmaps hu⟩ = activeCount M u c.1 ∧
        p1 ⟨2 * u + 1, two_mul_add_one_lt_numBitmaps hu⟩ = activeCount M u c.1 := by
      have hnotL := (not_inSubtree_child_self u).1
      exact ⟨by rw [hp1_spec.2 _ (by simp [hnotL])]; exact hpu.1,
             by rw [hp1_spec.2 _ (by simp [show (2 * u + 1) / 2 = u by omega, hnotL])]; exact hpu.2⟩
    have hrR1 : readBit X p1 (2 * u + 1) = nodeRightBit M (bfsDepth u) (bfsOffset u) c :=
      (readBit_buildBRWT M hu c hact p1 hp1_u.1 hp1_u.2).2
    set p2 := if readBit X p1 (2 * u + 1) = true then
      skipAux false d X h p1 (rightChildId (2 * u)) else p1
    have hp2_spec :
        (∀ v (hv : v < numNodes d), InSubtree (2 * u + 2) v →
          p2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1) ∧
          p2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1)) ∧
        (∀ idx : Fin (numBitmaps d), ¬ InSubtree (2 * u + 2) (idx.1 / 2) → p2 idx = p1 idx) := by
      cases hb2 : readBit X p1 (2 * u + 1) with
      | false =>
        have hfr : nodeActive M (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c = false := by
          rw [← hactR_eq, ← hrR1]; exact hb2
        refine ⟨fun v hv hsub ↦ ?_, fun _ _ ↦ by simp [p2, hb2]⟩
        have hfv := nodeActive_false_of_ancestor_false M hsub hv c hfr
        have hnotL : ¬ InSubtree (2 * u + 1) v :=
          fun hL ↦ not_inSubtree_left_and_right u v ⟨hL, hsub⟩
        have hpv := hp v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inr hsub)))
        have hp1v1 := hp1_spec.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ (by simp [hnotL])
        have hp1v2 := hp1_spec.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩
          (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])
        simp [p2, hb2, activeCount_succ, hfv, hp1v1, hp1v2, hpv.1, hpv.2]
      | true =>
        have htr : nodeActive M (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c = true := by
          rw [← hactR_eq, ← hrR1]; exact hb2
        have hrec := ih (2 * u + 2) hR_lt (by rw [bfsDepth_right]; omega) c htr p1
          (fun v hv hsub ↦ by
            have hnotL : ¬ InSubtree (2 * u + 1) v := fun hL ↦
              not_inSubtree_left_and_right u v ⟨hL, hsub⟩
            have hpv := hp v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inr hsub)))
            exact ⟨by rw [hp1_spec.2 _ (by simp [hnotL])]; exact hpv.1,
                   by rw [hp1_spec.2 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])]
                      exact hpv.2⟩)
        simpa [p2, hb2, rightChildId_two_mul] using hrec
    have hstep_eq : skipAux false d X (h + 1) p (2 * u) = incNodePtrs p2 (2 * u) := by
      simp [skipAux, hnotleaf, p1, p2]
    rw [hstep_eq]
    constructor
    · intro v hv hsub
      rcases (inSubtree_iff_eq_or_children u v).mp hsub with rfl | hL | hR
      · have hnotR := (not_inSubtree_child_self v).2
        have hp2_1 := hp2_spec.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ (by simp [hnotR])
        have hp2_2 := hp2_spec.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩
          (by simp [show (2 * v + 1) / 2 = v by omega, hnotR])
        simp [incNodePtrs, activeCount_succ, hact, hp2_1, hp2_2, hp1_u.1, hp1_u.2]
      · have hnotR : ¬ InSubtree (2 * u + 2) v := fun hR ↦
          not_inSubtree_left_and_right u v ⟨hL, hR⟩
        have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).1 (heq ▸ hL)
        have hp2_1 := hp2_spec.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ (by simp [hnotR])
        have hp2_2 := hp2_spec.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩
          (by simp [show (2 * v + 1) / 2 = v by omega, hnotR])
        have hp1v := hp1_spec.1 v hv hL
        refine ⟨?_, ?_⟩
        · simp only [incNodePtrs]
          split_ifs with hc
          · omega
          · rw [hp2_1, hp1v.1]
        · simp only [incNodePtrs]
          split_ifs with hc
          · omega
          · rw [hp2_2, hp1v.2]
      · have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).2 (heq ▸ hR)
        have hp2v := hp2_spec.1 v hv hR
        refine ⟨?_, ?_⟩
        · simp only [incNodePtrs]
          split_ifs with hc
          · omega
          · exact hp2v.1
        · simp only [incNodePtrs]
          split_ifs with hc
          · omega
          · exact hp2v.2
    · intro idx hnot
      have hne : idx.1 / 2 ≠ u := fun heq ↦ hnot (heq ▸ inSubtree_self u)
      have hnotL : ¬ InSubtree (2 * u + 1) (idx.1 / 2) := fun hL ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inl hL)))
      have hnotR : ¬ InSubtree (2 * u + 2) (idx.1 / 2) := fun hR ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inr hR)))
      simp only [incNodePtrs]
      split_ifs with hc
      · omega
      · rw [hp2_spec.2 idx hnotR, hp1_spec.2 idx hnotL]

/-- Exact pointer-and-output invariant of `Copy(X, pX, R, idNode)` (`main.tex:478-479`): whenever
`M_res` agrees with `M` on every row in `u`'s row block for column `c`, `copyAux` advances both
`p` (for `M`) and `R` (for `M_res`) from column prefix `c` to `c + 1` on `u`'s entire subtree,
leaving all entries outside `u`'s subtree unchanged. -/
theorem copyAux_spec {d n : ℕ} (M M_res : BinMatrix (2 ^ (d + 1)) n) :
    ∀ (h u : ℕ), u < numNodes d → bfsDepth u + h = d → ∀ (c : Fin n),
      nodeActive M (bfsDepth u) (bfsOffset u) c = true →
      (∀ r : Fin (2 ^ (d + 1)), r.1 / 2 ^ (d - bfsDepth u + 1) = bfsOffset u →
        M_res r c = M r c) →
      ∀ (p : Ptrs d) (R : HeapBRWT d),
      (∀ v (hv : v < numNodes d), InSubtree u v →
        p ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M v c.1 ∧
        p ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M v c.1) →
      (∀ v (hv : v < numNodes d), InSubtree u v →
        R ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = prefixLeftBits M_res v c.1 ∧
        R ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = prefixRightBits M_res v c.1) →
      let res := copyAux d (toHeapBitmaps (buildBRWT M)) h p R (2 * u)
      (∀ v (hv : v < numNodes d), InSubtree u v →
        res.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1) ∧
        res.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1)) ∧
      (∀ idx : Fin (numBitmaps d), ¬ InSubtree u (idx.1 / 2) → res.1 idx = p idx) ∧
      (∀ v (hv : v < numNodes d), InSubtree u v →
        res.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = prefixLeftBits M_res v (c.1 + 1) ∧
        res.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = prefixRightBits M_res v (c.1 + 1)) ∧
      (∀ idx : Fin (numBitmaps d), ¬ InSubtree u (idx.1 / 2) → res.2 idx = R idx) := by
  have hnode_agree : ∀ {u v : ℕ}, InSubtree u v → v < numNodes d → ∀ (c : Fin n),
      (∀ r : Fin (2 ^ (d + 1)), r.1 / 2 ^ (d - bfsDepth u + 1) = bfsOffset u →
        M_res r c = M r c) →
      nodeActive M_res (bfsDepth v) (bfsOffset v) c = nodeActive M (bfsDepth v) (bfsOffset v) c ∧
      nodeLeftBit M_res (bfsDepth v) (bfsOffset v) c = nodeLeftBit M (bfsDepth v) (bfsOffset v) c ∧
      nodeRightBit M_res (bfsDepth v) (bfsOffset v) c =
        nodeRightBit M (bfsDepth v) (bfsOffset v) c := by
    intro u v hsub hv c hagree
    refine ⟨?_, ?_, ?_⟩
    · cases hdv : bfsDepth v with
      | zero => simp
      | succ ℓv =>
        apply Bool.eq_iff_iff.mpr
        rw [nodeActive_succ_eq_true_iff, nodeActive_succ_eq_true_iff]
        constructor <;> rintro ⟨r, hrdiv, hrc⟩
        · have hru := rowBlock_of_inSubtree hsub hv (by rw [hdv]; exact hrdiv)
          exact ⟨r, hrdiv, by rw [← hagree r hru]; exact hrc⟩
        · have hru := rowBlock_of_inSubtree hsub hv (by rw [hdv]; exact hrdiv)
          exact ⟨r, hrdiv, by rw [hagree r hru]; exact hrc⟩
    · apply Bool.eq_iff_iff.mpr
      rw [nodeLeftBit_eq_true_iff, nodeLeftBit_eq_true_iff]
      constructor <;> rintro ⟨r, hrdiv, hrc⟩
      · have hru := rowBlock_left_of_inSubtree hsub hv hrdiv
        exact ⟨r, hrdiv, by rw [← hagree r hru]; exact hrc⟩
      · have hru := rowBlock_left_of_inSubtree hsub hv hrdiv
        exact ⟨r, hrdiv, by rw [hagree r hru]; exact hrc⟩
    · apply Bool.eq_iff_iff.mpr
      rw [nodeRightBit_eq_true_iff, nodeRightBit_eq_true_iff]
      constructor <;> rintro ⟨r, hrdiv, hrc⟩
      · have hru := rowBlock_right_of_inSubtree hsub hv hrdiv
        exact ⟨r, hrdiv, by rw [← hagree r hru]; exact hrc⟩
      · have hru := rowBlock_right_of_inSubtree hsub hv hrdiv
        exact ⟨r, hrdiv, by rw [hagree r hru]; exact hrc⟩
  intro h
  induction h with
  | zero =>
    intro u hu hh c hact hagree p R hp hR
    have hpu := hp u hu (inSubtree_self u)
    have hRu := hR u hu (inSubtree_self u)
    have ⟨hrL, hrR⟩ := readBit_buildBRWT M hu c hact p hpu.1 hpu.2
    have ⟨ha, hL, hRbit⟩ := hnode_agree (inSubtree_self u) hu c hagree
    dsimp only [copyAux]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv hsub
      have hvu := eq_of_inSubtree_of_depth_eq hv (by omega) hsub
      subst hvu
      simp only [incNodePtrs, activeCount_succ, hact, ↓reduceIte]
      exact ⟨by simp [hpu.1], by simp [hpu.2]⟩
    · intro idx hnot
      simp only [incNodePtrs]
      split_ifs with hc
      · exfalso; apply hnot
        have : idx.1 / 2 = u := by omega
        rw [this]; exact inSubtree_self u
      · rfl
    · intro v hv hsub
      have hvu := eq_of_inSubtree_of_depth_eq hv (by omega) hsub
      subst hvu
      simp only [appendNodeBits, prefixLeftBits_succ, prefixRightBits_succ, ha, hact, ↓reduceIte,
        hrL, hrR, hL, hRbit]
      exact ⟨by simp [hRu.1], by simp [hRu.2]⟩
    · intro idx hnot
      simp only [appendNodeBits]
      split_ifs with hc1 hc2
      · exfalso; apply hnot; have : idx.1 / 2 = u := by omega
        rw [this]; exact inSubtree_self u
      · exfalso; apply hnot; have : idx.1 / 2 = u := by omega
        rw [this]; exact inSubtree_self u
      · rfl
  | succ h ih =>
    intro u hu hh c hact hagree p R hp hR
    have hu_int : u < 2 ^ d - 1 := by
      have h2 := (bfsDepth_spec u).2
      have hle : 2 ^ (bfsDepth u + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hnotleaf : isLeafNode d (2 * u) = false := isLeafNode_two_mul_eq_false hu_int
    have hL_lt : 2 * u + 1 < numNodes d := left_child_lt_numNodes hu_int
    have hR_lt : 2 * u + 2 < numNodes d := right_child_lt_numNodes hu_int
    have hpu := hp u hu (inSubtree_self u)
    have hRu := hR u hu (inSubtree_self u)
    have ⟨hrL, hrR⟩ := readBit_buildBRWT M hu c hact p hpu.1 hpu.2
    have ⟨ha, hLbit, hRbit⟩ := hnode_agree (inSubtree_self u) hu c hagree
    have hℓ_lt : bfsDepth u < d := by omega
    have hactL_eq : nodeLeftBit M (bfsDepth u) (bfsOffset u) c =
        nodeActive M (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c := by
      rw [bfsDepth_left, bfsOffset_left]; exact nodeLeftBit_eq_nodeActive_left M hℓ_lt _ c
    have hactR_eq : nodeRightBit M (bfsDepth u) (bfsOffset u) c =
        nodeActive M (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c := by
      rw [bfsDepth_right, bfsOffset_right]; exact nodeRightBit_eq_nodeActive_right M hℓ_lt _ c
    set X := toHeapBitmaps (buildBRWT M)
    set res1 := if readBit X p (2 * u) = true then
      copyAux d X h p R (leftChildId (2 * u)) else (p, R)
    have hres1 :
        (∀ v (hv : v < numNodes d), InSubtree (2 * u + 1) v →
          res1.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1) ∧
          res1.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1)) ∧
        (∀ idx : Fin (numBitmaps d), ¬ InSubtree (2 * u + 1) (idx.1 / 2) → res1.1 idx = p idx) ∧
        (∀ v (hv : v < numNodes d), InSubtree (2 * u + 1) v →
          res1.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = prefixLeftBits M_res v (c.1 + 1) ∧
          res1.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ =
            prefixRightBits M_res v (c.1 + 1)) ∧
        (∀ idx : Fin (numBitmaps d), ¬ InSubtree (2 * u + 1) (idx.1 / 2) → res1.2 idx = R idx) := by
      cases hb1 : readBit X p (2 * u) with
      | false =>
        have hfl : nodeActive M (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c = false := by
          rw [← hactL_eq, ← hrL]; exact hb1
        refine ⟨fun v hv hsub ↦ ?_, fun _ _ ↦ by simp [res1, hb1],
          fun v hv hsub ↦ ?_, fun _ _ ↦ by simp [res1, hb1]⟩
        · have hfv := nodeActive_false_of_ancestor_false M hsub hv c hfl
          have hpv := hp v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inl hsub)))
          simp [res1, hb1, activeCount_succ, hfv, hpv.1, hpv.2]
        · have hfv := nodeActive_false_of_ancestor_false M hsub hv c hfl
          have hsub_u := (inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inl hsub))
          have hfv_res : nodeActive M_res (bfsDepth v) (bfsOffset v) c = false := by
            rw [(hnode_agree hsub_u hv c hagree).1]; exact hfv
          have hRv := hR v hv hsub_u
          simp [res1, hb1, prefixLeftBits_succ, prefixRightBits_succ, hfv_res, hRv.1, hRv.2]
      | true =>
        have htl : nodeActive M (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c = true := by
          rw [← hactL_eq, ← hrL]; exact hb1
        have hrec := ih (2 * u + 1) hL_lt (by rw [bfsDepth_left]; omega) c htl
          (fun r hr ↦ hagree r (rowBlock_of_inSubtree
            ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inl (inSubtree_self _)))) hL_lt hr))
          p R
          (fun v hv hsub ↦ hp v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inl hsub))))
          (fun v hv hsub ↦ hR v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inl hsub))))
        simpa [res1, hb1, leftChildId_two_mul] using hrec
    set res2 := if readBit X p (2 * u + 1) = true then
      copyAux d X h res1.1 res1.2 (rightChildId (2 * u)) else res1
    have hres2 :
        (∀ v (hv : v < numNodes d), InSubtree (2 * u + 2) v →
          res2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1) ∧
          res2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M v (c.1 + 1)) ∧
        (∀ idx : Fin (numBitmaps d), ¬ InSubtree (2 * u + 2) (idx.1 / 2) →
          res2.1 idx = res1.1 idx) ∧
        (∀ v (hv : v < numNodes d), InSubtree (2 * u + 2) v →
          res2.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = prefixLeftBits M_res v (c.1 + 1) ∧
          res2.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ =
            prefixRightBits M_res v (c.1 + 1)) ∧
        (∀ idx : Fin (numBitmaps d), ¬ InSubtree (2 * u + 2) (idx.1 / 2) →
          res2.2 idx = res1.2 idx) := by
      cases hb2 : readBit X p (2 * u + 1) with
      | false =>
        have hfr : nodeActive M (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c = false := by
          rw [← hactR_eq, ← hrR]; exact hb2
        refine ⟨fun v hv hsub ↦ ?_, fun _ _ ↦ by simp [res2, hb2],
          fun v hv hsub ↦ ?_, fun _ _ ↦ by simp [res2, hb2]⟩
        · have hfv := nodeActive_false_of_ancestor_false M hsub hv c hfr
          have hnotL : ¬ InSubtree (2 * u + 1) v := fun hL ↦
            not_inSubtree_left_and_right u v ⟨hL, hsub⟩
          have hpv := hp v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inr hsub)))
          have hp1 := hres1.2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ (by simp [hnotL])
          have hp2 := hres1.2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩
            (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])
          simp [res2, hb2, activeCount_succ, hfv, hp1, hp2, hpv.1, hpv.2]
        · have hfv := nodeActive_false_of_ancestor_false M hsub hv c hfr
          have hsub_u := (inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inr hsub))
          have hfv_res : nodeActive M_res (bfsDepth v) (bfsOffset v) c = false := by
            rw [(hnode_agree hsub_u hv c hagree).1]; exact hfv
          have hnotL : ¬ InSubtree (2 * u + 1) v := fun hL ↦
            not_inSubtree_left_and_right u v ⟨hL, hsub⟩
          have hRv := hR v hv hsub_u
          have hR1 := hres1.2.2.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ (by simp [hnotL])
          have hR2 := hres1.2.2.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩
            (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])
          simp [res2, hb2, prefixLeftBits_succ, prefixRightBits_succ, hfv_res, hR1, hR2, hRv.1,
            hRv.2]
      | true =>
        have htr : nodeActive M (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c = true := by
          rw [← hactR_eq, ← hrR]; exact hb2
        have hrec := ih (2 * u + 2) hR_lt (by rw [bfsDepth_right]; omega) c htr
          (fun r hr ↦ hagree r (rowBlock_of_inSubtree
            ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inr (inSubtree_self _)))) hR_lt hr))
          res1.1 res1.2
          (fun v hv hsub ↦ by
            have hnotL : ¬ InSubtree (2 * u + 1) v := fun hL ↦
              not_inSubtree_left_and_right u v ⟨hL, hsub⟩
            have hpv := hp v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inr hsub)))
            exact ⟨by rw [hres1.2.1 _ (by simp [hnotL])]; exact hpv.1,
                   by rw [hres1.2.1 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])]
                      exact hpv.2⟩)
          (fun v hv hsub ↦ by
            have hnotL : ¬ InSubtree (2 * u + 1) v := fun hL ↦
              not_inSubtree_left_and_right u v ⟨hL, hsub⟩
            have hRv := hR v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inr hsub)))
            exact ⟨by rw [hres1.2.2.2 _ (by simp [hnotL])]; exact hRv.1,
                   by rw [hres1.2.2.2 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])]
                      exact hRv.2⟩)
        simpa [res2, hb2, rightChildId_two_mul] using hrec
    have hstep_eq : copyAux d X (h + 1) p R (2 * u) =
        (incNodePtrs res2.1 (2 * u),
         appendNodeBits res2.2 (2 * u) (readBit X p (2 * u)) (readBit X p (2 * u + 1))) := by
      simp [copyAux, hnotleaf, res1, res2]
    rw [hstep_eq]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv hsub
      rcases (inSubtree_iff_eq_or_children u v).mp hsub with rfl | hL | hR'
      · have hnotL := (not_inSubtree_child_self v).1
        have hnotR := (not_inSubtree_child_self v).2
        have h1 : res2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M v c.1 := by
          rw [hres2.2.1 _ (by simp [hnotR]), hres1.2.1 _ (by simp [hnotL])]; exact hpu.1
        have h2 : res2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M v c.1 := by
          rw [hres2.2.1 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotR]),
              hres1.2.1 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])]
          exact hpu.2
        simp [incNodePtrs, activeCount_succ, hact, h1, h2]
      · have hnotR : ¬ InSubtree (2 * u + 2) v := fun hR' ↦
          not_inSubtree_left_and_right u v ⟨hL, hR'⟩
        have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).1 (heq ▸ hL)
        have hv1 := hres1.1 v hv hL
        have h2_1 := hres2.2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ (by simp [hnotR])
        have h2_2 := hres2.2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩
          (by simp [show (2 * v + 1) / 2 = v by omega, hnotR])
        refine ⟨?_, ?_⟩
        · simp only [incNodePtrs]
          split_ifs with hc
          · omega
          · rw [h2_1, hv1.1]
        · simp only [incNodePtrs]
          split_ifs with hc
          · omega
          · rw [h2_2, hv1.2]
      · have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).2 (heq ▸ hR')
        have hv2 := hres2.1 v hv hR'
        refine ⟨?_, ?_⟩
        · simp only [incNodePtrs]
          split_ifs with hc
          · omega
          · exact hv2.1
        · simp only [incNodePtrs]
          split_ifs with hc
          · omega
          · exact hv2.2
    · intro idx hnot
      have hne : idx.1 / 2 ≠ u := fun heq ↦ hnot (heq ▸ inSubtree_self u)
      have hnotL : ¬ InSubtree (2 * u + 1) (idx.1 / 2) := fun hL ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inl hL)))
      have hnotR : ¬ InSubtree (2 * u + 2) (idx.1 / 2) := fun hR' ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inr hR')))
      simp only [incNodePtrs]
      split_ifs with hc
      · omega
      · rw [hres2.2.1 idx hnotR, hres1.2.1 idx hnotL]
    · intro v hv hsub
      rcases (inSubtree_iff_eq_or_children u v).mp hsub with rfl | hL | hR'
      · have hnotL := (not_inSubtree_child_self v).1
        have hnotR := (not_inSubtree_child_self v).2
        have h1 : res2.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ =
          prefixLeftBits M_res v c.1 := by
          rw [hres2.2.2.2 _ (by simp [hnotR]), hres1.2.2.2 _ (by simp [hnotL])]; exact hRu.1
        have h2 : res2.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ =
            prefixRightBits M_res v c.1 := by
          rw [hres2.2.2.2 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotR]),
              hres1.2.2.2 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])]
          exact hRu.2
        simp [appendNodeBits, prefixLeftBits_succ, prefixRightBits_succ, ha, hact, hrL, hrR,
          hLbit, hRbit, h1, h2]
      · have hnotR : ¬ InSubtree (2 * u + 2) v := fun hR' ↦
          not_inSubtree_left_and_right u v ⟨hL, hR'⟩
        have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).1 (heq ▸ hL)
        have hv1 := hres1.2.2.1 v hv hL
        have h2_1 := hres2.2.2.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ (by simp [hnotR])
        have h2_2 := hres2.2.2.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩
          (by simp [show (2 * v + 1) / 2 = v by omega, hnotR])
        refine ⟨?_, ?_⟩
        · simp only [appendNodeBits]
          split_ifs with hc1 hc2
          · omega
          · omega
          · rw [h2_1, hv1.1]
        · simp only [appendNodeBits]
          split_ifs with hc1 hc2
          · omega
          · omega
          · rw [h2_2, hv1.2]
      · have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).2 (heq ▸ hR')
        have hv2 := hres2.2.2.1 v hv hR'
        refine ⟨?_, ?_⟩
        · simp only [appendNodeBits]
          split_ifs with hc1 hc2
          · omega
          · omega
          · exact hv2.1
        · simp only [appendNodeBits]
          split_ifs with hc1 hc2
          · omega
          · omega
          · exact hv2.2
    · intro idx hnot
      have hne : idx.1 / 2 ≠ u := fun heq ↦ hnot (heq ▸ inSubtree_self u)
      have hnotL : ¬ InSubtree (2 * u + 1) (idx.1 / 2) := fun hL ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inl hL)))
      have hnotR : ¬ InSubtree (2 * u + 2) (idx.1 / 2) := fun hR' ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inr hR')))
      simp only [appendNodeBits]
      split_ifs with hc1 hc2
      · omega
      · omega
      · rw [hres2.2.2.2 idx hnotR, hres1.2.2.2 idx hnotL]

end Papers.arxiv_2002_09041
