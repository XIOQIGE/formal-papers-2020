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

public import Papers.arxiv_2002_09041.BRWTSkipCopy

import Mathlib.Tactic.Positivity

/-!
# Algorithms 2–3 and Table 1: Depth-First Set Operations over Heap-Indexed BRWTs

This module formalizes the depth-first binary set operations from Section 3.2
(`main.tex:360-543`), built on the `Skip` and `Copy` primitives in `BRWTSkipCopy.lean`:

## Main definitions

- `SetOpKind`, `evalSetOp`, `matApplyOp`: the three depth-first set operations (`inter`, `diff`,
  `symmDiff`) and their leaf-level and matrix-level semantics.
- `dfsSetOpAux`, `dfsSetOpLoop`, `dfsSetOpBRWT`, `intersectBRWT`, `differenceBRWT`,
  `symmDiffBRWT`: Algorithms 2–3 (`IntersectBRWT`, `Intersect`, `main.tex:360-439`) and the
  repaired Table 1 snippets (`Difference`, `Symmetric difference`, `main.tex:485-543`).
- `differenceLiteralAux`, `differenceBRWTLiteral`, `symmDiffLiteralAux`, `symmDiffBRWTLiteral`:
  literal Table 1 variants omitting `kr <- 1` / `kl <- 1` after `Copy`.

## Main results

- `differenceBRWTLiteral_corrupts_brwt`, `symmDiffBRWTLiteral_corrupts_brwt`: concrete compiling
  counterexamples to the literal Table 1 pseudocode discrepancies (`main.tex:504, 519, 521, 529,
  531`), documented in `README.md` `## Formalization Notes`.
- `dfsSetOpBRWT_correct`, `intersectBRWT_correct`, `differenceBRWT_correct`,
  `symmDiffBRWT_correct`: exact bit-for-bit correctness theorems over `toHeapBitmaps (buildBRWT M)`
  for all heights `d`, widths `n`, and binary relation matrices
  `M₁, M₂ : BinMatrix (2 ^ (d + 1)) n`.
-/

public section

namespace Papers.arxiv_2002_09041

/-! ### Algorithms 2–3 and Table 1: `Intersect`, `Difference`, and `SymmDiff` -/

/-- The three depth-first binary set operations from Section 3.2 (`main.tex:317-543`). -/
inductive SetOpKind where
  /-- Set intersection (`main.tex:384-439`). -/
  | inter
  /-- Set difference (`main.tex:489-511`). -/
  | diff
  /-- Symmetric difference (`main.tex:513-539`). -/
  | symmDiff
  deriving DecidableEq, Repr

/-- Leaf Boolean connective for each depth-first set operation. -/
@[expose] def evalSetOp : SetOpKind → Bool → Bool → Bool
  | .inter, a, b => a && b
  | .diff, a, b => a && !b
  | .symmDiff, a, b => xor a b

/-- Matrix-level set operation corresponding to `SetOpKind`. -/
@[expose] def matApplyOp {r c : ℕ} : SetOpKind → BinMatrix r c → BinMatrix r c → BinMatrix r c
  | .inter => BinMatrix.matInter
  | .diff => BinMatrix.matDiff
  | .symmDiff => BinMatrix.matSymmDiff

/-- Recursive depth-first step implementing Algorithm 3 (`Intersect`) and the repaired Table 1
snippets (`Difference`, `SymmDiff`) on heap-indexed BRWTs (`main.tex:384-439, 485-543`). -/
def dfsSetOpAux (op : SetOpKind) (d : ℕ) (A B : HeapBRWT d) :
    ℕ → Ptrs d → Ptrs d → Bool → Bool → HeapBRWT d → ℕ →
      Bool × Ptrs d × Ptrs d × HeapBRWT d
  | h, pA, pB, rA, rB, R, idNode =>
      let idChLeft := leftChildId idNode
      let idChRight := rightChildId idNode
      let bA1 := rA && readBit A pA idNode
      let bA2 := rA && readBit A pA (idNode + 1)
      let bB1 := rB && readBit B pB idNode
      let bB2 := rB && readBit B pB (idNode + 1)
      let (kl, kr, pA', pB', R') :=
        match h with
        | 0 => (evalSetOp op bA1 bB1, evalSetOp op bA2 bB2, pA, pB, R)
        | h' + 1 =>
          if !isLeafNode d idNode then
            let (kl, pA1, pB1, R1) :=
              if bA1 && bB1 then
                dfsSetOpAux op d A B h' pA pB bA1 bB1 R idChLeft
              else if bA1 then
                match op with
                | .inter => (false, skipAux false d A h' pA idChLeft, pB, R)
                | .diff =>
                    let (pA1, R1) := copyAux d A h' pA R idChLeft
                    (true, pA1, pB, R1)
                | .symmDiff =>
                    let (pA1, R1) := copyAux d A h' pA R idChLeft
                    (true, pA1, pB, R1)
              else if bB1 then
                match op with
                | .inter => (false, pA, skipAux false d B h' pB idChLeft, R)
                | .diff => (false, pA, skipAux false d B h' pB idChLeft, R)
                | .symmDiff =>
                    let (pB1, R1) := copyAux d B h' pB R idChLeft
                    (true, pA, pB1, R1)
              else
                (false, pA, pB, R)
            let (kr, pA2, pB2, R2) :=
              if bA2 && bB2 then
                dfsSetOpAux op d A B h' pA1 pB1 bA2 bB2 R1 idChRight
              else if bA2 then
                match op with
                | .inter => (false, skipAux false d A h' pA1 idChRight, pB1, R1)
                | .diff =>
                    let (pA2, R2) := copyAux d A h' pA1 R1 idChRight
                    (true, pA2, pB1, R2)
                | .symmDiff =>
                    let (pA2, R2) := copyAux d A h' pA1 R1 idChRight
                    (true, pA2, pB1, R2)
              else if bB2 then
                match op with
                | .inter => (false, pA1, skipAux false d B h' pB1 idChRight, R1)
                | .diff => (false, pA1, skipAux false d B h' pB1 idChRight, R1)
                | .symmDiff =>
                    let (pB2, R2) := copyAux d B h' pB1 R1 idChRight
                    (true, pA1, pB2, R2)
              else
                (false, pA1, pB1, R1)
            (kl, kr, pA2, pB2, R2)
          else
            (evalSetOp op bA1 bB1, evalSetOp op bA2 bB2, pA, pB, R)
      let ROut := if kl || kr || isRootNode idNode then appendNodeBits R' idNode kl kr else R'
      let pAOut := if rA || isRootNode idNode then incNodePtrs pA' idNode else pA'
      let pBOut := if rB || isRootNode idNode then incNodePtrs pB' idNode else pB'
      (kl || kr, pAOut, pBOut, ROut)

/-- Column-by-column driver loop corresponding to Algorithm 2 (`main.tex:360-379`). -/
def dfsSetOpLoop (op : SetOpKind) (d : ℕ) (A B : HeapBRWT d) :
    ℕ → Ptrs d → Ptrs d → HeapBRWT d → Ptrs d × Ptrs d × HeapBRWT d
  | 0, pA, pB, R => (pA, pB, R)
  | m + 1, pA, pB, R =>
      let (pA1, pB1, R1) := dfsSetOpLoop op d A B m pA pB R
      let (_, pA2, pB2, R2) := dfsSetOpAux op d A B d pA1 pB1 true true R1 0
      (pA2, pB2, R2)

/-- Top-level depth-first driver for any `SetOpKind`. -/
def dfsSetOpBRWT (op : SetOpKind) (d n : ℕ) (A B : HeapBRWT d) : HeapBRWT d :=
  (dfsSetOpLoop op d A B n (initPointersBRWT d) (initPointersBRWT d) (emptyHeapBRWT d)).2.2

/-- Algorithm 2 & 3 (`IntersectBRWT`, `main.tex:360-439`). -/
def intersectBRWT (d n : ℕ) (A B : HeapBRWT d) : HeapBRWT d :=
  dfsSetOpBRWT .inter d n A B

/-- Repaired Table 1 `DifferenceBRWT` (`main.tex:489-511`, restoring `kr <- 1` after right-child
`Copy` and passing `R` to the recursive call). -/
def differenceBRWT (d n : ℕ) (A B : HeapBRWT d) : HeapBRWT d :=
  dfsSetOpBRWT .diff d n A B

/-- Repaired Table 1 `SymmDiffBRWT` (`main.tex:513-539`, restoring `kl <- 1` and `kr <- 1` after
`Copy`). -/
def symmDiffBRWT (d n : ℕ) (A B : HeapBRWT d) : HeapBRWT d :=
  dfsSetOpBRWT .symmDiff d n A B

/-! ### Literal Table 1 Models and Formalization Note Counterexamples -/

/-- Literal Table 1 `Difference` recursive step (`main.tex:489-511`): sets `kl <- 1` after
left-child `Copy`, but omits `kr <- 1` after right-child `Copy` (line 504). -/
def differenceLiteralAux (d : ℕ) (A B : HeapBRWT d) :
    ℕ → Ptrs d → Ptrs d → Bool → Bool → HeapBRWT d → ℕ →
      Bool × Ptrs d × Ptrs d × HeapBRWT d
  | h, pA, pB, rA, rB, R, idNode =>
      let bA1 := rA && readBit A pA idNode
      let bA2 := rA && readBit A pA (idNode + 1)
      let bB1 := rB && readBit B pB idNode
      let bB2 := rB && readBit B pB (idNode + 1)
      let (kl, kr, pA', pB', R') :=
        match h with
        | 0 => (bA1 && !bB1, bA2 && !bB2, pA, pB, R)
        | h' + 1 =>
          if !isLeafNode d idNode then
            let (kl, pA1, pB1, R1) :=
              if bA1 && bB1 then
                differenceLiteralAux d A B h' pA pB bA1 bB1 R (leftChildId idNode)
              else if bA1 then
                let (pA1, R1) := copyAux d A h' pA R (leftChildId idNode)
                (true, pA1, pB, R1)
              else if bB1 then
                (false, pA, skipAux false d B h' pB (leftChildId idNode), R)
              else (false, pA, pB, R)
            let (kr, pA2, pB2, R2) :=
              if bA2 && bB2 then
                differenceLiteralAux d A B h' pA1 pB1 bA2 bB2 R1 (rightChildId idNode)
              else if bA2 then
                let (pA2, R2) := copyAux d A h' pA1 R1 (rightChildId idNode)
                (false, pA2, pB1, R2) -- Literal Table 1 line 504: `kr` left at 0.
              else if bB2 then
                (false, pA1, skipAux false d B h' pB1 (rightChildId idNode), R1)
              else (false, pA1, pB1, R1)
            (kl, kr, pA2, pB2, R2)
          else
            (bA1 && !bB1, bA2 && !bB2, pA, pB, R)
      let ROut := if kl || kr || isRootNode idNode then appendNodeBits R' idNode kl kr else R'
      let pAOut := if rA || isRootNode idNode then incNodePtrs pA' idNode else pA'
      let pBOut := if rB || isRootNode idNode then incNodePtrs pB' idNode else pB'
      (kl || kr, pAOut, pBOut, ROut)

/-- Literal Table 1 `Difference` driver over `n` columns. -/
def differenceBRWTLiteral (d n : ℕ) (A B : HeapBRWT d) : HeapBRWT d :=
  let rec go : ℕ → Ptrs d → Ptrs d → HeapBRWT d → HeapBRWT d
    | 0, _, _, R => R
    | m + 1, pA, pB, R =>
        let (_, pA', pB', R') := differenceLiteralAux d A B d pA pB true true R 0
        go m pA' pB' R'
  go n (initPointersBRWT d) (initPointersBRWT d) (emptyHeapBRWT d)

/-- Literal Table 1 `Symmetric difference` recursive step (`main.tex:513-539`): omits `kl <- 1`
and `kr <- 1` in all four `Copy` branches (lines 519, 521, 529, 531). -/
def symmDiffLiteralAux (d : ℕ) (A B : HeapBRWT d) :
    ℕ → Ptrs d → Ptrs d → Bool → Bool → HeapBRWT d → ℕ →
      Bool × Ptrs d × Ptrs d × HeapBRWT d
  | h, pA, pB, rA, rB, R, idNode =>
      let bA1 := rA && readBit A pA idNode
      let bA2 := rA && readBit A pA (idNode + 1)
      let bB1 := rB && readBit B pB idNode
      let bB2 := rB && readBit B pB (idNode + 1)
      let (kl, kr, pA', pB', R') :=
        match h with
        | 0 => (xor bA1 bB1, xor bA2 bB2, pA, pB, R)
        | h' + 1 =>
          if !isLeafNode d idNode then
            let (kl, pA1, pB1, R1) :=
              if bA1 && bB1 then
                symmDiffLiteralAux d A B h' pA pB bA1 bB1 R (leftChildId idNode)
              else if bA1 then
                let (pA1, R1) := copyAux d A h' pA R (leftChildId idNode)
                (false, pA1, pB, R1) -- Literal Table 1 line 519: `kl` left at 0.
              else if bB1 then
                let (pB1, R1) := copyAux d B h' pB R (leftChildId idNode)
                (false, pA, pB1, R1) -- Literal Table 1 line 521: `kl` left at 0.
              else (false, pA, pB, R)
            let (kr, pA2, pB2, R2) :=
              if bA2 && bB2 then
                symmDiffLiteralAux d A B h' pA1 pB1 bA2 bB2 R1 (rightChildId idNode)
              else if bA2 then
                let (pA2, R2) := copyAux d A h' pA1 R1 (rightChildId idNode)
                (false, pA2, pB1, R2) -- Literal Table 1 line 529: `kr` left at 0.
              else if bB2 then
                let (pB2, R2) := copyAux d B h' pB1 R1 (rightChildId idNode)
                (false, pA1, pB2, R2) -- Literal Table 1 line 531: `kr` left at 0.
              else (false, pA1, pB1, R1)
            (kl, kr, pA2, pB2, R2)
          else
            (xor bA1 bB1, xor bA2 bB2, pA, pB, R)
      let ROut := if kl || kr || isRootNode idNode then appendNodeBits R' idNode kl kr else R'
      let pAOut := if rA || isRootNode idNode then incNodePtrs pA' idNode else pA'
      let pBOut := if rB || isRootNode idNode then incNodePtrs pB' idNode else pB'
      (kl || kr, pAOut, pBOut, ROut)

/-- Literal Table 1 `Symmetric difference` driver over `n` columns. -/
def symmDiffBRWTLiteral (d n : ℕ) (A B : HeapBRWT d) : HeapBRWT d :=
  let rec go : ℕ → Ptrs d → Ptrs d → HeapBRWT d → HeapBRWT d
    | 0, _, _, R => R
    | m + 1, pA, pB, R =>
        let (_, pA', pB', R') := symmDiffLiteralAux d A B d pA pB true true R 0
        go m pA' pB' R'
  go n (initPointersBRWT d) (initPointersBRWT d) (emptyHeapBRWT d)

/-- Counterexample to literal Table 1 `Difference` (`main.tex:504`): omitting `kr <- 1` after
`Copy(A, pA, R, idCh_right)` produces an inconsistent heap BRWT (`R[1] = [false]` has `0` ones
while `R[4] = [true]` has length `1`), disagreeing with `differenceBRWT`. -/
theorem differenceBRWTLiteral_corrupts_brwt :
    ∃ (tA tB : BRWTTree 1), tA.IsValid ∧ tB.IsValid ∧ tA.width = 1 ∧ tB.width = 1 ∧
      let Rlit := differenceBRWTLiteral 1 1 (toHeapBitmaps tA) (toHeapBitmaps tB)
      let Rrep := differenceBRWT 1 1 (toHeapBitmaps tA) (toHeapBitmaps tB)
      (Rlit ⟨1, by decide⟩).count true ≠ (Rlit ⟨4, by decide⟩).length ∧
      Rlit ⟨1, by decide⟩ = [false] ∧ Rlit ⟨4, by decide⟩ = [true] ∧
      Rrep ⟨1, by decide⟩ = [true] ∧ Rrep ⟨4, by decide⟩ = [true] := by
  let tA : BRWTTree 1 := .node [true] [true] (.leaf [true] [false]) (.leaf [true] [false])
  let tB : BRWTTree 1 := .node [true] [false] (.leaf [true] [false]) (.leaf [] [])
  have hA : tA.IsValid := by
    rw [BRWTTree.isValid_node_iff]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by have : j = 0 := by simp at hj; omega
                                  subst this; rfl⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by have : j = 0 := by simp at hj; omega
                                  subst this; rfl⟩
  have hB : tB.IsValid := by
    rw [BRWTTree.isValid_node_iff]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by have : j = 0 := by simp at hj; omega
                                  subst this; rfl⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by simp at hj⟩
  refine ⟨tA, tB, hA, hB, rfl, rfl, ?_⟩
  rw [toHeapBitmaps_height1, toHeapBitmaps_height1]
  decide

/-- Counterexample to literal Table 1 `Symmetric difference` (`main.tex:519, 521, 529, 531`):
omitting `kl <- 1` and `kr <- 1` after `Copy` produces an inconsistent heap BRWT (`R[1] = [false]`
has `0` ones while `R[4] = [true]` has length `1`), disagreeing with `symmDiffBRWT`. -/
theorem symmDiffBRWTLiteral_corrupts_brwt :
    ∃ (tA tB : BRWTTree 1), tA.IsValid ∧ tB.IsValid ∧ tA.width = 1 ∧ tB.width = 1 ∧
      let Rlit := symmDiffBRWTLiteral 1 1 (toHeapBitmaps tA) (toHeapBitmaps tB)
      let Rrep := symmDiffBRWT 1 1 (toHeapBitmaps tA) (toHeapBitmaps tB)
      (Rlit ⟨1, by decide⟩).count true ≠ (Rlit ⟨4, by decide⟩).length ∧
      Rlit ⟨1, by decide⟩ = [false] ∧ Rlit ⟨4, by decide⟩ = [true] ∧
      Rrep ⟨1, by decide⟩ = [true] ∧ Rrep ⟨4, by decide⟩ = [true] := by
  let tA : BRWTTree 1 := .node [true] [true] (.leaf [true] [false]) (.leaf [true] [false])
  let tB : BRWTTree 1 := .node [true] [false] (.leaf [true] [false]) (.leaf [] [])
  have hA : tA.IsValid := by
    rw [BRWTTree.isValid_node_iff]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by have : j = 0 := by simp at hj; omega
                                  subst this; rfl⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by have : j = 0 := by simp at hj; omega
                                  subst this; rfl⟩
  have hB : tB.IsValid := by
    rw [BRWTTree.isValid_node_iff]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by have : j = 0 := by simp at hj; omega
                                  subst this; rfl⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by simp at hj⟩
  refine ⟨tA, tB, hA, hB, rfl, rfl, ?_⟩
  rw [toHeapBitmaps_height1, toHeapBitmaps_height1]
  decide

/-! ### Correctness Proofs for `Intersect`, `Difference`, and `SymmDiff` -/

private def dfsChildStep (op : SetOpKind) (d : ℕ) (A B : HeapBRWT d) (h : ℕ)
    (bA bB : Bool) (qA qB : Ptrs d) (Q : HeapBRWT d) (idChild : ℕ) :
    Bool × Ptrs d × Ptrs d × HeapBRWT d :=
  if bA && bB then
    dfsSetOpAux op d A B h qA qB bA bB Q idChild
  else if bA then
    match op with
    | .inter => (false, skipAux false d A h qA idChild, qB, Q)
    | .diff => let r := copyAux d A h qA Q idChild; (true, r.1, qB, r.2)
    | .symmDiff => let r := copyAux d A h qA Q idChild; (true, r.1, qB, r.2)
  else if bB then
    match op with
    | .inter => (false, qA, skipAux false d B h qB idChild, Q)
    | .diff => (false, qA, skipAux false d B h qB idChild, Q)
    | .symmDiff => let r := copyAux d B h qB Q idChild; (true, qA, r.1, r.2)
  else
    (false, qA, qB, Q)

/-- Unified recursive invariant for `dfsSetOpAux` (`Intersect`, `Difference`, and `SymmDiff`):
for any `op : SetOpKind`, processing column `c` at node `u` (active in both `M₁` and `M₂`) returns
`kl || kr` matching `M_res := matApplyOp op M₁ M₂`, advances `pA`, `pB`, and `R` across `u`'s
entire subtree from prefix `c` to `c + 1`, and leaves all entries outside `u`'s subtree
unchanged. -/
private theorem dfsSetOpAux_spec (op : SetOpKind) {d n : ℕ}
    (M₁ M₂ : BinMatrix (2 ^ (d + 1)) n) :
    ∀ (h u : ℕ), u < numNodes d → bfsDepth u + h = d → ∀ (c : Fin n),
      nodeActive M₁ (bfsDepth u) (bfsOffset u) c = true →
      nodeActive M₂ (bfsDepth u) (bfsOffset u) c = true →
      ∀ (pA pB : Ptrs d) (R : HeapBRWT d),
      (∀ v (hv : v < numNodes d), InSubtree u v →
        pA ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₁ v c.1 ∧
        pA ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M₁ v c.1) →
      (∀ v (hv : v < numNodes d), InSubtree u v →
        pB ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₂ v c.1 ∧
        pB ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M₂ v c.1) →
      (∀ v (hv : v < numNodes d), InSubtree u v →
        R ⟨2 * v, two_mul_lt_numBitmaps hv⟩ =
          prefixLeftBits (matApplyOp op M₁ M₂) v c.1 ∧
        R ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ =
          prefixRightBits (matApplyOp op M₁ M₂) v c.1) →
      let M_res := matApplyOp op M₁ M₂
      let out := dfsSetOpAux op d (toHeapBitmaps (buildBRWT M₁)) (toHeapBitmaps (buildBRWT M₂))
        h pA pB true true R (2 * u)
      out.1 = (nodeLeftBit M_res (bfsDepth u) (bfsOffset u) c ||
               nodeRightBit M_res (bfsDepth u) (bfsOffset u) c) ∧
      (∀ v (hv : v < numNodes d), InSubtree u v →
        out.2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₁ v (c.1 + 1) ∧
        out.2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M₁ v (c.1 + 1)) ∧
      (∀ idx : Fin (numBitmaps d), ¬ InSubtree u (idx.1 / 2) → out.2.1 idx = pA idx) ∧
      (∀ v (hv : v < numNodes d), InSubtree u v →
        out.2.2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₂ v (c.1 + 1) ∧
        out.2.2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M₂ v (c.1 + 1)) ∧
      (∀ idx : Fin (numBitmaps d), ¬ InSubtree u (idx.1 / 2) → out.2.2.1 idx = pB idx) ∧
      (∀ v (hv : v < numNodes d), InSubtree u v →
        out.2.2.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = prefixLeftBits M_res v (c.1 + 1) ∧
        out.2.2.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ =
          prefixRightBits M_res v (c.1 + 1)) ∧
      (∀ idx : Fin (numBitmaps d), ¬ InSubtree u (idx.1 / 2) → out.2.2.2 idx = R idx) := by
  set M_res := matApplyOp op M₁ M₂
  set A := toHeapBitmaps (buildBRWT M₁)
  set B := toHeapBitmaps (buildBRWT M₂)
  have hmat_entry : ∀ r c, M_res r c = evalSetOp op (M₁ r c) (M₂ r c) := by
    intro r c; cases op <;> rfl
  have hor_act : ∀ (u : ℕ) (c : Fin n),
      (nodeLeftBit M_res (bfsDepth u) (bfsOffset u) c ||
       nodeRightBit M_res (bfsDepth u) (bfsOffset u) c || isRootNode (2 * u)) =
      nodeActive M_res (bfsDepth u) (bfsOffset u) c := by
    intro u c
    cases hu0 : u with
    | zero =>
      simp [bfsDepth_zero]
    | succ u' =>
      have hne : isRootNode (2 * (u' + 1)) = false := isRootNode_two_mul_succ u'
      have hpos : 0 < bfsDepth (u' + 1) := by
        have h2 := (bfsDepth_spec (u' + 1)).2
        by_contra h0
        have : bfsDepth (u' + 1) = 0 := by omega
        rw [this] at h2
        omega
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, bfsDepth (u' + 1) = ℓ + 1 := ⟨bfsDepth (u' + 1) - 1, by omega⟩
      rw [hne, Bool.or_false, hℓ, nodeActive_succ_eq_or]
  intro h
  induction h with
  | zero =>
    intro u hu hh c hact1 hact2 pA pB R hpA hpB hR
    have hd_eq : bfsDepth u = d := by omega
    have hj_lt : bfsOffset u < 2 ^ d := hd_eq ▸ bfsOffset_lt u
    have hpAu := hpA u hu (inSubtree_self u)
    have hpBu := hpB u hu (inSubtree_self u)
    have hRu := hR u hu (inSubtree_self u)
    have ⟨hrA1, hrA2⟩ := readBit_buildBRWT M₁ hu c hact1 pA hpAu.1 hpAu.2
    have ⟨hrB1, hrB2⟩ := readBit_buildBRWT M₂ hu c hact2 pB hpBu.1 hpBu.2
    have hkl : evalSetOp op (readBit A pA (2 * u)) (readBit B pB (2 * u)) =
        nodeLeftBit M_res (bfsDepth u) (bfsOffset u) c := by
      rw [hrA1, hrB1, hd_eq, nodeLeftBit_leaf M₁ hj_lt, nodeLeftBit_leaf M₂ hj_lt,
        nodeLeftBit_leaf M_res hj_lt, hmat_entry]
    have hkr : evalSetOp op (readBit A pA (2 * u + 1)) (readBit B pB (2 * u + 1)) =
        nodeRightBit M_res (bfsDepth u) (bfsOffset u) c := by
      rw [hrA2, hrB2, hd_eq, nodeRightBit_leaf M₁ hj_lt, nodeRightBit_leaf M₂ hj_lt,
        nodeRightBit_leaf M_res hj_lt, hmat_entry]
    dsimp only [dfsSetOpAux]
    simp only [Bool.true_and, Bool.true_or, ↓reduceIte, hkl, hkr, hor_act u c]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hsub
      have hvu := eq_of_inSubtree_of_depth_eq hv hd_eq hsub
      subst hvu
      rw [incNodePtrs_left pA hv, incNodePtrs_right pA hv, activeCount_succ, hact1]
      exact ⟨by simp [hpAu.1], by simp [hpAu.2]⟩
    · intro idx hnot
      exact incNodePtrs_ne pA idx (fun heq ↦ hnot (heq ▸ inSubtree_self u))
    · intro v hv hsub
      have hvu := eq_of_inSubtree_of_depth_eq hv hd_eq hsub
      subst hvu
      rw [incNodePtrs_left pB hv, incNodePtrs_right pB hv, activeCount_succ, hact2]
      exact ⟨by simp [hpBu.1], by simp [hpBu.2]⟩
    · intro idx hnot
      exact incNodePtrs_ne pB idx (fun heq ↦ hnot (heq ▸ inSubtree_self u))
    · intro v hv hsub
      have hvu := eq_of_inSubtree_of_depth_eq hv hd_eq hsub
      subst hvu
      cases ha : nodeActive M_res (bfsDepth v) (bfsOffset v) c with
      | false => simp [prefixLeftBits_succ, prefixRightBits_succ, ha, hRu.1, hRu.2]
      | true =>
        simp only [↓reduceIte, prefixLeftBits_succ, prefixRightBits_succ, ha]
        rw [appendNodeBits_left _ _ _ hv, appendNodeBits_right _ _ _ hv, hRu.1, hRu.2]
        exact ⟨rfl, rfl⟩
    · intro idx hnot
      cases nodeActive M_res (bfsDepth u) (bfsOffset u) c with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        exact appendNodeBits_ne R _ _ idx (fun heq ↦ hnot (heq ▸ inSubtree_self u))
  | succ h ih =>
    intro u hu hh c hact1 hact2 pA pB R hpA hpB hR
    have hu_int : u < 2 ^ d - 1 := by
      have h2 := (bfsDepth_spec u).2
      have hle : 2 ^ (bfsDepth u + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hnotleaf : isLeafNode d (2 * u) = false := isLeafNode_two_mul_eq_false hu_int
    have hL_lt : 2 * u + 1 < numNodes d := left_child_lt_numNodes hu_int
    have hR_lt : 2 * u + 2 < numNodes d := right_child_lt_numNodes hu_int
    have hℓ_lt : bfsDepth u < d := by omega
    have hpAu := hpA u hu (inSubtree_self u)
    have hpBu := hpB u hu (inSubtree_self u)
    have hRu := hR u hu (inSubtree_self u)
    have ⟨hrA1, hrA2⟩ := readBit_buildBRWT M₁ hu c hact1 pA hpAu.1 hpAu.2
    have ⟨hrB1, hrB2⟩ := readBit_buildBRWT M₂ hu c hact2 pB hpBu.1 hpBu.2
    have hchild_branch : ∀ (ch : ℕ), ch < numNodes d →
        bfsDepth ch = bfsDepth u + 1 → InSubtree u ch →
        ∀ (bA bB : Bool),
        bA = nodeActive M₁ (bfsDepth ch) (bfsOffset ch) c →
        bB = nodeActive M₂ (bfsDepth ch) (bfsOffset ch) c →
        ∀ (qA qB : Ptrs d) (Q : HeapBRWT d),
        (∀ v (hv : v < numNodes d), InSubtree ch v →
          qA ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₁ v c.1 ∧
          qA ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M₁ v c.1) →
        (∀ v (hv : v < numNodes d), InSubtree ch v →
          qB ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₂ v c.1 ∧
          qB ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M₂ v c.1) →
        (∀ v (hv : v < numNodes d), InSubtree ch v →
          Q ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = prefixLeftBits M_res v c.1 ∧
          Q ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = prefixRightBits M_res v c.1) →
        let stepRes := dfsChildStep op d A B h bA bB qA qB Q (2 * ch)
        stepRes.1 = nodeActive M_res (bfsDepth ch) (bfsOffset ch) c ∧
        (∀ v (hv : v < numNodes d), InSubtree ch v →
          stepRes.2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₁ v (c.1 + 1) ∧
          stepRes.2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M₁ v (c.1 + 1)) ∧
        (∀ idx : Fin (numBitmaps d), ¬ InSubtree ch (idx.1 / 2) → stepRes.2.1 idx = qA idx) ∧
        (∀ v (hv : v < numNodes d), InSubtree ch v →
          stepRes.2.2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₂ v (c.1 + 1) ∧
          stepRes.2.2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ =
            activeCount M₂ v (c.1 + 1)) ∧
        (∀ idx : Fin (numBitmaps d), ¬ InSubtree ch (idx.1 / 2) → stepRes.2.2.1 idx = qB idx) ∧
        (∀ v (hv : v < numNodes d), InSubtree ch v →
          stepRes.2.2.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ =
            prefixLeftBits M_res v (c.1 + 1) ∧
          stepRes.2.2.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ =
            prefixRightBits M_res v (c.1 + 1)) ∧
        (∀ idx : Fin (numBitmaps d), ¬ InSubtree ch (idx.1 / 2) → stepRes.2.2.2 idx = Q idx) := by
      intro ch hch_lt hd_ch _ bA bB hbA hbB qA qB Q hqA hqB hQ
      have hch_pos : 0 < bfsDepth ch := by omega
      have hch_res_zero : ∀ (h0 : ∀ r : Fin (2 ^ (d + 1)),
          r.1 / 2 ^ (d - bfsDepth ch + 1) = bfsOffset ch → M_res r c = false),
          nodeActive M_res (bfsDepth ch) (bfsOffset ch) c = false := by
        intro h0
        rw [hd_ch, Bool.eq_false_iff, ne_eq, nodeActive_succ_eq_true_iff]
        rintro ⟨r, hrdiv, hrc⟩
        have hfalse := h0 r (by rw [hd_ch]; exact hrdiv)
        rw [hfalse] at hrc
        exact Bool.noConfusion hrc
      have hch_res_agree : ∀ (X : BinMatrix (2 ^ (d + 1)) n)
          (hag : ∀ r : Fin (2 ^ (d + 1)),
            r.1 / 2 ^ (d - bfsDepth ch + 1) = bfsOffset ch → M_res r c = X r c),
          nodeActive M_res (bfsDepth ch) (bfsOffset ch) c =
            nodeActive X (bfsDepth ch) (bfsOffset ch) c := by
        intro X hag
        rw [hd_ch]
        apply Bool.eq_iff_iff.mpr
        rw [nodeActive_succ_eq_true_iff, nodeActive_succ_eq_true_iff]
        constructor <;> rintro ⟨r, hrdiv, hrc⟩
        · exact ⟨r, hrdiv, by rw [← hag r (by rw [hd_ch]; exact hrdiv)]; exact hrc⟩
        · exact ⟨r, hrdiv, by rw [hag r (by rw [hd_ch]; exact hrdiv)]; exact hrc⟩
      dsimp only [dfsChildStep]
      cases bA <;> cases bB
      · have hfa := hbA.symm; have hfb := hbB.symm
        have hres0 : nodeActive M_res (bfsDepth ch) (bfsOffset ch) c = false := by
          apply hch_res_zero
          intro r hr
          rw [hmat_entry, mat_false_on_rowBlock M₁ hch_pos c hfa r hr,
            mat_false_on_rowBlock M₂ hch_pos c hfb r hr]
          cases op <;> rfl
        refine ⟨by simp [hres0], ?_, fun _ _ ↦ rfl, ?_, fun _ _ ↦ rfl, ?_, fun _ _ ↦ rfl⟩
        · intro v hv hsub
          have hfv := nodeActive_false_of_ancestor_false M₁ hsub hv c hfa
          simp [activeCount_succ, hfv, (hqA v hv hsub).1, (hqA v hv hsub).2]
        · intro v hv hsub
          have hfv := nodeActive_false_of_ancestor_false M₂ hsub hv c hfb
          simp [activeCount_succ, hfv, (hqB v hv hsub).1, (hqB v hv hsub).2]
        · intro v hv hsub
          have hfv := nodeActive_false_of_ancestor_false M_res hsub hv c hres0
          simp [prefixLeftBits_succ, prefixRightBits_succ, hfv, (hQ v hv hsub).1, (hQ v hv hsub).2]
      · have hfa := hbA.symm; have htb := hbB.symm
        cases op with
        | inter | diff =>
          have hres0 : nodeActive M_res (bfsDepth ch) (bfsOffset ch) c = false := by
            apply hch_res_zero
            intro r hr
            rw [hmat_entry, mat_false_on_rowBlock M₁ hch_pos c hfa r hr]
            rfl
          have hskip := skipAux_spec M₂ h ch hch_lt (by omega) c htb qB hqB
          refine ⟨by simp [hres0], ?_, fun _ _ ↦ rfl, hskip.1, hskip.2, ?_, fun _ _ ↦ rfl⟩
          · intro v hv hsub
            have hfv := nodeActive_false_of_ancestor_false M₁ hsub hv c hfa
            simp [activeCount_succ, hfv, (hqA v hv hsub).1, (hqA v hv hsub).2]
          · intro v hv hsub
            have hfv := nodeActive_false_of_ancestor_false M_res hsub hv c hres0
            simp [prefixLeftBits_succ, prefixRightBits_succ, hfv, (hQ v hv hsub).1,
              (hQ v hv hsub).2]
        | symmDiff =>
          have hag : ∀ r : Fin (2 ^ (d + 1)),
              r.1 / 2 ^ (d - bfsDepth ch + 1) = bfsOffset ch → M_res r c = M₂ r c := by
            intro r hr
            rw [hmat_entry, mat_false_on_rowBlock M₁ hch_pos c hfa r hr]
            cases M₂ r c <;> rfl
          have hres1 : nodeActive M_res (bfsDepth ch) (bfsOffset ch) c = true := by
            rw [hch_res_agree M₂ hag, htb]
          have hcopy := copyAux_spec M₂ M_res h ch hch_lt (by omega) c htb hag qB Q hqB hQ
          refine ⟨by simp [hres1], ?_, fun _ _ ↦ rfl, hcopy.1, hcopy.2.1, hcopy.2.2.1, hcopy.2.2.2⟩
          · intro v hv hsub
            have hfv := nodeActive_false_of_ancestor_false M₁ hsub hv c hfa
            simp [activeCount_succ, hfv, (hqA v hv hsub).1, (hqA v hv hsub).2]
      · have hta := hbA.symm; have hfb := hbB.symm
        cases op with
        | inter =>
          have hres0 : nodeActive M_res (bfsDepth ch) (bfsOffset ch) c = false := by
            apply hch_res_zero
            intro r hr
            rw [hmat_entry, mat_false_on_rowBlock M₂ hch_pos c hfb r hr]
            cases M₁ r c <;> rfl
          have hskip := skipAux_spec M₁ h ch hch_lt (by omega) c hta qA hqA
          refine ⟨by simp [hres0], hskip.1, hskip.2, ?_, fun _ _ ↦ rfl, ?_, fun _ _ ↦ rfl⟩
          · intro v hv hsub
            have hfv := nodeActive_false_of_ancestor_false M₂ hsub hv c hfb
            simp [activeCount_succ, hfv, (hqB v hv hsub).1, (hqB v hv hsub).2]
          · intro v hv hsub
            have hfv := nodeActive_false_of_ancestor_false M_res hsub hv c hres0
            simp [prefixLeftBits_succ, prefixRightBits_succ, hfv, (hQ v hv hsub).1,
              (hQ v hv hsub).2]
        | diff | symmDiff =>
          have hag : ∀ r : Fin (2 ^ (d + 1)),
              r.1 / 2 ^ (d - bfsDepth ch + 1) = bfsOffset ch → M_res r c = M₁ r c := by
            intro r hr
            rw [hmat_entry, mat_false_on_rowBlock M₂ hch_pos c hfb r hr]
            cases M₁ r c <;> rfl
          have hres1 : nodeActive M_res (bfsDepth ch) (bfsOffset ch) c = true := by
            rw [hch_res_agree M₁ hag, hta]
          have hcopy := copyAux_spec M₁ M_res h ch hch_lt (by omega) c hta hag qA Q hqA hQ
          refine ⟨by simp [hres1], hcopy.1, hcopy.2.1, ?_, fun _ _ ↦ rfl, hcopy.2.2.1, hcopy.2.2.2⟩
          · intro v hv hsub
            have hfv := nodeActive_false_of_ancestor_false M₂ hsub hv c hfb
            simp [activeCount_succ, hfv, (hqB v hv hsub).1, (hqB v hv hsub).2]
      · have hta := hbA.symm; have htb := hbB.symm
        have hrec := ih ch hch_lt (by omega) c hta htb qA qB Q hqA hqB hQ
        have hact_or : (nodeLeftBit M_res (bfsDepth ch) (bfsOffset ch) c ||
            nodeRightBit M_res (bfsDepth ch) (bfsOffset ch) c) =
            nodeActive M_res (bfsDepth ch) (bfsOffset ch) c := by
          rw [hd_ch, nodeActive_succ_eq_or]
        refine ⟨by simpa [hact_or] using hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
          hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩
    have hbA1 : readBit A pA (2 * u) =
        nodeActive M₁ (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c := by
      rw [hrA1, bfsDepth_left, bfsOffset_left, nodeLeftBit_eq_nodeActive_left M₁ hℓ_lt]
    have hbB1 : readBit B pB (2 * u) =
        nodeActive M₂ (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c := by
      rw [hrB1, bfsDepth_left, bfsOffset_left, nodeLeftBit_eq_nodeActive_left M₂ hℓ_lt]
    have hbA2 : readBit A pA (2 * u + 1) =
        nodeActive M₁ (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c := by
      rw [hrA2, bfsDepth_right, bfsOffset_right, nodeRightBit_eq_nodeActive_right M₁ hℓ_lt]
    have hbB2 : readBit B pB (2 * u + 1) =
        nodeActive M₂ (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c := by
      rw [hrB2, bfsDepth_right, bfsOffset_right, nodeRightBit_eq_nodeActive_right M₂ hℓ_lt]
    set Lout := dfsChildStep op d A B h (readBit A pA (2 * u)) (readBit B pB (2 * u))
      pA pB R (2 * (2 * u + 1))
    have hLres := hchild_branch (2 * u + 1) hL_lt (bfsDepth_left u)
      ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inl (inSubtree_self _))))
      (readBit A pA (2 * u)) (readBit B pB (2 * u)) hbA1 hbB1 pA pB R
      (fun v hv hsub ↦ hpA v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inl hsub))))
      (fun v hv hsub ↦ hpB v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inl hsub))))
      (fun v hv hsub ↦ hR v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inl hsub))))
    dsimp only at hLres
    set Rout := dfsChildStep op d A B h (readBit A pA (2 * u + 1)) (readBit B pB (2 * u + 1))
      Lout.2.1 Lout.2.2.1 Lout.2.2.2 (2 * (2 * u + 2))
    have hRres := hchild_branch (2 * u + 2) hR_lt (bfsDepth_right u)
      ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inr (inSubtree_self _))))
      (readBit A pA (2 * u + 1)) (readBit B pB (2 * u + 1)) hbA2 hbB2 Lout.2.1 Lout.2.2.1 Lout.2.2.2
      (fun v hv hsub ↦ by
        have hnotL : ¬ InSubtree (2 * u + 1) v := fun hL ↦
          not_inSubtree_left_and_right u v ⟨hL, hsub⟩
        have h1 := hpA v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inr hsub)))
        exact ⟨by rw [hLres.2.2.1 _ (by simp [hnotL])]; exact h1.1,
               by rw [hLres.2.2.1 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])]
                  exact h1.2⟩)
      (fun v hv hsub ↦ by
        have hnotL : ¬ InSubtree (2 * u + 1) v := fun hL ↦
          not_inSubtree_left_and_right u v ⟨hL, hsub⟩
        have h1 := hpB v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inr hsub)))
        exact ⟨by rw [hLres.2.2.2.2.1 _ (by simp [hnotL])]; exact h1.1,
               by rw [hLres.2.2.2.2.1 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])]
                  exact h1.2⟩)
      (fun v hv hsub ↦ by
        have hnotL : ¬ InSubtree (2 * u + 1) v := fun hL ↦
          not_inSubtree_left_and_right u v ⟨hL, hsub⟩
        have h1 := hR v hv ((inSubtree_iff_eq_or_children u v).mpr (Or.inr (Or.inr hsub)))
        exact ⟨by rw [hLres.2.2.2.2.2.2 _ (by simp [hnotL])]; exact h1.1,
               by rw [hLres.2.2.2.2.2.2 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])]
                  exact h1.2⟩)
    dsimp only at hRres
    have hkl_eq : Lout.1 = nodeLeftBit M_res (bfsDepth u) (bfsOffset u) c := by
      rw [hLres.1, bfsDepth_left, bfsOffset_left, ← nodeLeftBit_eq_nodeActive_left M_res hℓ_lt]
    have hkr_eq : Rout.1 = nodeRightBit M_res (bfsDepth u) (bfsOffset u) c := by
      rw [hRres.1, bfsDepth_right, bfsOffset_right, ← nodeRightBit_eq_nodeActive_right M_res hℓ_lt]
    have hstep_eq : dfsSetOpAux op d A B (h + 1) pA pB true true R (2 * u) =
        (Lout.1 || Rout.1,
         incNodePtrs Rout.2.1 (2 * u),
         incNodePtrs Rout.2.2.1 (2 * u),
         if Lout.1 || Rout.1 || isRootNode (2 * u) then
           appendNodeBits Rout.2.2.2 (2 * u) Lout.1 Rout.1
         else Rout.2.2.2) := by
      simp [dfsSetOpAux, dfsChildStep, hnotleaf, leftChildId_two_mul, rightChildId_two_mul,
        Lout, Rout]
    rw [hstep_eq]
    dsimp only
    rw [hkl_eq, hkr_eq, hor_act u c]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hsub
      rcases (inSubtree_iff_eq_or_children u v).mp hsub with rfl | hL | hR'
      · have hnotL := (not_inSubtree_child_self v).1
        have hnotR := (not_inSubtree_child_self v).2
        have h1 : Rout.2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₁ v c.1 := by
          rw [hRres.2.2.1 _ (by simp [hnotR]), hLres.2.2.1 _ (by simp [hnotL])]; exact hpAu.1
        have h2 : Rout.2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ =
          activeCount M₁ v c.1 := by
          rw [hRres.2.2.1 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotR]),
              hLres.2.2.1 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])]
          exact hpAu.2
        rw [incNodePtrs_left _ hv, incNodePtrs_right _ hv, activeCount_succ, hact1, h1, h2]
        exact ⟨rfl, rfl⟩
      · have hnotR : ¬ InSubtree (2 * u + 2) v := fun hR' ↦
          not_inSubtree_left_and_right u v ⟨hL, hR'⟩
        have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).1 (heq ▸ hL)
        have hv1 := hLres.2.1 v hv hL
        have h2_1 := hRres.2.2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ (by simp [hnotR])
        have h2_2 := hRres.2.2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩
          (by simp [show (2 * v + 1) / 2 = v by omega, hnotR])
        exact ⟨by rw [incNodePtrs_ne _ _ (by dsimp only; omega), h2_1, hv1.1],
               by rw [incNodePtrs_ne _ _ (by dsimp only; omega), h2_2, hv1.2]⟩
      · have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).2 (heq ▸ hR')
        have hv2 := hRres.2.1 v hv hR'
        exact ⟨by rw [incNodePtrs_ne _ _ (by dsimp only; omega)]; exact hv2.1,
               by rw [incNodePtrs_ne _ _ (by dsimp only; omega)]; exact hv2.2⟩
    · intro idx hnot
      have hne : idx.1 / 2 ≠ u := fun heq ↦ hnot (heq ▸ inSubtree_self u)
      have hnotL : ¬ InSubtree (2 * u + 1) (idx.1 / 2) := fun hL ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inl hL)))
      have hnotR : ¬ InSubtree (2 * u + 2) (idx.1 / 2) := fun hR' ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inr hR')))
      rw [incNodePtrs_ne _ idx hne, hRres.2.2.1 idx hnotR, hLres.2.2.1 idx hnotL]
    · intro v hv hsub
      rcases (inSubtree_iff_eq_or_children u v).mp hsub with rfl | hL | hR'
      · have hnotL := (not_inSubtree_child_self v).1
        have hnotR := (not_inSubtree_child_self v).2
        have h1 : Rout.2.2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₂ v c.1 := by
          rw [hRres.2.2.2.2.1 _ (by simp [hnotR]),
            hLres.2.2.2.2.1 _ (by simp [hnotL])]; exact hpBu.1
        have h2 : Rout.2.2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ =
            activeCount M₂ v c.1 := by
          rw [hRres.2.2.2.2.1 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotR]),
              hLres.2.2.2.2.1 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])]
          exact hpBu.2
        rw [incNodePtrs_left _ hv, incNodePtrs_right _ hv, activeCount_succ, hact2, h1, h2]
        exact ⟨rfl, rfl⟩
      · have hnotR : ¬ InSubtree (2 * u + 2) v := fun hR' ↦
          not_inSubtree_left_and_right u v ⟨hL, hR'⟩
        have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).1 (heq ▸ hL)
        have hv1 := hLres.2.2.2.1 v hv hL
        have h2_1 := hRres.2.2.2.2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ (by simp [hnotR])
        have h2_2 := hRres.2.2.2.2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩
          (by simp [show (2 * v + 1) / 2 = v by omega, hnotR])
        exact ⟨by rw [incNodePtrs_ne _ _ (by dsimp only; omega), h2_1, hv1.1],
               by rw [incNodePtrs_ne _ _ (by dsimp only; omega), h2_2, hv1.2]⟩
      · have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).2 (heq ▸ hR')
        have hv2 := hRres.2.2.2.1 v hv hR'
        exact ⟨by rw [incNodePtrs_ne _ _ (by dsimp only; omega)]; exact hv2.1,
               by rw [incNodePtrs_ne _ _ (by dsimp only; omega)]; exact hv2.2⟩
    · intro idx hnot
      have hne : idx.1 / 2 ≠ u := fun heq ↦ hnot (heq ▸ inSubtree_self u)
      have hnotL : ¬ InSubtree (2 * u + 1) (idx.1 / 2) := fun hL ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inl hL)))
      have hnotR : ¬ InSubtree (2 * u + 2) (idx.1 / 2) := fun hR' ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inr hR')))
      rw [incNodePtrs_ne _ idx hne, hRres.2.2.2.2.1 idx hnotR, hLres.2.2.2.2.1 idx hnotL]
    · intro v hv hsub
      rcases (inSubtree_iff_eq_or_children u v).mp hsub with rfl | hL | hR'
      · have hnotL := (not_inSubtree_child_self v).1
        have hnotR := (not_inSubtree_child_self v).2
        have h1 : Rout.2.2.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ =
            prefixLeftBits M_res v c.1 := by
          rw [hRres.2.2.2.2.2.2 _ (by simp [hnotR]), hLres.2.2.2.2.2.2 _ (by simp [hnotL])]
          exact hRu.1
        have h2 : Rout.2.2.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ =
            prefixRightBits M_res v c.1 := by
          rw [hRres.2.2.2.2.2.2 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotR]),
              hLres.2.2.2.2.2.2 _ (by simp [show (2 * v + 1) / 2 = v by omega, hnotL])]
          exact hRu.2
        cases ha : nodeActive M_res (bfsDepth v) (bfsOffset v) c with
        | false => simp [prefixLeftBits_succ, prefixRightBits_succ, ha, h1, h2]
        | true =>
          simp only [↓reduceIte, prefixLeftBits_succ, prefixRightBits_succ, ha]
          rw [appendNodeBits_left _ _ _ hv, appendNodeBits_right _ _ _ hv, h1, h2]
          exact ⟨rfl, rfl⟩
      · have hnotR : ¬ InSubtree (2 * u + 2) v := fun hR' ↦
          not_inSubtree_left_and_right u v ⟨hL, hR'⟩
        have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).1 (heq ▸ hL)
        have hv1 := hLres.2.2.2.2.2.1 v hv hL
        have h2_1 := hRres.2.2.2.2.2.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ (by simp [hnotR])
        have h2_2 := hRres.2.2.2.2.2.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩
          (by simp [show (2 * v + 1) / 2 = v by omega, hnotR])
        cases nodeActive M_res (bfsDepth u) (bfsOffset u) c with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨by rw [h2_1, hv1.1], by rw [h2_2, hv1.2]⟩
        | true =>
          simp only [↓reduceIte]
          exact ⟨by rw [appendNodeBits_ne _ _ _ _ (by dsimp only; omega), h2_1, hv1.1],
                 by rw [appendNodeBits_ne _ _ _ _ (by dsimp only; omega), h2_2, hv1.2]⟩
      · have hne : v ≠ u := fun heq ↦ (not_inSubtree_child_self u).2 (heq ▸ hR')
        have hv2 := hRres.2.2.2.2.2.1 v hv hR'
        cases nodeActive M_res (bfsDepth u) (bfsOffset u) c with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hv2
        | true =>
          simp only [↓reduceIte]
          exact ⟨by rw [appendNodeBits_ne _ _ _ _ (by dsimp only; omega)]; exact hv2.1,
                 by rw [appendNodeBits_ne _ _ _ _ (by dsimp only; omega)]; exact hv2.2⟩
    · intro idx hnot
      have hne : idx.1 / 2 ≠ u := fun heq ↦ hnot (heq ▸ inSubtree_self u)
      have hnotL : ¬ InSubtree (2 * u + 1) (idx.1 / 2) := fun hL ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inl hL)))
      have hnotR : ¬ InSubtree (2 * u + 2) (idx.1 / 2) := fun hR' ↦
        hnot ((inSubtree_iff_eq_or_children u _).mpr (Or.inr (Or.inr hR')))
      cases nodeActive M_res (bfsDepth u) (bfsOffset u) c with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hRres.2.2.2.2.2.2 idx hnotR, hLres.2.2.2.2.2.2 idx hnotL]
      | true =>
        simp only [↓reduceIte]
        rw [appendNodeBits_ne _ _ _ idx hne, hRres.2.2.2.2.2.2 idx hnotR,
          hLres.2.2.2.2.2.2 idx hnotL]

/-- Unified correctness theorem for all three depth-first BRWT set operations
(`Intersect`, `Difference`, `SymmDiff`): bit-for-bit equality with
`toHeapBitmaps (buildBRWT ...)`. -/
theorem dfsSetOpBRWT_correct (op : SetOpKind) {d n : ℕ} (M₁ M₂ : BinMatrix (2 ^ (d + 1)) n) :
    dfsSetOpBRWT op d n (toHeapBitmaps (buildBRWT M₁)) (toHeapBitmaps (buildBRWT M₂)) =
      toHeapBitmaps (buildBRWT (matApplyOp op M₁ M₂)) := by
  set M_res := matApplyOp op M₁ M₂
  set A := toHeapBitmaps (buildBRWT M₁)
  set B := toHeapBitmaps (buildBRWT M₂)
  have hloop : ∀ (m : ℕ), m ≤ n →
      let out := dfsSetOpLoop op d A B m (initPointersBRWT d) (initPointersBRWT d) (emptyHeapBRWT d)
      (∀ v (hv : v < numNodes d),
        out.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₁ v m ∧
        out.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M₁ v m) ∧
      (∀ v (hv : v < numNodes d),
        out.2.1 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = activeCount M₂ v m ∧
        out.2.1 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = activeCount M₂ v m) ∧
      (∀ v (hv : v < numNodes d),
        out.2.2 ⟨2 * v, two_mul_lt_numBitmaps hv⟩ = prefixLeftBits M_res v m ∧
        out.2.2 ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ = prefixRightBits M_res v m) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ _ ↦ ⟨by simp [dfsSetOpLoop], by simp [dfsSetOpLoop]⟩,
              fun _ _ ↦ ⟨by simp [dfsSetOpLoop], by simp [dfsSetOpLoop]⟩,
              fun _ _ ↦ ⟨by simp [dfsSetOpLoop], by simp [dfsSetOpLoop]⟩⟩
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have h0_lt : 0 < numNodes d := numNodes_pos d
      set prev := dfsSetOpLoop op d A B m (initPointersBRWT d) (initPointersBRWT d)
        (emptyHeapBRWT d)
      have hrec := dfsSetOpAux_spec op M₁ M₂ d 0 h0_lt (by rw [bfsDepth_zero]; omega) ⟨m, by omega⟩
        (by rw [bfsDepth_zero]; exact nodeActive_zero M₁ _ _)
        (by rw [bfsDepth_zero]; exact nodeActive_zero M₂ _ _)
        prev.1 prev.2.1 prev.2.2
        (fun v hv _ ↦ hprev.1 v hv)
        (fun v hv _ ↦ hprev.2.1 v hv)
        (fun v hv _ ↦ hprev.2.2 v hv)
      simp only [dfsSetOpLoop]
      exact ⟨fun v hv ↦ hrec.2.1 v hv (inSubtree_root v),
             fun v hv ↦ hrec.2.2.2.1 v hv (inSubtree_root v),
             fun v hv ↦ hrec.2.2.2.2.2.1 v hv (inSubtree_root v)⟩
  have hfin := (hloop n (le_refl n)).2.2
  funext idx
  set v := idx.1 / 2
  have hv : v < numNodes d := lt_numNodes_of_lt_numBitmaps idx.2
  have hnode := bfsNodes_getElem_eq_levelNodes (buildBRWT M_res) hv
  rw [levelNodes_buildBRWT_getElem M_res (bfsDepth_le hv) (bfsOffset_lt v)] at hnode
  by_cases hmod : idx.1 % 2 = 0
  · have hidx : idx = ⟨2 * v, two_mul_lt_numBitmaps hv⟩ := by
      ext; dsimp only [v]; omega
    rw [hidx, dfsSetOpBRWT, (hfin v hv).1, toHeapBitmaps_even _ hv, hnode, prefixLeftBits_self]
  · have hidx : idx = ⟨2 * v + 1, two_mul_add_one_lt_numBitmaps hv⟩ := by
      ext; dsimp only [v]; omega
    rw [hidx, dfsSetOpBRWT, (hfin v hv).2, toHeapBitmaps_odd _ hv, hnode, prefixRightBits_self]

/-- Exact correctness of Algorithms 2 & 3 (`IntersectBRWT`, `main.tex:360-439`). -/
theorem intersectBRWT_correct {d n : ℕ} (M₁ M₂ : BinMatrix (2 ^ (d + 1)) n) :
    intersectBRWT d n (toHeapBitmaps (buildBRWT M₁)) (toHeapBitmaps (buildBRWT M₂)) =
      toHeapBitmaps (buildBRWT (BinMatrix.matInter M₁ M₂)) :=
  dfsSetOpBRWT_correct .inter M₁ M₂

/-- Exact correctness of repaired Table 1 `DifferenceBRWT` (`main.tex:489-511`). -/
theorem differenceBRWT_correct {d n : ℕ} (M₁ M₂ : BinMatrix (2 ^ (d + 1)) n) :
    differenceBRWT d n (toHeapBitmaps (buildBRWT M₁)) (toHeapBitmaps (buildBRWT M₂)) =
      toHeapBitmaps (buildBRWT (BinMatrix.matDiff M₁ M₂)) :=
  dfsSetOpBRWT_correct .diff M₁ M₂

/-- Exact correctness of repaired Table 1 `SymmDiffBRWT` (`main.tex:513-539`). -/
theorem symmDiffBRWT_correct {d n : ℕ} (M₁ M₂ : BinMatrix (2 ^ (d + 1)) n) :
    symmDiffBRWT d n (toHeapBitmaps (buildBRWT M₁)) (toHeapBitmaps (buildBRWT M₂)) =
      toHeapBitmaps (buildBRWT (BinMatrix.matSymmDiff M₁ M₂)) :=
  dfsSetOpBRWT_correct .symmDiff M₁ M₂

end Papers.arxiv_2002_09041
