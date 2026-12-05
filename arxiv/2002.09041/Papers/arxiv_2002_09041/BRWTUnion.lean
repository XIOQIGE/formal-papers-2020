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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2002_09041.BRWTQueries

import Mathlib.Tactic.Positivity

/-!
# Algorithm 1: Breadth-First Union over Flat BRWT Bitmaps (`UnionBRWT`)

This module formalizes Algorithm 1 (`UnionBRWT`, `main.tex:265-314`),
which computes the union of two binary relations directly over their level-order flat BRWT bitmaps
using two FIFO queues `Q_l` and `Q_r` of flag pairs `(f_A, f_B)`.

## Main definitions

- `UnionState`: machine state `(useQl, pA, pB, ql, qr, out)` of Algorithm 1.
- `unionInnerLeft`, `unionInnerRight`, `unionOuterStep`, `unionWhileLoop`: exact functional model
  of Algorithm 1's inner and outer loops parameterized by `checkLeafOnDelim : Bool`.
- `unionBRWTLiteral`: literal model of Algorithm 1 retaining line 38's post-increment
  `(!isLeaf(pA) ∨ !isLeaf(pB))` delimiter guard (`main.tex:307`).
- `unionBRWT`: repaired Algorithm 1 replacing line 38's guard with `children > 0` alone (since
  `children > 0` already implies internal-node children were enqueued on line 21) and initializing
  `numOfObjects` root pairs `0 ..< numOfObjects`.

## Main results

- `unionBRWTLiteral_underflows_on_valid_brwt`: concrete counterexample on valid height-1 BRWTs
  (4 rows, 2 columns) showing that literal line 38 drops the final `(false, false)` delimiter
  when `pA` and `pB` cross the internal-bit boundary, causing `Q_l.Remove()` on line 34 to
  underflow an empty queue (documented in `README.md` `## Formalization Notes`).
- `unionBRWT_correct`: full bit-for-bit correctness, queue-safety, and termination theorem proving
  `unionBRWT` on two valid flat BFS BRWT bitmaps equals
  `some (flattenBFS (buildBRWT (BinMatrix.matUnion M₁ M₂)))`
  for all heights `d`, widths `n`, and matrices `M₁, M₂ : BinMatrix (2 ^ (d + 1)) n`.
-/

public section

namespace Papers.arxiv_2002_09041

/-! ### Machine State and Exact Step Semantics of Algorithm 1 (`UnionBRWT`) -/

/-- State of the two-queue BFS traversal in Algorithm 1 (`main.tex:270-310`). -/
@[ext] structure UnionState where
  /-- Whether the current outer iteration reads from `Q_l` (`b_l`) or `Q_r` (`b_r`). -/
  useQl : Bool
  /-- Current read cursor in flat bitmap `A`. -/
  pA : ℕ
  /-- Current read cursor in flat bitmap `B`. -/
  pB : ℕ
  /-- Primary BFS queue `Q_l` (front = head of list). -/
  ql : List (Bool × Bool)
  /-- Secondary queue `Q_r` holding flags for the `b_r` half of the current node. -/
  qr : List (Bool × Bool)
  /-- Accumulated flat BFS output bitmap `R`. -/
  out : List Bool
  deriving DecidableEq, Repr

/-- One inner-loop pass for `useQ_l = true` (`main.tex:282-305`): consumes flags `(fA, fB)` from
`ql` until encountering the `(false, false)` delimiter, recording each flag in `qr`, emitting
`bA || bB`, enqueuing child flags onto `ql`, and advancing `pA`/`pB`. Returns `none` if `ql`
underflows before a `(false, false)` delimiter is reached. -/
def unionInnerLeft (A : List Bool) (intA : ℕ) (B : List Bool) (intB : ℕ)
    (fuel : ℕ) (fA fB : Bool) (pA pB children : ℕ)
    (ql qr : List (Bool × Bool)) (out : List Bool) :
    Option (ℕ × ℕ × ℕ × List (Bool × Bool) × List (Bool × Bool) × List Bool) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if fA || fB then
      let qr' := qr ++ [(fA, fB)]
      let bA := fA && A.getD pA false
      let bB := fB && B.getD pB false
      let enq := (bA || bB) && (decide (pA < intA) || decide (pB < intB))
      let ql' := if enq then ql ++ [(bA, bB)] else ql
      let children' := if enq then children + 1 else children
      let out' := out ++ [bA || bB]
      let pA' := if fA then pA + 1 else pA
      let pB' := if fB then pB + 1 else pB
      match ql' with
      | [] => none
      | (fA', fB') :: ql'' =>
        unionInnerLeft A intA B intB fuel' fA' fB' pA' pB' children' ql'' qr' out'
    else
      some (pA, pB, children, ql, qr, out)

/-- One inner-loop pass for `useQ_l = false` (`main.tex:282-305`): drains `qr` in FIFO order,
emitting `bA || bB`, enqueuing child flags onto `ql`, and advancing `pA`/`pB`. -/
def unionInnerRight (A : List Bool) (intA : ℕ) (B : List Bool) (intB : ℕ)
    (pA pB children : ℕ) (ql : List (Bool × Bool)) :
    List (Bool × Bool) → List Bool →
      (ℕ × ℕ × ℕ × List (Bool × Bool) × List Bool)
  | [], out => (pA, pB, children, ql, out)
  | (fA, fB) :: qrRest, out =>
      let bA := fA && A.getD pA false
      let bB := fB && B.getD pB false
      let enq := (bA || bB) && (decide (pA < intA) || decide (pB < intB))
      let ql' := if enq then ql ++ [(bA, bB)] else ql
      let children' := if enq then children + 1 else children
      let out' := out ++ [bA || bB]
      let pA' := if fA then pA + 1 else pA
      let pB' := if fB then pB + 1 else pB
      unionInnerRight A intA B intB pA' pB' children' ql' qrRest out'

/-- One outer-loop iteration of Algorithm 1 (`main.tex:278-309`). When `checkLeafOnDelim = true`,
line 38 checks `(!isLeaf(pA) ∨ !isLeaf(pB)) ∧ children > 0` verbatim; when `false`, line 38 checks
`children > 0` alone. -/
def unionOuterStep (checkLeafOnDelim : Bool) (A : List Bool) (intA : ℕ)
    (B : List Bool) (intB : ℕ) (st : UnionState) : Option UnionState :=
  if st.useQl then
    match st.ql with
    | [] => none
    | (fA, fB) :: qlRest =>
      match unionInnerLeft A intA B intB (qlRest.length + 2) fA fB st.pA st.pB 0 qlRest st.qr
          st.out with
      | none => none
      | some (pA', pB', children, ql', qr', out') =>
        let pushDelim :=
          if checkLeafOnDelim then
            (decide (pA' < intA) || decide (pB' < intB)) && decide (0 < children)
          else
            decide (0 < children)
        let ql'' := if pushDelim then ql' ++ [(false, false)] else ql'
        some ⟨false, pA', pB', ql'', qr', out'⟩
  else
    let (pA', pB', children, ql', out') :=
      unionInnerRight A intA B intB st.pA st.pB 0 st.ql st.qr st.out
    let pushDelim :=
      if checkLeafOnDelim then
        (decide (pA' < intA) || decide (pB' < intB)) && decide (0 < children)
      else
        decide (0 < children)
    let ql'' := if pushDelim then ql' ++ [(false, false)] else ql'
    some ⟨true, pA', pB', ql'', [], out'⟩

/-- Outer `while pA < |A| ∨ pB < |B|` loop of Algorithm 1 (`main.tex:277-310`). Returns `none` on
either queue underflow or fuel exhaustion. -/
def unionWhileLoop (checkLeafOnDelim : Bool) (A : List Bool) (intA : ℕ)
    (B : List Bool) (intB : ℕ) : ℕ → UnionState → Option (List Bool)
  | 0, st =>
      if st.pA < A.length || st.pB < B.length then none else some st.out
  | fuel + 1, st =>
      if st.pA < A.length || st.pB < B.length then
        match unionOuterStep checkLeafOnDelim A intA B intB st with
        | none => none
        | some st' => unionWhileLoop checkLeafOnDelim A intA B intB fuel st'
      else
        some st.out

/-- Initial state of Algorithm 1 for `numOfObjects = n` (`main.tex:270-276`):
`Q_l = [<1, 1> × n, <0, 0>]`, `Q_r = []`, `useQ_l = true`, `pA = pB = 0`, `R = []`. -/
def unionInitState (n : ℕ) : UnionState :=
  ⟨true, 0, 0, List.replicate n (true, true) ++ [(false, false)], [], []⟩

/-- Literal model of Algorithm 1 (`main.tex:265-314`) keeping line 38's post-increment
`(!isLeaf(pA) ∨ !isLeaf(pB)) ∧ children > 0` check. -/
def unionBRWTLiteral (n : ℕ) (A : List Bool) (intA : ℕ) (B : List Bool) (intB : ℕ) :
    Option (List Bool) :=
  unionWhileLoop true A intA B intB (A.length + B.length) (unionInitState n)

/-- Repaired Algorithm 1 (`UnionBRWT`, `main.tex:265-314`): drops the redundant post-increment
`!isLeaf` guard on line 38 so any `children > 0` enqueues the `(false, false)` delimiter. -/
def unionBRWT (n : ℕ) (A : List Bool) (intA : ℕ) (B : List Bool) (intB : ℕ) :
    Option (List Bool) :=
  unionWhileLoop false A intA B intB (A.length + B.length) (unionInitState n)

/-! ### Formalization Note Counterexample: Line 38 of Literal `UnionBRWT` (`main.tex:307`) -/

/-- Counterexample to the literal line 38 guard `(!isLeaf(pA) ∨ !isLeaf(pB)) ∧ children > 0` of
Algorithm 1 (`main.tex:307`): on two valid height-1 BRWTs (4 rows, 2 objects) where the bottom half
of the root is non-empty, `pA` and `pB` cross `internalBitCount` during the root's `b_r` pass, so
line 38 omits the `(false, false)` delimiter for the final leaf and `Q_l.Remove()` on line 34
underflows an empty queue (returning `none` for every fuel bound). -/
theorem unionBRWTLiteral_underflows_on_valid_brwt :
    ∃ (t₁ t₂ : BRWTTree 1),
      t₁.IsValid ∧ t₂.IsValid ∧ t₁.width = 2 ∧ t₂.width = 2 ∧
      (∀ fuel, unionWhileLoop true (flattenBFS t₁) (internalBitCount t₁)
        (flattenBFS t₂) (internalBitCount t₂) fuel (unionInitState 2) = none) ∧
      unionBRWTLiteral 2 (flattenBFS t₁) (internalBitCount t₁)
        (flattenBFS t₂) (internalBitCount t₂) = none := by
  let t₁ : BRWTTree 1 :=
    .node [true, false] [false, true] (.leaf [true] [false]) (.leaf [true] [false])
  let t₂ : BRWTTree 1 :=
    .node [true, false] [false, false] (.leaf [false] [true]) (.leaf [] [])
  have h1 : t₁.IsValid := by
    rw [BRWTTree.isValid_node_iff]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by
        have : j = 0 := by simp at hj; omega
        subst this; rfl⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by
        have : j = 0 := by simp at hj; omega
        subst this; rfl⟩
  have h2 : t₂.IsValid := by
    rw [BRWTTree.isValid_node_iff]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by
        have : j = 0 := by simp at hj; omega
        subst this; rfl⟩
    · rw [BRWTTree.isValidNonRoot_leaf_iff]
      exact ⟨rfl, fun j hj _ ↦ by simp at hj⟩
  have hf1 : flattenBFS t₁ = [true, false, false, true, true, false, true, false] := by
    simp [flattenBFS_eq_flatMap, bfsNodes_eq_flatMap, List.range_succ, levelNodes_zero,
      levelNodes_node_succ, t₁]
  have hf2 : flattenBFS t₂ = [true, false, false, false, false, true] := by
    simp [flattenBFS_eq_flatMap, bfsNodes_eq_flatMap, List.range_succ, levelNodes_zero,
      levelNodes_node_succ, t₂]
  have hi1 : internalBitCount t₁ = 4 := by
    simp [internalBitCount_eq, List.range_succ, levelNodes_zero, t₁]
  have hi2 : internalBitCount t₂ = 4 := by
    simp [internalBitCount_eq, List.range_succ, levelNodes_zero, t₂]
  have hall : ∀ fuel, unionWhileLoop true (flattenBFS t₁) (internalBitCount t₁)
      (flattenBFS t₂) (internalBitCount t₂) fuel (unionInitState 2) = none := by
    intro fuel
    rw [hf1, hf2, hi1, hi2]
    rcases fuel with _ | _ | _ | _ | _ | fuel
    · decide
    · decide
    · decide
    · decide
    · decide
    · simp [unionWhileLoop, unionOuterStep, unionInnerLeft, unionInnerRight, unionInitState]
  exact ⟨t₁, t₂, h1, h2, rfl, rfl, hall, hall _⟩

/-! ### Exact Correctness Proof of Repaired Algorithm 1 (`unionBRWT`) -/

private theorem nodeActive_matUnion {d n : ℕ} (M₁ M₂ : BinMatrix (2 ^ (d + 1)) n)
    (ℓ j : ℕ) (c : Fin n) :
    nodeActive (BinMatrix.matUnion M₁ M₂) ℓ j c =
      (nodeActive M₁ ℓ j c || nodeActive M₂ ℓ j c) := by
  cases ℓ with
  | zero => simp
  | succ ℓ =>
    apply Bool.eq_iff_iff.mpr
    rw [nodeActive_succ_eq_true_iff, Bool.or_eq_true,
      nodeActive_succ_eq_true_iff, nodeActive_succ_eq_true_iff]
    constructor
    · rintro ⟨r, hdiv, hr⟩
      simp only [BinMatrix.matUnion_apply, Bool.or_eq_true] at hr
      rcases hr with h1 | h2
      · exact Or.inl ⟨r, hdiv, h1⟩
      · exact Or.inr ⟨r, hdiv, h2⟩
    · rintro (⟨r, hdiv, hr⟩ | ⟨r, hdiv, hr⟩)
      · exact ⟨r, hdiv, by simp [hr]⟩
      · exact ⟨r, hdiv, by simp [hr]⟩

private theorem nodeLeftBit_matUnion {d n : ℕ} (M₁ M₂ : BinMatrix (2 ^ (d + 1)) n)
    (ℓ j : ℕ) (c : Fin n) :
    nodeLeftBit (BinMatrix.matUnion M₁ M₂) ℓ j c =
      (nodeLeftBit M₁ ℓ j c || nodeLeftBit M₂ ℓ j c) := by
  apply Bool.eq_iff_iff.mpr
  rw [nodeLeftBit_eq_true_iff, Bool.or_eq_true,
    nodeLeftBit_eq_true_iff, nodeLeftBit_eq_true_iff]
  constructor
  · rintro ⟨r, hdiv, hr⟩
    simp only [BinMatrix.matUnion_apply, Bool.or_eq_true] at hr
    rcases hr with h1 | h2
    · exact Or.inl ⟨r, hdiv, h1⟩
    · exact Or.inr ⟨r, hdiv, h2⟩
  · rintro (⟨r, hdiv, hr⟩ | ⟨r, hdiv, hr⟩)
    · exact ⟨r, hdiv, by simp [hr]⟩
    · exact ⟨r, hdiv, by simp [hr]⟩

private theorem nodeRightBit_matUnion {d n : ℕ} (M₁ M₂ : BinMatrix (2 ^ (d + 1)) n)
    (ℓ j : ℕ) (c : Fin n) :
    nodeRightBit (BinMatrix.matUnion M₁ M₂) ℓ j c =
      (nodeRightBit M₁ ℓ j c || nodeRightBit M₂ ℓ j c) := by
  apply Bool.eq_iff_iff.mpr
  rw [nodeRightBit_eq_true_iff, Bool.or_eq_true,
    nodeRightBit_eq_true_iff, nodeRightBit_eq_true_iff]
  constructor
  · rintro ⟨r, hdiv, hr⟩
    simp only [BinMatrix.matUnion_apply, Bool.or_eq_true] at hr
    rcases hr with h1 | h2
    · exact Or.inl ⟨r, hdiv, h1⟩
    · exact Or.inr ⟨r, hdiv, h2⟩
  · rintro (⟨r, hdiv, hr⟩ | ⟨r, hdiv, hr⟩)
    · exact ⟨r, hdiv, by simp [hr]⟩
    · exact ⟨r, hdiv, by simp [hr]⟩

/-- Depth `ℓ` of BFS node index `u < numNodes d`. -/
def bfsDepth (u : ℕ) : ℕ :=
  Nat.log 2 (u + 1)

/-- Horizontal offset `j` of BFS node index `u < numNodes d` within level `bfsDepth u`. -/
def bfsOffset (u : ℕ) : ℕ :=
  u + 1 - 2 ^ bfsDepth u

/-- Depth bounds for `bfsDepth u`. -/
theorem bfsDepth_spec (u : ℕ) :
    2 ^ bfsDepth u ≤ u + 1 ∧ u + 1 < 2 ^ (bfsDepth u + 1) := by
  have hne : u + 1 ≠ 0 := Nat.succ_ne_zero u
  exact ⟨Nat.pow_log_le_self 2 hne, Nat.lt_pow_succ_log_self (by omega) (u + 1)⟩

/-- Any BFS index `u < numNodes d` has `bfsDepth u ≤ d`. -/
theorem bfsDepth_le {d u : ℕ} (hu : u < numNodes d) : bfsDepth u ≤ d := by
  have h1 := (bfsDepth_spec u).1
  have hnn := numNodes_succ_eq d
  have hlt : 2 ^ bfsDepth u < 2 ^ (d + 1) := by omega
  have hlog : bfsDepth u < d + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

/-- Horizontal offset `bfsOffset u` is strictly less than `2 ^ bfsDepth u`. -/
theorem bfsOffset_lt (u : ℕ) : bfsOffset u < 2 ^ bfsDepth u := by
  have ⟨h1, h2⟩ := bfsDepth_spec u
  have hpow : 2 ^ (bfsDepth u + 1) = 2 ^ bfsDepth u * 2 := Nat.pow_succ 2 (bfsDepth u)
  simp only [bfsOffset]
  omega

/-- Recovering `u` from `bfsDepth u` and `bfsOffset u`. -/
theorem bfsIndex_eq (u : ℕ) : (2 ^ bfsDepth u - 1) + bfsOffset u = u := by
  have h1 := (bfsDepth_spec u).1
  have hpos : 1 ≤ 2 ^ bfsDepth u := Nat.one_le_two_pow
  simp only [bfsOffset]
  omega

/-- Left child heap index `2 * u + 1` has depth `bfsDepth u + 1`. -/
theorem bfsDepth_left (u : ℕ) : bfsDepth (2 * u + 1) = bfsDepth u + 1 := by
  have ⟨h1, h2⟩ := bfsDepth_spec u
  have hpow1 : 2 ^ (bfsDepth u + 1) = 2 ^ bfsDepth u * 2 := Nat.pow_succ 2 (bfsDepth u)
  have hpow2 : 2 ^ (bfsDepth u + 2) = 2 ^ (bfsDepth u + 1) * 2 := Nat.pow_succ 2 (bfsDepth u + 1)
  have hle : 2 ^ (bfsDepth u + 1) ≤ (2 * u + 1) + 1 := by omega
  have hlt : (2 * u + 1) + 1 < 2 ^ (bfsDepth u + 1 + 1) := by omega
  exact Nat.log_eq_of_pow_le_of_lt_pow hle hlt

/-- Right child heap index `2 * u + 2` has depth `bfsDepth u + 1`. -/
theorem bfsDepth_right (u : ℕ) : bfsDepth (2 * u + 2) = bfsDepth u + 1 := by
  have ⟨h1, h2⟩ := bfsDepth_spec u
  have hpow1 : 2 ^ (bfsDepth u + 1) = 2 ^ bfsDepth u * 2 := Nat.pow_succ 2 (bfsDepth u)
  have hpow2 : 2 ^ (bfsDepth u + 2) = 2 ^ (bfsDepth u + 1) * 2 := Nat.pow_succ 2 (bfsDepth u + 1)
  have hle : 2 ^ (bfsDepth u + 1) ≤ (2 * u + 2) + 1 := by omega
  have hlt : (2 * u + 2) + 1 < 2 ^ (bfsDepth u + 1 + 1) := by omega
  exact Nat.log_eq_of_pow_le_of_lt_pow hle hlt

/-- Left child heap index `2 * u + 1` has horizontal offset `2 * bfsOffset u`. -/
theorem bfsOffset_left (u : ℕ) : bfsOffset (2 * u + 1) = 2 * bfsOffset u := by
  have h1 := (bfsDepth_spec u).1
  have hpow : 2 ^ (bfsDepth u + 1) = 2 ^ bfsDepth u * 2 := Nat.pow_succ 2 (bfsDepth u)
  simp only [bfsOffset, bfsDepth_left]
  omega

/-- Right child heap index `2 * u + 2` has horizontal offset `2 * bfsOffset u + 1`. -/
theorem bfsOffset_right (u : ℕ) : bfsOffset (2 * u + 2) = 2 * bfsOffset u + 1 := by
  have h1 := (bfsDepth_spec u).1
  have hpow : 2 ^ (bfsDepth u + 1) = 2 ^ bfsDepth u * 2 := Nat.pow_succ 2 (bfsDepth u)
  simp only [bfsOffset, bfsDepth_right]
  omega

private theorem flatMap_range_length_levelNodes {d : ℕ} (t : BRWTTree d) {k : ℕ}
    (hk : k ≤ d + 1) : ((List.range k).flatMap (levelNodes t)).length = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega),
      List.flatMap_singleton, length_levelNodes t (by omega), Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Indexing `bfsNodes t` at BFS index `u < numNodes d` yields
`(levelNodes t (bfsDepth u))[bfsOffset u]`. -/
theorem bfsNodes_getElem_eq_levelNodes {d : ℕ} (t : BRWTTree d) {u : ℕ} (hu : u < numNodes d) :
    (bfsNodes t)[u]'(by rw [length_bfsNodes]; exact hu) =
      (levelNodes t (bfsDepth u))[bfsOffset u]'(by
        rw [length_levelNodes t (bfsDepth_le hu)]; exact bfsOffset_lt u) := by
  have hℓ : bfsDepth u ≤ d := bfsDepth_le hu
  have hsplit : List.range (d + 1) =
      List.range (bfsDepth u) ++ [bfsDepth u] ++
        (List.range (d - bfsDepth u)).map (· + (bfsDepth u + 1)) := by
    have h1 : List.range (bfsDepth u + 1) = List.range (bfsDepth u) ++ [bfsDepth u] :=
      List.range_succ
    rw [← h1]
    have h2 : d + 1 = (bfsDepth u + 1) + (d - bfsDepth u) := by omega
    conv_lhs => rw [h2]
    rw [List.range_add]
    congr 1
    apply List.map_congr_left
    intro x _
    omega
  have hlen_pre : ((List.range (bfsDepth u)).flatMap (levelNodes t)).length =
      2 ^ bfsDepth u - 1 := flatMap_range_length_levelNodes t (by omega)
  have hlen_mid : (levelNodes t (bfsDepth u)).length = 2 ^ bfsDepth u :=
    length_levelNodes t hℓ
  have hge : 2 ^ bfsDepth u - 1 ≤ u := by
    have := (bfsDepth_spec u).1
    omega
  have hlt : u - (2 ^ bfsDepth u - 1) < 2 ^ bfsDepth u := by
    have := bfsOffset_lt u
    have := bfsIndex_eq u
    omega
  have heq_list : bfsNodes t =
      ((List.range (bfsDepth u)).flatMap (levelNodes t) ++ levelNodes t (bfsDepth u)) ++
        ((List.range (d - bfsDepth u)).map (· + (bfsDepth u + 1))).flatMap (levelNodes t) := by
    rw [bfsNodes_eq_flatMap, hsplit, List.flatMap_append, List.flatMap_append,
      List.flatMap_singleton]
  have hstep : ∀ (L₁ L₂ : List (List Bool × List Bool)) (heq : L₁ = L₂)
      (h1 : u < L₁.length) (h2 : u < L₂.length), L₁[u]'h1 = L₂[u]'h2 := by
    rintro _ _ rfl _ _; rfl
  rw [hstep _ _ heq_list _ (by rw [← heq_list, length_bfsNodes]; exact hu)]
  rw [List.getElem_append_left (by rw [List.length_append, hlen_pre, hlen_mid]; omega)]
  rw [List.getElem_append_right (by rw [hlen_pre]; exact hge)]
  congr 1
  rw [hlen_pre]
  have := bfsIndex_eq u
  omega

private def unionPacket {d n : ℕ} (M₁ M₂ : BinMatrix (2 ^ (d + 1)) n) (u : ℕ) :
    List (Bool × Bool) :=
  ((List.finRange n).filter (nodeActive (BinMatrix.matUnion M₁ M₂) (bfsDepth u) (bfsOffset u))).map
    fun c ↦ (nodeActive M₁ (bfsDepth u) (bfsOffset u) c,
             nodeActive M₂ (bfsDepth u) (bfsOffset u) c)

private def delimPacket (pkt : List (Bool × Bool)) : List (Bool × Bool) :=
  if pkt.isEmpty then [] else pkt ++ [(false, false)]

private theorem node_empty_of_parent_empty {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    {u : ℕ} (hu : bfsDepth u < d)
    (hempty : ∀ c : Fin n, nodeActive M (bfsDepth u) (bfsOffset u) c = false) :
    (∀ c : Fin n, nodeActive M (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c = false) ∧
    (∀ c : Fin n, nodeActive M (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c = false) := by
  have h1 : ∀ c : Fin n, nodeActive M (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c = false := by
    intro c
    rw [bfsDepth_left, bfsOffset_left, ← nodeLeftBit_eq_nodeActive_left M hu]
    cases h : bfsDepth u with
    | zero =>
      have := hempty c
      rw [h] at this
      simp at this
    | succ ℓ' =>
      have ha := hempty c
      rw [h, nodeActive_succ_eq_or] at ha
      cases hL : nodeLeftBit M (ℓ' + 1) (bfsOffset u) c with
      | false => rfl
      | true => simp [hL] at ha
  have h2 : ∀ c : Fin n, nodeActive M (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c = false := by
    intro c
    rw [bfsDepth_right, bfsOffset_right, ← nodeRightBit_eq_nodeActive_right M hu]
    cases h : bfsDepth u with
    | zero =>
      have := hempty c
      rw [h] at this
      simp at this
    | succ ℓ' =>
      have ha := hempty c
      rw [h, nodeActive_succ_eq_or] at ha
      cases hR : nodeRightBit M (ℓ' + 1) (bfsOffset u) c with
      | false => rfl
      | true => simp [hR] at ha
  exact ⟨h1, h2⟩

private theorem filter_or_left {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter fun x ↦ p x || q x).filter p = l.filter p := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih]

private theorem filter_or_right {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter fun x ↦ p x || q x).filter q = l.filter q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih]

private theorem innerRight_run {α : Type*} (A : List Bool) (intA : ℕ) (B : List Bool) (intB : ℕ)
    (isInt : Bool) (cs : List α) (fA fB gA gB : α → Bool)
    (pA pB children : ℕ) (ql : List (Bool × Bool)) (out : List Bool)
    (hA_slice : A.drop pA = (cs.filter fA).map gA ++ A.drop (pA + (cs.filter fA).length))
    (hB_slice : B.drop pB = (cs.filter fB).map gB ++ B.drop (pB + (cs.filter fB).length))
    (hleaf : ∀ k₁ k₂, k₁ < (cs.filter fA).length ∨ k₂ < (cs.filter fB).length →
      k₁ ≤ (cs.filter fA).length → k₂ ≤ (cs.filter fB).length →
        (decide (pA + k₁ < intA) || decide (pB + k₂ < intB)) = isInt) :
    let qr := cs.map fun c ↦ (fA c, fB c)
    let emitted := cs.map fun c ↦ (fA c && gA c) || (fB c && gB c)
    let enqList :=
      if isInt then
        (cs.filter fun c ↦ (fA c && gA c) || (fB c && gB c)).map
          fun c ↦ (fA c && gA c, fB c && gB c)
      else []
    unionInnerRight A intA B intB pA pB children ql qr out =
      (pA + (cs.filter fA).length,
       pB + (cs.filter fB).length,
       children + enqList.length,
       ql ++ enqList,
       out ++ emitted) := by
  induction cs generalizing pA pB children ql out with
  | nil =>
    simp [unionInnerRight]
  | cons c rest ih =>
    dsimp only
    rw [List.map_cons, unionInnerRight]
    have hfA_get : (fA c && A.getD pA false) = (fA c && gA c) := by
      cases hfa : fA c with
      | false => rfl
      | true =>
        simp only [Bool.true_and]
        have hdrop : (A.drop pA)[0]? = some (gA c) := by
          rw [hA_slice]
          simp [hfa]
        rw [List.getElem?_drop, Nat.add_zero] at hdrop
        rw [List.getD_eq_getElem?_getD, hdrop]
        rfl
    have hfB_get : (fB c && B.getD pB false) = (fB c && gB c) := by
      cases hfb : fB c with
      | false => rfl
      | true =>
        simp only [Bool.true_and]
        have hdrop : (B.drop pB)[0]? = some (gB c) := by
          rw [hB_slice]
          simp [hfb]
        rw [List.getElem?_drop, Nat.add_zero] at hdrop
        rw [List.getD_eq_getElem?_getD, hdrop]
        rfl
    rw [hfA_get, hfB_get]
    set bit := (fA c && gA c) || (fB c && gB c)
    have hA_next : A.drop (if fA c then pA + 1 else pA) =
        (rest.filter fA).map gA ++
          A.drop ((if fA c then pA + 1 else pA) + (rest.filter fA).length) := by
      cases hfa : fA c with
      | false =>
        simpa [hfa] using hA_slice
      | true =>
        simp only [↓reduceIte]
        have h1 : (A.drop pA).drop 1 =
            ((rest.filter fA).map gA) ++ A.drop (pA + ((rest.filter fA).length + 1)) := by
          rw [hA_slice]
          simp [hfa]
        simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm 1] using h1
    have hB_next : B.drop (if fB c then pB + 1 else pB) =
        (rest.filter fB).map gB ++
          B.drop ((if fB c then pB + 1 else pB) + (rest.filter fB).length) := by
      cases hfb : fB c with
      | false =>
        simpa [hfb] using hB_slice
      | true =>
        simp only [↓reduceIte]
        have h1 : (B.drop pB).drop 1 =
            ((rest.filter fB).map gB) ++ B.drop (pB + ((rest.filter fB).length + 1)) := by
          rw [hB_slice]
          simp [hfb]
        simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm 1] using h1
    have hleaf_next : ∀ k₁ k₂, k₁ < (rest.filter fA).length ∨ k₂ < (rest.filter fB).length →
        ∀ (hk₁ : k₁ ≤ (rest.filter fA).length) (hk₂ : k₂ ≤ (rest.filter fB).length),
          (decide ((if fA c then pA + 1 else pA) + k₁ < intA) ||
           decide ((if fB c then pB + 1 else pB) + k₂ < intB)) = isInt := by
      intro k₁ k₂ hlt hk₁ hk₂
      set dA := if fA c then 1 else 0
      set dB := if fB c then 1 else 0
      have hlenA : ((c :: rest).filter fA).length = (rest.filter fA).length + dA := by
        cases hfa : fA c <;> simp [hfa, dA]
      have hlenB : ((c :: rest).filter fB).length = (rest.filter fB).length + dB := by
        cases hfb : fB c <;> simp [hfb, dB]
      have hlt' : dA + k₁ < ((c :: rest).filter fA).length ∨
          dB + k₂ < ((c :: rest).filter fB).length := by omega
      have hres := hleaf (dA + k₁) (dB + k₂) hlt' (by omega) (by omega)
      have heqA : (if fA c then pA + 1 else pA) + k₁ = pA + (dA + k₁) := by
        simp only [dA]; cases fA c <;> simp; omega
      have heqB : (if fB c then pB + 1 else pB) + k₂ = pB + (dB + k₂) := by
        simp only [dB]; cases fB c <;> simp; omega
      rw [heqA, heqB]
      exact hres
    have henq_eq : (bit && (decide (pA < intA) || decide (pB < intB))) = (bit && isInt) := by
      cases hbit : bit with
      | false => rfl
      | true =>
        simp only [Bool.true_and]
        have hfAB : fA c = true ∨ fB c = true := by
          cases h1 : fA c <;> cases h2 : fB c <;> simp [bit, h1, h2] at hbit ⊢
        have hlt0 : 0 < ((c :: rest).filter fA).length ∨ 0 < ((c :: rest).filter fB).length := by
          rcases hfAB with h1 | h2
          · exact Or.inl (by simp [h1])
          · exact Or.inr (by simp [h2])
        simpa using hleaf 0 0 hlt0 (Nat.zero_le _) (Nat.zero_le _)
    rw [henq_eq]
    have hrec := ih (if fA c then pA + 1 else pA) (if fB c then pB + 1 else pB)
      (if bit && isInt then children + 1 else children)
      (if bit && isInt then ql ++ [(fA c && gA c, fB c && gB c)] else ql)
      (out ++ [bit]) hA_next hB_next hleaf_next
    rw [hrec]
    have hsumA : (if fA c then pA + 1 else pA) + (rest.filter fA).length =
        pA + ((c :: rest).filter fA).length := by
      cases hfa : fA c <;> simp [hfa]; omega
    have hsumB : (if fB c then pB + 1 else pB) + (rest.filter fB).length =
        pB + ((c :: rest).filter fB).length := by
      cases hfb : fB c <;> simp [hfb]; omega
    rw [hsumA, hsumB]
    cases isInt <;> cases hbit : bit <;> simp [bit, hbit, List.append_assoc]
    omega

private theorem innerLeft_run {α : Type*} (A : List Bool) (intA : ℕ) (B : List Bool) (intB : ℕ)
    (isInt : Bool) (cs : List α) (fA fB gA gB : α → Bool)
    (hActive : ∀ c ∈ cs, (fA c || fB c) = true)
    (fuel : ℕ) (hfuel : cs.length < fuel)
    (pA pB children : ℕ) (qlTail qr : List (Bool × Bool)) (out : List Bool)
    (hA_slice : A.drop pA = (cs.filter fA).map gA ++ A.drop (pA + (cs.filter fA).length))
    (hB_slice : B.drop pB = (cs.filter fB).map gB ++ B.drop (pB + (cs.filter fB).length))
    (hleaf : ∀ k₁ k₂, k₁ < (cs.filter fA).length ∨ k₂ < (cs.filter fB).length →
      k₁ ≤ (cs.filter fA).length → k₂ ≤ (cs.filter fB).length →
        (decide (pA + k₁ < intA) || decide (pB + k₂ < intB)) = isInt) :
    let pkt := cs.map fun c ↦ (fA c, fB c)
    let emitted := cs.map fun c ↦ (fA c && gA c) || (fB c && gB c)
    let enqList :=
      if isInt then
        (cs.filter fun c ↦ (fA c && gA c) || (fB c && gB c)).map
          fun c ↦ (fA c && gA c, fB c && gB c)
      else []
    match pkt ++ [(false, false)] ++ qlTail with
    | [] => True
    | (xA, xB) :: restQl =>
      unionInnerLeft A intA B intB fuel xA xB pA pB children restQl qr out =
        some (pA + (cs.filter fA).length,
              pB + (cs.filter fB).length,
              children + enqList.length,
              qlTail ++ enqList,
              qr ++ pkt,
              out ++ emitted) := by
  induction cs generalizing fuel pA pB children qlTail qr out with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp [unionInnerLeft]
  | cons c rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      dsimp only
      simp only [List.map_cons, List.cons_append]
      unfold unionInnerLeft
      have hcAct : (fA c || fB c) = true := hActive c List.mem_cons_self
      simp only [hcAct, ↓reduceIte]
      have hfA_get : (fA c && A.getD pA false) = (fA c && gA c) := by
        cases hfa : fA c with
        | false => rfl
        | true =>
          simp only [Bool.true_and]
          have hdrop : (A.drop pA)[0]? = some (gA c) := by
            rw [hA_slice]; simp [hfa]
          rw [List.getElem?_drop, Nat.add_zero] at hdrop
          rw [List.getD_eq_getElem?_getD, hdrop]
          rfl
      have hfB_get : (fB c && B.getD pB false) = (fB c && gB c) := by
        cases hfb : fB c with
        | false => rfl
        | true =>
          simp only [Bool.true_and]
          have hdrop : (B.drop pB)[0]? = some (gB c) := by
            rw [hB_slice]; simp [hfb]
          rw [List.getElem?_drop, Nat.add_zero] at hdrop
          rw [List.getD_eq_getElem?_getD, hdrop]
          rfl
      rw [hfA_get, hfB_get]
      set bit := (fA c && gA c) || (fB c && gB c)
      have hlt0 : 0 < ((c :: rest).filter fA).length ∨ 0 < ((c :: rest).filter fB).length := by
        cases h1 : fA c <;> cases h2 : fB c <;> simp [h1, h2] at hcAct ⊢
      have henq_eq : (bit && (decide (pA < intA) || decide (pB < intB))) = (bit && isInt) := by
        cases hbit : bit with
        | false => rfl
        | true =>
          simp only [Bool.true_and]
          simpa using hleaf 0 0 hlt0 (Nat.zero_le _) (Nat.zero_le _)
      rw [henq_eq]
      have hA_next : A.drop (if fA c then pA + 1 else pA) =
          (rest.filter fA).map gA ++
            A.drop ((if fA c then pA + 1 else pA) + (rest.filter fA).length) := by
        cases hfa : fA c with
        | false => simpa [hfa] using hA_slice
        | true =>
          simp only [↓reduceIte]
          have h1 : (A.drop pA).drop 1 =
              ((rest.filter fA).map gA) ++ A.drop (pA + ((rest.filter fA).length + 1)) := by
            rw [hA_slice]; simp [hfa]
          simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm 1] using h1
      have hB_next : B.drop (if fB c then pB + 1 else pB) =
          (rest.filter fB).map gB ++
            B.drop ((if fB c then pB + 1 else pB) + (rest.filter fB).length) := by
        cases hfb : fB c with
        | false => simpa [hfb] using hB_slice
        | true =>
          simp only [↓reduceIte]
          have h1 : (B.drop pB).drop 1 =
              ((rest.filter fB).map gB) ++ B.drop (pB + ((rest.filter fB).length + 1)) := by
            rw [hB_slice]; simp [hfb]
          simpa [List.drop_drop, Nat.add_assoc, Nat.add_comm 1] using h1
      have hleaf_next : ∀ k₁ k₂, k₁ < (rest.filter fA).length ∨ k₂ < (rest.filter fB).length →
          ∀ (hk₁ : k₁ ≤ (rest.filter fA).length) (hk₂ : k₂ ≤ (rest.filter fB).length),
            (decide ((if fA c then pA + 1 else pA) + k₁ < intA) ||
             decide ((if fB c then pB + 1 else pB) + k₂ < intB)) = isInt := by
        intro k₁ k₂ hlt hk₁ hk₂
        set dA := if fA c then 1 else 0
        set dB := if fB c then 1 else 0
        have hlenA : ((c :: rest).filter fA).length = (rest.filter fA).length + dA := by
          cases hfa : fA c <;> simp [hfa, dA]
        have hlenB : ((c :: rest).filter fB).length = (rest.filter fB).length + dB := by
          cases hfb : fB c <;> simp [hfb, dB]
        have hres := hleaf (dA + k₁) (dB + k₂) (by omega) (by omega) (by omega)
        have heqA : (if fA c then pA + 1 else pA) + k₁ = pA + (dA + k₁) := by
          simp only [dA]; cases fA c <;> simp; omega
        have heqB : (if fB c then pB + 1 else pB) + k₂ = pB + (dB + k₂) := by
          simp only [dB]; cases fB c <;> simp; omega
        rw [heqA, heqB]
        exact hres
      set qlTail' := if bit && isInt then qlTail ++ [(fA c && gA c, fB c && gB c)] else qlTail
      have hql_eq : (if bit && isInt then
            (List.map (fun c ↦ (fA c, fB c)) rest ++ [(false, false)] ++ qlTail) ++
              [(fA c && gA c, fB c && gB c)]
          else
            List.map (fun c ↦ (fA c, fB c)) rest ++ [(false, false)] ++ qlTail) =
          List.map (fun c ↦ (fA c, fB c)) rest ++ [(false, false)] ++ qlTail' := by
        cases hbi : bit && isInt <;> simp [qlTail', hbi, List.append_assoc]
      rw [hql_eq]
      have hrec := ih (fun x hx ↦ hActive x (List.mem_cons_of_mem c hx)) fuel'
        (by simp at hfuel; omega)
        (if fA c then pA + 1 else pA) (if fB c then pB + 1 else pB)
        (if bit && isInt then children + 1 else children)
        qlTail' (qr ++ [(fA c, fB c)]) (out ++ [bit])
        hA_next hB_next hleaf_next
      dsimp only at hrec
      have hsumA : (if fA c then pA + 1 else pA) + (rest.filter fA).length =
          pA + ((c :: rest).filter fA).length := by
        cases hfa : fA c <;> simp [hfa]; omega
      have hsumB : (if fB c then pB + 1 else pB) + (rest.filter fB).length =
          pB + ((c :: rest).filter fB).length := by
        cases hfb : fB c <;> simp [hfb]; omega
      cases hnext : List.map (fun c ↦ (fA c, fB c)) rest ++ [(false, false)] ++ qlTail' with
      | nil =>
        have hne : (List.map (fun c ↦ (fA c, fB c)) rest ++ [(false, false)] ++ qlTail') ≠ [] := by
          simp
        exact absurd hnext hne
      | cons x restQl' =>
        rw [hnext] at hrec
        dsimp only at hrec ⊢
        rw [hrec, hsumA, hsumB]
        cases isInt <;> cases hbit : bit <;>
          simp [bit, hbit, qlTail', List.append_assoc]
        omega

private theorem bfsPrefixBits_eq {d : ℕ} (t : BRWTTree d) (u : ℕ) :
    flattenBFS t =
      (((bfsNodes t).take u).flatMap fun p ↦ p.1 ++ p.2) ++
      (((bfsNodes t).drop u).flatMap fun p ↦ p.1 ++ p.2) := by
  rw [flattenBFS_eq_flatMap, ← List.flatMap_append, List.take_append_drop]

private theorem internalBitCount_eq_take {d : ℕ} (t : BRWTTree d) :
    internalBitCount t = (((bfsNodes t).take (2 ^ d - 1)).flatMap fun p ↦ p.1 ++ p.2).length := by
  rw [internalBitCount_eq]
  congr 2
  rw [bfsNodes_eq_flatMap, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have hlen : ((List.range d).flatMap (levelNodes t)).length = 2 ^ d - 1 :=
    flatMap_range_length_levelNodes t (by omega)
  rw [List.take_left' hlen]

/-- Full correctness, queue-safety, and termination theorem for repaired Algorithm 1
(`unionBRWT`, `main.tex:265-314`): given any two height-`d`, width-`n` binary relation matrices
`M₁` and `M₂`, running `unionBRWT` directly on their flat BFS BRWT bitmaps produces the exact
flat BFS BRWT bitmap of `BinMatrix.matUnion M₁ M₂`. -/
theorem unionBRWT_correct {d n : ℕ} (M₁ M₂ : BinMatrix (2 ^ (d + 1)) n) :
    unionBRWT n (flattenBFS (buildBRWT M₁)) (internalBitCount (buildBRWT M₁))
      (flattenBFS (buildBRWT M₂)) (internalBitCount (buildBRWT M₂)) =
      some (flattenBFS (buildBRWT (BinMatrix.matUnion M₁ M₂))) := by
  set t₁ := buildBRWT M₁
  set t₂ := buildBRWT M₂
  set M := BinMatrix.matUnion M₁ M₂
  set t := buildBRWT M
  set A := flattenBFS t₁
  set B := flattenBFS t₂
  set intA := internalBitCount t₁
  set intB := internalBitCount t₂
  let prefBits (tr : BRWTTree d) (u : ℕ) : List Bool :=
    ((bfsNodes tr).take u).flatMap fun p ↦ p.1 ++ p.2
  let remBits (tr : BRWTTree d) (u : ℕ) : List Bool :=
    ((bfsNodes tr).drop u).flatMap fun p ↦ p.1 ++ p.2
  let qlInv (u : ℕ) : List (Bool × Bool) :=
    ((List.range (2 * min u (2 ^ d - 1) + 1)).drop u).flatMap
      fun v ↦ delimPacket (unionPacket M₁ M₂ v)
  have hdrop_eq : ∀ (tr : BRWTTree d) (u : ℕ), u ≤ numNodes d →
      (flattenBFS tr).drop (prefBits tr u).length = remBits tr u := by
    intro tr u _
    rw [bfsPrefixBits_eq tr u, List.drop_left]
  have hrem_cons : ∀ (tr : BRWTTree d) {u : ℕ} (hu : u < numNodes d),
      remBits tr u =
        ((bfsNodes tr)[u]'(by rw [length_bfsNodes]; exact hu)).1 ++
        ((bfsNodes tr)[u]'(by rw [length_bfsNodes]; exact hu)).2 ++
        remBits tr (u + 1) := by
    intro tr u hu
    simp only [remBits]
    rw [List.drop_eq_getElem_cons (by rw [length_bfsNodes]; exact hu), List.flatMap_cons,
      List.append_assoc]
  have hpref_succ : ∀ (tr : BRWTTree d) {u : ℕ} (hu : u < numNodes d),
      prefBits tr (u + 1) =
        prefBits tr u ++
        ((bfsNodes tr)[u]'(by rw [length_bfsNodes]; exact hu)).1 ++
        ((bfsNodes tr)[u]'(by rw [length_bfsNodes]; exact hu)).2 := by
    intro tr u hu
    simp only [prefBits]
    rw [List.take_succ_eq_append_getElem (by rw [length_bfsNodes]; exact hu), List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]
  have hloop : ∀ (u : ℕ) (hu : u ≤ numNodes d) (fuel : ℕ)
      (hfuel : (remBits t₁ u).length + (remBits t₂ u).length ≤ fuel),
      unionWhileLoop false A intA B intB fuel
        ⟨true, (prefBits t₁ u).length, (prefBits t₂ u).length, qlInv u, [], prefBits t u⟩ =
        some (flattenBFS t) := by
    intro u hu
    induction k : numNodes d - u generalizing u with
    | zero =>
      intro fuel _
      have heq : u = numNodes d := by omega
      subst heq
      have hlenA : (prefBits t₁ (numNodes d)).length = A.length := by
        simp only [prefBits, A, flattenBFS_eq_flatMap]
        rw [show (bfsNodes t₁).take (numNodes d) = bfsNodes t₁ by
          rw [← length_bfsNodes t₁, List.take_length]]
      have hlenB : (prefBits t₂ (numNodes d)).length = B.length := by
        simp only [prefBits, B, flattenBFS_eq_flatMap]
        rw [show (bfsNodes t₂).take (numNodes d) = bfsNodes t₂ by
          rw [← length_bfsNodes t₂, List.take_length]]
      have hout : prefBits t (numNodes d) = flattenBFS t := by
        simp only [prefBits, flattenBFS_eq_flatMap]
        rw [show (bfsNodes t).take (numNodes d) = bfsNodes t by
          rw [← length_bfsNodes t, List.take_length]]
      cases fuel <;> simp [unionWhileLoop, hlenA, hlenB, hout]
    | succ k ih =>
      intro fuel hfuel
      have hu_lt : u < numNodes d := by omega
      have hℓ_le : bfsDepth u ≤ d := bfsDepth_le hu_lt
      have hj_lt : bfsOffset u < 2 ^ bfsDepth u := bfsOffset_lt u
      set ℓ := bfsDepth u
      set j := bfsOffset u
      set cs := (List.finRange n).filter (nodeActive M ℓ j)
      have hnode1 := bfsNodes_getElem_eq_levelNodes t₁ hu_lt
      rw [levelNodes_buildBRWT_getElem M₁ hℓ_le hj_lt] at hnode1
      have hnode2 := bfsNodes_getElem_eq_levelNodes t₂ hu_lt
      rw [levelNodes_buildBRWT_getElem M₂ hℓ_le hj_lt] at hnode2
      have hnodeM := bfsNodes_getElem_eq_levelNodes t hu_lt
      rw [levelNodes_buildBRWT_getElem M hℓ_le hj_lt] at hnodeM
      have hcs1 : cs.filter (nodeActive M₁ ℓ j) = (List.finRange n).filter (nodeActive M₁ ℓ j) := by
        have hM_eq : nodeActive M ℓ j = fun c ↦ nodeActive M₁ ℓ j c || nodeActive M₂ ℓ j c := by
          funext c; exact nodeActive_matUnion M₁ M₂ ℓ j c
        simpa only [cs, hM_eq] using filter_or_left (List.finRange n)
          (nodeActive M₁ ℓ j) (nodeActive M₂ ℓ j)
      have hcs2 : cs.filter (nodeActive M₂ ℓ j) = (List.finRange n).filter (nodeActive M₂ ℓ j) := by
        have hM_eq : nodeActive M ℓ j = fun c ↦ nodeActive M₁ ℓ j c || nodeActive M₂ ℓ j c := by
          funext c; exact nodeActive_matUnion M₁ M₂ ℓ j c
        simpa only [cs, hM_eq] using filter_or_right (List.finRange n)
          (nodeActive M₁ ℓ j) (nodeActive M₂ ℓ j)
      have hbl1 : ((bfsNodes t₁)[u]'(by rw [length_bfsNodes]; exact hu_lt)).1 =
          (cs.filter (nodeActive M₁ ℓ j)).map (nodeLeftBit M₁ ℓ j) := by
        rw [hnode1, hcs1]
      have hbr1 : ((bfsNodes t₁)[u]'(by rw [length_bfsNodes]; exact hu_lt)).2 =
          (cs.filter (nodeActive M₁ ℓ j)).map (nodeRightBit M₁ ℓ j) := by
        rw [hnode1, hcs1]
      have hbl2 : ((bfsNodes t₂)[u]'(by rw [length_bfsNodes]; exact hu_lt)).1 =
          (cs.filter (nodeActive M₂ ℓ j)).map (nodeLeftBit M₂ ℓ j) := by
        rw [hnode2, hcs2]
      have hbr2 : ((bfsNodes t₂)[u]'(by rw [length_bfsNodes]; exact hu_lt)).2 =
          (cs.filter (nodeActive M₂ ℓ j)).map (nodeRightBit M₂ ℓ j) := by
        rw [hnode2, hcs2]
      have hblM : ((bfsNodes t)[u]'(by rw [length_bfsNodes]; exact hu_lt)).1 =
          cs.map fun c ↦
            (nodeActive M₁ ℓ j c && nodeLeftBit M₁ ℓ j c) ||
            (nodeActive M₂ ℓ j c && nodeLeftBit M₂ ℓ j c) := by
        rw [hnodeM]
        apply List.map_congr_left
        intro c _
        rw [nodeLeftBit_matUnion]
        have h1 : (nodeActive M₁ ℓ j c && nodeLeftBit M₁ ℓ j c) = nodeLeftBit M₁ ℓ j c := by
          cases hℓ0 : ℓ with
          | zero => simp
          | succ ℓ' =>
            cases hb : nodeLeftBit M₁ (ℓ' + 1) j c with
            | false => simp
            | true =>
              have ha : nodeActive M₁ (ℓ' + 1) j c = true := by
                rw [nodeActive_succ_eq_or, hb]; rfl
              simp [ha]
        have h2 : (nodeActive M₂ ℓ j c && nodeLeftBit M₂ ℓ j c) = nodeLeftBit M₂ ℓ j c := by
          cases hℓ0 : ℓ with
          | zero => simp
          | succ ℓ' =>
            cases hb : nodeLeftBit M₂ (ℓ' + 1) j c with
            | false => simp
            | true =>
              have ha : nodeActive M₂ (ℓ' + 1) j c = true := by
                rw [nodeActive_succ_eq_or, hb]; rfl
              simp [ha]
        rw [h1, h2]
      have hbrM : ((bfsNodes t)[u]'(by rw [length_bfsNodes]; exact hu_lt)).2 =
          cs.map fun c ↦
            (nodeActive M₁ ℓ j c && nodeRightBit M₁ ℓ j c) ||
            (nodeActive M₂ ℓ j c && nodeRightBit M₂ ℓ j c) := by
        rw [hnodeM]
        apply List.map_congr_left
        intro c _
        rw [nodeRightBit_matUnion]
        have h1 : (nodeActive M₁ ℓ j c && nodeRightBit M₁ ℓ j c) = nodeRightBit M₁ ℓ j c := by
          cases hℓ0 : ℓ with
          | zero => simp
          | succ ℓ' =>
            cases hb : nodeRightBit M₁ (ℓ' + 1) j c with
            | false => simp
            | true =>
              have ha : nodeActive M₁ (ℓ' + 1) j c = true := by
                rw [nodeActive_succ_eq_or, hb]; simp
              simp [ha]
        have h2 : (nodeActive M₂ ℓ j c && nodeRightBit M₂ ℓ j c) = nodeRightBit M₂ ℓ j c := by
          cases hℓ0 : ℓ with
          | zero => simp
          | succ ℓ' =>
            cases hb : nodeRightBit M₂ (ℓ' + 1) j c with
            | false => simp
            | true =>
              have ha : nodeActive M₂ (ℓ' + 1) j c = true := by
                rw [nodeActive_succ_eq_or, hb]; simp
              simp [ha]
        rw [h1, h2]
      have hbound_ql : u < 2 * min u (2 ^ d - 1) + 1 := by
        have hnn := numNodes_succ_eq d
        have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        omega
      have hql_split : qlInv u =
          delimPacket (unionPacket M₁ M₂ u) ++
            ((List.range (2 * min u (2 ^ d - 1) + 1)).drop (u + 1)).flatMap
              fun v ↦ delimPacket (unionPacket M₁ M₂ v) := by
        simp only [qlInv]
        rw [List.drop_eq_getElem_cons (by simp [hbound_ql]), List.flatMap_cons]
        simp
      by_cases hcs_empty : cs = []
      · -- Node `u` is empty in `M₁ ∪ M₂`: 0 bits in `t₁`, `t₂`, `t` and empty children.
        have hpkt_empty : unionPacket M₁ M₂ u = [] := by
          have hup : unionPacket M₁ M₂ u =
              cs.map fun c ↦ (nodeActive M₁ ℓ j c, nodeActive M₂ ℓ j c) := rfl
          rw [hup, hcs_empty]
          rfl
        have hbl1_nil : ((bfsNodes t₁)[u]'(by rw [length_bfsNodes]; exact hu_lt)).1 = [] := by
          rw [hbl1, hcs_empty]; rfl
        have hbr1_nil : ((bfsNodes t₁)[u]'(by rw [length_bfsNodes]; exact hu_lt)).2 = [] := by
          rw [hbr1, hcs_empty]; rfl
        have hbl2_nil : ((bfsNodes t₂)[u]'(by rw [length_bfsNodes]; exact hu_lt)).1 = [] := by
          rw [hbl2, hcs_empty]; rfl
        have hbr2_nil : ((bfsNodes t₂)[u]'(by rw [length_bfsNodes]; exact hu_lt)).2 = [] := by
          rw [hbr2, hcs_empty]; rfl
        have hblM_nil : ((bfsNodes t)[u]'(by rw [length_bfsNodes]; exact hu_lt)).1 = [] := by
          rw [hblM, hcs_empty]; rfl
        have hbrM_nil : ((bfsNodes t)[u]'(by rw [length_bfsNodes]; exact hu_lt)).2 = [] := by
          rw [hbrM, hcs_empty]; rfl
        have hp1_eq : prefBits t₁ (u + 1) = prefBits t₁ u := by
          rw [hpref_succ t₁ hu_lt, hbl1_nil, hbr1_nil]; simp
        have hp2_eq : prefBits t₂ (u + 1) = prefBits t₂ u := by
          rw [hpref_succ t₂ hu_lt, hbl2_nil, hbr2_nil]; simp
        have hpM_eq : prefBits t (u + 1) = prefBits t u := by
          rw [hpref_succ t hu_lt, hblM_nil, hbrM_nil]; simp
        have hr1_eq : remBits t₁ u = remBits t₁ (u + 1) := by
          rw [hrem_cons t₁ hu_lt, hbl1_nil, hbr1_nil]; simp
        have hr2_eq : remBits t₂ u = remBits t₂ (u + 1) := by
          rw [hrem_cons t₂ hu_lt, hbl2_nil, hbr2_nil]; simp
        have hql_eq : qlInv u = qlInv (u + 1) := by
          rw [hql_split, hpkt_empty]
          simp only [delimPacket, List.isEmpty_nil, ↓reduceIte, List.nil_append, qlInv]
          by_cases hint : u < 2 ^ d - 1
          · have hmin1 : min u (2 ^ d - 1) = u := Nat.min_eq_left (by omega)
            have hmin2 : min (u + 1) (2 ^ d - 1) = u + 1 := Nat.min_eq_left (by omega)
            rw [hmin1, hmin2]
            have hrange : (List.range (2 * (u + 1) + 1)).drop (u + 1) =
                (List.range (2 * u + 1)).drop (u + 1) ++ [2 * u + 1, 2 * u + 2] := by
              rw [show 2 * (u + 1) + 1 = ((2 * u + 1) + 1) + 1 by omega,
                List.range_succ, List.range_succ, List.append_assoc,
                List.drop_append_of_le_length (by simp; omega)]
              rfl
            rw [hrange, List.flatMap_append]
            have hℓ_lt : bfsDepth u < d := by
              have hle := (bfsDepth_spec u).1
              have hlt : 2 ^ bfsDepth u < 2 ^ d := by omega
              exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
            have hall_false : ∀ c : Fin n, nodeActive M (bfsDepth u) (bfsOffset u) c = false := by
              intro c
              by_contra hne
              have htrue : nodeActive M (bfsDepth u) (bfsOffset u) c = true := by
                cases h : nodeActive M (bfsDepth u) (bfsOffset u) c <;> simp [h] at hne ⊢
              have hmem : c ∈ cs := List.mem_filter.mpr ⟨List.mem_finRange c, htrue⟩
              rw [hcs_empty] at hmem
              exact List.not_mem_nil hmem
            have ⟨hcL, hcR⟩ := node_empty_of_parent_empty M hℓ_lt hall_false
            have hpL : unionPacket M₁ M₂ (2 * u + 1) = [] := by
              simp only [unionPacket]
              have : (List.finRange n).filter
                  (nodeActive M (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1))) = [] := by
                rw [List.filter_eq_nil_iff]
                intro c _; simp [hcL c]
              rw [this]; rfl
            have hpR : unionPacket M₁ M₂ (2 * u + 2) = [] := by
              simp only [unionPacket]
              have : (List.finRange n).filter
                  (nodeActive M (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2))) = [] := by
                rw [List.filter_eq_nil_iff]
                intro c _; simp [hcR c]
              rw [this]; rfl
            simp [hpL, hpR]
          · have hmin1 : min u (2 ^ d - 1) = 2 ^ d - 1 := Nat.min_eq_right (by omega)
            have hmin2 : min (u + 1) (2 ^ d - 1) = 2 ^ d - 1 := Nat.min_eq_right (by omega)
            rw [hmin1, hmin2]
        rw [← hp1_eq, ← hp2_eq, ← hpM_eq, hql_eq]
        exact ih (u + 1) (by omega) (by omega) fuel (by rw [← hr1_eq, ← hr2_eq]; exact hfuel)
      · -- Node `u` is non-empty in `M₁ ∪ M₂`: consumes 2 outer iterations (`b_l` then `b_r`).
        have hcs_pos : 0 < cs.length := List.length_pos_iff.mpr hcs_empty
        have hActive_cs : ∀ c ∈ cs, (nodeActive M₁ ℓ j c || nodeActive M₂ ℓ j c) = true := by
          intro c hc
          rw [← nodeActive_matUnion]
          exact (List.mem_filter.mp hc).2
        have hpos_sum : 0 < (cs.filter (nodeActive M₁ ℓ j)).length +
            (cs.filter (nodeActive M₂ ℓ j)).length := by
          rcases List.exists_mem_of_ne_nil cs hcs_empty with ⟨c, hc⟩
          rcases Bool.or_eq_true_iff.mp (hActive_cs c hc) with h1 | h2
          · have : c ∈ cs.filter (nodeActive M₁ ℓ j) := List.mem_filter.mpr ⟨hc, h1⟩
            have := List.length_pos_of_mem this
            omega
          · have : c ∈ cs.filter (nodeActive M₂ ℓ j) := List.mem_filter.mpr ⟨hc, h2⟩
            have := List.length_pos_of_mem this
            omega
        have hrem_len : (remBits t₁ u).length + (remBits t₂ u).length =
            2 * ((cs.filter (nodeActive M₁ ℓ j)).length +
                 (cs.filter (nodeActive M₂ ℓ j)).length) +
            ((remBits t₁ (u + 1)).length + (remBits t₂ (u + 1)).length) := by
          rw [hrem_cons t₁ hu_lt, hrem_cons t₂ hu_lt, hbl1, hbr1, hbl2, hbr2]
          simp only [List.length_append, List.length_map]
          omega
        have hfuel2 : 2 ≤ fuel := by omega
        obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 2 := ⟨fuel - 2, by omega⟩
        have hlenA_eq : A.length = (prefBits t₁ u).length + (remBits t₁ u).length := by
          have := congrArg List.length (bfsPrefixBits_eq t₁ u)
          simpa only [List.length_append] using this
        have hlenB_eq : B.length = (prefBits t₂ u).length + (remBits t₂ u).length := by
          have := congrArg List.length (bfsPrefixBits_eq t₂ u)
          simpa only [List.length_append] using this
        have hguard1 : ((prefBits t₁ u).length < A.length || (prefBits t₂ u).length < B.length) =
            true := by
          rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          omega
        set isInt : Bool := decide (u < 2 ^ d - 1)
        have hInt_cond : ∀ (tr : BRWTTree d),
            (u < 2 ^ d - 1 → (prefBits tr (u + 1)).length ≤ internalBitCount tr) ∧
            (¬ u < 2 ^ d - 1 → internalBitCount tr ≤ (prefBits tr u).length) := by
          intro tr
          constructor
          · intro hu_int
            rw [internalBitCount_eq_take]
            simp only [prefBits]
            have hsub : (bfsNodes tr).take (2 ^ d - 1) =
                (bfsNodes tr).take (u + 1) ++ ((bfsNodes tr).drop (u + 1)).take (2 ^ d - 1 - (u +
                  1)) := by
              rw [← List.take_add, show (u + 1) + (2 ^ d - 1 - (u + 1)) = 2 ^ d - 1 by omega]
            rw [hsub, List.flatMap_append, List.length_append]
            omega
          · intro hu_leaf
            rw [internalBitCount_eq_take]
            simp only [prefBits]
            have hsub : (bfsNodes tr).take u =
                (bfsNodes tr).take (2 ^ d - 1) ++ ((bfsNodes tr).drop (2 ^ d - 1)).take (u -
                  (2 ^ d - 1)) := by
              rw [← List.take_add, show (2 ^ d - 1) + (u - (2 ^ d - 1)) = u by omega]
            rw [hsub, List.flatMap_append, List.length_append]
            omega
        have hleaf_L : ∀ k₁ k₂,
            k₁ < (cs.filter (nodeActive M₁ ℓ j)).length ∨
            k₂ < (cs.filter (nodeActive M₂ ℓ j)).length →
            ∀ (hk₁ : k₁ ≤ (cs.filter (nodeActive M₁ ℓ j)).length)
              (hk₂ : k₂ ≤ (cs.filter (nodeActive M₂ ℓ j)).length),
              (decide ((prefBits t₁ u).length + k₁ < intA) ||
               decide ((prefBits t₂ u).length + k₂ < intB)) = isInt := by
          intro k₁ k₂ hlt hk₁ hk₂
          have h1 := hInt_cond t₁
          have h2 := hInt_cond t₂
          have hlen1 : (prefBits t₁ (u + 1)).length =
              (prefBits t₁ u).length + 2 * (cs.filter (nodeActive M₁ ℓ j)).length := by
            rw [hpref_succ t₁ hu_lt, hbl1, hbr1]; simp; omega
          have hlen2 : (prefBits t₂ (u + 1)).length =
              (prefBits t₂ u).length + 2 * (cs.filter (nodeActive M₂ ℓ j)).length := by
            rw [hpref_succ t₂ hu_lt, hbl2, hbr2]; simp; omega
          by_cases hu_int : u < 2 ^ d - 1
          · have ha := h1.1 hu_int
            have hb := h2.1 hu_int
            simp only [isInt, hu_int, decide_true]
            rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            rcases hlt with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          · have ha := h1.2 hu_int
            have hb := h2.2 hu_int
            simp only [isInt, hu_int, decide_false]
            have hfa : ¬ (prefBits t₁ u).length + k₁ < intA := by omega
            have hfb : ¬ (prefBits t₂ u).length + k₂ < intB := by omega
            simp [hfa, hfb]
        have hA_slice_L : A.drop (prefBits t₁ u).length =
            (cs.filter (nodeActive M₁ ℓ j)).map (nodeLeftBit M₁ ℓ j) ++
              A.drop ((prefBits t₁ u).length + (cs.filter (nodeActive M₁ ℓ j)).length) := by
          rw [hdrop_eq t₁ u hu, hrem_cons t₁ hu_lt, hbl1]
          have hdrop2 : A.drop ((prefBits t₁ u).length + (cs.filter (nodeActive M₁ ℓ j)).length) =
              ((bfsNodes t₁)[u]'(by rw [length_bfsNodes]; exact hu_lt)).2 ++ remBits t₁ (u +
                1) := by
            rw [← List.drop_drop, hdrop_eq t₁ u hu, hrem_cons t₁ hu_lt, hbl1]
            rw [List.append_assoc, List.drop_left' (List.length_map ..)]
          rw [hdrop2, List.append_assoc]
        have hB_slice_L : B.drop (prefBits t₂ u).length =
            (cs.filter (nodeActive M₂ ℓ j)).map (nodeLeftBit M₂ ℓ j) ++
              B.drop ((prefBits t₂ u).length + (cs.filter (nodeActive M₂ ℓ j)).length) := by
          rw [hdrop_eq t₂ u hu, hrem_cons t₂ hu_lt, hbl2]
          have hdrop2 : B.drop ((prefBits t₂ u).length + (cs.filter (nodeActive M₂ ℓ j)).length) =
              ((bfsNodes t₂)[u]'(by rw [length_bfsNodes]; exact hu_lt)).2 ++ remBits t₂ (u +
                1) := by
            rw [← List.drop_drop, hdrop_eq t₂ u hu, hrem_cons t₂ hu_lt, hbl2]
            rw [List.append_assoc, List.drop_left' (List.length_map ..)]
          rw [hdrop2, List.append_assoc]
        -- Outer step 1 (`useQl = true`): process `b_l` of node `u`.
        set qlTail := ((List.range (2 * min u (2 ^ d - 1) + 1)).drop (u + 1)).flatMap
          fun v ↦ delimPacket (unionPacket M₁ M₂ v)
        have hql_ne : unionPacket M₁ M₂ u ≠ [] := by
          have hup : unionPacket M₁ M₂ u =
              cs.map fun c ↦ (nodeActive M₁ ℓ j c, nodeActive M₂ ℓ j c) := rfl
          rw [hup]
          simp [hcs_empty]
        have hql_expand : qlInv u = unionPacket M₁ M₂ u ++ [(false, false)] ++ qlTail := by
          rw [hql_split]
          simp [delimPacket, List.isEmpty_iff.not.mpr hql_ne, qlTail, List.append_assoc]
        have hstep1 : unionOuterStep false A intA B intB
            ⟨true, (prefBits t₁ u).length, (prefBits t₂ u).length, qlInv u, [], prefBits t u⟩ =
            some ⟨false,
              (prefBits t₁ u).length + (cs.filter (nodeActive M₁ ℓ j)).length,
              (prefBits t₂ u).length + (cs.filter (nodeActive M₂ ℓ j)).length,
              qlTail ++ (if isInt then delimPacket (unionPacket M₁ M₂ (2 * u + 1)) else []),
              unionPacket M₁ M₂ u,
              prefBits t u ++ ((bfsNodes t)[u]'(by rw [length_bfsNodes]; exact hu_lt)).1⟩ := by
          unfold unionOuterStep
          simp only [↓reduceIte, hql_expand]
          cases hhead : unionPacket M₁ M₂ u ++ [(false, false)] ++ qlTail with
          | nil =>
            have : unionPacket M₁ M₂ u ++ [(false, false)] ++ qlTail ≠ [] := by simp
            exact absurd hhead this
          | cons hd restQl =>
            rcases hd with ⟨xA, xB⟩
            have hhead' : (cs.map fun c ↦ (nodeActive M₁ ℓ j c, nodeActive M₂ ℓ j c)) ++
                [(false, false)] ++ qlTail = (xA, xB) :: restQl := hhead
            have hlen_rest : cs.length < restQl.length + 2 := by
              have hlen_all := congrArg List.length hhead'
              simp only [List.length_append, List.length_map, List.length_cons,
                List.length_nil] at hlen_all
              omega
            have hrun := innerLeft_run A intA B intB isInt cs
              (nodeActive M₁ ℓ j) (nodeActive M₂ ℓ j) (nodeLeftBit M₁ ℓ j) (nodeLeftBit M₂ ℓ j)
              hActive_cs (restQl.length + 2) hlen_rest
              (prefBits t₁ u).length (prefBits t₂ u).length 0 qlTail [] (prefBits t u)
              hA_slice_L hB_slice_L hleaf_L
            dsimp only at hrun
            rw [hhead'] at hrun
            dsimp only at hrun ⊢
            rw [hrun]
            simp only [Nat.zero_add, List.nil_append, Option.some.injEq]
            have henq_eq : (if isInt then
                (cs.filter fun c ↦
                  (nodeActive M₁ ℓ j c && nodeLeftBit M₁ ℓ j c) ||
                  (nodeActive M₂ ℓ j c && nodeLeftBit M₂ ℓ j c)).map
                  fun c ↦ (nodeActive M₁ ℓ j c && nodeLeftBit M₁ ℓ j c,
                           nodeActive M₂ ℓ j c && nodeLeftBit M₂ ℓ j c)
              else []) = if isInt then unionPacket M₁ M₂ (2 * u + 1) else [] := by
              by_cases hu_int : u < 2 ^ d - 1
              · simp only [isInt, hu_int, decide_true, ↓reduceIte, unionPacket]
                have hℓ_lt : ℓ < d := by
                  have hle := (bfsDepth_spec u).1
                  have hlt : 2 ^ bfsDepth u < 2 ^ d := by omega
                  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
                have hleft1 : ∀ c : Fin n,
                    (nodeActive M₁ ℓ j c && nodeLeftBit M₁ ℓ j c) =
                      nodeActive M₁ (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c := by
                  intro c
                  rw [bfsDepth_left, bfsOffset_left, ← nodeLeftBit_eq_nodeActive_left M₁ hℓ_lt]
                  cases hℓ0 : ℓ with
                  | zero => simp [j]
                  | succ ℓ' =>
                    cases hb : nodeLeftBit M₁ (ℓ' + 1) j c with
                    | false => simp
                    | true =>
                      have ha : nodeActive M₁ (ℓ' + 1) j c = true := by
                        rw [nodeActive_succ_eq_or, hb]; rfl
                      simp [ha]
                have hleft2 : ∀ c : Fin n,
                    (nodeActive M₂ ℓ j c && nodeLeftBit M₂ ℓ j c) =
                      nodeActive M₂ (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c := by
                  intro c
                  rw [bfsDepth_left, bfsOffset_left, ← nodeLeftBit_eq_nodeActive_left M₂ hℓ_lt]
                  cases hℓ0 : ℓ with
                  | zero => simp [j]
                  | succ ℓ' =>
                    cases hb : nodeLeftBit M₂ (ℓ' + 1) j c with
                    | false => simp
                    | true =>
                      have ha : nodeActive M₂ (ℓ' + 1) j c = true := by
                        rw [nodeActive_succ_eq_or, hb]; rfl
                      simp [ha]
                have hfilt_eq : (cs.filter fun c ↦
                    (nodeActive M₁ ℓ j c && nodeLeftBit M₁ ℓ j c) ||
                    (nodeActive M₂ ℓ j c && nodeLeftBit M₂ ℓ j c)) =
                    (List.finRange n).filter
                      (nodeActive M (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1))) := by
                  simp only [cs, List.filter_filter]
                  congr 1
                  funext c
                  rw [hleft1 c, hleft2 c, ← nodeActive_matUnion]
                  cases hchild : nodeActive M (bfsDepth (2 * u + 1)) (bfsOffset (2 * u + 1)) c with
                  | false => simp
                  | true =>
                    simp only [Bool.true_and]
                    rw [bfsDepth_left, bfsOffset_left,
                      ← nodeLeftBit_eq_nodeActive_left M hℓ_lt] at hchild
                    cases hℓ0 : ℓ with
                    | zero => simp
                    | succ ℓ' =>
                      rw [hℓ0] at hchild
                      rw [nodeActive_succ_eq_or, hchild]; rfl
                rw [hfilt_eq]
                apply List.map_congr_left
                intro c _
                rw [hleft1 c, hleft2 c]
              · simp [isInt, hu_int]
            rw [henq_eq, ← hblM]
            congr 1
            cases isInt with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              cases hup : unionPacket M₁ M₂ (2 * u + 1) with
              | nil => simp [delimPacket]
              | cons hd' tl' => simp [delimPacket, List.append_assoc]
        -- Outer step 2 (`useQl = false`): process `b_r` of node `u`.
        set pA1 := (prefBits t₁ u).length + (cs.filter (nodeActive M₁ ℓ j)).length
        set pB1 := (prefBits t₂ u).length + (cs.filter (nodeActive M₂ ℓ j)).length
        have hguard2 : (pA1 < A.length || pB1 < B.length) = true := by
          rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          omega
        have hA_slice_R : A.drop pA1 =
            (cs.filter (nodeActive M₁ ℓ j)).map (nodeRightBit M₁ ℓ j) ++
              A.drop (pA1 + (cs.filter (nodeActive M₁ ℓ j)).length) := by
          have hdrop1 : A.drop pA1 =
              ((bfsNodes t₁)[u]'(by rw [length_bfsNodes]; exact hu_lt)).2 ++ remBits t₁ (u +
                1) := by
            rw [show pA1 = (prefBits t₁ u).length + (cs.filter (nodeActive M₁ ℓ j)).length from rfl,
              ← List.drop_drop, hdrop_eq t₁ u hu, hrem_cons t₁ hu_lt, hbl1, List.append_assoc,
              List.drop_left' (List.length_map ..)]
          have hdrop2 : A.drop (pA1 + (cs.filter (nodeActive M₁ ℓ j)).length) =
            remBits t₁ (u + 1) := by
            rw [← List.drop_drop, hdrop1, hbr1, List.drop_left' (List.length_map ..)]
          rw [hdrop1, hdrop2, hbr1]
        have hB_slice_R : B.drop pB1 =
            (cs.filter (nodeActive M₂ ℓ j)).map (nodeRightBit M₂ ℓ j) ++
              B.drop (pB1 + (cs.filter (nodeActive M₂ ℓ j)).length) := by
          have hdrop1 : B.drop pB1 =
              ((bfsNodes t₂)[u]'(by rw [length_bfsNodes]; exact hu_lt)).2 ++ remBits t₂ (u +
                1) := by
            rw [show pB1 = (prefBits t₂ u).length + (cs.filter (nodeActive M₂ ℓ j)).length from rfl,
              ← List.drop_drop, hdrop_eq t₂ u hu, hrem_cons t₂ hu_lt, hbl2, List.append_assoc,
              List.drop_left' (List.length_map ..)]
          have hdrop2 : B.drop (pB1 + (cs.filter (nodeActive M₂ ℓ j)).length) =
            remBits t₂ (u + 1) := by
            rw [← List.drop_drop, hdrop1, hbr2, List.drop_left' (List.length_map ..)]
          rw [hdrop1, hdrop2, hbr2]
        have hleaf_R : ∀ k₁ k₂,
            k₁ < (cs.filter (nodeActive M₁ ℓ j)).length ∨
            k₂ < (cs.filter (nodeActive M₂ ℓ j)).length →
            ∀ (hk₁ : k₁ ≤ (cs.filter (nodeActive M₁ ℓ j)).length)
              (hk₂ : k₂ ≤ (cs.filter (nodeActive M₂ ℓ j)).length),
              (decide (pA1 + k₁ < intA) || decide (pB1 + k₂ < intB)) = isInt := by
          intro k₁ k₂ hlt hk₁ hk₂
          have h1 := hInt_cond t₁
          have h2 := hInt_cond t₂
          have hlen1 : (prefBits t₁ (u + 1)).length =
              pA1 + (cs.filter (nodeActive M₁ ℓ j)).length := by
            rw [hpref_succ t₁ hu_lt, hbl1, hbr1]; simp [pA1]; omega
          have hlen2 : (prefBits t₂ (u + 1)).length =
              pB1 + (cs.filter (nodeActive M₂ ℓ j)).length := by
            rw [hpref_succ t₂ hu_lt, hbl2, hbr2]; simp [pB1]; omega
          by_cases hu_int : u < 2 ^ d - 1
          · have ha := h1.1 hu_int
            have hb := h2.1 hu_int
            simp only [isInt, hu_int, decide_true]
            rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            rcases hlt with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          · have ha := h1.2 hu_int
            have hb := h2.2 hu_int
            simp only [isInt, hu_int, decide_false]
            have hfa : ¬ pA1 + k₁ < intA := by omega
            have hfb : ¬ pB1 + k₂ < intB := by omega
            simp [hfa, hfb]
        set qlMid := qlTail ++ (if isInt then delimPacket (unionPacket M₁ M₂ (2 * u + 1)) else [])
        have hstep2 : unionOuterStep false A intA B intB
            ⟨false, pA1, pB1, qlMid, unionPacket M₁ M₂ u,
              prefBits t u ++ ((bfsNodes t)[u]'(by rw [length_bfsNodes]; exact hu_lt)).1⟩ =
            some ⟨true, (prefBits t₁ (u + 1)).length, (prefBits t₂ (u + 1)).length,
              qlInv (u + 1), [], prefBits t (u + 1)⟩ := by
          unfold unionOuterStep
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hrun := innerRight_run A intA B intB isInt cs
            (nodeActive M₁ ℓ j) (nodeActive M₂ ℓ j) (nodeRightBit M₁ ℓ j) (nodeRightBit M₂ ℓ j)
            pA1 pB1 0 qlMid
            (prefBits t u ++ ((bfsNodes t)[u]'(by rw [length_bfsNodes]; exact hu_lt)).1)
            hA_slice_R hB_slice_R hleaf_R
          rw [show unionPacket M₁ M₂ u =
            cs.map fun c ↦ (nodeActive M₁ ℓ j c, nodeActive M₂ ℓ j c) from rfl]
          rw [hrun]
          simp only [Nat.zero_add, Option.some.injEq]
          have henq_eq : (if isInt then
              (cs.filter fun c ↦
                (nodeActive M₁ ℓ j c && nodeRightBit M₁ ℓ j c) ||
                (nodeActive M₂ ℓ j c && nodeRightBit M₂ ℓ j c)).map
                fun c ↦ (nodeActive M₁ ℓ j c && nodeRightBit M₁ ℓ j c,
                         nodeActive M₂ ℓ j c && nodeRightBit M₂ ℓ j c)
            else []) = if isInt then unionPacket M₁ M₂ (2 * u + 2) else [] := by
            by_cases hu_int : u < 2 ^ d - 1
            · simp only [isInt, hu_int, decide_true, ↓reduceIte, unionPacket]
              have hℓ_lt : ℓ < d := by
                have hle := (bfsDepth_spec u).1
                have hlt : 2 ^ bfsDepth u < 2 ^ d := by omega
                exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
              have hright1 : ∀ c : Fin n,
                  (nodeActive M₁ ℓ j c && nodeRightBit M₁ ℓ j c) =
                    nodeActive M₁ (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c := by
                intro c
                rw [bfsDepth_right, bfsOffset_right, ← nodeRightBit_eq_nodeActive_right M₁ hℓ_lt]
                cases hℓ0 : ℓ with
                | zero => simp [j]
                | succ ℓ' =>
                  cases hb : nodeRightBit M₁ (ℓ' + 1) j c with
                  | false => simp
                  | true =>
                    have ha : nodeActive M₁ (ℓ' + 1) j c = true := by
                      rw [nodeActive_succ_eq_or, hb]; simp
                    simp [ha]
              have hright2 : ∀ c : Fin n,
                  (nodeActive M₂ ℓ j c && nodeRightBit M₂ ℓ j c) =
                    nodeActive M₂ (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c := by
                intro c
                rw [bfsDepth_right, bfsOffset_right, ← nodeRightBit_eq_nodeActive_right M₂ hℓ_lt]
                cases hℓ0 : ℓ with
                | zero => simp [j]
                | succ ℓ' =>
                  cases hb : nodeRightBit M₂ (ℓ' + 1) j c with
                  | false => simp
                  | true =>
                    have ha : nodeActive M₂ (ℓ' + 1) j c = true := by
                      rw [nodeActive_succ_eq_or, hb]; simp
                    simp [ha]
              have hfilt_eq : (cs.filter fun c ↦
                  (nodeActive M₁ ℓ j c && nodeRightBit M₁ ℓ j c) ||
                  (nodeActive M₂ ℓ j c && nodeRightBit M₂ ℓ j c)) =
                  (List.finRange n).filter
                    (nodeActive M (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2))) := by
                simp only [cs, List.filter_filter]
                congr 1
                funext c
                rw [hright1 c, hright2 c, ← nodeActive_matUnion]
                cases hchild : nodeActive M (bfsDepth (2 * u + 2)) (bfsOffset (2 * u + 2)) c with
                | false => simp
                | true =>
                  simp only [Bool.true_and]
                  rw [bfsDepth_right, bfsOffset_right,
                    ← nodeRightBit_eq_nodeActive_right M hℓ_lt] at hchild
                  cases hℓ0 : ℓ with
                  | zero => simp
                  | succ ℓ' =>
                    rw [hℓ0] at hchild
                    rw [nodeActive_succ_eq_or, hchild]; simp
              rw [hfilt_eq]
              apply List.map_congr_left
              intro c _
              rw [hright1 c, hright2 c]
            · simp [isInt, hu_int]
          have hpA_end : pA1 + (cs.filter (nodeActive M₁ ℓ j)).length =
              (prefBits t₁ (u + 1)).length := by
            rw [hpref_succ t₁ hu_lt, hbl1, hbr1]; simp [pA1]; omega
          have hpB_end : pB1 + (cs.filter (nodeActive M₂ ℓ j)).length =
              (prefBits t₂ (u + 1)).length := by
            rw [hpref_succ t₂ hu_lt, hbl2, hbr2]; simp [pB1]; omega
          have hql_end : (if 0 < (if isInt then unionPacket M₁ M₂ (2 * u + 2) else []).length then
              (qlMid ++ if isInt then unionPacket M₁ M₂ (2 * u + 2) else []) ++ [(false, false)]
            else qlMid ++ if isInt then unionPacket M₁ M₂ (2 * u + 2) else []) =
              qlInv (u + 1) := by
            have hstep_ql : (if 0 < (if isInt then unionPacket M₁ M₂ (2 * u +
              2) else []).length then
                (qlMid ++ if isInt then unionPacket M₁ M₂ (2 * u + 2) else []) ++ [(false, false)]
              else qlMid ++ if isInt then unionPacket M₁ M₂ (2 * u + 2) else []) =
                qlMid ++ if isInt then delimPacket (unionPacket M₁ M₂ (2 * u + 2)) else [] := by
              cases isInt with
              | false => simp
              | true =>
                simp only [↓reduceIte]
                cases hup : unionPacket M₁ M₂ (2 * u + 2) with
                | nil => simp [delimPacket]
                | cons hd' tl' => simp [delimPacket, List.append_assoc]
            rw [hstep_ql]
            by_cases hu_int : u < 2 ^ d - 1
            · simp only [qlMid, isInt, hu_int, decide_true, ↓reduceIte, qlInv, qlTail]
              have hmin1 : min u (2 ^ d - 1) = u := Nat.min_eq_left (by omega)
              have hmin2 : min (u + 1) (2 ^ d - 1) = u + 1 := Nat.min_eq_left (by omega)
              rw [hmin1, hmin2]
              have hrange : (List.range (2 * (u + 1) + 1)).drop (u + 1) =
                  (List.range (2 * u + 1)).drop (u + 1) ++ [2 * u + 1, 2 * u + 2] := by
                rw [show 2 * (u + 1) + 1 = ((2 * u + 1) + 1) + 1 by omega,
                  List.range_succ, List.range_succ, List.append_assoc,
                  List.drop_append_of_le_length (by simp; omega)]
                rfl
              rw [hrange, List.flatMap_append]
              simp [List.append_assoc]
            · simp only [qlMid, isInt, hu_int, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.append_nil, qlInv, qlTail]
              have hmin1 : min u (2 ^ d - 1) = 2 ^ d - 1 := Nat.min_eq_right (by omega)
              have hmin2 : min (u + 1) (2 ^ d - 1) = 2 ^ d - 1 := Nat.min_eq_right (by omega)
              rw [hmin1, hmin2]
          rw [henq_eq, ← hbrM]
          simp only [decide_eq_true_eq]
          refine UnionState.ext rfl hpA_end hpB_end hql_end rfl ?_
          rw [hpref_succ t hu_lt]
        -- Combine outer steps 1 and 2, then apply the inductive hypothesis at `u + 1`.
        simp only [unionWhileLoop, hguard1, ↓reduceIte, hstep1, hguard2, hstep2]
        exact ih (u + 1) (by omega) (by omega) fuel' (by omega)
  -- Specialize `hloop` to `u = 0`.
  by_cases hn : n = 0
  · subst hn
    have hA_nil : A = [] := by
      rw [show A = flattenBFS t₁ from rfl, flattenBFS_eq_flatMap]
      rw [List.flatMap_eq_nil_iff]
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨u, hu, rfl⟩
      have hu' : u < numNodes d := by simpa using hu
      have hnd := bfsNodes_getElem_eq_levelNodes t₁ hu'
      rw [levelNodes_buildBRWT_getElem M₁ (bfsDepth_le hu') (bfsOffset_lt u)] at hnd
      simp [hnd]
    have hB_nil : B = [] := by
      rw [show B = flattenBFS t₂ from rfl, flattenBFS_eq_flatMap]
      rw [List.flatMap_eq_nil_iff]
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨u, hu, rfl⟩
      have hu' : u < numNodes d := by simpa using hu
      have hnd := bfsNodes_getElem_eq_levelNodes t₂ hu'
      rw [levelNodes_buildBRWT_getElem M₂ (bfsDepth_le hu') (bfsOffset_lt u)] at hnd
      simp [hnd]
    have hM_nil : flattenBFS t = [] := by
      rw [flattenBFS_eq_flatMap, List.flatMap_eq_nil_iff]
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨u, hu, rfl⟩
      have hu' : u < numNodes d := by simpa using hu
      have hnd := bfsNodes_getElem_eq_levelNodes t hu'
      rw [levelNodes_buildBRWT_getElem M (bfsDepth_le hu') (bfsOffset_lt u)] at hnd
      simp [hnd]
    simp [unionBRWT, unionWhileLoop, unionInitState, hA_nil, hB_nil, hM_nil]
  · have hql0 : qlInv 0 = List.replicate n (true, true) ++ [(false, false)] := by
      have hd0 : bfsDepth 0 = 0 := Nat.log_of_lt (by omega : 1 < 2)
      have ho0 : bfsOffset 0 = 0 := by simp [bfsOffset, hd0]
      have hp0 : unionPacket M₁ M₂ 0 = List.replicate n (true, true) := by
        simp only [unionPacket, hd0, ho0, nodeActive_zero]
        have hfilt : (List.finRange n).filter (nodeActive M 0 0) = List.finRange n := by
          simp
        rw [hfilt]
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp
      have hne0 : unionPacket M₁ M₂ 0 ≠ [] := by
        rw [hp0]
        intro h
        have := congrArg List.length h
        simp [hn] at this
      simp [qlInv, delimPacket, hp0, hn]
    have hrem0_1 : remBits t₁ 0 = A := by
      simp [remBits, A, flattenBFS_eq_flatMap]
    have hrem0_2 : remBits t₂ 0 = B := by
      simp [remBits, B, flattenBFS_eq_flatMap]
    have hinit := hloop 0 (Nat.zero_le _) (A.length + B.length) (by rw [hrem0_1, hrem0_2])
    simpa only [unionBRWT, unionInitState, prefBits, List.take_zero, List.flatMap_nil,
      List.length_nil, hql0] using hinit

end Papers.arxiv_2002_09041
