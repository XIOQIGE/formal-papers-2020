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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.SymmDiff

import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop

/-!
# Core Definitions for Compressed Binary Relation Data Structures (`arXiv:2002.09041`)

This module defines the foundational mathematical objects from Sections 1–3 of
Quijada-Fuentes, Penabad, Ladra, and Gutiérrez, *"Compressed Data Structures for Binary Relations
in Practice"* (`arXiv:2002.09041`, IEEE Access 2020):

## Main definitions

- `isRelated`, `successors`, `predecessors`, `rangeNeighborhood`: the four neighborhood queries
  over a binary relation `R ⊆ A × B` (Section 1, `main.tex:72-80`).
- `BinMatrix`, `BinMatrix.toRel`, `BinMatrix.matUnion`, `BinMatrix.matInter`, `BinMatrix.matDiff`,
  `BinMatrix.matSymmDiff`: finite Boolean matrix representations of binary relations and their
  four set operations.
- `rank1`, `select1`, `activeCols`, `restrictCols`: `rank` and `select` primitives over bitmaps
  and column-subsequence restriction.
- `BRWTTree`, `BRWTTree.IsValid`, `BRWTTree.IsValidNonRoot`, `buildBRWT`, `brwtIsRelated`,
  `decodeBRWT`: conceptual Binary Relation Wavelet Tree (Section 2.2, `main.tex:166-196`).
- `numNodes`, `numBitmaps`, `leftChildId`, `rightChildId`, `isLeafNode`, `levelNodes`,
  `bfsNodes`, `flattenBFS`, `internalBitCount`, `HeapBRWT`, `toHeapBitmaps`: BFS flat-bitmap and
  heap-indexed node-bitmap serializations used by Section 3 algorithms.

## Main results

- Distributivity of `successors`, `predecessors`, and `rangeNeighborhood` over set operations.
- Matrix-to-relation soundness for `matUnion`, `matInter`, `matDiff`, `matSymmDiff`.
- Complete `rank1`/`select1`/`activeCols`/`restrictCols` API.
- Level-order node count, heap-index child formulas, and flat-vs-heap serialization equivalence.
-/

public section

namespace Papers.arxiv_2002_09041

/-! ### Section 1: Abstract Binary Relations and Neighborhood Queries -/

section AbstractRelations

variable {α β : Type*}

/-- Membership test `isRelated(x, y)` for a binary relation `R ⊆ α × β` (`main.tex:75`). -/
@[expose] def isRelated (R : Set (α × β)) (x : α) (y : β) : Prop :=
  (x, y) ∈ R

/-- Successor neighborhood `successors(x) = {y ∈ β | x R y}` (`main.tex:76`). -/
@[expose] def successors (R : Set (α × β)) (x : α) : Set β :=
  {y | (x, y) ∈ R}

/-- Predecessor neighborhood `predecessors(y) = {x ∈ α | x R y}` (`main.tex:77`). -/
@[expose] def predecessors (R : Set (α × β)) (y : β) : Set α :=
  {x | (x, y) ∈ R}

/-- Range neighborhood `rangeNeighborhood(x₁, y₁, x₂, y₂)` (`main.tex:79`). -/
@[expose] def rangeNeighborhood [Preorder α] [Preorder β] (R : Set (α × β))
    (x₁ : α) (y₁ : β) (x₂ : α) (y₂ : β) : Set (α × β) :=
  {p ∈ R | x₁ ≤ p.1 ∧ p.1 ≤ x₂ ∧ y₁ ≤ p.2 ∧ p.2 ≤ y₂}

/-- Characterization of `isRelated` membership. -/
@[simp] theorem isRelated_iff (R : Set (α × β)) (x : α) (y : β) :
    isRelated R x y ↔ (x, y) ∈ R := Iff.rfl

/-- Characterization of membership in `successors`. -/
@[simp] theorem mem_successors_iff (R : Set (α × β)) (x : α) (y : β) :
    y ∈ successors R x ↔ (x, y) ∈ R := Iff.rfl

/-- Characterization of membership in `predecessors`. -/
@[simp] theorem mem_predecessors_iff (R : Set (α × β)) (x : α) (y : β) :
    x ∈ predecessors R y ↔ (x, y) ∈ R := Iff.rfl

/-- Characterization of membership in `rangeNeighborhood`. -/
theorem mem_rangeNeighborhood_iff [Preorder α] [Preorder β] (R : Set (α × β))
    (x₁ : α) (y₁ : β) (x₂ : α) (y₂ : β) (p : α × β) :
    p ∈ rangeNeighborhood R x₁ y₁ x₂ y₂ ↔
      p ∈ R ∧ x₁ ≤ p.1 ∧ p.1 ≤ x₂ ∧ y₁ ≤ p.2 ∧ p.2 ≤ y₂ := Iff.rfl

/-- `successors` distributes over union. -/
theorem successors_union (R₁ R₂ : Set (α × β)) (x : α) :
    successors (R₁ ∪ R₂) x = successors R₁ x ∪ successors R₂ x := rfl

/-- `successors` distributes over intersection. -/
theorem successors_inter (R₁ R₂ : Set (α × β)) (x : α) :
    successors (R₁ ∩ R₂) x = successors R₁ x ∩ successors R₂ x := rfl

/-- `successors` distributes over set difference. -/
theorem successors_diff (R₁ R₂ : Set (α × β)) (x : α) :
    successors (R₁ \ R₂) x = successors R₁ x \ successors R₂ x := rfl

/-- `successors` distributes over symmetric difference. -/
theorem successors_symmDiff (R₁ R₂ : Set (α × β)) (x : α) :
    successors (symmDiff R₁ R₂) x = symmDiff (successors R₁ x) (successors R₂ x) := by
  ext y
  simp [symmDiff, successors]

/-- `predecessors` distributes over union. -/
theorem predecessors_union (R₁ R₂ : Set (α × β)) (y : β) :
    predecessors (R₁ ∪ R₂) y = predecessors R₁ y ∪ predecessors R₂ y := rfl

/-- `predecessors` distributes over intersection. -/
theorem predecessors_inter (R₁ R₂ : Set (α × β)) (y : β) :
    predecessors (R₁ ∩ R₂) y = predecessors R₁ y ∩ predecessors R₂ y := rfl

/-- `predecessors` distributes over set difference. -/
theorem predecessors_diff (R₁ R₂ : Set (α × β)) (y : β) :
    predecessors (R₁ \ R₂) y = predecessors R₁ y \ predecessors R₂ y := rfl

/-- `predecessors` distributes over symmetric difference. -/
theorem predecessors_symmDiff (R₁ R₂ : Set (α × β)) (y : β) :
    predecessors (symmDiff R₁ R₂) y = symmDiff (predecessors R₁ y) (predecessors R₂ y) := by
  ext x
  simp [symmDiff, predecessors]

/-- `rangeNeighborhood` distributes over union. -/
theorem rangeNeighborhood_union [Preorder α] [Preorder β] (R₁ R₂ : Set (α × β))
    (x₁ : α) (y₁ : β) (x₂ : α) (y₂ : β) :
    rangeNeighborhood (R₁ ∪ R₂) x₁ y₁ x₂ y₂ =
      rangeNeighborhood R₁ x₁ y₁ x₂ y₂ ∪ rangeNeighborhood R₂ x₁ y₁ x₂ y₂ := by
  ext p
  simp only [Set.mem_union, mem_rangeNeighborhood_iff]
  tauto

/-- `rangeNeighborhood` distributes over intersection. -/
theorem rangeNeighborhood_inter [Preorder α] [Preorder β] (R₁ R₂ : Set (α × β))
    (x₁ : α) (y₁ : β) (x₂ : α) (y₂ : β) :
    rangeNeighborhood (R₁ ∩ R₂) x₁ y₁ x₂ y₂ =
      rangeNeighborhood R₁ x₁ y₁ x₂ y₂ ∩ rangeNeighborhood R₂ x₁ y₁ x₂ y₂ := by
  ext p
  simp only [Set.mem_inter_iff, mem_rangeNeighborhood_iff]
  tauto

/-- `rangeNeighborhood` distributes over set difference. -/
theorem rangeNeighborhood_diff [Preorder α] [Preorder β] (R₁ R₂ : Set (α × β))
    (x₁ : α) (y₁ : β) (x₂ : α) (y₂ : β) :
    rangeNeighborhood (R₁ \ R₂) x₁ y₁ x₂ y₂ =
      rangeNeighborhood R₁ x₁ y₁ x₂ y₂ \ rangeNeighborhood R₂ x₁ y₁ x₂ y₂ := by
  ext p
  simp only [Set.mem_sdiff, mem_rangeNeighborhood_iff]
  tauto

/-- `rangeNeighborhood` distributes over symmetric difference. -/
theorem rangeNeighborhood_symmDiff [Preorder α] [Preorder β] (R₁ R₂ : Set (α × β))
    (x₁ : α) (y₁ : β) (x₂ : α) (y₂ : β) :
    rangeNeighborhood (symmDiff R₁ R₂) x₁ y₁ x₂ y₂ =
      symmDiff (rangeNeighborhood R₁ x₁ y₁ x₂ y₂) (rangeNeighborhood R₂ x₁ y₁ x₂ y₂) := by
  ext p
  simp only [Set.mem_symmDiff, mem_rangeNeighborhood_iff]
  tauto

end AbstractRelations

/-! ### Finite Binary Relation Matrices and Set Operations -/

/-- A binary relation on `Fin r × Fin c` represented as an `r × c` Boolean matrix. -/
abbrev BinMatrix (r c : ℕ) : Type := Matrix (Fin r) (Fin c) Bool

namespace BinMatrix

/-- The binary relation `Set (Fin r × Fin c)` represented by a Boolean matrix `M`. -/
@[expose] def toRel {r c : ℕ} (M : BinMatrix r c) : Set (Fin r × Fin c) :=
  {p | M p.1 p.2 = true}

/-- Membership in `M.toRel` corresponds to entry equality with `true`. -/
@[simp] theorem mem_toRel_iff {r c : ℕ} (M : BinMatrix r c) (p : Fin r × Fin c) :
    p ∈ M.toRel ↔ M p.1 p.2 = true := Iff.rfl

/-- Pointwise Boolean union of two binary relation matrices. -/
@[expose] def matUnion {r c : ℕ} (A B : BinMatrix r c) : BinMatrix r c :=
  Matrix.of fun i j ↦ A i j || B i j

/-- Pointwise Boolean intersection of two binary relation matrices. -/
@[expose] def matInter {r c : ℕ} (A B : BinMatrix r c) : BinMatrix r c :=
  Matrix.of fun i j ↦ A i j && B i j

/-- Pointwise Boolean difference of two binary relation matrices. -/
@[expose] def matDiff {r c : ℕ} (A B : BinMatrix r c) : BinMatrix r c :=
  Matrix.of fun i j ↦ A i j && !B i j

/-- Pointwise Boolean symmetric difference of two binary relation matrices. -/
@[expose] def matSymmDiff {r c : ℕ} (A B : BinMatrix r c) : BinMatrix r c :=
  Matrix.of fun i j ↦ xor (A i j) (B i j)

/-- Entry evaluation of `matUnion`. -/
@[simp] theorem matUnion_apply {r c : ℕ} (A B : BinMatrix r c) (i : Fin r) (j : Fin c) :
    matUnion A B i j = (A i j || B i j) := rfl

/-- Entry evaluation of `matInter`. -/
@[simp] theorem matInter_apply {r c : ℕ} (A B : BinMatrix r c) (i : Fin r) (j : Fin c) :
    matInter A B i j = (A i j && B i j) := rfl

/-- Entry evaluation of `matDiff`. -/
@[simp] theorem matDiff_apply {r c : ℕ} (A B : BinMatrix r c) (i : Fin r) (j : Fin c) :
    matDiff A B i j = (A i j && !B i j) := rfl

/-- Entry evaluation of `matSymmDiff`. -/
@[simp] theorem matSymmDiff_apply {r c : ℕ} (A B : BinMatrix r c) (i : Fin r) (j : Fin c) :
    matSymmDiff A B i j = xor (A i j) (B i j) := rfl

/-- `matUnion` corresponds to relation union. -/
theorem toRel_matUnion {r c : ℕ} (A B : BinMatrix r c) :
    (matUnion A B).toRel = A.toRel ∪ B.toRel := by
  ext ⟨i, j⟩
  simp

/-- `matInter` corresponds to relation intersection. -/
theorem toRel_matInter {r c : ℕ} (A B : BinMatrix r c) :
    (matInter A B).toRel = A.toRel ∩ B.toRel := by
  ext ⟨i, j⟩
  simp

/-- `matDiff` corresponds to relation difference. -/
theorem toRel_matDiff {r c : ℕ} (A B : BinMatrix r c) :
    (matDiff A B).toRel = A.toRel \ B.toRel := by
  ext ⟨i, j⟩
  simp

/-- `matSymmDiff` corresponds to relation symmetric difference. -/
theorem toRel_matSymmDiff {r c : ℕ} (A B : BinMatrix r c) :
    (matSymmDiff A B).toRel = symmDiff A.toRel B.toRel := by
  ext ⟨i, j⟩
  simp only [mem_toRel_iff, matSymmDiff_apply, Set.mem_symmDiff]
  cases A i j <;> cases B i j <;> decide

/-- Top half (first `2^d` rows) of a `2^(d+1) × c` binary matrix. -/
@[expose] def topHalf {d c : ℕ} (M : BinMatrix (2 ^ (d + 1)) c) : BinMatrix (2 ^ d) c :=
  Matrix.of fun i j ↦ M ⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩ j

/-- Bottom half (last `2^d` rows) of a `2^(d+1) × c` binary matrix. -/
@[expose] def botHalf {d c : ℕ} (M : BinMatrix (2 ^ (d + 1)) c) : BinMatrix (2 ^ d) c :=
  Matrix.of fun i j ↦ M ⟨2 ^ d + i.1, by rw [Nat.pow_succ]; omega⟩ j

/-- Entry evaluation of `topHalf`. -/
@[simp] theorem topHalf_apply {d c : ℕ} (M : BinMatrix (2 ^ (d + 1)) c)
    (i : Fin (2 ^ d)) (j : Fin c) :
    topHalf M i j =
      M ⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩ j := rfl

/-- Entry evaluation of `botHalf`. -/
@[simp] theorem botHalf_apply {d c : ℕ} (M : BinMatrix (2 ^ (d + 1)) c)
    (i : Fin (2 ^ d)) (j : Fin c) :
    botHalf M i j = M ⟨2 ^ d + i.1, by rw [Nat.pow_succ]; omega⟩ j := rfl

/-- Boolean test checking whether column `j` of `M` contains at least one `true` entry. -/
@[expose] def colHasOne {r c : ℕ} (M : BinMatrix r c) (j : Fin c) : Bool :=
  (List.finRange r).any fun i ↦ M i j

/-- `colHasOne M j = true` iff some row `i` has `M i j = true`. -/
theorem colHasOne_eq_true_iff {r c : ℕ} (M : BinMatrix r c) (j : Fin c) :
    colHasOne M j = true ↔ ∃ i : Fin r, M i j = true := by
  simp [colHasOne]

/-- `colHasOne M j = false` iff every row `i` has `M i j = false`. -/
theorem colHasOne_eq_false_iff {r c : ℕ} (M : BinMatrix r c) (j : Fin c) :
    colHasOne M j = false ↔ ∀ i : Fin r, M i j = false := by
  rw [Bool.eq_false_iff, ne_eq, colHasOne_eq_true_iff]
  push Not
  simp

/-- `colHasOne` commutes with `matUnion`. -/
theorem colHasOne_matUnion {r c : ℕ} (A B : BinMatrix r c) (j : Fin c) :
    colHasOne (matUnion A B) j = (colHasOne A j || colHasOne B j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [colHasOne_eq_true_iff, Bool.or_eq_true, matUnion_apply]
  exact ⟨fun ⟨i, h⟩ ↦ h.elim (fun ha ↦ Or.inl ⟨i, ha⟩) (fun hb ↦ Or.inr ⟨i, hb⟩),
    fun h ↦ h.elim (fun ⟨i, ha⟩ ↦ ⟨i, Or.inl ha⟩) (fun ⟨i, hb⟩ ↦ ⟨i, Or.inr hb⟩)⟩

/-- `colHasOne` on a `2^(d+1)`-row matrix equals the disjunction over its top and bottom halves. -/
theorem colHasOne_halves {d c : ℕ} (M : BinMatrix (2 ^ (d + 1)) c) (j : Fin c) :
    colHasOne M j = (colHasOne (topHalf M) j || colHasOne (botHalf M) j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [colHasOne_eq_true_iff, Bool.or_eq_true, topHalf_apply, botHalf_apply]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hlt : i.1 < 2 ^ d
    · exact Or.inl ⟨⟨i.1, hlt⟩, hi⟩
    · refine Or.inr ⟨⟨i.1 - 2 ^ d, by
        have hlt2 : i.1 < 2 ^ (d + 1) := i.2
        have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
        omega⟩, ?_⟩
      convert hi using 2
      ext
      dsimp only
      omega
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨_, hi⟩
    · exact ⟨_, hi⟩

end BinMatrix

/-! ### Bitmap `rank1`, `select1`, and Active-Column Restriction -/

/-- `rank1 bs i` is the number of `true` bits strictly before position `i` in bitmap `bs`. -/
@[expose] def rank1 (bs : List Bool) (i : ℕ) : ℕ :=
  (bs.take i).count true

/-- Helper implementing `select1` with a running index offset `idx`. -/
def select1Aux : List Bool → ℕ → ℕ → Option ℕ
  | [], _, _ => none
  | true :: _, 0, idx => some idx
  | true :: rest, k + 1, idx => select1Aux rest k (idx + 1)
  | false :: rest, k, idx => select1Aux rest k (idx + 1)

/-- `select1 bs k` returns the 0-based position of the `k`-th `true` bit in `bs`, if it exists. -/
def select1 (bs : List Bool) (k : ℕ) : Option ℕ :=
  select1Aux bs k 0

/-- `rank1` at position `0` is `0`. -/
@[simp] theorem rank1_zero (bs : List Bool) : rank1 bs 0 = 0 := rfl

/-- `rank1` on the empty bitmap is `0`. -/
@[simp] theorem rank1_nil (i : ℕ) : rank1 [] i = 0 := by
  simp [rank1]

/-- `rank1` on a `cons` at `i + 1`. -/
@[simp] theorem rank1_cons_succ (b : Bool) (bs : List Bool) (i : ℕ) :
    rank1 (b :: bs) (i + 1) = (if b then 1 else 0) + rank1 bs i := by
  simp only [rank1, List.take_succ_cons, List.count_cons, beq_iff_eq]
  cases b <;> simp [Nat.add_comm]

/-- `rank1` at any position is bounded by the total number of `true` bits. -/
theorem rank1_le_count (bs : List Bool) (i : ℕ) : rank1 bs i ≤ bs.count true := by
  induction bs generalizing i with
  | nil => simp
  | cons b rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [rank1_cons_succ, List.count_cons, beq_iff_eq]
      have h := ih i
      cases b <;> simp <;> omega

/-- `rank1 bs i` equals `bs.count true` whenever `bs.length ≤ i`. -/
theorem rank1_of_length_le (bs : List Bool) {i : ℕ} (hi : bs.length ≤ i) :
    rank1 bs i = bs.count true := by
  simp [rank1, List.take_of_length_le hi]

/-- Stepping `rank1` across position `i < bs.length`. -/
theorem rank1_succ_of_lt (bs : List Bool) {i : ℕ} (hi : i < bs.length) :
    rank1 bs (i + 1) = rank1 bs i + if bs[i] then 1 else 0 := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [rank1_cons_succ, List.getElem_cons_succ]
      rw [ih hi]
      omega

/-- `rank1 bs` is monotone in the position index. -/
@[gcongr] theorem rank1_mono (bs : List Bool) {i j : ℕ} (hij : i ≤ j) :
    rank1 bs i ≤ rank1 bs j := by
  induction bs generalizing i j with
  | nil => simp
  | cons b rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [rank1_cons_succ]
        have h := ih (Nat.le_of_succ_le_succ hij)
        omega

/-- At a `true` bit `bs[i] = true`, `rank1 bs i` is strictly less than `bs.count true`. -/
theorem rank1_lt_count_of_getElem (bs : List Bool) {i : ℕ} (hi : i < bs.length)
    (hb : bs[i] = true) : rank1 bs i < bs.count true := by
  have hstep := rank1_succ_of_lt bs hi
  simp only [hb, ↓reduceIte] at hstep
  have hle := rank1_le_count bs (i + 1)
  omega

/-- If `i < j` and `bs[i] = true`, then `rank1 bs i < rank1 bs j`. -/
theorem rank1_strictMono_of_getElem (bs : List Bool) {i j : ℕ} (hij : i < j)
    (hi : i < bs.length) (hb : bs[i] = true) : rank1 bs i < rank1 bs j := by
  have hstep := rank1_succ_of_lt bs hi
  simp only [hb, ↓reduceIte] at hstep
  have hle := rank1_mono bs (show i + 1 ≤ j by omega)
  omega

private theorem select1Aux_shift (bs : List Bool) (k idx : ℕ) :
    select1Aux bs k idx = (select1Aux bs k 0).map (· + idx) := by
  induction bs generalizing k idx with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [select1Aux]
      rw [ih k (idx + 1), ih k 1, Option.map_map]
      congr 1
      funext x
      simp only [Function.comp_apply]
      omega
    | true =>
      cases k with
      | zero => simp [select1Aux]
      | succ k =>
        simp only [select1Aux]
        rw [ih k (idx + 1), ih k 1, Option.map_map]
        congr 1
        funext x
        simp only [Function.comp_apply]
        omega

/-- `select1` on `nil` returns `none`. -/
@[simp] theorem select1_nil (k : ℕ) : select1 [] k = none := by rfl

/-- `select1` on `true :: rest` at `0` returns `some 0`. -/
@[simp] theorem select1_cons_true_zero (rest : List Bool) :
    select1 (true :: rest) 0 = some 0 := by rfl

/-- `select1` on `true :: rest` at `k + 1`. -/
@[simp] theorem select1_cons_true_succ (rest : List Bool) (k : ℕ) :
    select1 (true :: rest) (k + 1) = (select1 rest k).map (· + 1) := by
  simpa [select1, select1Aux] using select1Aux_shift rest k 1

/-- `select1` on `false :: rest`. -/
@[simp] theorem select1_cons_false (rest : List Bool) (k : ℕ) :
    select1 (false :: rest) k = (select1 rest k).map (· + 1) := by
  simpa [select1, select1Aux] using select1Aux_shift rest k 1

/-- Any index returned by `select1` lies within the bitmap length and holds `true`. -/
theorem select1_spec (bs : List Bool) {k i : ℕ} (h : select1 bs k = some i) :
    ∃ (hi : i < bs.length), bs[i] = true := by
  induction bs generalizing k i with
  | nil => simp at h
  | cons b rest ih =>
    cases b with
    | false =>
      rw [select1_cons_false] at h
      rcases Option.map_eq_some_iff.mp h with ⟨j, hj, rfl⟩
      rcases ih hj with ⟨hjlt, hbj⟩
      exact ⟨Nat.succ_lt_succ hjlt, hbj⟩
    | true =>
      cases k with
      | zero =>
        simp only [select1_cons_true_zero, Option.some.injEq] at h
        subst h
        exact ⟨Nat.zero_lt_succ _, rfl⟩
      | succ k =>
        rw [select1_cons_true_succ] at h
        rcases Option.map_eq_some_iff.mp h with ⟨j, hj, rfl⟩
        rcases ih hj with ⟨hjlt, hbj⟩
        exact ⟨Nat.succ_lt_succ hjlt, hbj⟩

/-- `rank1` is a left inverse to `select1`. -/
theorem rank1_select1 (bs : List Bool) {k i : ℕ} (h : select1 bs k = some i) :
    rank1 bs i = k := by
  induction bs generalizing k i with
  | nil => simp at h
  | cons b rest ih =>
    cases b with
    | false =>
      rw [select1_cons_false] at h
      rcases Option.map_eq_some_iff.mp h with ⟨j, hj, rfl⟩
      simp [ih hj]
    | true =>
      cases k with
      | zero =>
        simp only [select1_cons_true_zero, Option.some.injEq] at h
        subst h
        simp
      | succ k =>
        rw [select1_cons_true_succ] at h
        rcases Option.map_eq_some_iff.mp h with ⟨j, hj, rfl⟩
        simp [ih hj, Nat.add_comm]

/-- `select1` recovers any index `i` where `bs[i] = true` from `rank1 bs i`. -/
theorem select1_rank1 (bs : List Bool) {i : ℕ} (hi : i < bs.length) (hb : bs[i] = true) :
    select1 bs (rank1 bs i) = some i := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hb
      subst hb
      simp
    | succ i =>
      have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getElem_cons_succ] at hb
      cases b with
      | false =>
        simp only [rank1_cons_succ, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          select1_cons_false]
        rw [ih hi' hb]
        rfl
      | true =>
        simp only [rank1_cons_succ, ↓reduceIte, Nat.add_comm 1, select1_cons_true_succ]
        rw [ih hi' hb]
        rfl

/-- `select1 bs k` succeeds iff `k < bs.count true`. -/
theorem select1_isSome_iff (bs : List Bool) (k : ℕ) :
    (select1 bs k).isSome ↔ k < bs.count true := by
  induction bs generalizing k with
  | nil => simp
  | cons b rest ih =>
    cases b with
    | false =>
      simp [select1_cons_false, ih]
    | true =>
      cases k with
      | zero => simp
      | succ k =>
        simp [select1_cons_true_succ, ih]

/-- `select1` is strictly monotone in `k`. -/
theorem select1_strictMono (bs : List Bool) {k₁ k₂ i₁ i₂ : ℕ}
    (h₁ : select1 bs k₁ = some i₁) (h₂ : select1 bs k₂ = some i₂) (hk : k₁ < k₂) :
    i₁ < i₂ := by
  by_contra hge
  have hle : i₂ ≤ i₁ := Nat.le_of_not_lt hge
  have hr : rank1 bs i₂ ≤ rank1 bs i₁ := rank1_mono bs hle
  rw [rank1_select1 bs h₁, rank1_select1 bs h₂] at hr
  omega

/-- The strictly increasing list of 0-based indices where bitmap `bs` holds `true`. -/
def activeCols (bs : List Bool) : List ℕ :=
  (List.range bs.length).filter fun i ↦ bs.getD i false

private theorem activeCols_cons_aux (b : Bool) (rest : List Bool) :
    activeCols (b :: rest) =
      (if b then [0] else []) ++ (activeCols rest).map (· + 1) := by
  simp only [activeCols, List.length_cons, List.range_succ_eq_map, List.filter_cons,
    List.getD_cons_zero]
  rw [List.filter_map]
  have hcomp : ((fun i ↦ (b :: rest).getD i false) ∘ Nat.succ) = fun i ↦ rest.getD i false := by
    funext i
    simp
  rw [hcomp]
  cases b <;> simp

/-- `activeCols` of the empty list is empty. -/
@[simp] theorem activeCols_nil : activeCols [] = [] := by rfl

/-- Characterization of `activeCols bs` as filtering `List.range bs.length`. -/
theorem activeCols_eq_filter_range (bs : List Bool) :
    activeCols bs = (List.range bs.length).filter fun i ↦ bs.getD i false := by rfl

/-- Membership characterization for `activeCols bs`. -/
theorem mem_activeCols_iff (bs : List Bool) (c : ℕ) :
    c ∈ activeCols bs ↔ c < bs.length ∧ bs.getD c false = true := by
  simp [activeCols]

/-- The number of active columns equals `bs.count true`. -/
@[simp] theorem length_activeCols (bs : List Bool) :
    (activeCols bs).length = bs.count true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [activeCols_cons_aux, List.length_append, List.length_map, ih, List.count_cons]
    cases b <;> simp [Nat.add_comm]

/-- Indexing into `activeCols bs` matches `select1 bs`. -/
theorem activeCols_getElem_eq_select1 (bs : List Bool) {k : ℕ} (hk : k < (activeCols bs).length) :
    select1 bs k = some (activeCols bs)[k] := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b rest ih =>
    cases b with
    | false =>
      have hk' : k < (activeCols rest).length := by
        simpa [length_activeCols] using hk
      have heq : (activeCols (false :: rest))[k] = (activeCols rest)[k] + 1 := by
        simp [activeCols_cons_aux]
      rw [select1_cons_false, ih hk', heq]
      rfl
    | true =>
      cases k with
      | zero =>
        simp [activeCols_cons_aux]
      | succ k =>
        have hk' : k < (activeCols rest).length := by
          simp only [length_activeCols, List.count_cons, beq_self_eq_true, ↓reduceIte] at hk ⊢
          omega
        have heq : (activeCols (true :: rest))[k + 1] = (activeCols rest)[k] + 1 := by
          simp [activeCols_cons_aux]
        rw [select1_cons_true_succ, ih hk', heq]
        rfl

/-- Every entry of `activeCols bs` is `< bs.length` and holds `true`. -/
theorem activeCols_getElem_spec (bs : List Bool) {k : ℕ} (hk : k < (activeCols bs).length) :
    ∃ (hi : (activeCols bs)[k] < bs.length), bs[(activeCols bs)[k]] = true :=
  select1_spec bs (activeCols_getElem_eq_select1 bs hk)

/-- Accessing `activeCols bs` at `rank1 bs i` recovers `i` whenever `bs[i] = true`. -/
theorem activeCols_rank1 (bs : List Bool) {i : ℕ} (hi : i < bs.length) (hb : bs[i] = true) :
    (activeCols bs)[rank1 bs i]'(by
      rw [length_activeCols]; exact rank1_lt_count_of_getElem bs hi hb) = i := by
  have h1 := activeCols_getElem_eq_select1 bs
    (by rw [length_activeCols]; exact rank1_lt_count_of_getElem bs hi hb)
  have h2 := select1_rank1 bs hi hb
  rw [h2] at h1
  exact Option.some.inj h1.symm

/-- Restrict a binary matrix `M : BinMatrix r c` to the columns where `bs` is `true`. -/
def restrictCols {r c : ℕ} (bs : List Bool) (hbs : bs.length = c) (M : BinMatrix r c) :
    BinMatrix r (bs.count true) :=
  Matrix.of fun i k ↦
    let hk : k.1 < (activeCols bs).length := by rw [length_activeCols]; exact k.2
    let colIdx : Fin c := ⟨(activeCols bs)[k.1], hbs ▸ (activeCols_getElem_spec bs hk).1⟩
    M i colIdx

/-- Evaluating `restrictCols` at column `k` looks up the `k`-th active column of `M`. -/
theorem restrictCols_apply {r c : ℕ} (bs : List Bool) (hbs : bs.length = c) (M : BinMatrix r c)
    (i : Fin r) (k : Fin (bs.count true)) :
    restrictCols bs hbs M i k =
      M i ⟨(activeCols bs)[k.1]'(by rw [length_activeCols]; exact k.2),
        hbs ▸ (activeCols_getElem_spec bs (by rw [length_activeCols]; exact k.2)).1⟩ := by rfl

/-- Evaluating `restrictCols` at `rank1 bs j` recovers column `j` whenever `bs[j] = true`. -/
theorem restrictCols_rank1 {r c : ℕ} (bs : List Bool) (hbs : bs.length = c) (M : BinMatrix r c)
    (i : Fin r) (j : Fin c) (hb : bs[j.1]'(hbs.symm ▸ j.2) = true) :
    restrictCols bs hbs M i
      ⟨rank1 bs j.1, rank1_lt_count_of_getElem bs (hbs.symm ▸ j.2) hb⟩ = M i j := by
  rw [restrictCols_apply]
  congr 1
  ext
  exact activeCols_rank1 bs (hbs.symm ▸ j.2) hb

/-! ### Section 2.2: Conceptual Binary Relation Wavelet Tree (BRWT) -/

/-- Conceptual Binary Relation Wavelet Tree of height `d`, representing `2^(d+1)` rows
(`main.tex:166-196`). Each node stores top-half bitmap `bl` and bottom-half bitmap `br`. -/
inductive BRWTTree : ℕ → Type where
  /-- Leaf node representing 2 rows (`bl` for the top row, `br` for the bottom row). -/
  | leaf (bl br : List Bool) : BRWTTree 0
  /-- Internal node splitting `2^(d+2)` rows into top half (`left`) and bottom half (`right`). -/
  | node {d : ℕ} (bl br : List Bool) (left right : BRWTTree d) : BRWTTree (d + 1)
  deriving DecidableEq, Repr

namespace BRWTTree

/-- Top-half bitmap `b_l` stored at the root of a BRWT subtree. -/
@[expose] def bl : ∀ {d : ℕ}, BRWTTree d → List Bool
  | _, .leaf bl _ => bl
  | _, .node bl _ _ _ => bl

/-- Bottom-half bitmap `b_r` stored at the root of a BRWT subtree. -/
@[expose] def br : ∀ {d : ℕ}, BRWTTree d → List Bool
  | _, .leaf _ br => br
  | _, .node _ br _ _ => br

/-- Number of columns (objects) represented at the root of a BRWT subtree. -/
@[expose] def width {d : ℕ} (t : BRWTTree d) : ℕ :=
  t.bl.length

/-- Top-half bitmap of a leaf BRWT. -/
@[simp] theorem bl_leaf (bl br : List Bool) : (BRWTTree.leaf bl br).bl = bl := by rfl

/-- Bottom-half bitmap of a leaf BRWT. -/
@[simp] theorem br_leaf (bl br : List Bool) : (BRWTTree.leaf bl br).br = br := by rfl

/-- Top-half bitmap of an internal BRWT node. -/
@[simp] theorem bl_node {d : ℕ} (bl br : List Bool) (left right : BRWTTree d) :
    (BRWTTree.node bl br left right).bl = bl := by rfl

/-- Bottom-half bitmap of an internal BRWT node. -/
@[simp] theorem br_node {d : ℕ} (bl br : List Bool) (left right : BRWTTree d) :
    (BRWTTree.node bl br left right).br = br := by rfl

/-- Width of a leaf BRWT. -/
@[simp] theorem width_leaf (bl br : List Bool) : (BRWTTree.leaf bl br).width = bl.length := by rfl

/-- Width of an internal BRWT node. -/
@[simp] theorem width_node {d : ℕ} (bl br : List Bool) (left right : BRWTTree d) :
    (BRWTTree.node bl br left right).width = bl.length := by rfl

/-- Structural invariant for a non-root BRWT subtree: equal `bl`/`br` lengths, every column has
at least one `1` bit (`bl[j] || br[j] = true`), and child widths match `count true`. -/
def IsValidNonRoot : ∀ {d : ℕ}, BRWTTree d → Prop
  | _, .leaf bl br =>
      bl.length = br.length ∧
      ∀ (j : ℕ) (h1 : j < bl.length) (h2 : j < br.length), (bl[j] || br[j]) = true
  | _, .node bl br left right =>
      bl.length = br.length ∧
      (∀ (j : ℕ) (h1 : j < bl.length) (h2 : j < br.length), (bl[j] || br[j]) = true) ∧
      left.width = bl.count true ∧
      right.width = br.count true ∧
      left.IsValidNonRoot ∧
      right.IsValidNonRoot

/-- Structural invariant for a root BRWT: equal `bl`/`br` lengths, child widths match `count true`,
and all proper subtrees satisfy `IsValidNonRoot`. Root columns may be all-zero. -/
def IsValid : ∀ {d : ℕ}, BRWTTree d → Prop
  | _, .leaf bl br => bl.length = br.length
  | _, .node bl br left right =>
      bl.length = br.length ∧
      left.width = bl.count true ∧
      right.width = br.count true ∧
      left.IsValidNonRoot ∧
      right.IsValidNonRoot

/-- Every valid non-root BRWT is also a valid root BRWT. -/
theorem IsValidNonRoot.toIsValid : ∀ {d : ℕ} {t : BRWTTree d}, t.IsValidNonRoot → t.IsValid
  | _, .leaf _ _, h => h.1
  | _, .node _ _ _ _, h => ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- In any valid BRWT, `bl` and `br` have equal length. -/
theorem IsValid.bl_length_eq_br_length : ∀ {d : ℕ} {t : BRWTTree d},
    t.IsValid → t.bl.length = t.br.length
  | _, .leaf _ _, h => h
  | _, .node _ _ _ _, h => h.1

/-- Non-root validity characterization for a leaf. -/
theorem isValidNonRoot_leaf_iff (bl br : List Bool) :
    (BRWTTree.leaf bl br).IsValidNonRoot ↔
      bl.length = br.length ∧
      ∀ (j : ℕ) (h1 : j < bl.length) (h2 : j < br.length), (bl[j] || br[j]) = true := Iff.rfl

/-- Non-root validity characterization for an internal node. -/
theorem isValidNonRoot_node_iff {d : ℕ} (bl br : List Bool) (left right : BRWTTree d) :
    (BRWTTree.node bl br left right).IsValidNonRoot ↔
      bl.length = br.length ∧
      (∀ (j : ℕ) (h1 : j < bl.length) (h2 : j < br.length), (bl[j] || br[j]) = true) ∧
      left.width = bl.count true ∧
      right.width = br.count true ∧
      left.IsValidNonRoot ∧
      right.IsValidNonRoot := Iff.rfl

/-- Root validity characterization for a leaf. -/
@[simp] theorem isValid_leaf_iff (bl br : List Bool) :
    (BRWTTree.leaf bl br).IsValid ↔ bl.length = br.length := Iff.rfl

/-- Root validity characterization for an internal node. -/
theorem isValid_node_iff {d : ℕ} (bl br : List Bool) (left right : BRWTTree d) :
    (BRWTTree.node bl br left right).IsValid ↔
      bl.length = br.length ∧
      left.width = bl.count true ∧
      right.width = br.count true ∧
      left.IsValidNonRoot ∧
      right.IsValidNonRoot := Iff.rfl

end BRWTTree

/-- Build the canonical BRWT representing a `2^(d+1) × n` binary relation matrix. -/
def buildBRWT : ∀ {d n : ℕ}, BinMatrix (2 ^ (d + 1)) n → BRWTTree d
  | 0, n, M =>
      let bl := List.ofFn fun j : Fin n ↦ M ⟨0, by decide⟩ j
      let br := List.ofFn fun j : Fin n ↦ M ⟨1, by decide⟩ j
      .leaf bl br
  | d + 1, n, M =>
      let Mtop := BinMatrix.topHalf M
      let Mbot := BinMatrix.botHalf M
      let bl := List.ofFn fun j : Fin n ↦ BinMatrix.colHasOne Mtop j
      let br := List.ofFn fun j : Fin n ↦ BinMatrix.colHasOne Mbot j
      let left := buildBRWT (restrictCols bl (List.length_ofFn) Mtop)
      let right := buildBRWT (restrictCols br (List.length_ofFn) Mbot)
      .node bl br left right

/-- Width of `buildBRWT M` equals the number of columns `n`. -/
@[simp] theorem buildBRWT_width : ∀ {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n),
    (buildBRWT M).width = n
  | 0, _, _ => by simp [buildBRWT, BRWTTree.width, BRWTTree.bl]
  | _ + 1, _, _ => by simp [buildBRWT, BRWTTree.width, BRWTTree.bl]

/-- Constructor equation for `buildBRWT` at height `0` (2 rows). -/
theorem buildBRWT_zero {n : ℕ} (M : BinMatrix 2 n) :
    buildBRWT (d := 0) M =
      .leaf (List.ofFn fun j : Fin n ↦ M ⟨0, by decide⟩ j)
            (List.ofFn fun j : Fin n ↦ M ⟨1, by decide⟩ j) := by rfl

/-- Constructor equation for `buildBRWT` at height `d + 1` (`2^(d+2)` rows). -/
theorem buildBRWT_succ {d n : ℕ} (M : BinMatrix (2 ^ (d + 2)) n) :
    buildBRWT (d := d + 1) M =
      let bl := List.ofFn fun j : Fin n ↦ BinMatrix.colHasOne (BinMatrix.topHalf M) j
      let br := List.ofFn fun j : Fin n ↦ BinMatrix.colHasOne (BinMatrix.botHalf M) j
      .node bl br
        (buildBRWT (restrictCols bl List.length_ofFn (BinMatrix.topHalf M)))
        (buildBRWT (restrictCols br List.length_ofFn (BinMatrix.botHalf M))) := by rfl

/-- Top-down compressed `isRelated` query on a `BRWTTree` using `rank1` (`main.tex:169-190`). -/
def brwtIsRelated : ∀ {d : ℕ}, BRWTTree d → Fin (2 ^ (d + 1)) → ℕ → Bool
  | 0, .leaf bl br, r, c =>
      if r.1 = 0 then bl.getD c false else br.getD c false
  | d + 1, .node bl br left right, r, c =>
      if hr : r.1 < 2 ^ (d + 1) then
        if bl.getD c false then brwtIsRelated left ⟨r.1, hr⟩ (rank1 bl c) else false
      else
        if br.getD c false then
          brwtIsRelated right
            ⟨r.1 - 2 ^ (d + 1), by
              have hlt : r.1 < 2 ^ (d + 2) := r.2
              have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
              omega⟩
            (rank1 br c)
        else false

/-- `brwtIsRelated` equation at a leaf. -/
@[simp] theorem brwtIsRelated_leaf (bl br : List Bool) (r : Fin 2) (c : ℕ) :
    brwtIsRelated (.leaf bl br) r c =
      if r.1 = 0 then bl.getD c false else br.getD c false := by rfl

/-- `brwtIsRelated` equation on the top half of an internal node. -/
theorem brwtIsRelated_node_top {d : ℕ} (bl br : List Bool) (left right : BRWTTree d)
    (r : Fin (2 ^ (d + 2))) (hr : r.1 < 2 ^ (d + 1)) (c : ℕ) :
    brwtIsRelated (.node bl br left right) r c =
      if bl.getD c false then brwtIsRelated left ⟨r.1, hr⟩ (rank1 bl c) else false := by
  simp [brwtIsRelated, hr]

/-- `brwtIsRelated` equation on the bottom half of an internal node. -/
theorem brwtIsRelated_node_bot {d : ℕ} (bl br : List Bool) (left right : BRWTTree d)
    (r : Fin (2 ^ (d + 2))) (hr : ¬ r.1 < 2 ^ (d + 1)) (c : ℕ) :
    brwtIsRelated (.node bl br left right) r c =
      if br.getD c false then
        brwtIsRelated right
          ⟨r.1 - 2 ^ (d + 1), by
            have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
            omega⟩
          (rank1 br c)
      else false := by
  simp [brwtIsRelated, hr]

/-- Decode a `BRWTTree d` back into its `2^(d+1) × t.width` binary relation matrix. -/
def decodeBRWT {d : ℕ} (t : BRWTTree d) : BinMatrix (2 ^ (d + 1)) t.width :=
  Matrix.of fun r c ↦ brwtIsRelated t r c.1

/-- Entry evaluation of `decodeBRWT`. -/
@[simp] theorem decodeBRWT_apply {d : ℕ} (t : BRWTTree d)
    (r : Fin (2 ^ (d + 1))) (c : Fin t.width) :
    decodeBRWT t r c = brwtIsRelated t r c.1 := by rfl

/-! ### Heap Indexing and Level-Order (BFS) Serialization of BRWTs -/

/-- Total number of nodes `2^(d+1) - 1` in a full binary tree of height `d`. -/
@[expose] def numNodes (d : ℕ) : ℕ :=
  2 ^ (d + 1) - 1

/-- Total number of node bitmaps `2 * (2^(d+1) - 1)` (two per node: `b_l` and `b_r`). -/
@[expose] def numBitmaps (d : ℕ) : ℕ :=
  2 * numNodes d

/-- Left-child bitmap identifier `idCh_left = (idNode + 1) * 2` (`main.tex:389, 454`). -/
@[expose] def leftChildId (idNode : ℕ) : ℕ :=
  (idNode + 1) * 2

/-- Right-child bitmap identifier `idCh_right = (idNode + 2) * 2` (`main.tex:390, 459`). -/
@[expose] def rightChildId (idNode : ℕ) : ℕ :=
  (idNode + 2) * 2

/-- Root node test `isRootNode(idNode)` (`main.tex:423`). -/
@[expose] def isRootNode (idNode : ℕ) : Bool :=
  idNode == 0

/-- Leaf node test `isLeaf(idNode)` for heap-indexed BRWTs of height `d` (`main.tex:399, 451`). -/
@[expose] def isLeafNode (d idNode : ℕ) : Bool :=
  decide (2 * (2 ^ d - 1) ≤ idNode)

/-- Left child formula matches `2 * (2 * u + 1)` when `idNode = 2 * u`. -/
theorem leftChildId_two_mul (u : ℕ) : leftChildId (2 * u) = 2 * (2 * u + 1) := by
  simp only [leftChildId]
  omega

/-- Right child formula matches `2 * (2 * u + 2)` when `idNode = 2 * u`. -/
theorem rightChildId_two_mul (u : ℕ) : rightChildId (2 * u) = 2 * (2 * u + 2) := by
  simp only [rightChildId]
  omega

/-- Algebraic node count identity: `numNodes d + 1 = 2 ^ (d + 1)`. -/
theorem numNodes_succ_eq (d : ℕ) : numNodes d + 1 = 2 ^ (d + 1) := by
  simp only [numNodes]
  have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  omega

/-- Every height-`d` BRWT has at least `1` node (`0 < numNodes d`). -/
theorem numNodes_pos (d : ℕ) : 0 < numNodes d := by
  have h := numNodes_succ_eq d
  have hge : 2 ≤ 2 ^ (d + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Every internal node `u < 2 ^ d - 1` has its left child `2 * u + 1 < numNodes d`. -/
theorem left_child_lt_numNodes {d u : ℕ} (hu : u < 2 ^ d - 1) : 2 * u + 1 < numNodes d := by
  have h := numNodes_succ_eq d
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

/-- Every internal node `u < 2 ^ d - 1` has its right child `2 * u + 2 < numNodes d`. -/
theorem right_child_lt_numNodes {d u : ℕ} (hu : u < 2 ^ d - 1) : 2 * u + 2 < numNodes d := by
  have h := numNodes_succ_eq d
  have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  omega

/-- Valid node index `u < numNodes d` yields a valid even bitmap index `2 * u < numBitmaps d`. -/
theorem two_mul_lt_numBitmaps {d u : ℕ} (hu : u < numNodes d) : 2 * u < numBitmaps d := by
  simp only [numBitmaps]
  omega

/-- Valid node index `u < numNodes d` yields a valid odd bitmap index `2 * u + 1 < numBitmaps d`. -/
theorem two_mul_add_one_lt_numBitmaps {d u : ℕ} (hu : u < numNodes d) :
    2 * u + 1 < numBitmaps d := by
  simp only [numBitmaps]
  omega

/-- Any bitmap index `k < numBitmaps d` maps to a valid node index `k / 2 < numNodes d`. -/
theorem lt_numNodes_of_lt_numBitmaps {d k : ℕ} (hk : k < numBitmaps d) : k / 2 < numNodes d := by
  simp only [numBitmaps] at hk
  omega

/-- `isRootNode 0 = true`. -/
@[simp] theorem isRootNode_zero : isRootNode 0 = true := by rfl

/-- Non-zero even heap indices are not the root node. -/
@[simp] theorem isRootNode_two_mul_succ (u : ℕ) : isRootNode (2 * (u + 1)) = false := by
  simp [isRootNode]

/-- Internal node index `u < 2 ^ d - 1` satisfies `isLeafNode d (2 * u) = false`. -/
theorem isLeafNode_two_mul_eq_false {d u : ℕ} (hu : u < 2 ^ d - 1) :
    isLeafNode d (2 * u) = false := by
  simp only [isLeafNode, decide_eq_false_iff_not]
  omega

/-- The list of `(bl, br)` pairs at depth `ℓ` (0 = root) in left-to-right order. -/
def levelNodes : ∀ {d : ℕ}, BRWTTree d → ℕ → List (List Bool × List Bool)
  | 0, .leaf bl br, 0 => [(bl, br)]
  | 0, .leaf _ _, _ + 1 => []
  | _ + 1, .node bl br _ _, 0 => [(bl, br)]
  | _ + 1, .node _ _ left right, ℓ + 1 => levelNodes left ℓ ++ levelNodes right ℓ

/-- Depth 0 of any `BRWTTree` has only its root `(bl, br)` pair. -/
@[simp] theorem levelNodes_zero : ∀ {d : ℕ} (t : BRWTTree d),
    levelNodes t 0 = [(t.bl, t.br)]
  | 0, .leaf _ _ => rfl
  | _ + 1, .node _ _ _ _ => rfl

/-- Depth `ℓ + 1` of an internal node is the concatenation of depth `ℓ` of its children. -/
@[simp] theorem levelNodes_node_succ {d : ℕ} (bl br : List Bool) (left right : BRWTTree d) (ℓ : ℕ) :
    levelNodes (.node bl br left right) (ℓ + 1) =
      levelNodes left ℓ ++ levelNodes right ℓ := by rfl

/-- Depth `ℓ ≤ d` of a height-`d` BRWT contains exactly `2^ℓ` nodes. -/
theorem length_levelNodes : ∀ {d : ℕ} (t : BRWTTree d) {ℓ : ℕ}, ℓ ≤ d →
    (levelNodes t ℓ).length = 2 ^ ℓ
  | 0, .leaf _ _, 0, _ => rfl
  | 0, .leaf _ _, _ + 1, h => by omega
  | _ + 1, .node _ _ _ _, 0, _ => rfl
  | _ + 1, .node _ _ left right, ℓ + 1, h => by
      simp only [levelNodes_node_succ, List.length_append]
      rw [length_levelNodes left (by omega), length_levelNodes right (by omega), Nat.pow_succ]
      omega

/-- All `(bl, br)` pairs of a `BRWTTree d` in breadth-first (level-order) traversal. -/
def bfsNodes {d : ℕ} (t : BRWTTree d) : List (List Bool × List Bool) :=
  (List.range (d + 1)).flatMap (levelNodes t)

private theorem sum_pow_two_range (k : ℕ) :
    ((List.range k).map (fun ℓ ↦ 2 ^ ℓ)).sum = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- `bfsNodes t` has length `numNodes d = 2^(d+1) - 1`. -/
@[simp] theorem length_bfsNodes {d : ℕ} (t : BRWTTree d) :
    (bfsNodes t).length = numNodes d := by
  simp only [bfsNodes, List.length_flatMap, numNodes]
  have hmap : (List.range (d + 1)).map (fun ℓ ↦ (levelNodes t ℓ).length) =
      (List.range (d + 1)).map (fun ℓ ↦ 2 ^ ℓ) := by
    apply List.map_congr_left
    intro ℓ hℓ
    exact length_levelNodes t (Nat.lt_succ_iff.mp (List.mem_range.mp hℓ))
  rw [hmap, sum_pow_two_range]

/-- Flat BFS bitmap representation concatenating `b_l ++ b_r` of every node in level order
(used by Algorithm 1 `UnionBRWT`, `main.tex:254-314`). -/
def flattenBFS {d : ℕ} (t : BRWTTree d) : List Bool :=
  (bfsNodes t).flatMap fun p ↦ p.1 ++ p.2

/-- Equation expressing `flattenBFS t` in terms of `bfsNodes t`. -/
theorem flattenBFS_eq_flatMap {d : ℕ} (t : BRWTTree d) :
    flattenBFS t = (bfsNodes t).flatMap fun p ↦ p.1 ++ p.2 := by rfl

/-- Equation expressing `bfsNodes t` in terms of `levelNodes t`. -/
theorem bfsNodes_eq_flatMap {d : ℕ} (t : BRWTTree d) :
    bfsNodes t = (List.range (d + 1)).flatMap (levelNodes t) := by rfl

/-- Total number of bits belonging to internal (non-leaf) nodes in `flattenBFS t`. -/
def internalBitCount {d : ℕ} (t : BRWTTree d) : ℕ :=
  (((List.range d).flatMap (levelNodes t)).flatMap fun p ↦ p.1 ++ p.2).length

/-- Equation expressing `internalBitCount t` via the first `d` levels. -/
theorem internalBitCount_eq {d : ℕ} (t : BRWTTree d) :
    internalBitCount t =
      (((List.range d).flatMap (levelNodes t)).flatMap fun p ↦ p.1 ++ p.2).length := by rfl

/-- Leaf-level flat bits of `t`. -/
def leafBits {d : ℕ} (t : BRWTTree d) : List Bool :=
  (levelNodes t d).flatMap fun p ↦ p.1 ++ p.2

/-- `flattenBFS t` splits cleanly into internal-node bits followed by leaf-node bits. -/
theorem flattenBFS_eq_internal_append_leaf {d : ℕ} (t : BRWTTree d) :
    flattenBFS t =
      (((List.range d).flatMap (levelNodes t)).flatMap fun p ↦ p.1 ++ p.2) ++ leafBits t := by
  simp [flattenBFS, bfsNodes, leafBits, List.range_succ, List.flatMap_append]

/-- Heap-indexed node-bitmap representation (`2 * u` holds `b_l` and `2 * u + 1` holds `b_r`),
used by Algorithms 2, 3, 4 and Table 1 (`main.tex:360-543`). -/
abbrev HeapBRWT (d : ℕ) : Type := Fin (numBitmaps d) → List Bool

/-- Convert a conceptual `BRWTTree d` into its heap-indexed node-bitmap array `HeapBRWT d`. -/
def toHeapBitmaps {d : ℕ} (t : BRWTTree d) : HeapBRWT d := fun idx ↦
  let u := idx.1 / 2
  have hu : u < (bfsNodes t).length := by
    rw [length_bfsNodes]
    have hlt := idx.2
    simp only [numBitmaps] at hlt
    omega
  if idx.1 % 2 = 0 then (bfsNodes t)[u].1 else (bfsNodes t)[u].2

/-- Heap-index even entry holds `b_l` of node `u`. -/
theorem toHeapBitmaps_even {d : ℕ} (t : BRWTTree d) {u : ℕ} (hu : u < numNodes d) :
    toHeapBitmaps t ⟨2 * u, by simp only [numBitmaps]; omega⟩ =
      ((bfsNodes t)[u]'(by rw [length_bfsNodes]; exact hu)).1 := by
  simp [toHeapBitmaps]

/-- Heap-index odd entry holds `b_r` of node `u`. -/
theorem toHeapBitmaps_odd {d : ℕ} (t : BRWTTree d) {u : ℕ} (hu : u < numNodes d) :
    toHeapBitmaps t ⟨2 * u + 1, by simp only [numBitmaps]; omega⟩ =
      ((bfsNodes t)[u]'(by rw [length_bfsNodes]; exact hu)).2 := by
  have hdiv : (2 * u + 1) / 2 = u := by omega
  simp [toHeapBitmaps, hdiv]

/-- Flattening all bitmaps of `toHeapBitmaps t` in index order recovers `flattenBFS t`. -/
theorem flatMap_toHeapBitmaps_eq_flattenBFS {d : ℕ} (t : BRWTTree d) :
    (List.finRange (numBitmaps d)).flatMap (toHeapBitmaps t) = flattenBFS t := by
  have haux : ∀ (m : ℕ) (hm : m ≤ numNodes d),
      ((List.range (2 * m)).map fun k ↦
          if hk : k < numBitmaps d then toHeapBitmaps t ⟨k, hk⟩ else []).flatten =
        (((bfsNodes t).take m).flatMap fun p ↦ p.1 ++ p.2) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < numNodes d := by omega
      have h1 : 2 * m < numBitmaps d := by simp only [numBitmaps]; omega
      have h2 : 2 * m + 1 < numBitmaps d := by simp only [numBitmaps]; omega
      have htake : (bfsNodes t).take (m + 1) =
          (bfsNodes t).take m ++ [(bfsNodes t)[m]'(by rw [length_bfsNodes]; exact hm_lt)] := by
        rw [List.take_succ_eq_append_getElem (by rw [length_bfsNodes]; exact hm_lt)]
      rw [Nat.mul_succ, show 2 * m + 2 = (2 * m + 1) + 1 by omega,
        List.range_succ, List.range_succ, List.map_append, List.map_append,
        List.flatten_append, List.flatten_append, ih (by omega), htake, List.flatMap_append]
      simp only [List.map_singleton, List.flatten_singleton, List.flatMap_singleton, h1, h2,
        ↓reduceDIte, toHeapBitmaps_even t hm_lt, toHeapBitmaps_odd t hm_lt, List.append_assoc]
  have hfin : (List.finRange (numBitmaps d)).flatMap (toHeapBitmaps t) =
      ((List.range (2 * numNodes d)).map fun k ↦
          if hk : k < numBitmaps d then toHeapBitmaps t ⟨k, hk⟩ else []).flatten := by
    rw [List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, List.length_map, List.length_range, numBitmaps]
    · intro k hk1 hk2
      simp only [List.length_map, List.length_finRange] at hk1
      simp [hk1]
  rw [hfin, haux (numNodes d) (le_refl _)]
  rw [show (bfsNodes t).take (numNodes d) = bfsNodes t by
    rw [← length_bfsNodes t, List.take_length]]
  rfl

end Papers.arxiv_2002_09041
