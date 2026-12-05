module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kohei Nishikawa, Takahisa Toda, "Exact
   Method for Generating Strategy-Solvable Sudoku Clues", arXiv:2005.14098,
   https://arxiv.org/abs/2005.14098, DOI: https://doi.org/10.3390/a13070171. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Relation
public import PaperLib.Combinatorics.Hypergraph.CriticalSets
public import PaperLib.Combinatorics.StructuralDecomposition.SudokuEnumeration

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# State Transition Model of Strategy-Solvable Sudoku

This module formalizes Sections 2 and 3 of Kohei Nishikawa and Takahisa Toda,
*Exact Method for Generating Strategy-Solvable Sudoku Clues* (`arXiv:2005.14098`),
developed parametrically for general $m^2 \times m^2$ Sudoku grids and specialized to the
standard $9 \times 9$ case ($m = 3$).

## Main definitions

* `Cell`, `SudokuGroup`, `SudokuGroup.cells`, `InSameGroup`: cells, rows, columns, and
  $m \times m$ blocks, shown equivalent to the hyperedges of `Hypergraph.sudokuHypergraph m`.
* `ExtendsPartialGrid`, `IsProperSudoku`: partial Sudoku clue grids and proper Sudokus
  (unique `Matrix.IsSudokuMatrixFinSq` solution).
* `S2Antecedent`, `GridState`: grid states $(f, g)$ satisfying conditions $S_1$ and $S_2$.
* `StateTransitionRelation`, `StateTransitionModel`, `sudokuModel`: state transition relations
  satisfying placement/removal monotonicity and the stuttering property, and Sudoku models
  $(Q, R, I, F)$ with initial states `IsInitialState` and final states `IsFinalState`.
* `IsTransitionSeq`, `IsStrategySolvable`, `HasStrategySolvableState`, `StrategySolvableClues`:
  strategy-solvability (, `main.tex:297`) and the Strategy-solvable
  Sudoku Clues problem (`main.tex:302`).

## Main results

* `prop_state`, `prop_state_nine`: Proposition 1 (, `main.tex:326`),
  distinct cells in a common group cannot hold the same nonzero digit.
* `corollary_final_state_is_sudoku_solution`, `corollary_final_state_is_sudoku_solution_nine`:
  Corollary 1 (`main.tex:339`), every final state represents a valid `Matrix.IsSudokuMatrixFinSq`
  Sudoku solution.
* `prop_bound`, `prop_bound_nine`: Proposition 2 (, `main.tex:351`),
  any strictly candidate-reducing transition chain has length at most $m^6 - m^4$ ($648$ for
  $9 \times 9$).
* `exists_stutter_le_bound`, `stutter_propagates`, `strategySolvable_iff_bounded`,
  `strategySolvable_nine_iff_bounded`: sufficiency of $K = m^6 - m^4 + 1$ ($K = 649$ for
  $9 \times 9$, `main.tex:477-482`).
-/

public section

namespace Papers.arxiv_2005_14098

open Finset

/-- A cell `(i, j)` in an `m ^ 2 × m ^ 2` Sudoku grid (rows and columns indexed from `0` to
`m ^ 2 - 1`). -/
public abbrev Cell (m : ℕ) : Type := Fin (m ^ 2) × Fin (m ^ 2)

/-- The `3 * m ^ 2` groups of an `m ^ 2 × m ^ 2` Sudoku grid: rows, columns, and `m × m`
blocks (`main.tex:179-181`). -/
inductive SudokuGroup (m : ℕ) : Type
  /-- The `i`-th row. -/
  | row (i : Fin (m ^ 2))
  /-- The `j`-th column. -/
  | col (j : Fin (m ^ 2))
  /-- The `(a, b)`-th `m × m` block. -/
  | block (a b : Fin m)
  deriving DecidableEq

namespace SudokuGroup

/-- Equivalence decomposing `SudokuGroup m` into a finite sum of index types. -/
def equivSum (m : ℕ) :
    SudokuGroup m ≃ (Fin (m ^ 2) ⊕ Fin (m ^ 2)) ⊕ (Fin m × Fin m) where
  toFun
    | row i => Sum.inl (Sum.inl i)
    | col j => Sum.inl (Sum.inr j)
    | block a b => Sum.inr (a, b)
  invFun
    | Sum.inl (Sum.inl i) => row i
    | Sum.inl (Sum.inr j) => col j
    | Sum.inr (a, b) => block a b
  left_inv g := by cases g <;> rfl
  right_inv x := by rcases x with (i | j) | ⟨a, b⟩ <;> rfl

instance instFintype (m : ℕ) : Fintype (SudokuGroup m) :=
  Fintype.ofEquiv _ (equivSum m).symm

/-- The finite set of cells belonging to a Sudoku group (`main.tex:181`). -/
def cells {m : ℕ} : SudokuGroup m → Finset (Cell m)
  | row i => Finset.univ.filter fun c : Cell m ↦ c.1 = i
  | col j => Finset.univ.filter fun c : Cell m ↦ c.2 = j
  | block a b => Finset.univ.filter fun c : Cell m ↦
      c.1.val / m = a.val ∧ c.2.val / m = b.val

/-- Membership characterization for a row group. -/
@[simp]
theorem mem_cells_row {m : ℕ} (i : Fin (m ^ 2)) (c : Cell m) :
    c ∈ (row i).cells ↔ c.1 = i := by
  simp [cells]

/-- Membership characterization for a column group. -/
@[simp]
theorem mem_cells_col {m : ℕ} (j : Fin (m ^ 2)) (c : Cell m) :
    c ∈ (col j).cells ↔ c.2 = j := by
  simp [cells]

/-- Membership characterization for a block group. -/
@[simp]
theorem mem_cells_block {m : ℕ} (a b : Fin m) (c : Cell m) :
    c ∈ (block a b).cells ↔ c.1.val / m = a.val ∧ c.2.val / m = b.val := by
  simp [cells]

/-- The block group containing a given cell (when `0 < m`). -/
def blockOf {m : ℕ} (hm : 0 < m) (c : Cell m) : SudokuGroup m :=
  block
    ⟨c.1.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [sq] using c.1.isLt)⟩
    ⟨c.2.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [sq] using c.2.isLt)⟩

/-- Every cell lies in its own `blockOf` group. -/
theorem mem_cells_blockOf {m : ℕ} (hm : 0 < m) (c : Cell m) :
    c ∈ (blockOf hm c).cells := by
  simp [blockOf]

/-- Every cell belongs to `row c.1`. -/
theorem mem_cells_row_self {m : ℕ} (c : Cell m) : c ∈ (row c.1).cells := by
  simp

/-- Every cell belongs to `col c.2`. -/
theorem mem_cells_col_self {m : ℕ} (c : Cell m) : c ∈ (col c.2).cells := by
  simp

/-- Every group's cell set is a hyperedge of `Hypergraph.sudokuHypergraph m`. -/
theorem coe_cells_mem_sudokuHypergraph {m : ℕ} (G : SudokuGroup m) :
    (G.cells : Set (Cell m)) ∈ (Hypergraph.sudokuHypergraph m).edgeSet := by
  rw [Hypergraph.mem_sudokuHypergraph_edgeSet_iff]
  cases G with
  | row i =>
    left; refine ⟨i, ?_⟩; ext c; simp
  | col j =>
    right; left; refine ⟨j, ?_⟩; ext c; simp
  | block a b =>
    right; right; refine ⟨a, b, ?_⟩; ext c; simp

/-- Every hyperedge of `Hypergraph.sudokuHypergraph m` is the cell set of a `SudokuGroup m`. -/
theorem exists_group_of_mem_sudokuHypergraph {m : ℕ} {e : Set (Cell m)}
    (he : e ∈ (Hypergraph.sudokuHypergraph m).edgeSet) :
    ∃ G : SudokuGroup m, (G.cells : Set (Cell m)) = e := by
  rw [Hypergraph.mem_sudokuHypergraph_edgeSet_iff] at he
  rcases he with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨a, b, rfl⟩
  · refine ⟨row i, ?_⟩; ext c; simp
  · refine ⟨col j, ?_⟩; ext c; simp
  · refine ⟨block a b, ?_⟩; ext c; simp

/-- Every Sudoku group has cardinality `m ^ 2`. -/
theorem card_cells {m : ℕ} (G : SudokuGroup m) : G.cells.card = m ^ 2 := by
  have hunif := Hypergraph.isUniform_sudokuHypergraph m
  have hmem := coe_cells_mem_sudokuHypergraph G
  have hncard : ((G.cells : Set (Cell m))).ncard = m ^ 2 := (hunif _ hmem).2
  simpa [Set.ncard_coe_finset] using hncard

/-- The `3` groups containing cell `c` (when `0 < m`) are `row c.1`, `col c.2`, and
`blockOf hm c`. -/
theorem mem_cells_iff_eq_groups {m : ℕ} (hm : 0 < m) (G : SudokuGroup m) (c : Cell m) :
    c ∈ G.cells ↔ G = row c.1 ∨ G = col c.2 ∨ G = blockOf hm c := by
  constructor
  · intro hc
    cases G with
    | row i =>
      left; congr; exact (mem_cells_row i c).mp hc |>.symm
    | col j =>
      right; left; congr; exact (mem_cells_col j c).mp hc |>.symm
    | block a b =>
      right; right
      rcases (mem_cells_block a b c).mp hc with ⟨ha, hb⟩
      unfold blockOf
      congr 1
      · exact Fin.ext ha.symm
      · exact Fin.ext hb.symm
  · rintro (rfl | rfl | rfl)
    · exact mem_cells_row_self c
    · exact mem_cells_col_self c
    · exact mem_cells_blockOf hm c

end SudokuGroup

/-- Two cells lie in a common group (same row, same column, or same `m × m` block). -/
def InSameGroup {m : ℕ} (c c' : Cell m) : Prop :=
  ∃ G : SudokuGroup m, c ∈ G.cells ∧ c' ∈ G.cells

/-- Coordinate characterization of `InSameGroup`. -/
theorem inSameGroup_iff {m : ℕ} (c c' : Cell m) :
    InSameGroup c c' ↔
      c.1 = c'.1 ∨ c.2 = c'.2 ∨
        (c.1.val / m = c'.1.val / m ∧ c.2.val / m = c'.2.val / m) := by
  constructor
  · rintro ⟨G, hc, hc'⟩
    cases G with
    | row i =>
      left
      rw [SudokuGroup.mem_cells_row] at hc hc'
      exact hc.trans hc'.symm
    | col j =>
      right; left
      rw [SudokuGroup.mem_cells_col] at hc hc'
      exact hc.trans hc'.symm
    | block a b =>
      right; right
      rw [SudokuGroup.mem_cells_block] at hc hc'
      exact ⟨hc.1.trans hc'.1.symm, hc.2.trans hc'.2.symm⟩
  · rintro (hr | hc | ⟨hb1, hb2⟩)
    · exact ⟨.row c.1, by simp, by simp [hr]⟩
    · exact ⟨.col c.2, by simp, by simp [hc]⟩
    · have hm : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        have := c.1.isLt
        simp [hm0] at this
      exact ⟨SudokuGroup.blockOf hm c, SudokuGroup.mem_cells_blockOf hm c, by
        simp [SudokuGroup.blockOf, hb1, hb2]⟩

instance instDecidableInSameGroup {m : ℕ} (c c' : Cell m) :
    Decidable (InSameGroup c c') :=
  decidable_of_iff _ (inSameGroup_iff c c').symm

/-- `InSameGroup` is reflexive. -/
theorem inSameGroup_refl {m : ℕ} (c : Cell m) : InSameGroup c c :=
  ⟨.row c.1, by simp, by simp⟩

/-- `InSameGroup` is symmetric. -/
theorem inSameGroup_symm {m : ℕ} {c c' : Cell m} (h : InSameGroup c c') :
    InSameGroup c' c := by
  rcases h with ⟨G, hc, hc'⟩
  exact ⟨G, hc', hc⟩

/-- Two cells belonging to a common `SudokuGroup m` satisfy `InSameGroup`. -/
theorem inSameGroup_of_mem {m : ℕ} (G : SudokuGroup m) {c c' : Cell m}
    (hc : c ∈ G.cells) (hc' : c' ∈ G.cells) : InSameGroup c c' :=
  ⟨G, hc, hc'⟩

/-- A completed `m ^ 2 × m ^ 2` grid `M` extends a partially completed grid `f` if `M` agrees
with `f` on every cell where `f` places a nonzero digit (`main.tex:184-190`). -/
def ExtendsPartialGrid {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (f : Cell m → Fin (m ^ 2 + 1)) : Prop :=
  ∀ (c : Cell m) (n : Fin (m ^ 2)), f c = n.succ → M c.1 c.2 = n

/-- Characterization of `ExtendsPartialGrid`. -/
theorem extendsPartialGrid_iff {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (f : Cell m → Fin (m ^ 2 + 1)) :
    ExtendsPartialGrid M f ↔ ∀ (c : Cell m) (n : Fin (m ^ 2)), f c = n.succ → M c.1 c.2 = n :=
  Iff.rfl

/-- A partially completed Sudoku grid is *proper* if it has a unique valid Sudoku solution
(`main.tex:191`). -/
def IsProperSudoku {m : ℕ} (f : Cell m → Fin (m ^ 2 + 1)) : Prop :=
  ∃! M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)),
    M.IsSudokuMatrixFinSq ∧ ExtendsPartialGrid M f

/-- Characterization of `IsProperSudoku`. -/
theorem isProperSudoku_iff {m : ℕ} (f : Cell m → Fin (m ^ 2 + 1)) :
    IsProperSudoku f ↔
      ∃! M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)),
        M.IsSudokuMatrixFinSq ∧ ExtendsPartialGrid M f :=
  Iff.rfl

/-- Every Sudoku matrix `M` maps distinct cells in a common group to distinct digits. -/
theorem isSudokuMatrixFinSq_ne_of_inSameGroup {m : ℕ}
    {M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2))}
    (hM : M.IsSudokuMatrixFinSq) {c c' : Cell m} (hG : InSameGroup c c') (hne : c ≠ c') :
    M c.1 c.2 ≠ M c'.1 c'.2 := by
  intro heq
  apply hne
  rw [inSameGroup_iff] at hG
  rcases hG with hr | hc | ⟨hb1, hb2⟩
  · have hcol : c.2 = c'.2 := hM.row_injective c.1 (by simpa [hr] using heq)
    exact Prod.ext hr hcol
  · have hrow : c.1 = c'.1 := hM.col_injective c.2 (by simpa [hc] using heq)
    exact Prod.ext hrow hc
  · have hm : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have := c.1.isLt
      simp [hm0] at this
    let a : Fin m := ⟨c.1.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [sq] using c.1.isLt)⟩
    let b : Fin m := ⟨c.2.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [sq] using c.2.isLt)⟩
    let p : Fin m × Fin m := (⟨c.1.val % m, Nat.mod_lt _ hm⟩, ⟨c.2.val % m, Nat.mod_lt _ hm⟩)
    let p' : Fin m × Fin m := (⟨c'.1.val % m, Nat.mod_lt _ hm⟩, ⟨c'.2.val % m, Nat.mod_lt _ hm⟩)
    have hc1 : Matrix.sudokuBlockEquiv m (a, p.1) = c.1 := by
      ext; simp only [Matrix.sudokuBlockEquiv_apply_val, a, p]; linarith [Nat.div_add_mod c.1.val m]
    have hc2 : Matrix.sudokuBlockEquiv m (b, p.2) = c.2 := by
      ext; simp only [Matrix.sudokuBlockEquiv_apply_val, b, p]; linarith [Nat.div_add_mod c.2.val m]
    have hc'1 : Matrix.sudokuBlockEquiv m (a, p'.1) = c'.1 := by
      ext; simp only [Matrix.sudokuBlockEquiv_apply_val, a, p']
      rw [hb1]; linarith [Nat.div_add_mod c'.1.val m]
    have hc'2 : Matrix.sudokuBlockEquiv m (b, p'.2) = c'.2 := by
      ext; simp only [Matrix.sudokuBlockEquiv_apply_val, b, p']
      rw [hb2]; linarith [Nat.div_add_mod c'.2.val m]
    have hp : p = p' := hM.subblock_injective a b (by simpa [hc1, hc2, hc'1, hc'2] using heq)
    have h1 : c.1 = c'.1 := by rw [← hc1, ← hc'1, hp]
    have h2 : c.2 = c'.2 := by rw [← hc2, ← hc'2, hp]
    exact Prod.ext h1 h2

/-- Every digit appears in every group of a valid `Matrix.IsSudokuMatrixFinSq` solution. -/
theorem isSudokuMatrixFinSq_exists_in_group {m : ℕ}
    {M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2))}
    (hM : M.IsSudokuMatrixFinSq) (G : SudokuGroup m) (n : Fin (m ^ 2)) :
    ∃ c ∈ G.cells, M c.1 c.2 = n := by
  have hinj : Set.InjOn (fun c : Cell m ↦ M c.1 c.2) (G.cells : Set (Cell m)) := by
    intro c hc c' hc' heq
    by_contra hne
    exact isSudokuMatrixFinSq_ne_of_inSameGroup hM ⟨G, hc, hc'⟩ hne heq
  have hcard : (G.cells.image fun c : Cell m ↦ M c.1 c.2).card = Fintype.card (Fin (m ^ 2)) := by
    rw [Finset.card_image_of_injOn hinj, G.card_cells, Fintype.card_fin]
  have huniv : (G.cells.image fun c : Cell m ↦ M c.1 c.2) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hmem : n ∈ G.cells.image fun c : Cell m ↦ M c.1 c.2 := by
    rw [huniv]; exact Finset.mem_univ n
  exact Finset.mem_image.mp hmem

/-- The antecedent of condition $S_2$ (`main.tex:262-264`): either a different nonzero digit `n'`
is placed at cell `c`, or digit `n` is placed at some different cell `c'` sharing a group
with `c`. -/
def S2Antecedent {m : ℕ} (f : Cell m → Fin (m ^ 2 + 1)) (c : Cell m) (n : Fin (m ^ 2)) : Prop :=
  (∃ n' : Fin (m ^ 2), n' ≠ n ∧ f c = n'.succ) ∨
    (∃ c' : Cell m, c' ≠ c ∧ InSameGroup c c' ∧ f c' = n.succ)

/-- Characterization of `S2Antecedent` in terms of `f c` being nonzero and unequal to `n.succ`,
or a peer cell holding `n.succ`. -/
theorem s2Antecedent_iff {m : ℕ} (f : Cell m → Fin (m ^ 2 + 1)) (c : Cell m) (n : Fin (m ^ 2)) :
    S2Antecedent f c n ↔
      (f c ≠ 0 ∧ f c ≠ n.succ) ∨
        (∃ c' : Cell m, c' ≠ c ∧ InSameGroup c c' ∧ f c' = n.succ) := by
  unfold S2Antecedent
  constructor
  · rintro (⟨n', hne, hfc⟩ | hpeer)
    · left
      exact ⟨by rw [hfc]; exact Fin.succ_ne_zero n',
        by rw [hfc]; exact fun h ↦ hne (Fin.succ_injective _ h)⟩
    · right; exact hpeer
  · rintro (⟨h0, hne⟩ | hpeer)
    · left
      refine ⟨(f c).pred h0, ?_, (Fin.succ_pred (f c) h0).symm⟩
      intro heq
      apply hne
      rw [← Fin.succ_pred (f c) h0, heq]
    · right; exact hpeer

/-- Group-indexed characterization of `S2Antecedent`, matching Formulas (10)–(11). -/
theorem s2Antecedent_iff_groups {m : ℕ} (f : Cell m → Fin (m ^ 2 + 1)) (c : Cell m)
    (n : Fin (m ^ 2)) :
    S2Antecedent f c n ↔
      (∃ n' : Fin (m ^ 2), n' ≠ n ∧ f c = n'.succ) ∨
        (∃ G : SudokuGroup m, c ∈ G.cells ∧
          ∃ c' ∈ G.cells.erase c, f c' = n.succ) := by
  unfold S2Antecedent InSameGroup
  constructor
  · rintro (hd | ⟨c', hne, ⟨G, hc, hc'⟩, hfc'⟩)
    · exact Or.inl hd
    · exact Or.inr ⟨G, hc, c', Finset.mem_erase.mpr ⟨hne, hc'⟩, hfc'⟩
  · rintro (hd | ⟨G, hc, c', hc', hfc'⟩)
    · exact Or.inl hd
    · rcases Finset.mem_erase.mp hc' with ⟨hne, hc'G⟩
      exact Or.inr ⟨c', hne, ⟨G, hc, hc'G⟩, hfc'⟩

instance instDecidableS2Antecedent {m : ℕ} (f : Cell m → Fin (m ^ 2 + 1))
    (c : Cell m) (n : Fin (m ^ 2)) : Decidable (S2Antecedent f c n) :=
  decidable_of_iff _ (s2Antecedent_iff f c n).symm

/-- Direct witness for `S2Antecedent` from a different nonzero digit at the same cell. -/
theorem s2Antecedent_of_ne_digit {m : ℕ} {f : Cell m → Fin (m ^ 2 + 1)} {c : Cell m}
    {n n' : Fin (m ^ 2)} (hne : n' ≠ n) (hf : f c = n'.succ) :
    S2Antecedent f c n :=
  Or.inl ⟨n', hne, hf⟩

/-- Direct witness for `S2Antecedent` from the same digit placed at a different peer cell. -/
theorem s2Antecedent_of_peer {m : ℕ} {f : Cell m → Fin (m ^ 2 + 1)} {c c' : Cell m}
    {n : Fin (m ^ 2)} (hne : c' ≠ c) (hG : InSameGroup c c') (hf : f c' = n.succ) :
    S2Antecedent f c n :=
  Or.inr ⟨c', hne, hG, hf⟩

/-- A state of an `m ^ 2 × m ^ 2` Sudoku grid (`main.tex:254-266`): a placement function
`f : Cell m → Fin (m ^ 2 + 1)` (`0` for empty, `n.succ` for nonzero digit `n + 1`) and a
candidate-set function `g : Cell m → Finset (Fin (m ^ 2))` satisfying conditions $S_1$ and
$S_2$. -/
@[ext]
structure GridState (m : ℕ) : Type where
  /-- Digit placement function (`0` means empty, `n.succ` means digit `n + 1` is placed). -/
  f : Cell m → Fin (m ^ 2 + 1)
  /-- Candidate set at each cell. -/
  g : Cell m → Finset (Fin (m ^ 2))
  /-- Condition $S_1$ (`main.tex:260`): every cell has at least one candidate. -/
  s1 : ∀ c : Cell m, (g c).Nonempty
  /-- Condition $S_2$ (`main.tex:262-264`): any digit satisfying the $S_2$ antecedent is ruled
  out from the candidates at `c`. -/
  s2 : ∀ (c : Cell m) (n : Fin (m ^ 2)), S2Antecedent f c n → n ∉ g c

namespace GridState

instance instDecidableEq (m : ℕ) : DecidableEq (GridState m) := fun q₁ q₂ ↦
  decidable_of_iff (q₁.f = q₂.f ∧ q₁.g = q₂.g) (by
    constructor
    · rintro ⟨hf, hg⟩; exact GridState.ext hf hg
    · rintro rfl; exact ⟨rfl, rfl⟩)

/-- If digit `n` is placed at cell `c` in a grid state `q`, then `n` belongs to `q.g c`. -/
theorem mem_g_of_f_eq_succ {m : ℕ} (q : GridState m) {c : Cell m} {n : Fin (m ^ 2)}
    (hf : q.f c = n.succ) : n ∈ q.g c := by
  by_contra hnot
  rcases q.s1 c with ⟨n', hn'⟩
  have hne : n' ≠ n := fun h ↦ hnot (h ▸ hn')
  have hant : S2Antecedent q.f c n' := Or.inl ⟨n, hne.symm, hf⟩
  exact q.s2 c n' hant hn'

/-- If digit `n` is placed at cell `c`, then `{n}` is the exact candidate set at `c`. -/
theorem g_eq_singleton_of_f_eq_succ {m : ℕ} (q : GridState m) {c : Cell m} {n : Fin (m ^ 2)}
    (hf : q.f c = n.succ) : q.g c = {n} := by
  ext n'
  simp only [Finset.mem_singleton]
  constructor
  · intro hn'
    by_contra hne
    exact q.s2 c n' (Or.inl ⟨n, fun h ↦ hne h.symm, hf⟩) hn'
  · rintro rfl
    exact q.mem_g_of_f_eq_succ hf

/-- Total number of cell-candidate pairs `(c, n)` with `n ∈ q.g c` (`m_s` in
`main.tex:358`). -/
def candidateCount {m : ℕ} (q : GridState m) : ℕ :=
  ∑ c : Cell m, (q.g c).card

/-- Lower bound `m ^ 4 ≤ candidateCount q` from condition $S_1$ (`81 ≤ m_s` in
`main.tex:359`). -/
theorem pow_four_le_candidateCount {m : ℕ} (q : GridState m) :
    m ^ 4 ≤ q.candidateCount := by
  unfold candidateCount
  calc
    m ^ 4 = ∑ _c : Cell m, 1 := by
      simp [Fintype.card_prod, Fintype.card_fin]
      ring
    _ ≤ ∑ c : Cell m, (q.g c).card :=
      Finset.sum_le_sum fun c _ ↦ Finset.card_pos.mpr (q.s1 c)

/-- Upper bound `candidateCount q ≤ m ^ 6` (`m_s ≤ 729` in `main.tex:359`). -/
theorem candidateCount_le_pow_six {m : ℕ} (q : GridState m) :
    q.candidateCount ≤ m ^ 6 := by
  unfold candidateCount
  calc
    ∑ c : Cell m, (q.g c).card ≤ ∑ _c : Cell m, m ^ 2 :=
      Finset.sum_le_sum fun c _ ↦ by
        simpa [Fintype.card_fin] using Finset.card_le_univ (q.g c)
    _ = m ^ 6 := by
      simp [Fintype.card_prod, Fintype.card_fin]
      ring

/-- Strict drop of `candidateCount` whenever candidate sets are pointwise monotone and distinct. -/
theorem candidateCount_lt_of_subset_ne {m : ℕ} {q₁ q₂ : GridState m}
    (hsub : ∀ c : Cell m, q₂.g c ⊆ q₁.g c) (hne : q₁.g ≠ q₂.g) :
    q₂.candidateCount < q₁.candidateCount := by
  have hcell : ∃ c : Cell m, q₂.g c ≠ q₁.g c := by
    by_contra hall
    push Not at hall
    exact hne (funext fun c ↦ (hall c).symm)
  rcases hcell with ⟨c₀, hc₀⟩
  unfold candidateCount
  exact Finset.sum_lt_sum (fun c _ ↦ Finset.card_le_card (hsub c))
    ⟨c₀, Finset.mem_univ c₀,
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub c₀, hc₀⟩)⟩

end GridState

/-- **Proposition 1** (, `main.tex:326-329`), for general $m^2 \times m^2$
Sudoku: in any grid state `q`, if two cells `c, c'` lie in a common group and satisfy
`q.f c = q.f c'`, then `c = c'` or `q.f c = 0`. -/
theorem prop_state {m : ℕ} (q : GridState m) {c c' : Cell m}
    (hG : InSameGroup c c') (hf : q.f c = q.f c') :
    c = c' ∨ q.f c = 0 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne, h0⟩
  let n : Fin (m ^ 2) := (q.f c).pred h0
  have hfc : q.f c = n.succ := (Fin.succ_pred (q.f c) h0).symm
  have hfc' : q.f c' = n.succ := hf.symm.trans hfc
  have hmem : n ∈ q.g c := q.mem_g_of_f_eq_succ hfc
  have hant : S2Antecedent q.f c n := Or.inr ⟨c', hne.symm, hG, hfc'⟩
  exact q.s2 c n hant hmem

/-- **Proposition 1** (, `main.tex:326-329`), specialized to standard
$9 \times 9$ Sudoku (`m = 3`). -/
theorem prop_state_nine (q : GridState 3) {c c' : Cell 3}
    (hG : InSameGroup c c') (hf : q.f c = q.f c') :
    c = c' ∨ q.f c = 0 :=
  prop_state q hG hf

/-- A state `q` is an *initial state* for clue positions `S` (`main.tex:287-292`) if `q.f` is
nonzero precisely on `S` and `n ∉ q.g c` holds iff the antecedent of $S_2$ holds. -/
def IsInitialState {m : ℕ} (S : Finset (Cell m)) (q : GridState m) : Prop :=
  (∀ c ∈ S, q.f c ≠ 0) ∧
  (∀ c ∉ S, q.f c = 0) ∧
  (∀ (c : Cell m) (n : Fin (m ^ 2)), n ∉ q.g c ↔ S2Antecedent q.f c n)

/-- Unfolded characterization of `IsInitialState`. -/
theorem isInitialState_iff {m : ℕ} (S : Finset (Cell m)) (q : GridState m) :
    IsInitialState S q ↔
      (∀ c ∈ S, q.f c ≠ 0) ∧
      (∀ c ∉ S, q.f c = 0) ∧
      (∀ (c : Cell m) (n : Fin (m ^ 2)), n ∉ q.g c ↔ S2Antecedent q.f c n) :=
  Iff.rfl

/-- A state `q` is a *final state* (`main.tex:294-295`) if a nonzero digit is placed in every
cell. -/
def IsFinalState {m : ℕ} (q : GridState m) : Prop :=
  ∀ c : Cell m, q.f c ≠ 0

/-- Characterization of `IsFinalState`. -/
theorem isFinalState_iff {m : ℕ} (q : GridState m) :
    IsFinalState q ↔ ∀ c : Cell m, q.f c ≠ 0 :=
  Iff.rfl

instance instDecidableIsFinalState {m : ℕ} (q : GridState m) :
    Decidable (IsFinalState q) :=
  decidable_of_iff _ (isFinalState_iff q).symm

/-- The completed `m ^ 2 × m ^ 2` matrix extracted from a final state `q`. -/
def GridState.toSolutionMatrix {m : ℕ} (q : GridState m) (hq : IsFinalState q) :
    Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)) :=
  Matrix.of fun i j ↦ (q.f (i, j)).pred (hq (i, j))

/-- Evaluating `toSolutionMatrix` at `(i, j)` recovers the placed digit. -/
@[simp]
theorem GridState.toSolutionMatrix_apply {m : ℕ} (q : GridState m) (hq : IsFinalState q)
    (i j : Fin (m ^ 2)) :
    (q.toSolutionMatrix hq i j).succ = q.f (i, j) := by
  simp [toSolutionMatrix]

/-- **Corollary 1** (`main.tex:339-341`), for general $m^2 \times m^2$ Sudoku: every final
state represents a valid Sudoku solution (`Matrix.IsSudokuMatrixFinSq`). -/
theorem corollary_final_state_is_sudoku_solution {m : ℕ} (q : GridState m)
    (hq : IsFinalState q) :
    (q.toSolutionMatrix hq).IsSudokuMatrixFinSq := by
  rw [Matrix.isSudokuMatrixFinSq_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro r c₁ c₂ heq
    have hf : q.f (r, c₁) = q.f (r, c₂) := by
      rw [← q.toSolutionMatrix_apply hq r c₁, ← q.toSolutionMatrix_apply hq r c₂, heq]
    rcases prop_state q ⟨.row r, by simp, by simp⟩ hf with hcell | h0
    · exact congrArg Prod.snd hcell
    · exact absurd h0 (hq (r, c₁))
  · intro c r₁ r₂ heq
    dsimp only at heq
    have hf : q.f (r₁, c) = q.f (r₂, c) := by
      rw [← q.toSolutionMatrix_apply hq r₁ c, ← q.toSolutionMatrix_apply hq r₂ c, heq]
    rcases prop_state q ⟨.col c, by simp, by simp⟩ hf with hcell | h0
    · exact congrArg Prod.fst hcell
    · exact absurd h0 (hq (r₁, c))
  · intro k l p₁ p₂ heq
    dsimp only at heq
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    let c₁ : Cell m := (Matrix.sudokuBlockEquiv m (k, p₁.1), Matrix.sudokuBlockEquiv m (l, p₁.2))
    let c₂ : Cell m := (Matrix.sudokuBlockEquiv m (k, p₂.1), Matrix.sudokuBlockEquiv m (l, p₂.2))
    have hc₁ : c₁ ∈ (SudokuGroup.block k l).cells := by
      rw [SudokuGroup.mem_cells_block]
      simp only [c₁, Matrix.sudokuBlockEquiv_apply_val]
      constructor
      · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt p₁.1.isLt, Nat.zero_add]
      · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt p₁.2.isLt, Nat.zero_add]
    have hc₂ : c₂ ∈ (SudokuGroup.block k l).cells := by
      rw [SudokuGroup.mem_cells_block]
      simp only [c₂, Matrix.sudokuBlockEquiv_apply_val]
      constructor
      · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt p₂.1.isLt, Nat.zero_add]
      · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt p₂.2.isLt, Nat.zero_add]
    have hf : q.f c₁ = q.f c₂ := by
      rw [← q.toSolutionMatrix_apply hq c₁.1 c₁.2, ← q.toSolutionMatrix_apply hq c₂.1 c₂.2]
      exact congrArg Fin.succ heq
    rcases prop_state q ⟨.block k l, hc₁, hc₂⟩ hf with hcell | h0
    · have h1 : (k, p₁.1) = (k, p₂.1) :=
        (Matrix.sudokuBlockEquiv m).injective (congrArg Prod.fst hcell)
      have h2 : (l, p₁.2) = (l, p₂.2) :=
        (Matrix.sudokuBlockEquiv m).injective (congrArg Prod.snd hcell)
      exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2
    · exact absurd h0 (hq c₁)

/-- **Corollary 1** (`main.tex:339-341`), specialized to standard $9 \times 9$ Sudoku
(`m = 3`). -/
theorem corollary_final_state_is_sudoku_solution_nine (q : GridState 3)
    (hq : IsFinalState q) :
    (q.toSolutionMatrix hq).IsSudokuMatrixFinSq :=
  corollary_final_state_is_sudoku_solution q hq

/-- In every final state, each nonzero digit appears in a unique cell of every group
(`main.tex:346`). -/
theorem final_state_existsUnique_digit_in_group {m : ℕ} (q : GridState m)
    (hq : IsFinalState q) (G : SudokuGroup m) (n : Fin (m ^ 2)) :
    ∃! c : Cell m, c ∈ G.cells ∧ q.f c = n.succ := by
  have hsol := corollary_final_state_is_sudoku_solution q hq
  rcases isSudokuMatrixFinSq_exists_in_group hsol G n with ⟨c, hcG, hcn⟩
  refine ⟨c, ⟨hcG, ?_⟩, ?_⟩
  · rw [← q.toSolutionMatrix_apply hq c.1 c.2, hcn]
  · rintro c' ⟨hc'G, hc'n⟩
    have hf : q.f c' = q.f c := by
      rw [hc'n, ← q.toSolutionMatrix_apply hq c.1 c.2, hcn]
    rcases prop_state q ⟨G, hc'G, hcG⟩ hf with hEq | h0
    · exact hEq
    · exact absurd h0 (hq c')

/-- A *state transition relation* on `GridState m` (`main.tex:275-285`), satisfying:
1. monotonicity of placed digits,
2. monotonicity of eliminated candidates, and
3. the stuttering assumption: if `q₁ R q₂`, `q₂ R q₃`, and `q₁.g = q₂.g`, then `q₂ = q₃`. -/
@[ext]
structure StateTransitionRelation (m : ℕ) : Type where
  /-- The underlying binary transition relation on grid states. -/
  rel : GridState m → GridState m → Prop
  /-- Placed nonzero digits persist across transitions (`main.tex:278`). -/
  mono_f : ∀ {q q' : GridState m}, rel q q' →
    ∀ (c : Cell m) (n : Fin (m ^ 2)), q.f c = n.succ → q'.f c = n.succ
  /-- Ruled-out candidates remain ruled out across transitions (`main.tex:278`). -/
  mono_g : ∀ {q q' : GridState m}, rel q q' →
    ∀ (c : Cell m) (n : Fin (m ^ 2)), n ∉ q.g c → n ∉ q'.g c
  /-- Stuttering assumption (`main.tex:281`): once candidates do not change, the next state
  cannot change further. -/
  stutter : ∀ {q₁ q₂ q₃ : GridState m},
    rel q₁ q₂ → rel q₂ q₃ → q₁.g = q₂.g → q₂ = q₃

namespace StateTransitionRelation

/-- Candidate sets shrink (weakly) along any transition. -/
theorem g_subset_of_rel {m : ℕ} (R : StateTransitionRelation m) {q q' : GridState m}
    (h : R.rel q q') (c : Cell m) : q'.g c ⊆ q.g c := by
  intro n hn
  by_contra hnot
  exact R.mono_g h c n hnot hn

/-- `candidateCount` decreases strictly whenever a transition modifies `g`. -/
theorem candidateCount_lt_of_rel_ne {m : ℕ} (R : StateTransitionRelation m)
    {q q' : GridState m} (h : R.rel q q') (hne : q.g ≠ q'.g) :
    q'.candidateCount < q.candidateCount := by
  have hcell : ∃ c : Cell m, q'.g c ≠ q.g c := by
    by_contra hall
    push Not at hall
    exact hne (funext fun c ↦ (hall c).symm)
  rcases hcell with ⟨c₀, hc₀⟩
  have hssub : q'.g c₀ ⊂ q.g c₀ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨R.g_subset_of_rel h c₀, hc₀⟩
  exact Finset.sum_lt_sum (fun c _ ↦ Finset.card_le_card (R.g_subset_of_rel h c))
    ⟨c₀, Finset.mem_univ c₀, Finset.card_lt_card hssub⟩

/-- The unlabelled `Cslib.LTS` induced by a `StateTransitionRelation`. -/
def toLTS {m : ℕ} (R : StateTransitionRelation m) : Cslib.LTS (GridState m) Unit where
  Tr q _ q' := R.rel q q'

end StateTransitionRelation

/-- A *state transition model* of Sudoku `(Q, R, I, F)` (`main.tex:250`). -/
@[ext]
structure StateTransitionModel (m : ℕ) : Type where
  /-- The state transition relation `R`. -/
  R : StateTransitionRelation m
  /-- The set `I` of initial states. -/
  I : Set (GridState m)
  /-- The set `F` of final states. -/
  F : Set (GridState m)

/-- The canonical Sudoku state transition model determined by a transition relation `R` and a
set `S` of clue positions (`main.tex:307-310`). -/
def sudokuModel {m : ℕ} (R : StateTransitionRelation m) (S : Finset (Cell m)) :
    StateTransitionModel m where
  R := R
  I := {q : GridState m | IsInitialState S q}
  F := {q : GridState m | IsFinalState q}

/-- Transition relation of `sudokuModel`. -/
@[simp]
theorem sudokuModel_R {m : ℕ} (R : StateTransitionRelation m) (S : Finset (Cell m)) :
    (sudokuModel R S).R = R := by rfl

/-- Initial states of `sudokuModel`. -/
@[simp]
theorem sudokuModel_I {m : ℕ} (R : StateTransitionRelation m) (S : Finset (Cell m)) :
    (sudokuModel R S).I = {q : GridState m | IsInitialState S q} := by rfl

/-- Final states of `sudokuModel`. -/
@[simp]
theorem sudokuModel_F {m : ℕ} (R : StateTransitionRelation m) (S : Finset (Cell m)) :
    (sudokuModel R S).F = {q : GridState m | IsFinalState q} := by rfl

/-- A finite sequence `q₀, …, q_k` of states is a valid transition sequence for `R` if
`q_s R q_{s+1}` for all `s ∈ {0, …, k - 1}`. -/
def IsTransitionSeq {m : ℕ} (R : StateTransitionRelation m) (k : ℕ)
    (seq : Fin (k + 1) → GridState m) : Prop :=
  ∀ s : Fin k, R.rel (seq s.castSucc) (seq s.succ)

/-- Characterization of `IsTransitionSeq`. -/
theorem isTransitionSeq_iff {m : ℕ} (R : StateTransitionRelation m) (k : ℕ)
    (seq : Fin (k + 1) → GridState m) :
    IsTransitionSeq R k seq ↔ ∀ s : Fin k, R.rel (seq s.castSucc) (seq s.succ) :=
  Iff.rfl

/-- **Definition 3.1** (, `main.tex:297-300`): a state `q₀` is
*strategy-solvable* in `(Q, R, I, F)` if there is a finite transition sequence
`q₀, …, q_k` with `q₀ ∈ I`, `q_k ∈ F`, and `q_s R q_{s+1}` for all `s < k`. -/
def IsStrategySolvable {m : ℕ} (M : StateTransitionModel m) (q₀ : GridState m) : Prop :=
  ∃ (k : ℕ) (seq : Fin (k + 1) → GridState m),
    seq 0 = q₀ ∧ q₀ ∈ M.I ∧ seq (Fin.last k) ∈ M.F ∧ IsTransitionSeq M.R k seq

/-- Characterization of `IsStrategySolvable`. -/
theorem isStrategySolvable_iff {m : ℕ} (M : StateTransitionModel m) (q₀ : GridState m) :
    IsStrategySolvable M q₀ ↔
      ∃ (k : ℕ) (seq : Fin (k + 1) → GridState m),
        seq 0 = q₀ ∧ q₀ ∈ M.I ∧ seq (Fin.last k) ∈ M.F ∧ IsTransitionSeq M.R k seq :=
  Iff.rfl

/-- **Definition 3.2** (`main.tex:302-305`): the *Strategy-solvable Sudoku Clues* (SSC)
decision problem asks whether a model `(Q, R, I, F)` admits a strategy-solvable state. -/
def HasStrategySolvableState {m : ℕ} (M : StateTransitionModel m) : Prop :=
  ∃ q₀ : GridState m, IsStrategySolvable M q₀

/-- SSC specialized to a transition relation `R` and clue position set `S` (`main.tex:307-310`). -/
def StrategySolvableClues {m : ℕ} (R : StateTransitionRelation m) (S : Finset (Cell m)) : Prop :=
  HasStrategySolvableState (sudokuModel R S)

/-- Characterization of `StrategySolvableClues`. -/
theorem strategySolvableClues_iff {m : ℕ} (R : StateTransitionRelation m) (S : Finset (Cell m)) :
    StrategySolvableClues R S ↔ ∃ q₀ : GridState m, IsStrategySolvable (sudokuModel R S) q₀ :=
  Iff.rfl

/-- Equivalence between finite transition sequences of length `k` and `k`-step `Cslib.LTS.MTr`
derivations. -/
theorem exists_transitionSeq_iff_lts_mtr {m : ℕ} (R : StateTransitionRelation m) (k : ℕ)
    (q₀ qf : GridState m) :
    (∃ seq : Fin (k + 1) → GridState m,
        seq 0 = q₀ ∧ seq (Fin.last k) = qf ∧ IsTransitionSeq R k seq) ↔
      R.toLTS.MTr q₀ (List.replicate k ()) qf := by
  induction k generalizing q₀ with
  | zero =>
    constructor
    · rintro ⟨seq, h0, hf, _⟩
      have hEq : q₀ = qf := by rw [← h0, ← hf]; rfl
      rw [hEq]
      exact Cslib.LTS.MTr.refl
    · intro hmtr
      have hEq : q₀ = qf := Cslib.LTS.MTr.nil_eq R.toLTS hmtr
      exact ⟨fun _ ↦ q₀, rfl, hEq, fun s ↦ Fin.elim0 s⟩
  | succ k ih =>
    constructor
    · rintro ⟨seq, h0, hf, hseq⟩
      have hstep : R.toLTS.Tr q₀ () (seq (Fin.succ 0)) := by
        simpa [StateTransitionRelation.toLTS, h0] using hseq 0
      have htail : R.toLTS.MTr (seq (Fin.succ 0)) (List.replicate k ()) qf :=
        (ih (seq (Fin.succ 0))).mp
          ⟨fun i ↦ seq i.succ, rfl, hf, fun s ↦ hseq s.succ⟩
      simpa [List.replicate_succ] using Cslib.LTS.MTr.stepL hstep htail
    · intro hmtr
      rw [List.replicate_succ] at hmtr
      cases hmtr with
      | stepL htr htail =>
        rename_i q₁
        rcases (ih q₁).mpr htail with ⟨seq', h0', hf', hseq'⟩
        refine ⟨Fin.cons q₀ seq', rfl, ?_, ?_⟩
        · rw [← Fin.succ_last, Fin.cons_succ]
          exact hf'
        · intro s
          refine Fin.cases ?_ ?_ s
          · simpa [StateTransitionRelation.toLTS, h0'] using htr
          · intro j
            simpa using hseq' j

/-- Equivalence between `IsStrategySolvable` and reachability via `Relation.ReflTransGen`. -/
theorem isStrategySolvable_iff_reflTransGen {m : ℕ} (M : StateTransitionModel m)
    (q₀ : GridState m) :
    IsStrategySolvable M q₀ ↔
      q₀ ∈ M.I ∧ ∃ qf ∈ M.F, Relation.ReflTransGen M.R.rel q₀ qf := by
  constructor
  · rintro ⟨k, seq, h0, hI, hF, hseq⟩
    refine ⟨hI, seq (Fin.last k), hF, ?_⟩
    have hreach : ∀ i : Fin (k + 1), Relation.ReflTransGen M.R.rel (seq 0) (seq i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact Relation.ReflTransGen.refl
      | succ j ih => exact Relation.ReflTransGen.tail ih (hseq j)
    simpa [h0] using hreach (Fin.last k)
  · rintro ⟨hI, qf, hF, hrt⟩
    have hseq_of_rt : ∀ {a b : GridState m}, Relation.ReflTransGen M.R.rel a b →
        ∃ (k : ℕ) (seq : Fin (k + 1) → GridState m),
          seq 0 = a ∧ seq (Fin.last k) = b ∧ IsTransitionSeq M.R k seq := by
      intro a b h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨0, fun _ ↦ b, rfl, rfl, fun s ↦ Fin.elim0 s⟩
      | head hab _ ih =>
        rcases ih with ⟨k, seq, h0, hf, hseq⟩
        refine ⟨k + 1, Fin.cons _ seq, rfl, ?_, ?_⟩
        · rw [← Fin.succ_last, Fin.cons_succ]
          exact hf
        · intro s
          refine Fin.cases ?_ ?_ s
          · simpa [h0] using hab
          · intro j; simpa using hseq j
    rcases hseq_of_rt hrt with ⟨k, seq, h0, hf, hseq⟩
    exact ⟨k, seq, h0, hI, hf ▸ hF, hseq⟩

/-- Along any transition sequence whose candidate sets strictly change at every step,
`candidateCount` drops by at least `i` after `i` steps. -/
private theorem candidateCount_add_le_of_strict {m : ℕ} (R : StateTransitionRelation m)
    {k : ℕ} (seq : Fin (k + 1) → GridState m) (hseq : IsTransitionSeq R k seq)
    (hne : ∀ s : Fin k, (seq s.castSucc).g ≠ (seq s.succ).g) :
    ∀ i : Fin (k + 1), (seq i).candidateCount + i.val ≤ (seq 0).candidateCount := by
  intro i
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hlt : (seq j.succ).candidateCount < (seq j.castSucc).candidateCount :=
      R.candidateCount_lt_of_rel_ne (hseq j) (hne j)
    have hval : j.succ.val = j.castSucc.val + 1 := by simp
    omega

/-- **Proposition 2** (, `main.tex:351-355`), for general $m^2 \times m^2$
Sudoku: if `q₀, …, q_k` is a transition sequence with `g_s ≠ g_{s+1}` for every
`s ∈ {0, …, k - 1}`, then `k ≤ m ^ 6 - m ^ 4`. -/
theorem prop_bound {m : ℕ} (R : StateTransitionRelation m) {k : ℕ}
    (seq : Fin (k + 1) → GridState m) (hseq : IsTransitionSeq R k seq)
    (hne : ∀ s : Fin k, (seq s.castSucc).g ≠ (seq s.succ).g) :
    k ≤ m ^ 6 - m ^ 4 := by
  have hdrop := candidateCount_add_le_of_strict R seq hseq hne (Fin.last k)
  have hlo : m ^ 4 ≤ (seq (Fin.last k)).candidateCount :=
    (seq (Fin.last k)).pow_four_le_candidateCount
  have hhi : (seq 0).candidateCount ≤ m ^ 6 :=
    (seq 0).candidateCount_le_pow_six
  simp only [Fin.val_last] at hdrop
  omega

/-- **Proposition 2** (, `main.tex:351-355`), specialized to standard
$9 \times 9$ Sudoku (`m = 3`): any strictly candidate-reducing transition chain has length
at most `648`. -/
theorem prop_bound_nine (R : StateTransitionRelation 3) {k : ℕ}
    (seq : Fin (k + 1) → GridState 3) (hseq : IsTransitionSeq R k seq)
    (hne : ∀ s : Fin k, (seq s.castSucc).g ≠ (seq s.succ).g) :
    k ≤ 648 := by
  simpa using prop_bound R seq hseq hne

/-- Any transition sequence of length `K ≥ m ^ 6 - m ^ 4 + 1` (`K ≥ 649` for `m = 3`) must
contain a step where the candidate set does not change (`main.tex:477-481`). -/
theorem exists_stutter_le_bound {m K : ℕ} (R : StateTransitionRelation m)
    (hK : m ^ 6 - m ^ 4 + 1 ≤ K) (seq : Fin (K + 1) → GridState m)
    (hseq : IsTransitionSeq R K seq) :
    ∃ s : Fin K, (seq s.castSucc).g = (seq s.succ).g := by
  by_contra hall
  push Not at hall
  have hle := prop_bound R seq hseq hall
  omega

/-- Once `g` does not change at step `s₀` (`g_{s₀} = g_{s₀+1}`), the stuttering property
forces the sequence to remain constant at `seq s₀.succ` for all later indices
(`main.tex:479`). -/
theorem stutter_propagates {m k : ℕ} (R : StateTransitionRelation m)
    (seq : Fin (k + 1) → GridState m) (hseq : IsTransitionSeq R k seq)
    (s₀ : Fin k) (hg : (seq s₀.castSucc).g = (seq s₀.succ).g) :
    ∀ t : Fin (k + 1), s₀.succ ≤ t → seq t = seq s₀.succ := by
  intro t
  induction t using Fin.induction with
  | zero =>
    intro hle
    exfalso
    have h0 : s₀.val + 1 ≤ 0 := hle
    omega
  | succ j ih =>
    intro hle
    by_cases heq : j.succ = s₀.succ
    · rw [heq]
    · have hlt : s₀.succ < j.succ := lt_of_le_of_ne hle (Ne.symm heq)
      have hle_prev : s₀.succ ≤ j.castSucc := by
        change s₀.val + 1 ≤ j.val
        have hlt' : s₀.val + 1 < j.val + 1 := hlt
        omega
      have hprev : seq j.castSucc = seq s₀.succ := ih hle_prev
      have hrel1 : R.rel (seq s₀.castSucc) (seq j.castSucc) := by
        rw [hprev]; exact hseq s₀
      have hrel2 : R.rel (seq j.castSucc) (seq j.succ) := hseq j
      have hg' : (seq s₀.castSucc).g = (seq j.castSucc).g := by
        rw [hprev]; exact hg
      exact (R.stutter hrel1 hrel2 hg').symm.trans hprev

/-- Sufficiency of bounded step horizon `m ^ 6 - m ^ 4 + 1` (`main.tex:477-482`): a state `q₀`
is strategy-solvable in `(Q, R, I, F)` iff it admits a transition sequence to `F` of length
at most `m ^ 6 - m ^ 4 + 1`. -/
theorem strategySolvable_iff_bounded {m : ℕ} (M : StateTransitionModel m) (q₀ : GridState m) :
    IsStrategySolvable M q₀ ↔
      ∃ (k : ℕ) (seq : Fin (k + 1) → GridState m),
        k ≤ m ^ 6 - m ^ 4 + 1 ∧
        seq 0 = q₀ ∧ q₀ ∈ M.I ∧ seq (Fin.last k) ∈ M.F ∧ IsTransitionSeq M.R k seq := by
  constructor
  · rintro ⟨k, seq, h0, hI, hF, hseq⟩
    by_cases hk : k ≤ m ^ 6 - m ^ 4 + 1
    · exact ⟨k, seq, hk, h0, hI, hF, hseq⟩
    · have hK : m ^ 6 - m ^ 4 + 1 ≤ k := by omega
      let K : ℕ := m ^ 6 - m ^ 4 + 1
      let pref : Fin (K + 1) → GridState m :=
        fun i ↦ seq ⟨i.val, by omega⟩
      have hpref : IsTransitionSeq M.R K pref := by
        intro s
        have hs : s.val < k := by omega
        simpa [pref] using hseq ⟨s.val, hs⟩
      rcases exists_stutter_le_bound M.R (le_refl K) pref hpref with ⟨s₀, hg₀⟩
      let s₁ : Fin k := ⟨s₀.val, by omega⟩
      have hg₁ : (seq s₁.castSucc).g = (seq s₁.succ).g := by
        simpa [pref, s₁] using hg₀
      have hlast : seq (Fin.last k) = seq s₁.succ :=
        stutter_propagates M.R seq hseq s₁ hg₁ (Fin.last k) (by
          change s₁.val + 1 ≤ k; omega)
      let k' : ℕ := s₀.val + 1
      let seq' : Fin (k' + 1) → GridState m :=
        fun i ↦ seq ⟨i.val, by omega⟩
      refine ⟨k', seq', by omega, ?_, hI, ?_, ?_⟩
      · simpa [seq'] using h0
      · have hEq : seq' (Fin.last k') = seq s₁.succ := by
          simp [seq', k', s₁]
        rw [hEq, ← hlast]
        exact hF
      · intro s
        have hs : s.val < k := by omega
        simpa [seq'] using hseq ⟨s.val, hs⟩
  · rintro ⟨k, seq, _, h0, hI, hF, hseq⟩
    exact ⟨k, seq, h0, hI, hF, hseq⟩

/-- Specialization of `strategySolvable_iff_bounded` to standard $9 \times 9$ Sudoku
(`K = 649`, `main.tex:477-482`). -/
theorem strategySolvable_nine_iff_bounded (M : StateTransitionModel 3) (q₀ : GridState 3) :
    IsStrategySolvable M q₀ ↔
      ∃ (k : ℕ) (seq : Fin (k + 1) → GridState 3),
        k ≤ 649 ∧
        seq 0 = q₀ ∧ q₀ ∈ M.I ∧ seq (Fin.last k) ∈ M.F ∧ IsTransitionSeq M.R k seq := by
  simpa using strategySolvable_iff_bounded M q₀

/-- Build a valid final `GridState m` from any flat Sudoku solution `M.IsSudokuMatrixFinSq`. -/
def gridStateOfSudokuMatrix {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (hM : M.IsSudokuMatrixFinSq) : GridState m where
  f c := (M c.1 c.2).succ
  g c := {M c.1 c.2}
  s1 c := Finset.singleton_nonempty _
  s2 c n hant := by
    simp only [Finset.mem_singleton]
    rcases hant with ⟨n', hne, hf⟩ | ⟨c', hne, hG, hf'⟩
    · have hEq : M c.1 c.2 = n' := Fin.succ_injective _ hf
      rw [hEq]; exact hne.symm
    · have hEq : M c'.1 c'.2 = n := Fin.succ_injective _ hf'
      rw [← hEq]
      exact fun h ↦ isSudokuMatrixFinSq_ne_of_inSameGroup hM (inSameGroup_symm hG) hne h

/-- Placed digits of `gridStateOfSudokuMatrix`. -/
@[simp]
theorem gridStateOfSudokuMatrix_f {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (hM : M.IsSudokuMatrixFinSq) (c : Cell m) :
    (gridStateOfSudokuMatrix M hM).f c = (M c.1 c.2).succ := by rfl

/-- Candidate sets of `gridStateOfSudokuMatrix`. -/
@[simp]
theorem gridStateOfSudokuMatrix_g {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (hM : M.IsSudokuMatrixFinSq) (c : Cell m) :
    (gridStateOfSudokuMatrix M hM).g c = {M c.1 c.2} := by rfl

/-- `gridStateOfSudokuMatrix` is a final state. -/
theorem isFinalState_gridStateOfSudokuMatrix {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (hM : M.IsSudokuMatrixFinSq) :
    IsFinalState (gridStateOfSudokuMatrix M hM) :=
  fun _ ↦ Fin.succ_ne_zero _

/-- `gridStateOfSudokuMatrix` is an initial state for the full clue set `Finset.univ`. -/
theorem isInitialState_univ_gridStateOfSudokuMatrix {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (hM : M.IsSudokuMatrixFinSq) :
    IsInitialState Finset.univ (gridStateOfSudokuMatrix M hM) := by
  refine ⟨fun c _ ↦ Fin.succ_ne_zero _, fun c hc ↦ (hc (Finset.mem_univ c)).elim, ?_⟩
  intro c n
  constructor
  · intro hnot
    simp only [gridStateOfSudokuMatrix, Finset.mem_singleton] at hnot
    exact Or.inl ⟨M c.1 c.2, fun h ↦ hnot h.symm, rfl⟩
  · exact (gridStateOfSudokuMatrix M hM).s2 c n

/-- The canonical flat cyclic `m ^ 2 × m ^ 2` Sudoku matrix lifted from `PaperLib`'s
`Matrix.cyclicSudokuMatrix`. -/
def flatCyclicSudokuMatrix (m : ℕ) :
    Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)) :=
  Matrix.reindex (Matrix.sudokuBlockEquiv m) (Matrix.sudokuBlockEquiv m)
    (Matrix.cyclicSudokuMatrix m)

/-- Entry evaluation of `flatCyclicSudokuMatrix m`. -/
theorem flatCyclicSudokuMatrix_apply (m : ℕ) (i j : Fin (m ^ 2)) :
    flatCyclicSudokuMatrix m i j =
      Matrix.cyclicSudokuMatrix m
        ((Matrix.sudokuBlockEquiv m).symm i) ((Matrix.sudokuBlockEquiv m).symm j) := by
  simp [flatCyclicSudokuMatrix]

/-- `flatCyclicSudokuMatrix m` is a valid flat Sudoku matrix for every `m`. -/
theorem isSudokuMatrixFinSq_flatCyclicSudokuMatrix (m : ℕ) :
    (flatCyclicSudokuMatrix m).IsSudokuMatrixFinSq := by
  unfold flatCyclicSudokuMatrix
  rw [Matrix.isSudokuMatrixFinSq_reindex_sudokuBlockEquiv_iff]
  exact Matrix.isSudokuMatrix_cyclicSudokuMatrix m

/-- Build an initial `GridState m` from any Sudoku solution `M` restricted to a clue set `S`. -/
def initialStateOfMatrix {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (hM : M.IsSudokuMatrixFinSq) (S : Finset (Cell m)) : GridState m where
  f c := if c ∈ S then (M c.1 c.2).succ else 0
  g c := Finset.univ.filter fun n : Fin (m ^ 2) ↦
    ¬ S2Antecedent (fun x ↦ if x ∈ S then (M x.1 x.2).succ else 0) c n
  s1 c := by
    refine ⟨M c.1 c.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rintro (⟨n', hne, hfc⟩ | ⟨c', hne, hG, hfc'⟩)
    · by_cases hc : c ∈ S
      · simp only [hc, ↓reduceIte] at hfc
        exact hne (Fin.succ_injective _ hfc).symm
      · simp only [hc, ↓reduceIte] at hfc
        exact Fin.succ_ne_zero n' hfc.symm
    · by_cases hc' : c' ∈ S
      · simp only [hc', ↓reduceIte] at hfc'
        exact isSudokuMatrixFinSq_ne_of_inSameGroup hM (inSameGroup_symm hG) hne
          (Fin.succ_injective _ hfc')
      · simp only [hc', ↓reduceIte] at hfc'
        exact Fin.succ_ne_zero _ hfc'.symm
  s2 c n hant := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact hant

/-- Placed digits of `initialStateOfMatrix`. -/
@[simp]
theorem initialStateOfMatrix_f {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (hM : M.IsSudokuMatrixFinSq) (S : Finset (Cell m)) (c : Cell m) :
    (initialStateOfMatrix M hM S).f c = if c ∈ S then (M c.1 c.2).succ else 0 := by rfl

/-- Candidate membership of `initialStateOfMatrix`. -/
@[simp]
theorem mem_initialStateOfMatrix_g {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (hM : M.IsSudokuMatrixFinSq) (S : Finset (Cell m)) (c : Cell m) (n : Fin (m ^ 2)) :
    n ∈ (initialStateOfMatrix M hM S).g c ↔
      ¬ S2Antecedent (initialStateOfMatrix M hM S).f c n := by
  simp [initialStateOfMatrix]

/-- `initialStateOfMatrix M hM S` satisfies `IsInitialState S`. -/
theorem isInitialState_initialStateOfMatrix {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (hM : M.IsSudokuMatrixFinSq) (S : Finset (Cell m)) :
    IsInitialState S (initialStateOfMatrix M hM S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp [initialStateOfMatrix, hc]
  · intro c hc
    simp [initialStateOfMatrix, hc]
  · intro c n
    simp [initialStateOfMatrix]

/-- `M` extends the partial grid of `initialStateOfMatrix M hM S`. -/
theorem extendsPartialGrid_initialStateOfMatrix {m : ℕ}
    (M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin (m ^ 2)))
    (hM : M.IsSudokuMatrixFinSq) (S : Finset (Cell m)) :
    ExtendsPartialGrid M (initialStateOfMatrix M hM S).f := by
  intro c n hfc
  dsimp only [initialStateOfMatrix] at hfc
  by_cases hc : c ∈ S
  · simp only [hc, ↓reduceIte] at hfc
    exact Fin.succ_injective _ hfc
  · simp only [hc, ↓reduceIte] at hfc
    exact (Fin.succ_ne_zero n hfc.symm).elim

end Papers.arxiv_2005_14098
