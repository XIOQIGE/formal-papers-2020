module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Bourin, Eun-Young Lee, "A
   Pythagorean theorem for partitioned matrices", arXiv:2011.13261,
   https://arxiv.org/abs/2011.13261, DOI: https://doi.org/10.1090/proc/15677. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod

/-!
# Combinatorial Rectangle Partitions (`arXiv:2011.13261`)

Combinatorial rectangle partitions `Papers.arxiv_2011_13261.RectPartition ι κ` of a finite
Cartesian grid `ι × κ` into `r` nonempty disjoint rectangles `rowSet k ×ˢ colSet k`, supporting
Jean-Christophe Bourin and Eun-Young Lee, *A Pythagorean theorem for partitioned matrices*
(`main.tex`).

## Main declarations

- `Papers.arxiv_2011_13261.RectPartition`: partition of `ι × κ` into `r` nonempty disjoint
  Cartesian rectangles.
- `Papers.arxiv_2011_13261.RectPartition.IsColCompatible`,
  `Papers.arxiv_2011_13261.RectPartition.IsRowCompatible`: column and row compatibility
  predicates.
- `Papers.arxiv_2011_13261.RectPartition.transpose`: row-column transpose of a rectangle
  partition.
- `Papers.arxiv_2011_13261.RectPartition.blockOf`: unique block index containing `(i, j)`.
- `Papers.arxiv_2011_13261.RectPartition.sum_card_mul_card`: area conservation
  `∑ k, |rowSet k| * |colSet k| = |ι| * |κ|`.
- `Papers.arxiv_2011_13261.RectPartition.eraseFullColBlock`,
  `Papers.arxiv_2011_13261.RectPartition.eraseFullRowBlock`: restriction of a partition after
  deleting a block spanning all rows or all columns.
- `Papers.arxiv_2011_13261.RectPartition.isRowCompatible_or_isColCompatible_of_r_le_three`:
  every partition into at most 3 rectangles is row-compatible or column-compatible.
- `Papers.arxiv_2011_13261.RectPartition.four_block_dichotomy`: every 4-rectangle partition
  either has a block spanning all rows, has a block spanning all columns, or is row-compatible or
  column-compatible.

## Source correspondence

- `main.tex`:
  - Section 1 (, lines 98–116): `Papers.arxiv_2011_13261.RectPartition`,
    `Papers.arxiv_2011_13261.RectPartition.IsColCompatible`,
    `Papers.arxiv_2011_13261.RectPartition.IsRowCompatible`.
  - Section 2:
    `Papers.arxiv_2011_13261.RectPartition.isRowCompatible_or_isColCompatible_of_r_le_three`.
  - Section 4:
    `Papers.arxiv_2011_13261.RectPartition.four_block_dichotomy`,
    `Papers.arxiv_2011_13261.RectPartition.eraseFullColBlock`,
    `Papers.arxiv_2011_13261.RectPartition.eraseFullRowBlock`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_13261

/-- A partition of a finite Cartesian grid `ι × κ` into `r` nonempty disjoint rectangles
`rowSet k ×ˢ colSet k`. -/
@[ext]
structure RectPartition (ι κ : Type*) [DecidableEq ι] [DecidableEq κ]
    [Fintype ι] [Fintype κ] where
  /-- Number of rectangular blocks in the partition. -/
  r : ℕ
  /-- Row index subset of the `k`-th block. -/
  rowSet : Fin r → Finset ι
  /-- Column index subset of the `k`-th block. -/
  colSet : Fin r → Finset κ
  /-- Every block has at least one row. -/
  rowSet_nonempty : ∀ k, (rowSet k).Nonempty
  /-- Every block has at least one column. -/
  colSet_nonempty : ∀ k, (colSet k).Nonempty
  /-- Distinct blocks cover disjoint Cartesian rectangles in `ι × κ`. -/
  pairwise_disjoint :
    Pairwise fun k l ↦ Disjoint (rowSet k ×ˢ colSet k) (rowSet l ×ˢ colSet l)
  /-- Every entry `(i, j)` of `ι × κ` lies in at least one block. -/
  cover : ∀ (i : ι) (j : κ), ∃ k, i ∈ rowSet k ∧ j ∈ colSet k

namespace RectPartition

section Basic

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

/-- A rectangle partition is column-compatible if every two blocks occupy either the exact same
column set or disjoint column sets. -/
def IsColCompatible (P : RectPartition ι κ) : Prop :=
  ∀ k l, P.colSet k = P.colSet l ∨ Disjoint (P.colSet k) (P.colSet l)

/-- A rectangle partition is row-compatible if every two blocks occupy either the exact same row
set or disjoint row sets. -/
def IsRowCompatible (P : RectPartition ι κ) : Prop :=
  ∀ k l, P.rowSet k = P.rowSet l ∨ Disjoint (P.rowSet k) (P.rowSet l)

theorem isColCompatible_def (P : RectPartition ι κ) :
    P.IsColCompatible = ∀ k l, P.colSet k = P.colSet l ∨ Disjoint (P.colSet k) (P.colSet l) :=
  rfl

@[simp, grind =]
theorem isColCompatible_iff (P : RectPartition ι κ) :
    P.IsColCompatible ↔ ∀ k l, P.colSet k = P.colSet l ∨ Disjoint (P.colSet k) (P.colSet l) :=
  Iff.rfl

theorem isRowCompatible_def (P : RectPartition ι κ) :
    P.IsRowCompatible = ∀ k l, P.rowSet k = P.rowSet l ∨ Disjoint (P.rowSet k) (P.rowSet l) :=
  rfl

@[simp, grind =]
theorem isRowCompatible_iff (P : RectPartition ι κ) :
    P.IsRowCompatible ↔ ∀ k l, P.rowSet k = P.rowSet l ∨ Disjoint (P.rowSet k) (P.rowSet l) :=
  Iff.rfl

/-- Transpose of a rectangle partition, swapping rows and columns. -/
def transpose (P : RectPartition ι κ) : RectPartition κ ι where
  r := P.r
  rowSet := P.colSet
  colSet := P.rowSet
  rowSet_nonempty := P.colSet_nonempty
  colSet_nonempty := P.rowSet_nonempty
  pairwise_disjoint k l hkl := by
    dsimp only
    rw [Finset.disjoint_left]
    rintro ⟨j, i⟩ h₁ h₂
    have hp₁ : (i, j) ∈ P.rowSet k ×ˢ P.colSet k :=
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp h₁).2, (Finset.mem_product.mp h₁).1⟩
    have hp₂ : (i, j) ∈ P.rowSet l ×ˢ P.colSet l :=
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp h₂).2, (Finset.mem_product.mp h₂).1⟩
    exact Finset.disjoint_left.mp (P.pairwise_disjoint hkl) hp₁ hp₂
  cover j i := by
    obtain ⟨k, hi, hj⟩ := P.cover i j
    exact ⟨k, hj, hi⟩

@[simp]
theorem transpose_r (P : RectPartition ι κ) : P.transpose.r = P.r := rfl

@[simp]
theorem transpose_rowSet (P : RectPartition ι κ) : P.transpose.rowSet = P.colSet := rfl

@[simp]
theorem transpose_colSet (P : RectPartition ι κ) : P.transpose.colSet = P.rowSet := rfl

@[simp]
theorem transpose_transpose (P : RectPartition ι κ) : P.transpose.transpose = P := rfl

theorem isRowCompatible_transpose_iff (P : RectPartition ι κ) :
    P.transpose.IsRowCompatible ↔ P.IsColCompatible :=
  Iff.rfl

theorem isColCompatible_transpose_iff (P : RectPartition ι κ) :
    P.transpose.IsColCompatible ↔ P.IsRowCompatible :=
  Iff.rfl

/-- At most one block of `P` can contain a given grid entry `(i, j)`. -/
theorem eq_of_mem_of_mem (P : RectPartition ι κ) {k l : Fin P.r} {i : ι} {j : κ}
    (hk : i ∈ P.rowSet k ∧ j ∈ P.colSet k) (hl : i ∈ P.rowSet l ∧ j ∈ P.colSet l) :
    k = l := by
  by_contra hne
  have hp₁ : (i, j) ∈ P.rowSet k ×ˢ P.colSet k := Finset.mem_product.mpr hk
  have hp₂ : (i, j) ∈ P.rowSet l ×ˢ P.colSet l := Finset.mem_product.mpr hl
  exact Finset.disjoint_left.mp (P.pairwise_disjoint hne) hp₁ hp₂

/-- If two distinct blocks share a column, their row sets are disjoint. -/
theorem disjoint_rowSet_of_mem_colSet (P : RectPartition ι κ) {k l : Fin P.r} (hkl : k ≠ l)
    {j : κ} (hjk : j ∈ P.colSet k) (hjl : j ∈ P.colSet l) :
    Disjoint (P.rowSet k) (P.rowSet l) :=
  Finset.disjoint_left.mpr fun _ hik hil ↦ absurd (P.eq_of_mem_of_mem ⟨hik, hjk⟩ ⟨hil, hjl⟩) hkl

/-- If two distinct blocks share a row, their column sets are disjoint. -/
theorem disjoint_colSet_of_mem_rowSet (P : RectPartition ι κ) {k l : Fin P.r} (hkl : k ≠ l)
    {i : ι} (hik : i ∈ P.rowSet k) (hil : i ∈ P.rowSet l) :
    Disjoint (P.colSet k) (P.colSet l) :=
  P.transpose.disjoint_rowSet_of_mem_colSet hkl hik hil

/-- The unique block index of `P` containing the entry `(i, j)`. -/
noncomputable def blockOf (P : RectPartition ι κ) (i : ι) (j : κ) : Fin P.r :=
  (P.cover i j).choose

theorem blockOf_def (P : RectPartition ι κ) (i : ι) (j : κ) :
    P.blockOf i j = (P.cover i j).choose :=
  rfl

theorem mem_blockOf (P : RectPartition ι κ) (i : ι) (j : κ) :
    i ∈ P.rowSet (P.blockOf i j) ∧ j ∈ P.colSet (P.blockOf i j) :=
  (P.cover i j).choose_spec

@[simp]
theorem row_mem_blockOf (P : RectPartition ι κ) (i : ι) (j : κ) :
    i ∈ P.rowSet (P.blockOf i j) :=
  (P.mem_blockOf i j).1

@[simp]
theorem col_mem_blockOf (P : RectPartition ι κ) (i : ι) (j : κ) :
    j ∈ P.colSet (P.blockOf i j) :=
  (P.mem_blockOf i j).2

@[simp]
theorem blockOf_eq_iff (P : RectPartition ι κ) {i : ι} {j : κ} {k : Fin P.r} :
    P.blockOf i j = k ↔ i ∈ P.rowSet k ∧ j ∈ P.colSet k :=
  ⟨fun h ↦ h ▸ P.mem_blockOf i j, fun hk ↦ P.eq_of_mem_of_mem (P.mem_blockOf i j) hk⟩

/-- The number of blocks is positive if and only if both index types are nonempty. -/
theorem r_pos_iff (P : RectPartition ι κ) : 0 < P.r ↔ Nonempty ι ∧ Nonempty κ := by
  refine ⟨fun hr ↦ ?_, fun ⟨⟨i⟩, ⟨j⟩⟩ ↦ (P.blockOf i j).pos⟩
  obtain ⟨i, -⟩ := P.rowSet_nonempty ⟨0, hr⟩
  obtain ⟨j, -⟩ := P.colSet_nonempty ⟨0, hr⟩
  exact ⟨⟨i⟩, ⟨j⟩⟩

/-- The sum of block areas equals the total cardinality `|ι| * |κ|`. -/
theorem sum_card_mul_card (P : RectPartition ι κ) :
    ∑ k : Fin P.r, (P.rowSet k).card * (P.colSet k).card =
      Fintype.card ι * Fintype.card κ := by
  simp_rw [← Finset.card_product]
  rw [← Finset.card_biUnion (fun k _ l _ hkl ↦ P.pairwise_disjoint hkl)]
  have huniv : Finset.univ.biUnion (fun k ↦ P.rowSet k ×ˢ P.colSet k) = Finset.univ := by
    ext ⟨i, j⟩
    simpa only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_product, true_and, iff_true] using
      P.cover i j
  rw [huniv, Finset.card_univ, Fintype.card_prod]

/-- Order-preserving embedding of `Fin (r - 1)` into `Fin r` skipping a fixed index `k`. -/
def skipBlockIdx {r : ℕ} (k : Fin r) (m : Fin (r - 1)) : Fin r :=
  finCongr (Nat.sub_add_cancel k.pos) ((finCongr (Nat.sub_add_cancel k.pos).symm k).succAbove m)

private lemma skipBlockIdx_injective {r : ℕ} (k : Fin r) :
    Function.Injective (skipBlockIdx k) :=
  fun _ _ h ↦ Fin.succAbove_right_injective ((finCongr (Nat.sub_add_cancel k.pos)).injective h)

private lemma skipBlockIdx_ne {r : ℕ} (k : Fin r) (m : Fin (r - 1)) :
    skipBlockIdx k m ≠ k := by
  intro h
  have h' : (finCongr (Nat.sub_add_cancel k.pos).symm k).succAbove m =
      finCongr (Nat.sub_add_cancel k.pos).symm k := by
    simpa [skipBlockIdx] using congrArg (finCongr (Nat.sub_add_cancel k.pos).symm) h
  exact Fin.succAbove_ne _ _ h'

private lemma exists_skipBlockIdx_of_ne {r : ℕ} (k l : Fin r) (hkl : l ≠ k) :
    ∃ m : Fin (r - 1), skipBlockIdx k m = l := by
  let e := finCongr (Nat.sub_add_cancel k.pos)
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (show e.symm l ≠ e.symm k from
    fun h ↦ hkl (e.symm.injective h))
  exact ⟨m, by change e ((e.symm k).succAbove m) = l; rw [hm, e.apply_symm_apply]⟩

/-- Deleting a block `k` spanning all rows (`P.rowSet k = Finset.univ`) restricts `P` to a
`(P.r - 1)`-block rectangle partition on `{j : κ // j ∉ P.colSet k}`. -/
def eraseFullColBlock (P : RectPartition ι κ) (k : Fin P.r) (hk : P.rowSet k = Finset.univ) :
    RectPartition ι {j : κ // j ∉ P.colSet k} where
  r := P.r - 1
  rowSet m := P.rowSet (skipBlockIdx k m)
  colSet m := (P.colSet (skipBlockIdx k m)).subtype fun j ↦ j ∉ P.colSet k
  rowSet_nonempty m := P.rowSet_nonempty (skipBlockIdx k m)
  colSet_nonempty m := by
    obtain ⟨i, hi⟩ := P.rowSet_nonempty (skipBlockIdx k m)
    obtain ⟨j, hj⟩ := P.colSet_nonempty (skipBlockIdx k m)
    refine ⟨⟨j, fun hjk ↦ absurd (P.eq_of_mem_of_mem ⟨hi, hj⟩ ⟨hk ▸ Finset.mem_univ i, hjk⟩)
      (skipBlockIdx_ne k m)⟩, Finset.mem_subtype.mpr hj⟩
  pairwise_disjoint m₁ m₂ hm := by
    dsimp only
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_subtype] at h₁ h₂
    exact absurd (P.eq_of_mem_of_mem h₁ h₂) (skipBlockIdx_injective k |>.ne hm)
  cover i j := by
    obtain ⟨l, hil, hjl⟩ := P.cover i j.1
    obtain ⟨m, rfl⟩ := exists_skipBlockIdx_of_ne k l (fun h ↦ j.2 (h ▸ hjl))
    exact ⟨m, hil, Finset.mem_subtype.mpr hjl⟩

@[simp]
theorem eraseFullColBlock_r (P : RectPartition ι κ) (k : Fin P.r)
    (hk : P.rowSet k = Finset.univ) :
    (P.eraseFullColBlock k hk).r = P.r - 1 :=
  rfl

/-- Deleting a block `k` spanning all columns (`P.colSet k = Finset.univ`) restricts `P` to a
`(P.r - 1)`-block rectangle partition on `{i : ι // i ∉ P.rowSet k}`. -/
def eraseFullRowBlock (P : RectPartition ι κ) (k : Fin P.r) (hk : P.colSet k = Finset.univ) :
    RectPartition {i : ι // i ∉ P.rowSet k} κ :=
  (P.transpose.eraseFullColBlock k hk).transpose

@[simp]
theorem eraseFullRowBlock_r (P : RectPartition ι κ) (k : Fin P.r)
    (hk : P.colSet k = Finset.univ) :
    (P.eraseFullRowBlock k hk).r = P.r - 1 :=
  rfl

/-- Removing a full-row-set block preserves and reflects column compatibility. -/
theorem isColCompatible_eraseFullColBlock_iff (P : RectPartition ι κ) (k : Fin P.r)
    (hk : P.rowSet k = Finset.univ) :
    (P.eraseFullColBlock k hk).IsColCompatible ↔ P.IsColCompatible := by
  have hdisj : ∀ l, l ≠ k → Disjoint (P.colSet l) (P.colSet k) := fun l hlk ↦ by
    obtain ⟨i, hi⟩ := P.rowSet_nonempty l
    exact P.disjoint_colSet_of_mem_rowSet hlk hi (hk ▸ Finset.mem_univ i)
  constructor
  · intro hcomp l₁ l₂
    by_cases hl₁ : l₁ = k
    · by_cases hl₂ : l₂ = k
      · exact Or.inl (by rw [hl₁, hl₂])
      · exact Or.inr (hl₁ ▸ (hdisj l₂ hl₂).symm)
    · by_cases hl₂ : l₂ = k
      · exact Or.inr (hl₂ ▸ hdisj l₁ hl₁)
      · obtain ⟨m₁, rfl⟩ := exists_skipBlockIdx_of_ne k l₁ hl₁
        obtain ⟨m₂, rfl⟩ := exists_skipBlockIdx_of_ne k l₂ hl₂
        rcases hcomp m₁ m₂ with heq | hdj
        · refine Or.inl (Finset.ext fun j ↦ ?_)
          by_cases hjk : j ∈ P.colSet k
          · exact iff_of_false (Finset.disjoint_right.mp (hdisj _ hl₁) hjk)
              (Finset.disjoint_right.mp (hdisj _ hl₂) hjk)
          · simpa only [eraseFullColBlock, Finset.mem_subtype] using Finset.ext_iff.mp heq ⟨j, hjk⟩
        · refine Or.inr (Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_)
          have hjk : j ∉ P.colSet k := Finset.disjoint_left.mp (hdisj _ hl₁) hj₁
          exact Finset.disjoint_left.mp hdj
            (show (⟨j, hjk⟩ : {x : κ // x ∉ P.colSet k}) ∈ _ from Finset.mem_subtype.mpr hj₁)
            (show (⟨j, hjk⟩ : {x : κ // x ∉ P.colSet k}) ∈ _ from Finset.mem_subtype.mpr hj₂)
  · intro hcomp m₁ m₂
    rcases hcomp (skipBlockIdx k m₁) (skipBlockIdx k m₂) with heq | hdj
    · refine Or.inl ?_
      change Finset.subtype _ (P.colSet (skipBlockIdx k m₁)) =
        Finset.subtype _ (P.colSet (skipBlockIdx k m₂))
      rw [heq]
    · exact Or.inr (Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
        Finset.disjoint_left.mp hdj (Finset.mem_subtype.mp hj₁) (Finset.mem_subtype.mp hj₂))

/-- Removing a full-column-set block preserves and reflects row compatibility. -/
theorem isRowCompatible_eraseFullRowBlock_iff (P : RectPartition ι κ) (k : Fin P.r)
    (hk : P.colSet k = Finset.univ) :
    (P.eraseFullRowBlock k hk).IsRowCompatible ↔ P.IsRowCompatible :=
  P.transpose.isColCompatible_eraseFullColBlock_iff k hk

private lemma isColCompatible_of_r_le_two (P : RectPartition ι κ) (h : P.r ≤ 2) :
    P.IsColCompatible := by
  intro k l
  rcases eq_or_ne k l with rfl | hkl
  · exact Or.inl rfl
  · by_cases hdj : Disjoint (P.colSet k) (P.colSet l)
    · exact Or.inr hdj
    · obtain ⟨j₀, hj₀k, hj₀l⟩ := Finset.not_disjoint_iff.mp hdj
      have hr_disj := P.disjoint_rowSet_of_mem_colSet hkl hj₀k hj₀l
      have huniv : ∀ a b : Fin P.r, a ≠ b → Disjoint (P.rowSet a) (P.rowSet b) →
          P.colSet a = Finset.univ := fun a b _ hd ↦ by
        obtain ⟨i_a, hi_a⟩ := P.rowSet_nonempty a
        ext j
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨m, him, hjm⟩ := P.cover i_a j
        rcases (show m = a ∨ m = b by omega) with rfl | rfl
        · exact hjm
        · exact False.elim (Finset.disjoint_left.mp hd hi_a him)
      exact Or.inl ((huniv k l hkl hr_disj).trans (huniv l k hkl.symm hr_disj.symm).symm)

/-- Every rectangle partition with at most 2 blocks is both row-compatible and column-compatible. -/
theorem isRowCompatible_and_isColCompatible_of_r_le_two (P : RectPartition ι κ)
    (h : P.r ≤ 2) : P.IsRowCompatible ∧ P.IsColCompatible :=
  ⟨P.transpose.isColCompatible_of_r_le_two h, P.isColCompatible_of_r_le_two h⟩

/-- Every rectangle partition into at most 3 blocks is either row-compatible or
column-compatible. -/
theorem isRowCompatible_or_isColCompatible_of_r_le_three (P : RectPartition ι κ)
    (h : P.r ≤ 3) : P.IsRowCompatible ∨ P.IsColCompatible := by
  rcases Nat.lt_or_eq_of_le h with hlt | hr3
  · exact Or.inl (P.isRowCompatible_and_isColCompatible_of_r_le_two (by omega)).1
  · by_cases hrow : ∃ k, P.rowSet k = Finset.univ
    · obtain ⟨k, hk⟩ := hrow
      exact Or.inr <| (P.isColCompatible_eraseFullColBlock_iff k hk).mp <|
        ((P.eraseFullColBlock k hk).isRowCompatible_and_isColCompatible_of_r_le_two
          (by simp [hr3])).2
    · by_cases hcol : ∃ k, P.colSet k = Finset.univ
      · obtain ⟨k, hk⟩ := hcol
        exact Or.inl <| (P.isRowCompatible_eraseFullRowBlock_iff k hk).mp <|
          ((P.eraseFullRowBlock k hk).isRowCompatible_and_isColCompatible_of_r_le_two
            (by simp [hr3])).1
      · push Not at hrow hcol
        exfalso
        let k₀ : Fin P.r := ⟨0, by omega⟩
        obtain ⟨i₀, hi₀⟩ := P.rowSet_nonempty k₀
        obtain ⟨j₀, hj₀⟩ := P.colSet_nonempty k₀
        obtain ⟨i₁, hi₁⟩ : ∃ i₁, i₁ ∉ P.rowSet k₀ := by
          by_contra! hall; exact hrow k₀ (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ ∉ P.colSet k₀ := by
          by_contra! hall; exact hcol k₀ (Finset.eq_univ_iff_forall.mpr hall)
        let k₁ := P.blockOf i₁ j₀
        let k₂ := P.blockOf i₀ j₁
        have hk₁₀ : k₁ ≠ k₀ := fun heq ↦ hi₁ (heq ▸ P.row_mem_blockOf i₁ j₀)
        have hk₂₀ : k₂ ≠ k₀ := fun heq ↦ hj₁ (heq ▸ P.col_mem_blockOf i₀ j₁)
        have hk₁₂ : k₁ ≠ k₂ := fun heq ↦
          hk₁₀ (P.eq_of_mem_of_mem ⟨heq ▸ P.row_mem_blockOf i₀ j₁, P.col_mem_blockOf i₁ j₀⟩
            ⟨hi₀, hj₀⟩)
        have hthree : ∀ m : Fin P.r, m = k₀ ∨ m = k₁ ∨ m = k₂ := fun m ↦ by omega
        rcases hthree (P.blockOf i₁ j₁) with h0 | h1 | h2
        · exact hi₁ (h0 ▸ P.row_mem_blockOf i₁ j₁)
        · refine hcol k₁ (Finset.eq_univ_iff_forall.mpr fun j ↦ ?_)
          rcases hthree (P.blockOf i₁ j) with hm0 | hm1 | hm2
          · exact False.elim (hi₁ (hm0 ▸ P.row_mem_blockOf i₁ j))
          · exact hm1 ▸ P.col_mem_blockOf i₁ j
          · exact False.elim <| hk₁₂ <| P.eq_of_mem_of_mem
              ⟨P.row_mem_blockOf i₁ j₀, h1 ▸ P.col_mem_blockOf i₁ j₁⟩
              ⟨hm2 ▸ P.row_mem_blockOf i₁ j, P.col_mem_blockOf i₀ j₁⟩
        · refine hrow k₂ (Finset.eq_univ_iff_forall.mpr fun i ↦ ?_)
          rcases hthree (P.blockOf i j₁) with hm0 | hm1 | hm2
          · exact False.elim (hj₁ (hm0 ▸ P.col_mem_blockOf i j₁))
          · exact False.elim <| hk₁₂ <| P.eq_of_mem_of_mem
              ⟨P.row_mem_blockOf i₁ j₀, hm1 ▸ P.col_mem_blockOf i j₁⟩
              ⟨h2 ▸ P.row_mem_blockOf i₁ j₁, P.col_mem_blockOf i₀ j₁⟩
          · exact hm2 ▸ P.row_mem_blockOf i j₁

/-- Symmetric helper for 4-block partitions when two blocks `k₀, k₁` have complementary row sets
and `¬ P.colSet k₀ ⊆ P.colSet k₁`, forcing `P.IsRowCompatible`. -/
private lemma isRowCompatible_of_rowSet_compl_of_not_subset (P : RectPartition ι κ)
    (hrow : ∀ k, P.rowSet k ≠ Finset.univ) (hcol : ∀ k, P.colSet k ≠ Finset.univ)
    {k₀ k₁ k₂ k₃ : Fin P.r} (hk₂₀ : k₂ ≠ k₀) (hk₂₁ : k₂ ≠ k₁)
    (hk₃₀ : k₃ ≠ k₀) (hk₃₁ : k₃ ≠ k₁) (hk₂₃ : k₂ ≠ k₃)
    (hfour : ∀ m : Fin P.r, m = k₀ ∨ m = k₁ ∨ m = k₂ ∨ m = k₃)
    (hdisj₀₁ : Disjoint (P.rowSet k₀) (P.rowSet k₁))
    (hrow₁ : ∀ i, i ∈ P.rowSet k₁ ↔ i ∉ P.rowSet k₀)
    (hnsub : ¬ P.colSet k₀ ⊆ P.colSet k₁) : P.IsRowCompatible := by
  obtain ⟨i₀, hi₀⟩ := P.rowSet_nonempty k₀
  obtain ⟨i₁, hi₁⟩ := P.rowSet_nonempty k₁
  have hi₁_not₀ : i₁ ∉ P.rowSet k₀ := (hrow₁ i₁).mp hi₁
  obtain ⟨j₀', hj₀'₀, hj₀'_not₁⟩ := Finset.not_subset.mp hnsub
  obtain ⟨j₁, hj₁_not₀⟩ : ∃ j₁, j₁ ∉ P.colSet k₀ := by
    by_contra! hall; exact hcol k₀ (Finset.eq_univ_iff_forall.mpr hall)
  have haux : ∀ a b : Fin P.r, a ≠ k₀ → b ≠ k₀ → b ≠ k₁ → a ≠ b →
      (∀ m : Fin P.r, m = k₀ ∨ m = k₁ ∨ m = a ∨ m = b) →
      j₀' ∈ P.colSet a → P.IsRowCompatible := by
    intro a b ha₀ hb₀ hb₁ hab hall_m hj₀'a
    have ha_disj₀ : Disjoint (P.rowSet a) (P.rowSet k₀) :=
      P.disjoint_rowSet_of_mem_colSet ha₀ hj₀'a hj₀'₀
    have ha_sub₁ : P.rowSet a ⊆ P.rowSet k₁ :=
      fun i hia ↦ (hrow₁ i).mpr (Finset.disjoint_left.mp ha_disj₀ hia)
    have hb_cover : ∀ i ∈ P.rowSet k₀, ∀ j ∉ P.colSet k₀,
        i ∈ P.rowSet b ∧ j ∈ P.colSet b := by
      intro i hi_in₀ j hj_not₀
      rcases hall_m (P.blockOf i j) with hm | hm | hm | hm
      · exact False.elim (hj_not₀ (hm ▸ P.col_mem_blockOf i j))
      · exact False.elim (Finset.disjoint_left.mp hdisj₀₁ hi_in₀ (hm ▸ P.row_mem_blockOf i j))
      · exact False.elim (Finset.disjoint_left.mp ha_disj₀ (hm ▸ P.row_mem_blockOf i j) hi_in₀)
      · exact hm ▸ P.mem_blockOf i j
    have hj₀'_not_b : j₀' ∉ P.colSet b :=
      Finset.disjoint_right.mp
        (P.disjoint_colSet_of_mem_rowSet hb₀ (hb_cover i₀ hi₀ j₁ hj₁_not₀).1 hi₀) hj₀'₀
    have ha_eq : P.rowSet a = P.rowSet k₁ := by
      refine Finset.Subset.antisymm ha_sub₁ fun i hi_in₁ ↦ ?_
      have hi_not₀ : i ∉ P.rowSet k₀ := Finset.disjoint_left.mp hdisj₀₁.symm hi_in₁
      rcases hall_m (P.blockOf i j₀') with hm | hm | hm | hm
      · exact False.elim (hi_not₀ (hm ▸ P.row_mem_blockOf i j₀'))
      · exact False.elim (hj₀'_not₁ (hm ▸ P.col_mem_blockOf i j₀'))
      · exact hm ▸ P.row_mem_blockOf i j₀'
      · exact False.elim (hj₀'_not_b (hm ▸ P.col_mem_blockOf i j₀'))
    have hb_eq : P.rowSet b = P.rowSet k₀ := by
      refine Finset.Subset.antisymm (fun i hib ↦ ?_)
        (fun i hi_in₀ ↦ (hb_cover i hi_in₀ j₁ hj₁_not₀).1)
      by_contra hi_not₀
      have hi_in₁ : i ∈ P.rowSet k₁ := (hrow₁ i).mpr hi_not₀
      have hj₁_b : j₁ ∈ P.colSet b := (hb_cover i₀ hi₀ j₁ hj₁_not₀).2
      have hj₁_not₁ : j₁ ∉ P.colSet k₁ :=
        Finset.disjoint_left.mp (P.disjoint_colSet_of_mem_rowSet hb₁ hib hi_in₁) hj₁_b
      have hj₁_not_a : j₁ ∉ P.colSet a :=
        Finset.disjoint_left.mp
          (P.disjoint_colSet_of_mem_rowSet hab.symm hib (ha_eq.symm ▸ hi_in₁)) hj₁_b
      refine hrow b (Finset.eq_univ_iff_forall.mpr fun x ↦ ?_)
      by_cases hx : x ∈ P.rowSet k₀
      · exact (hb_cover x hx j₁ hj₁_not₀).1
      · rcases hall_m (P.blockOf x j₁) with hm | hm | hm | hm
        · exact False.elim (hj₁_not₀ (hm ▸ P.col_mem_blockOf x j₁))
        · exact False.elim (hj₁_not₁ (hm ▸ P.col_mem_blockOf x j₁))
        · exact False.elim (hj₁_not_a (hm ▸ P.col_mem_blockOf x j₁))
        · exact hm ▸ P.row_mem_blockOf x j₁
    intro x y
    rcases hall_m x with rfl | rfl | rfl | rfl <;>
      rcases hall_m y with rfl | rfl | rfl | rfl <;>
      simp [ha_eq, hb_eq, hdisj₀₁, hdisj₀₁.symm]
  rcases hfour (P.blockOf i₁ j₀') with hm | hm | hm | hm
  · exact False.elim (hi₁_not₀ (hm ▸ P.row_mem_blockOf i₁ j₀'))
  · exact False.elim (hj₀'_not₁ (hm ▸ P.col_mem_blockOf i₁ j₀'))
  · exact haux k₂ k₃ hk₂₀ hk₃₀ hk₃₁ hk₂₃ hfour (hm ▸ P.col_mem_blockOf i₁ j₀')
  · exact haux k₃ k₂ hk₃₀ hk₂₀ hk₂₁ hk₂₃.symm
      (fun x ↦ by
        rcases hfour x with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl)))
      (hm ▸ P.col_mem_blockOf i₁ j₀')

/-- Helper for `four_block_dichotomy` when `P.r = 4`, no block spans all rows or all columns, and
a column `j₀ ∈ P.colSet k₀` meets exactly one other block `k₁`. -/
private lemma four_block_of_unique_col_neighbor (P : RectPartition ι κ) (h : P.r = 4)
    (hrow : ∀ k, P.rowSet k ≠ Finset.univ) (hcol : ∀ k, P.colSet k ≠ Finset.univ)
    (k₀ k₁ : Fin P.r) (hk₁₀ : k₁ ≠ k₀) {j₀ : κ} (hj₀ : j₀ ∈ P.colSet k₀)
    (hj₀₁ : j₀ ∈ P.colSet k₁) (hS : ∀ k, k ≠ k₀ → j₀ ∈ P.colSet k → k = k₁) :
    P.IsRowCompatible ∨ P.IsColCompatible := by
  have hdisj₀₁ : Disjoint (P.rowSet k₀) (P.rowSet k₁) :=
    P.disjoint_rowSet_of_mem_colSet hk₁₀.symm hj₀ hj₀₁
  have hrow₁ : ∀ i, i ∈ P.rowSet k₁ ↔ i ∉ P.rowSet k₀ := fun i ↦
    ⟨fun hi₁ hi₀' ↦ Finset.disjoint_left.mp hdisj₀₁ hi₀' hi₁, fun hi₀' ↦
      hS (P.blockOf i j₀) (fun heq ↦ hi₀' (heq ▸ P.row_mem_blockOf i j₀))
        (P.col_mem_blockOf i j₀) ▸ P.row_mem_blockOf i j₀⟩
  have hrem_card : ((Finset.univ.erase k₀).erase k₁).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk₁₀, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, h]
  obtain ⟨k₂, k₃, hk₂₃, hrem⟩ := Finset.card_eq_two.mp hrem_card
  have hk₂_mem : k₂ ∈ (Finset.univ.erase k₀).erase k₁ := hrem ▸ Finset.mem_insert_self _ _
  have hk₃_mem : k₃ ∈ (Finset.univ.erase k₀).erase k₁ :=
    hrem ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hk₂₁ : k₂ ≠ k₁ := (Finset.mem_erase.mp hk₂_mem).1
  have hk₂₀ : k₂ ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₂_mem).2).1
  have hk₃₁ : k₃ ≠ k₁ := (Finset.mem_erase.mp hk₃_mem).1
  have hk₃₀ : k₃ ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₃_mem).2).1
  have hfour : ∀ m : Fin P.r, m = k₀ ∨ m = k₁ ∨ m = k₂ ∨ m = k₃ := fun m ↦ by
    by_cases hm₀ : m = k₀; · exact Or.inl hm₀
    by_cases hm₁ : m = k₁; · exact Or.inr (Or.inl hm₁)
    have hm : m ∈ (Finset.univ.erase k₀).erase k₁ :=
      Finset.mem_erase.mpr ⟨hm₁, Finset.mem_erase.mpr ⟨hm₀, Finset.mem_univ m⟩⟩
    rw [hrem, Finset.mem_insert, Finset.mem_singleton] at hm
    exact Or.inr (Or.inr hm)
  by_cases heqcol : P.colSet k₀ = P.colSet k₁
  · let P₃ : RectPartition ι κ := {
      r := 3
      rowSet := fun m ↦ if m = 0 then Finset.univ else if m = 1 then P.rowSet k₂ else P.rowSet k₃
      colSet := fun m ↦ if m = 0 then P.colSet k₀ else if m = 1 then P.colSet k₂ else P.colSet k₃
      rowSet_nonempty := fun m ↦ by
        obtain ⟨i₀, -⟩ := P.rowSet_nonempty k₀
        have : Nonempty ι := ⟨i₀⟩
        split_ifs
        · exact Finset.univ_nonempty
        · exact P.rowSet_nonempty k₂
        · exact P.rowSet_nonempty k₃
      colSet_nonempty := fun m ↦ by split_ifs <;> exact P.colSet_nonempty _
      pairwise_disjoint := fun m₁ m₂ hm ↦ by
        dsimp only
        rw [Finset.disjoint_left]
        rintro ⟨i, j⟩ h₁ h₂
        simp only [Finset.mem_product] at h₁ h₂
        have hdisj_m : ∀ x, x = k₂ ∨ x = k₃ → i ∈ P.rowSet x → j ∈ P.colSet x →
            j ∉ P.colSet k₀ := fun x hx hix hjx hj₀' ↦ by
          by_cases hi₀' : i ∈ P.rowSet k₀
          · have := P.eq_of_mem_of_mem ⟨hix, hjx⟩ ⟨hi₀', hj₀'⟩
            rcases hx with rfl | rfl <;> contradiction
          · have := P.eq_of_mem_of_mem ⟨hix, hjx⟩ ⟨(hrow₁ i).mpr hi₀', heqcol ▸ hj₀'⟩
            rcases hx with rfl | rfl <;> contradiction
        by_cases hm₁0 : m₁ = 0 <;> by_cases hm₁1 : m₁ = 1 <;>
          by_cases hm₂0 : m₂ = 0 <;> by_cases hm₂1 : m₂ = 1
        all_goals simp only [hm₁0, hm₁1, hm₂0, hm₂1, ↓reduceIte] at h₁ h₂
        all_goals try exact hm (hm₁0.trans hm₂0.symm)
        all_goals try exact hm (hm₁1.trans hm₂1.symm)
        all_goals try exact hdisj_m k₂ (Or.inl rfl) h₂.1 h₂.2 h₁.2
        all_goals try exact hdisj_m k₃ (Or.inr rfl) h₂.1 h₂.2 h₁.2
        all_goals try exact hdisj_m k₂ (Or.inl rfl) h₁.1 h₁.2 h₂.2
        all_goals try exact hdisj_m k₃ (Or.inr rfl) h₁.1 h₁.2 h₂.2
        all_goals try exact hk₂₃ (P.eq_of_mem_of_mem h₁ h₂)
        all_goals try exact hk₂₃ (P.eq_of_mem_of_mem h₂ h₁)
        exact hm (by omega)
      cover := fun i j ↦ by
        obtain ⟨m, him, hjm⟩ := P.cover i j
        rcases hfour m with rfl | rfl | rfl | rfl
        · exact ⟨0, Finset.mem_univ i, hjm⟩
        · exact ⟨0, Finset.mem_univ i, heqcol ▸ hjm⟩
        · exact ⟨1, him, hjm⟩
        · exact ⟨2, him, hjm⟩
    }
    have hP₃_col : P₃.IsColCompatible :=
      (P₃.isColCompatible_eraseFullColBlock_iff (0 : Fin 3) rfl).mp
        ((P₃.eraseFullColBlock (0 : Fin 3) rfl).isRowCompatible_and_isColCompatible_of_r_le_two
          le_rfl).2
    refine Or.inr fun a b ↦ ?_
    have mapIdx : ∀ m : Fin P.r, ∃ t : Fin 3, P.colSet m = P₃.colSet t := fun m ↦ by
      rcases hfour m with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨0, heqcol.symm⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    obtain ⟨ta, hta⟩ := mapIdx a
    obtain ⟨tb, htb⟩ := mapIdx b
    rw [hta, htb]
    exact hP₃_col ta tb
  · by_cases hsub : P.colSet k₀ ⊆ P.colSet k₁
    · have hnsub₁₀ : ¬ P.colSet k₁ ⊆ P.colSet k₀ :=
        fun h₁₀ ↦ heqcol (Finset.Subset.antisymm hsub h₁₀)
      exact Or.inl <| P.isRowCompatible_of_rowSet_compl_of_not_subset hrow hcol
        hk₂₁ hk₂₀ hk₃₁ hk₃₀ hk₂₃
        (fun m ↦ by
          rcases hfour m with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl)))
        hdisj₀₁.symm (fun i ↦ ⟨fun hi₀' hi₁' ↦ (hrow₁ i).mp hi₁' hi₀',
          fun hi₁' ↦ by_contra fun hi₀' ↦ hi₁' ((hrow₁ i).mpr hi₀')⟩) hnsub₁₀
    · exact Or.inl <| P.isRowCompatible_of_rowSet_compl_of_not_subset hrow hcol
        hk₂₀ hk₂₁ hk₃₀ hk₃₁ hk₂₃ hfour hdisj₀₁ hrow₁ hsub

/-- Structural dichotomy for 4-block rectangle partitions: either some block spans all rows, some
block spans all columns, or the entire partition is row-compatible or column-compatible. -/
theorem four_block_dichotomy (P : RectPartition ι κ) (h : P.r = 4) :
    (∃ k, P.rowSet k = Finset.univ) ∨ (∃ k, P.colSet k = Finset.univ) ∨
      P.IsRowCompatible ∨ P.IsColCompatible := by
  by_cases hrow : ∃ k, P.rowSet k = Finset.univ
  · exact Or.inl hrow
  · by_cases hcol : ∃ k, P.colSet k = Finset.univ
    · exact Or.inr (Or.inl hcol)
    · refine Or.inr (Or.inr ?_)
      push Not at hrow hcol
      let k₀ : Fin P.r := ⟨0, by omega⟩
      obtain ⟨i₀, hi₀⟩ := P.rowSet_nonempty k₀
      obtain ⟨j₀, hj₀⟩ := P.colSet_nonempty k₀
      let S_col : Finset (Fin P.r) := Finset.univ.filter fun k ↦ k ≠ k₀ ∧ j₀ ∈ P.colSet k
      let S_row : Finset (Fin P.r) := Finset.univ.filter fun k ↦ k ≠ k₀ ∧ i₀ ∈ P.rowSet k
      have hS_col_ne : S_col.Nonempty := by
        obtain ⟨i₁, hi₁⟩ : ∃ i₁, i₁ ∉ P.rowSet k₀ := by
          by_contra! hall; exact hrow k₀ (Finset.eq_univ_iff_forall.mpr hall)
        exact ⟨P.blockOf i₁ j₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun heq ↦ hi₁ (heq ▸ P.row_mem_blockOf i₁ j₀),
            P.col_mem_blockOf i₁ j₀⟩⟩
      have hS_row_ne : S_row.Nonempty := by
        obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ ∉ P.colSet k₀ := by
          by_contra! hall; exact hcol k₀ (Finset.eq_univ_iff_forall.mpr hall)
        exact ⟨P.blockOf i₀ j₁, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun heq ↦ hj₁ (heq ▸ P.col_mem_blockOf i₀ j₁),
            P.row_mem_blockOf i₀ j₁⟩⟩
      have hdisj : Disjoint S_col S_row := by
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        simp only [S_col, S_row, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact hk₁.1 (P.eq_of_mem_of_mem ⟨hk₂.2, hk₁.2⟩ ⟨hi₀, hj₀⟩)
      have hsub_erase : S_col ∪ S_row ⊆ Finset.univ.erase k₀ := fun k hk ↦ by
        rcases Finset.mem_union.mp hk with hk | hk <;>
          exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hk).2.1, Finset.mem_univ k⟩
      have hcard_sum : S_col.card + S_row.card ≤ 3 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        calc (S_col ∪ S_row).card ≤ (Finset.univ.erase k₀).card := Finset.card_le_card hsub_erase
          _ = 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
              Fintype.card_fin, h]
      have hone : S_col.card = 1 ∨ S_row.card = 1 := by
        have := Finset.Nonempty.card_pos hS_col_ne
        have := Finset.Nonempty.card_pos hS_row_ne
        omega
      rcases hone with hc1 | hr1
      · obtain ⟨k₁, hk₁_eq⟩ := Finset.card_eq_one.mp hc1
        have hk₁_mem : k₁ ∈ S_col := by rw [hk₁_eq]; exact Finset.mem_singleton_self k₁
        simp only [S_col, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁_mem
        refine P.four_block_of_unique_col_neighbor h hrow hcol k₀ k₁ hk₁_mem.1 hj₀ hk₁_mem.2
          fun k hk₀' hjk ↦ ?_
        have hmem : k ∈ S_col := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk₀', hjk⟩
        rwa [hk₁_eq, Finset.mem_singleton] at hmem
      · obtain ⟨k₁, hk₁_eq⟩ := Finset.card_eq_one.mp hr1
        have hk₁_mem : k₁ ∈ S_row := by rw [hk₁_eq]; exact Finset.mem_singleton_self k₁
        simp only [S_row, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁_mem
        have hS_row_uniq : ∀ k : Fin P.r, k ≠ k₀ → i₀ ∈ P.rowSet k → k = k₁ := fun k hk₀' hik ↦ by
          have hmem : k ∈ S_row := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk₀', hik⟩
          rwa [hk₁_eq, Finset.mem_singleton] at hmem
        exact (P.transpose.four_block_of_unique_col_neighbor h hcol hrow k₀ k₁ hk₁_mem.1
          hi₀ hk₁_mem.2 hS_row_uniq).symm

end Basic

end RectPartition

end Papers.arxiv_2011_13261
