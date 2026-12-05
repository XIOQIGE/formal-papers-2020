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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2011_13261.RectPartition

import TauCeti.Analysis.InnerProductSpace.OrthogonalLast
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Contiguous Block Partitions and Hyperplane Compressions (`arXiv:2011.13261`)

Contiguous submatrix partitions `Papers.arxiv_2011_13261.BlockPartition d d'` and complex matrix
subspace compressions `Papers.arxiv_2011_13261.hyperplaneCompression` for Jean-Christophe Bourin
and Eun-Young Lee, *A Pythagorean theorem for partitioned matrices*
(`main.tex`), re-exporting `Papers.arxiv_2011_13261.RectPartition`.

## Main declarations

- `Papers.arxiv_2011_13261.BlockPartition`: contiguous submatrix partition of `Fin d × Fin d'`.
- `Papers.arxiv_2011_13261.BlockPartition.block`,
  `Papers.arxiv_2011_13261.BlockPartition.toRectPartition`,
  `Papers.arxiv_2011_13261.BlockPartition.IsColCompatible`,
  `Papers.arxiv_2011_13261.BlockPartition.IsRowCompatible`,
  `Papers.arxiv_2011_13261.BlockPartition.transpose`.
- `Papers.arxiv_2011_13261.BlockPartition.sigmaColEquiv`,
  `Papers.arxiv_2011_13261.BlockPartition.directSumCol`.
- `Papers.arxiv_2011_13261.gridBlock`, `Papers.arxiv_2011_13261.BlockPartition.grid`,
  `Papers.arxiv_2011_13261.BlockPartition.singleCols`,
  `Papers.arxiv_2011_13261.BlockPartition.singleRows`,
  `Papers.arxiv_2011_13261.BlockPartition.borderCol`,
  `Papers.arxiv_2011_13261.BlockPartition.borderRow`,
  `Papers.arxiv_2011_13261.padRows`,
  `Papers.arxiv_2011_13261.BlockPartition.padRowsBottom`,
  `Papers.arxiv_2011_13261.BlockPartition.fiveByFiveFourBlocks`.
- `Papers.arxiv_2011_13261.hyperplaneCompression`,
  `Papers.arxiv_2011_13261.inner_hyperplaneCompression_apply`,
  `Papers.arxiv_2011_13261.singularValues_hyperplaneCompression_le`,
  `Papers.arxiv_2011_13261.exists_unitary_hyperplane_reduction`.

## Source correspondence

- `main.tex`:
  - Section 1 (, lines 98–116): `BlockPartition`,
    `BlockPartition.fiveByFiveFourBlocks`, `hyperplaneCompression`.
  - Section 2:
    `BlockPartition.isRowCompatible_or_isColCompatible_of_r_le_three`,
    `BlockPartition.directSumCol`.
  - Section 3: `BlockPartition.borderCol`,
    `BlockPartition.borderRow`, `singularValues_hyperplaneCompression_le`,
    `exists_unitary_hyperplane_reduction`.
  - Section 5 (–): `BlockPartition.grid`,
    `BlockPartition.singleCols`, `BlockPartition.singleRows`, `BlockPartition.padRowsBottom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_13261

open Matrix

/-! ### 1. Contiguous Submatrix Partitions -/

/-- A partition of a `d × d'` matrix grid into `r` contiguous rectangular submatrices
`[rowStart k, rowStart k + rowLen k) × [colStart k, colStart k + colLen k)`. -/
@[ext]
structure BlockPartition (d d' : ℕ) where
  /-- Number of contiguous rectangular blocks in the partition. -/
  r : ℕ
  /-- Starting row index of the `k`-th block. -/
  rowStart : Fin r → ℕ
  /-- Number of rows of the `k`-th block. -/
  rowLen : Fin r → ℕ
  /-- Starting column index of the `k`-th block. -/
  colStart : Fin r → ℕ
  /-- Number of columns of the `k`-th block. -/
  colLen : Fin r → ℕ
  /-- Every block has a positive number of rows. -/
  rowLen_pos : ∀ k, 0 < rowLen k
  /-- Every block has a positive number of columns. -/
  colLen_pos : ∀ k, 0 < colLen k
  /-- Every block's row interval lies within `[0, d)`. -/
  row_bound : ∀ k, rowStart k + rowLen k ≤ d
  /-- Every block's column interval lies within `[0, d')`. -/
  col_bound : ∀ k, colStart k + colLen k ≤ d'
  /-- Distinct blocks cover disjoint index rectangles in `[0, d) × [0, d')`. -/
  pairwise_disjoint :
    Pairwise fun k l ↦
      Disjoint
        (Finset.Ico (rowStart k) (rowStart k + rowLen k) ×ˢ
          Finset.Ico (colStart k) (colStart k + colLen k))
        (Finset.Ico (rowStart l) (rowStart l + rowLen l) ×ˢ
          Finset.Ico (colStart l) (colStart l + colLen l))
  /-- Every entry `(i, j)` with `i < d` and `j < d'` lies in some block. -/
  cover :
    ∀ i < d, ∀ j < d', ∃ k,
      i ∈ Finset.Ico (rowStart k) (rowStart k + rowLen k) ∧
        j ∈ Finset.Ico (colStart k) (colStart k + colLen k)

/-- The `(i, j)`-th `n × n` contiguous block of an `(m * n) × (m * n)` matrix. -/
def gridBlock {m n : ℕ} {R : Type*} (A : Matrix (Fin (m * n)) (Fin (m * n)) R)
    (i j : Fin m) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (a b : Fin n) ↦
    A ⟨(i : ℕ) * n + a, by nlinarith [i.isLt, a.isLt]⟩
      ⟨(j : ℕ) * n + b, by nlinarith [j.isLt, b.isLt]⟩

theorem gridBlock_def {m n : ℕ} {R : Type*} (A : Matrix (Fin (m * n)) (Fin (m * n)) R)
    (i j : Fin m) :
    gridBlock A i j = Matrix.of fun (a b : Fin n) ↦
      A ⟨(i : ℕ) * n + a, by nlinarith [i.isLt, a.isLt]⟩
        ⟨(j : ℕ) * n + b, by nlinarith [j.isLt, b.isLt]⟩ :=
  rfl

@[simp, grind =]
theorem gridBlock_apply {m n : ℕ} {R : Type*} (A : Matrix (Fin (m * n)) (Fin (m * n)) R)
    (i j : Fin m) (a b : Fin n) :
    gridBlock A i j a b =
      A ⟨(i : ℕ) * n + a, by nlinarith [i.isLt, a.isLt]⟩
        ⟨(j : ℕ) * n + b, by nlinarith [j.isLt, b.isLt]⟩ :=
  rfl

/-- Pad an `m × n` matrix at the bottom with zero rows to obtain an `m' × n` matrix. -/
def padRows {m n : ℕ} {R : Type*} [Zero R] (m' : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin m') (Fin n) R :=
  Matrix.of fun (i : Fin m') (j : Fin n) ↦
    if hi : (i : ℕ) < m then A ⟨i, hi⟩ j else 0

theorem padRows_def {m n : ℕ} {R : Type*} [Zero R] (m' : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    padRows m' A = Matrix.of fun (i : Fin m') (j : Fin n) ↦
      if hi : (i : ℕ) < m then A ⟨i, hi⟩ j else 0 :=
  rfl

theorem padRows_apply {m m' n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m') (j : Fin n) :
    padRows m' A i j = if hi : (i : ℕ) < m then A ⟨i, hi⟩ j else 0 :=
  rfl

@[simp]
theorem padRows_apply_of_lt {m m' n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin m) (Fin n) R)
    {i : Fin m'} (hi : (i : ℕ) < m) (j : Fin n) :
    padRows m' A i j = A ⟨i, hi⟩ j := by
  dsimp only [padRows, of_apply]
  simp only [hi, ↓reduceDIte]

@[simp]
theorem padRows_apply_of_ge {m m' n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin m) (Fin n) R)
    {i : Fin m'} (hi : m ≤ (i : ℕ)) (j : Fin n) :
    padRows m' A i j = 0 := by
  dsimp only [padRows, of_apply]
  simp only [not_lt.mpr hi, ↓reduceDIte]

/-- Padding a matrix at the bottom with zero rows (`m ≤ m'`) leaves the Gram matrix `Aᴴ * A`
unchanged. -/
@[simp]
theorem conjTranspose_mul_padRows_self {m m' n : ℕ} {R : Type*} [Semiring R] [StarRing R]
    (hm : m ≤ m') (A : Matrix (Fin m) (Fin n) R) :
    (padRows m' A)ᴴ * padRows m' A = Aᴴ * A := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [← Finset.sum_subset (s₁ := Finset.univ.map (Fin.castLEEmb hm))
    (Finset.subset_univ _) fun k _ hk ↦ ?_]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ((Fin.castLEEmb hm k : Fin m') : ℕ) < m := k.isLt
    rw [conjTranspose_apply, conjTranspose_apply, padRows_apply_of_lt A hk,
      padRows_apply_of_lt A hk]
    rfl
  · have hkge : m ≤ (k : ℕ) := by
      by_contra! hlt
      exact hk (Finset.mem_map.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [conjTranspose_apply, padRows_apply_of_ge A hkge, star_zero, zero_mul]

namespace BlockPartition

section Core

variable {d d' : ℕ}

/-- Transpose of a contiguous block partition, swapping row intervals and column intervals. -/
def transpose (P : BlockPartition d d') : BlockPartition d' d where
  r := P.r
  rowStart := P.colStart
  rowLen := P.colLen
  colStart := P.rowStart
  colLen := P.rowLen
  rowLen_pos := P.colLen_pos
  colLen_pos := P.rowLen_pos
  row_bound := P.col_bound
  col_bound := P.row_bound
  pairwise_disjoint k l hkl := by
    dsimp only
    rw [Finset.disjoint_left]
    rintro ⟨j, i⟩ h₁ h₂
    have hp₁ : (i, j) ∈ Finset.Ico (P.rowStart k) (P.rowStart k + P.rowLen k) ×ˢ
        Finset.Ico (P.colStart k) (P.colStart k + P.colLen k) :=
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp h₁).2, (Finset.mem_product.mp h₁).1⟩
    have hp₂ : (i, j) ∈ Finset.Ico (P.rowStart l) (P.rowStart l + P.rowLen l) ×ˢ
        Finset.Ico (P.colStart l) (P.colStart l + P.colLen l) :=
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp h₂).2, (Finset.mem_product.mp h₂).1⟩
    exact Finset.disjoint_left.mp (P.pairwise_disjoint hkl) hp₁ hp₂
  cover j hj i hi := by
    obtain ⟨k, hik, hjk⟩ := P.cover i hi j hj
    exact ⟨k, hjk, hik⟩

@[simp]
theorem transpose_r (P : BlockPartition d d') : P.transpose.r = P.r := rfl

@[simp]
theorem transpose_rowStart (P : BlockPartition d d') : P.transpose.rowStart = P.colStart := rfl

@[simp]
theorem transpose_rowLen (P : BlockPartition d d') : P.transpose.rowLen = P.colLen := rfl

@[simp]
theorem transpose_colStart (P : BlockPartition d d') : P.transpose.colStart = P.rowStart := rfl

@[simp]
theorem transpose_colLen (P : BlockPartition d d') : P.transpose.colLen = P.rowLen := rfl

@[simp]
theorem transpose_transpose (P : BlockPartition d d') : P.transpose.transpose = P := rfl

/-- Embedding of the local row indices `Fin (P.rowLen k)` of block `k` into `Fin d`. -/
def rowEmb (P : BlockPartition d d') (k : Fin P.r) : Fin (P.rowLen k) ↪ Fin d :=
  ⟨fun i ↦ ⟨P.rowStart k + i, by have := P.row_bound k; omega⟩,
    fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩

/-- Embedding of the local column indices `Fin (P.colLen k)` of block `k` into `Fin d'`. -/
def colEmb (P : BlockPartition d d') (k : Fin P.r) : Fin (P.colLen k) ↪ Fin d' :=
  P.transpose.rowEmb k

@[simp, grind =]
theorem val_rowEmb_apply (P : BlockPartition d d') (k : Fin P.r) (i : Fin (P.rowLen k)) :
    ((P.rowEmb k i : Fin d) : ℕ) = P.rowStart k + i :=
  rfl

@[simp, grind =]
theorem val_colEmb_apply (P : BlockPartition d d') (k : Fin P.r) (j : Fin (P.colLen k)) :
    ((P.colEmb k j : Fin d') : ℕ) = P.colStart k + j :=
  rfl

/-- Finset of row indices in `Fin d` occupied by the `k`-th block. -/
def rowFinset (P : BlockPartition d d') (k : Fin P.r) : Finset (Fin d) :=
  Finset.univ.map (P.rowEmb k)

/-- Finset of column indices in `Fin d'` occupied by the `k`-th block. -/
def colFinset (P : BlockPartition d d') (k : Fin P.r) : Finset (Fin d') :=
  P.transpose.rowFinset k

@[simp]
theorem card_rowFinset (P : BlockPartition d d') (k : Fin P.r) :
    (P.rowFinset k).card = P.rowLen k := by
  simp [rowFinset]

@[simp]
theorem card_colFinset (P : BlockPartition d d') (k : Fin P.r) :
    (P.colFinset k).card = P.colLen k :=
  P.transpose.card_rowFinset k

@[simp, grind =]
theorem mem_rowFinset_iff (P : BlockPartition d d') (k : Fin P.r) (i : Fin d) :
    i ∈ P.rowFinset k ↔
      (i : ℕ) ∈ Finset.Ico (P.rowStart k) (P.rowStart k + P.rowLen k) := by
  simp only [rowFinset, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff, val_rowEmb_apply,
    Finset.mem_Ico]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨(i : ℕ) - P.rowStart k, by omega⟩, by dsimp only; omega⟩⟩

@[simp, grind =]
theorem mem_colFinset_iff (P : BlockPartition d d') (k : Fin P.r) (j : Fin d') :
    j ∈ P.colFinset k ↔
      (j : ℕ) ∈ Finset.Ico (P.colStart k) (P.colStart k + P.colLen k) :=
  P.transpose.mem_rowFinset_iff k j

theorem rowFinset_eq_iff (P : BlockPartition d d') (k l : Fin P.r) :
    P.rowFinset k = P.rowFinset l ↔
      P.rowStart k = P.rowStart l ∧ P.rowLen k = P.rowLen l := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, hl⟩ ↦ by ext i; simp [hs, hl]⟩
  have hcard : P.rowLen k = P.rowLen l := by
    simpa only [card_rowFinset] using congrArg Finset.card h
  have hk_pos := P.rowLen_pos k
  have hk_bd := P.row_bound k
  have hl_bd := P.row_bound l
  have hmem_k : (⟨P.rowStart k, by omega⟩ : Fin d) ∈ P.rowFinset l := by
    rw [← h, mem_rowFinset_iff, Finset.mem_Ico]
    exact ⟨le_rfl, by dsimp only; omega⟩
  have hmem_l : (⟨P.rowStart l, by omega⟩ : Fin d) ∈ P.rowFinset k := by
    rw [h, mem_rowFinset_iff, Finset.mem_Ico]
    exact ⟨le_rfl, by dsimp only; omega⟩
  simp only [mem_rowFinset_iff, Finset.mem_Ico] at hmem_k hmem_l
  exact ⟨by omega, hcard⟩

theorem colFinset_eq_iff (P : BlockPartition d d') (k l : Fin P.r) :
    P.colFinset k = P.colFinset l ↔
      P.colStart k = P.colStart l ∧ P.colLen k = P.colLen l :=
  P.transpose.rowFinset_eq_iff k l

theorem disjoint_rowFinset_iff (P : BlockPartition d d') (k l : Fin P.r) :
    Disjoint (P.rowFinset k) (P.rowFinset l) ↔
      P.rowStart k + P.rowLen k ≤ P.rowStart l ∨ P.rowStart l + P.rowLen l ≤ P.rowStart k := by
  rw [Finset.disjoint_left]
  refine ⟨fun h ↦ ?_, fun h i hik hil ↦ by
    rw [mem_rowFinset_iff, Finset.mem_Ico] at hik hil; omega⟩
  by_contra! hlt
  have hk_pos := P.rowLen_pos k
  have hl_pos := P.rowLen_pos l
  have hk_bd := P.row_bound k
  have hl_bd := P.row_bound l
  refine h (a := ⟨max (P.rowStart k) (P.rowStart l), by omega⟩) ?_ ?_ <;>
    · simp only [mem_rowFinset_iff, Finset.mem_Ico]; omega

theorem disjoint_colFinset_iff (P : BlockPartition d d') (k l : Fin P.r) :
    Disjoint (P.colFinset k) (P.colFinset l) ↔
      P.colStart k + P.colLen k ≤ P.colStart l ∨ P.colStart l + P.colLen l ≤ P.colStart k :=
  P.transpose.disjoint_rowFinset_iff k l

/-- Extract the `k`-th contiguous rectangular submatrix of `A`. -/
def block {R : Type*} (P : BlockPartition d d') (A : Matrix (Fin d) (Fin d') R)
    (k : Fin P.r) : Matrix (Fin (P.rowLen k)) (Fin (P.colLen k)) R :=
  A.submatrix (P.rowEmb k) (P.colEmb k)

theorem block_def {R : Type*} (P : BlockPartition d d') (A : Matrix (Fin d) (Fin d') R)
    (k : Fin P.r) :
    P.block A k = A.submatrix (P.rowEmb k) (P.colEmb k) :=
  rfl

@[simp, grind =]
theorem block_apply {R : Type*} (P : BlockPartition d d') (A : Matrix (Fin d) (Fin d') R)
    (k : Fin P.r) (i : Fin (P.rowLen k)) (j : Fin (P.colLen k)) :
    P.block A k i j = A (P.rowEmb k i) (P.colEmb k j) :=
  rfl

@[simp]
theorem transpose_block_transpose {R : Type*} (P : BlockPartition d d')
    (A : Matrix (Fin d) (Fin d') R) (k : Fin P.r) :
    P.transpose.block Aᵀ k = (P.block A k)ᵀ :=
  rfl

@[simp]
theorem transpose_block_conjTranspose {R : Type*} [Star R] (P : BlockPartition d d')
    (A : Matrix (Fin d) (Fin d') R) (k : Fin P.r) :
    P.transpose.block Aᴴ k = (P.block A k)ᴴ :=
  rfl

/-- Underlying combinatorial rectangle partition of `Fin d × Fin d'`. -/
def toRectPartition (P : BlockPartition d d') : RectPartition (Fin d) (Fin d') where
  r := P.r
  rowSet := P.rowFinset
  colSet := P.colFinset
  rowSet_nonempty k := Finset.card_pos.mp (by rw [card_rowFinset]; exact P.rowLen_pos k)
  colSet_nonempty k := Finset.card_pos.mp (by rw [card_colFinset]; exact P.colLen_pos k)
  pairwise_disjoint k l hkl := by
    dsimp only
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h₁ h₂
    simp only [Finset.mem_product, mem_rowFinset_iff, mem_colFinset_iff] at h₁ h₂
    have hp₁ : ((i : ℕ), (j : ℕ)) ∈ Finset.Ico (P.rowStart k) (P.rowStart k + P.rowLen k) ×ˢ
        Finset.Ico (P.colStart k) (P.colStart k + P.colLen k) := Finset.mem_product.mpr h₁
    have hp₂ : ((i : ℕ), (j : ℕ)) ∈ Finset.Ico (P.rowStart l) (P.rowStart l + P.rowLen l) ×ˢ
        Finset.Ico (P.colStart l) (P.colStart l + P.colLen l) := Finset.mem_product.mpr h₂
    exact Finset.disjoint_left.mp (P.pairwise_disjoint hkl) hp₁ hp₂
  cover i j := by
    obtain ⟨k, hi, hj⟩ := P.cover i.1 i.2 j.1 j.2
    exact ⟨k, (P.mem_rowFinset_iff k i).mpr hi, (P.mem_colFinset_iff k j).mpr hj⟩

@[simp]
theorem toRectPartition_r (P : BlockPartition d d') : P.toRectPartition.r = P.r := rfl

@[simp]
theorem toRectPartition_rowSet (P : BlockPartition d d') :
    P.toRectPartition.rowSet = P.rowFinset :=
  rfl

@[simp]
theorem toRectPartition_colSet (P : BlockPartition d d') :
    P.toRectPartition.colSet = P.colFinset :=
  rfl

/-- A contiguous block partition is column-compatible if every pair of blocks occupies either the
same set of columns or disjoint sets of columns. -/
def IsColCompatible (P : BlockPartition d d') : Prop :=
  ∀ k l, P.colFinset k = P.colFinset l ∨ Disjoint (P.colFinset k) (P.colFinset l)

/-- A contiguous block partition is row-compatible if every pair of blocks occupies either the
same set of rows or disjoint sets of rows. -/
def IsRowCompatible (P : BlockPartition d d') : Prop :=
  ∀ k l, P.rowFinset k = P.rowFinset l ∨ Disjoint (P.rowFinset k) (P.rowFinset l)

theorem isColCompatible_def (P : BlockPartition d d') :
    P.IsColCompatible =
      ∀ k l, P.colFinset k = P.colFinset l ∨ Disjoint (P.colFinset k) (P.colFinset l) :=
  rfl

theorem isRowCompatible_def (P : BlockPartition d d') :
    P.IsRowCompatible =
      ∀ k l, P.rowFinset k = P.rowFinset l ∨ Disjoint (P.rowFinset k) (P.rowFinset l) :=
  rfl

theorem isColCompatible_iff_toRectPartition (P : BlockPartition d d') :
    P.IsColCompatible ↔ P.toRectPartition.IsColCompatible :=
  Iff.rfl

theorem isRowCompatible_iff_toRectPartition (P : BlockPartition d d') :
    P.IsRowCompatible ↔ P.toRectPartition.IsRowCompatible :=
  Iff.rfl

theorem isRowCompatible_transpose_iff (P : BlockPartition d d') :
    P.transpose.IsRowCompatible ↔ P.IsColCompatible :=
  Iff.rfl

theorem isColCompatible_transpose_iff (P : BlockPartition d d') :
    P.transpose.IsColCompatible ↔ P.IsRowCompatible :=
  Iff.rfl

theorem isColCompatible_iff_colStart_colLen (P : BlockPartition d d') :
    P.IsColCompatible ↔ ∀ k l, (P.colStart k = P.colStart l ∧ P.colLen k = P.colLen l) ∨
      (P.colStart k + P.colLen k ≤ P.colStart l ∨ P.colStart l + P.colLen l ≤ P.colStart k) := by
  simp only [isColCompatible_def, colFinset_eq_iff, disjoint_colFinset_iff]

theorem isRowCompatible_iff_rowStart_rowLen (P : BlockPartition d d') :
    P.IsRowCompatible ↔ ∀ k l, (P.rowStart k = P.rowStart l ∧ P.rowLen k = P.rowLen l) ∨
      (P.rowStart k + P.rowLen k ≤ P.rowStart l ∨ P.rowStart l + P.rowLen l ≤ P.rowStart k) := by
  simp only [isRowCompatible_def, rowFinset_eq_iff, disjoint_rowFinset_iff]

/-- A contiguous block partition has a positive number of blocks iff `0 < d` and `0 < d'`. -/
theorem r_pos_iff (P : BlockPartition d d') : 0 < P.r ↔ 0 < d ∧ 0 < d' := by
  simpa only [toRectPartition_r, Fin.pos_iff_nonempty] using P.toRectPartition.r_pos_iff

/-- When `0 < P.r`, the sum of block column widths is at least `d'`. -/
theorem col_le_sum_colLen (P : BlockPartition d d') (hr : 0 < P.r) :
    d' ≤ ∑ k : Fin P.r, P.colLen k := by
  obtain ⟨hd, _⟩ := P.r_pos_iff.mp hr
  have hsub : (Finset.univ : Finset (Fin d')) ⊆ Finset.univ.biUnion P.colFinset := fun j _ ↦ by
    obtain ⟨k, -, hjk⟩ := P.toRectPartition.cover ⟨0, hd⟩ j
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hjk⟩
  calc d' = (Finset.univ : Finset (Fin d')).card := (Fintype.card_fin d').symm
    _ ≤ (Finset.univ.biUnion P.colFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ k : Fin P.r, (P.colFinset k).card := Finset.card_biUnion_le
    _ = ∑ k : Fin P.r, P.colLen k := by simp only [card_colFinset]

/-- When `0 < P.r`, the sum of block row heights is at least `d`. -/
theorem row_le_sum_rowLen (P : BlockPartition d d') (hr : 0 < P.r) :
    d ≤ ∑ k : Fin P.r, P.rowLen k :=
  P.transpose.col_le_sum_colLen hr

/-- Total entry count identity `∑ k, rowLen k * colLen k = d * d'`. -/
theorem sum_area (P : BlockPartition d d') :
    ∑ k : Fin P.r, P.rowLen k * P.colLen k = d * d' := by
  have h := P.toRectPartition.sum_card_mul_card
  simp only [toRectPartition_r, toRectPartition_rowSet, toRectPartition_colSet, card_rowFinset,
    card_colFinset, Fintype.card_fin] at h
  exact h

/-- Every contiguous block partition into at most 3 blocks is row-compatible or
column-compatible. -/
theorem isRowCompatible_or_isColCompatible_of_r_le_three (P : BlockPartition d d')
    (hr : P.r ≤ 3) : P.IsRowCompatible ∨ P.IsColCompatible :=
  P.toRectPartition.isRowCompatible_or_isColCompatible_of_r_le_three hr

/-- Canonical equivalence `(Σ k : Fin P.r, Fin (P.colLen k)) ≃ Fin (∑ k, P.colLen k)`. -/
def sigmaColEquiv (P : BlockPartition d d') :
    (Σ k : Fin P.r, Fin (P.colLen k)) ≃ Fin (∑ k, P.colLen k) :=
  finSigmaFinEquiv

theorem sigmaColEquiv_def (P : BlockPartition d d') :
    P.sigmaColEquiv = finSigmaFinEquiv :=
  rfl

/-- Direct sum `⨁ k, B k` of square column-sized matrices `B k`, indexed by `Fin (∑ k, colLen k)`
via `P.sigmaColEquiv`. -/
def directSumCol {R : Type*} [Zero R] (P : BlockPartition d d')
    (B : ∀ k : Fin P.r, Matrix (Fin (P.colLen k)) (Fin (P.colLen k)) R) :
    Matrix (Fin (∑ k, P.colLen k)) (Fin (∑ k, P.colLen k)) R :=
  (blockDiagonal' B).submatrix P.sigmaColEquiv.symm P.sigmaColEquiv.symm

theorem directSumCol_def {R : Type*} [Zero R] (P : BlockPartition d d')
    (B : ∀ k : Fin P.r, Matrix (Fin (P.colLen k)) (Fin (P.colLen k)) R) :
    P.directSumCol B = (blockDiagonal' B).submatrix P.sigmaColEquiv.symm P.sigmaColEquiv.symm :=
  rfl

@[simp]
theorem directSumCol_sigmaColEquiv {R : Type*} [Zero R] (P : BlockPartition d d')
    (B : ∀ k : Fin P.r, Matrix (Fin (P.colLen k)) (Fin (P.colLen k)) R)
    (x y : Σ k : Fin P.r, Fin (P.colLen k)) :
    P.directSumCol B (P.sigmaColEquiv x) (P.sigmaColEquiv y) = blockDiagonal' B x y := by
  simp [directSumCol]

@[simp]
theorem submatrix_directSumCol_sigmaColEquiv {R : Type*} [Zero R] (P : BlockPartition d d')
    (B : ∀ k : Fin P.r, Matrix (Fin (P.colLen k)) (Fin (P.colLen k)) R) :
    (P.directSumCol B).submatrix P.sigmaColEquiv P.sigmaColEquiv = blockDiagonal' B := by
  ext x y
  simp [directSumCol]

@[simp]
theorem directSumCol_zero {R : Type*} [Zero R] (P : BlockPartition d d') :
    P.directSumCol (0 : ∀ k : Fin P.r, Matrix (Fin (P.colLen k)) (Fin (P.colLen k)) R) = 0 := by
  simp [directSumCol]

@[simp]
theorem directSumCol_add {R : Type*} [AddZeroClass R] (P : BlockPartition d d')
    (B₁ B₂ : ∀ k : Fin P.r, Matrix (Fin (P.colLen k)) (Fin (P.colLen k)) R) :
    P.directSumCol (fun k ↦ B₁ k + B₂ k) = P.directSumCol B₁ + P.directSumCol B₂ := by
  rw [directSumCol_def, directSumCol_def, directSumCol_def,
    show (fun k ↦ B₁ k + B₂ k) = B₁ + B₂ from rfl, blockDiagonal'_add]
  rfl

@[simp]
theorem directSumCol_mul {R : Type*} [NonUnitalNonAssocSemiring R] (P : BlockPartition d d')
    (B₁ B₂ : ∀ k : Fin P.r, Matrix (Fin (P.colLen k)) (Fin (P.colLen k)) R) :
    P.directSumCol (fun k ↦ B₁ k * B₂ k) = P.directSumCol B₁ * P.directSumCol B₂ := by
  simp [directSumCol, ← blockDiagonal'_mul, submatrix_mul_equiv]

@[simp]
theorem directSumCol_conjTranspose {R : Type*} [AddMonoid R] [StarAddMonoid R]
    (P : BlockPartition d d')
    (B : ∀ k : Fin P.r, Matrix (Fin (P.colLen k)) (Fin (P.colLen k)) R) :
    (P.directSumCol B)ᴴ = P.directSumCol (fun k ↦ (B k)ᴴ) := by
  ext i j
  simp [directSumCol, ← blockDiagonal'_conjTranspose]

@[simp]
theorem trace_directSumCol {R : Type*} [AddCommMonoid R] (P : BlockPartition d d')
    (B : ∀ k : Fin P.r, Matrix (Fin (P.colLen k)) (Fin (P.colLen k)) R) :
    (P.directSumCol B).trace = ∑ k : Fin P.r, (B k).trace := by
  rw [trace, directSumCol_def]
  simp only [diag_apply, submatrix_apply]
  rw [P.sigmaColEquiv.symm.sum_comp (fun x ↦ blockDiagonal' B x x)]
  exact trace_blockDiagonal' B

end Core

section Constructors

/-- Uniform `m × m` grid partition of an `(m * n) × (m * n)` matrix into `n × n` blocks. -/
def grid {m n : ℕ} (hn : 0 < n) : BlockPartition (m * n) (m * n) where
  r := m * m
  rowStart k := (finProdFinEquiv.symm k).1 * n
  rowLen _ := n
  colStart k := (finProdFinEquiv.symm k).2 * n
  colLen _ := n
  rowLen_pos _ := hn
  colLen_pos _ := hn
  row_bound k := by
    calc ((finProdFinEquiv.symm k).1 : ℕ) * n + n
        = ((finProdFinEquiv.symm k).1 + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n (finProdFinEquiv.symm k).1.isLt
  col_bound k := by
    calc ((finProdFinEquiv.symm k).2 : ℕ) * n + n
        = ((finProdFinEquiv.symm k).2 + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n (finProdFinEquiv.symm k).2.isLt
  pairwise_disjoint k l hkl := by
    dsimp only
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_Ico] at h₁ h₂
    have hp : (finProdFinEquiv.symm k).1 ≠ (finProdFinEquiv.symm l).1 ∨
        (finProdFinEquiv.symm k).2 ≠ (finProdFinEquiv.symm l).2 := by
      by_contra! hall
      exact finProdFinEquiv.symm.injective.ne hkl (Prod.ext hall.1 hall.2)
    rcases hp with h1 | h2
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hgt
      · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
        nlinarith
      · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hgt)
        nlinarith
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h2) with hlt | hgt
      · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
        nlinarith
      · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hgt)
        nlinarith
  cover u hu v hv := by
    let i : Fin m := ⟨u / n, Nat.div_lt_of_lt_mul (by linarith)⟩
    let j : Fin m := ⟨v / n, Nat.div_lt_of_lt_mul (by linarith)⟩
    refine ⟨finProdFinEquiv (i, j), ?_, ?_⟩
    · simp only [Equiv.symm_apply_apply, Finset.mem_Ico, i]
      have hdiv := Nat.div_add_mod u n
      rw [Nat.mul_comm] at hdiv
      have hmod := Nat.mod_lt u hn
      omega
    · simp only [Equiv.symm_apply_apply, Finset.mem_Ico, j]
      have hdiv := Nat.div_add_mod v n
      rw [Nat.mul_comm] at hdiv
      have hmod := Nat.mod_lt v hn
      omega

@[simp]
theorem grid_r {m n : ℕ} (hn : 0 < n) : (grid (m := m) hn).r = m * m := rfl

@[simp]
theorem grid_rowLen {m n : ℕ} (hn : 0 < n) (k : Fin (m * m)) :
    (grid (m := m) hn).rowLen k = n :=
  rfl

@[simp]
theorem grid_colLen {m n : ℕ} (hn : 0 < n) (k : Fin (m * m)) :
    (grid (m := m) hn).colLen k = n :=
  rfl

private lemma grid_interval_dichotomy {m n : ℕ} (a b : Fin m) :
    ((a : ℕ) * n = (b : ℕ) * n ∧ n = n) ∨
      ((a : ℕ) * n + n ≤ (b : ℕ) * n ∨ (b : ℕ) * n + n ≤ (a : ℕ) * n) := by
  rcases lt_trichotomy (a : ℕ) (b : ℕ) with hlt | heq | hgt
  · exact Or.inr (Or.inl (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right n hlt))
  · exact Or.inl ⟨by rw [heq], rfl⟩
  · exact Or.inr (Or.inr (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right n hgt))

/-- The `m × m` grid partition is row-compatible. -/
theorem isRowCompatible_grid {m n : ℕ} (hn : 0 < n) :
    (grid (m := m) hn).IsRowCompatible :=
  (grid (m := m) hn).isRowCompatible_iff_rowStart_rowLen.mpr fun k l ↦
    grid_interval_dichotomy (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm l).1

/-- The `m × m` grid partition is column-compatible. -/
theorem isColCompatible_grid {m n : ℕ} (hn : 0 < n) :
    (grid (m := m) hn).IsColCompatible :=
  (grid (m := m) hn).isColCompatible_iff_colStart_colLen.mpr fun k l ↦
    grid_interval_dichotomy (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm l).2

/-- Under `finProdFinEquiv`, the `(i, j)`-th block of `grid hn` is `gridBlock A i j`. -/
@[simp]
theorem grid_block_finProdFinEquiv {m n : ℕ} {R : Type*} (hn : 0 < n)
    (A : Matrix (Fin (m * n)) (Fin (m * n)) R) (i j : Fin m) :
    (grid hn).block A (finProdFinEquiv (i, j)) = gridBlock A i j := by
  refine Matrix.ext fun a b ↦ ?_
  change A _ _ = A _ _
  congr 1 <;> apply Fin.ext <;>
    · dsimp only [grid, rowEmb, colEmb, transpose]
      simp only [Equiv.symm_apply_apply]
      rfl

theorem grid_block_eq_gridBlock {m n : ℕ} {R : Type*} (hn : 0 < n)
    (A : Matrix (Fin (m * n)) (Fin (m * n)) R) (k : Fin (m * m)) :
    (grid hn).block A k =
      gridBlock A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  have hk : k = finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) := by
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  conv_lhs => rw [hk]
  exact grid_block_finProdFinEquiv hn A _ _

/-- Partition of a `d × d'` matrix (`0 < d`) into its `d'` individual `d × 1` columns. -/
def singleCols {d d' : ℕ} (hd : 0 < d) : BlockPartition d d' where
  r := d'
  rowStart _ := 0
  rowLen _ := d
  colStart k := k
  colLen _ := 1
  rowLen_pos _ := hd
  colLen_pos _ := Nat.one_pos
  row_bound _ := by omega
  col_bound k := k.isLt
  pairwise_disjoint k l hkl := by
    dsimp only
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_Ico] at h₁ h₂
    exact hkl (Fin.ext (by omega))
  cover i hi j hj := ⟨⟨j, hj⟩, Finset.mem_Ico.mpr ⟨Nat.zero_le i, by omega⟩,
    Finset.mem_Ico.mpr ⟨le_rfl, by dsimp only; omega⟩⟩

@[simp]
theorem singleCols_r {d d' : ℕ} (hd : 0 < d) : (singleCols (d' := d') hd).r = d' := rfl

@[simp]
theorem singleCols_rowStart {d d' : ℕ} (hd : 0 < d) (k : Fin d') :
    (singleCols (d' := d') hd).rowStart k = 0 :=
  rfl

@[simp]
theorem singleCols_rowLen {d d' : ℕ} (hd : 0 < d) (k : Fin d') :
    (singleCols (d' := d') hd).rowLen k = d :=
  rfl

@[simp]
theorem singleCols_colStart {d d' : ℕ} (hd : 0 < d) (k : Fin d') :
    (singleCols (d' := d') hd).colStart k = k :=
  rfl

@[simp]
theorem singleCols_colLen {d d' : ℕ} (hd : 0 < d) (k : Fin d') :
    (singleCols (d' := d') hd).colLen k = 1 :=
  rfl

theorem isColCompatible_singleCols {d d' : ℕ} (hd : 0 < d) :
    (singleCols (d' := d') hd).IsColCompatible := by
  rw [isColCompatible_iff_colStart_colLen]
  intro k l
  dsimp only [singleCols]
  omega

theorem isRowCompatible_singleCols {d d' : ℕ} (hd : 0 < d) :
    (singleCols (d' := d') hd).IsRowCompatible :=
  (singleCols (d' := d') hd).isRowCompatible_iff_rowStart_rowLen.mpr fun _ _ ↦ Or.inl ⟨rfl, rfl⟩

/-- Partition of a `d × d'` matrix (`0 < d'`) into its `d` individual `1 × d'` rows. -/
def singleRows {d d' : ℕ} (hd' : 0 < d') : BlockPartition d d' :=
  (singleCols (d := d') (d' := d) hd').transpose

@[simp]
theorem singleRows_r {d d' : ℕ} (hd' : 0 < d') : (singleRows (d := d) hd').r = d := rfl

@[simp]
theorem singleRows_rowStart {d d' : ℕ} (hd' : 0 < d') (k : Fin d) :
    (singleRows (d := d) hd').rowStart k = k :=
  rfl

@[simp]
theorem singleRows_rowLen {d d' : ℕ} (hd' : 0 < d') (k : Fin d) :
    (singleRows (d := d) hd').rowLen k = 1 :=
  rfl

@[simp]
theorem singleRows_colStart {d d' : ℕ} (hd' : 0 < d') (k : Fin d) :
    (singleRows (d := d) hd').colStart k = 0 :=
  rfl

@[simp]
theorem singleRows_colLen {d d' : ℕ} (hd' : 0 < d') (k : Fin d) :
    (singleRows (d := d) hd').colLen k = d' :=
  rfl

theorem isRowCompatible_singleRows {d d' : ℕ} (hd' : 0 < d') :
    (singleRows (d := d) hd').IsRowCompatible :=
  isColCompatible_singleCols (d := d') (d' := d) hd'

theorem isColCompatible_singleRows {d d' : ℕ} (hd' : 0 < d') :
    (singleRows (d := d) hd').IsColCompatible :=
  isRowCompatible_singleCols (d := d') (d' := d) hd'

/-- Three-block column-compatible border partition of `(m + 1) × (m + 1)` (`0 < m`):
block `0` is top-left `m × m`, block `1` is bottom-left `1 × m`, and block `2` is the last column
`(m + 1) × 1`. -/
def borderCol (m : ℕ) (hm : 0 < m) : BlockPartition (m + 1) (m + 1) where
  r := 3
  rowStart k := if k = 0 then 0 else if k = 1 then m else 0
  rowLen k := if k = 0 then m else if k = 1 then 1 else m + 1
  colStart k := if k = 0 then 0 else if k = 1 then 0 else m
  colLen k := if k = 0 then m else if k = 1 then m else 1
  rowLen_pos k := by fin_cases k <;> simp [hm]
  colLen_pos k := by fin_cases k <;> simp [hm]
  row_bound k := by fin_cases k <;> simp
  col_bound k := by fin_cases k <;> simp
  pairwise_disjoint k l hkl := by
    dsimp only
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_Ico] at h₁ h₂
    fin_cases k <;> fin_cases l <;> simp_all <;> omega
  cover i hi j hj := by
    by_cases hjm : j < m
    · by_cases him : i < m
      · exact ⟨0, by simp [him], by simp [hjm]⟩
      · exact ⟨1, by simp; omega, by simp [hjm]⟩
    · exact ⟨2, by simp [hi], by simp; omega⟩

@[simp]
theorem borderCol_r (m : ℕ) (hm : 0 < m) : (borderCol m hm).r = 3 := rfl

theorem isColCompatible_borderCol (m : ℕ) (hm : 0 < m) : (borderCol m hm).IsColCompatible := by
  rw [isColCompatible_iff_colStart_colLen]
  intro k l
  fin_cases k <;> fin_cases l <;> simp [borderCol]

@[simp]
theorem borderCol_block_zero {m : ℕ} {R : Type*} (hm : 0 < m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (borderCol m hm).block A (0 : Fin 3) = A.submatrix Fin.castSucc Fin.castSucc := by
  refine Matrix.ext fun i j ↦ ?_
  change A _ _ = A _ _
  congr 1
  · apply Fin.ext; change 0 + (i : ℕ) = (i : ℕ); omega
  · apply Fin.ext; change 0 + (j : ℕ) = (j : ℕ); omega

@[simp]
theorem borderCol_block_one_apply {m : ℕ} {R : Type*} (hm : 0 < m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin 1) (j : Fin m) :
    (borderCol m hm).block A (1 : Fin 3) i j = A (Fin.last m) j.castSucc := by
  change A _ _ = A _ _
  congr 1
  · apply Fin.ext; change m + (i : ℕ) = m; omega
  · apply Fin.ext; change 0 + (j : ℕ) = (j : ℕ); omega

@[simp]
theorem borderCol_block_two_apply {m : ℕ} {R : Type*} (hm : 0 < m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin (m + 1)) (j : Fin 1) :
    (borderCol m hm).block A (2 : Fin 3) i j = A i (Fin.last m) := by
  change A _ _ = A _ _
  congr 1
  · apply Fin.ext; change 0 + (i : ℕ) = (i : ℕ); omega
  · apply Fin.ext; change m + (j : ℕ) = m; omega

/-- Three-block row-compatible border partition of `(m + 1) × (m + 1)` (`0 < m`):
block `0` is top-left `m × m`, block `1` is top-right `m × 1`, and block `2` is the last row
`1 × (m + 1)`. -/
def borderRow (m : ℕ) (hm : 0 < m) : BlockPartition (m + 1) (m + 1) :=
  (borderCol m hm).transpose

@[simp]
theorem borderRow_r (m : ℕ) (hm : 0 < m) : (borderRow m hm).r = 3 := rfl

theorem isRowCompatible_borderRow (m : ℕ) (hm : 0 < m) : (borderRow m hm).IsRowCompatible :=
  isColCompatible_borderCol m hm

@[simp]
theorem borderRow_block_zero {m : ℕ} {R : Type*} (hm : 0 < m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (borderRow m hm).block A (0 : Fin 3) = A.submatrix Fin.castSucc Fin.castSucc := by
  refine Matrix.ext fun i j ↦ ?_
  change A _ _ = A _ _
  congr 1
  · apply Fin.ext; change 0 + (i : ℕ) = (i : ℕ); omega
  · apply Fin.ext; change 0 + (j : ℕ) = (j : ℕ); omega

@[simp]
theorem borderRow_block_one_apply {m : ℕ} {R : Type*} (hm : 0 < m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin m) (j : Fin 1) :
    (borderRow m hm).block A (1 : Fin 3) i j = A i.castSucc (Fin.last m) := by
  change A _ _ = A _ _
  congr 1
  · apply Fin.ext; change 0 + (i : ℕ) = (i : ℕ); omega
  · apply Fin.ext; change m + (j : ℕ) = m; omega

@[simp]
theorem borderRow_block_two_apply {m : ℕ} {R : Type*} (hm : 0 < m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i : Fin 1) (j : Fin (m + 1)) :
    (borderRow m hm).block A (2 : Fin 3) i j = A (Fin.last m) j := by
  change A _ _ = A _ _
  congr 1
  · apply Fin.ext; change m + (i : ℕ) = m; omega
  · apply Fin.ext; change 0 + (j : ℕ) = (j : ℕ); omega

/-- Extend a `d × d'` block partition (`0 < P.r`, `d ≤ d'`) to a square `d' × d'` block partition
by lengthening all blocks touching the bottom row (`rowStart k + rowLen k = d`) by `d' - d`. -/
def padRowsBottom {d d' : ℕ} (P : BlockPartition d d') (hr : 0 < P.r) (hdd' : d ≤ d') :
    BlockPartition d' d' where
  r := P.r
  rowStart := P.rowStart
  rowLen k := if P.rowStart k + P.rowLen k = d then P.rowLen k + (d' - d) else P.rowLen k
  colStart := P.colStart
  colLen := P.colLen
  rowLen_pos k := by have := P.rowLen_pos k; split_ifs <;> omega
  colLen_pos := P.colLen_pos
  row_bound k := by have := P.row_bound k; split_ifs <;> omega
  col_bound := P.col_bound
  pairwise_disjoint k l hkl := by
    dsimp only
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_Ico] at h₁ h₂
    obtain ⟨hd, _⟩ := P.r_pos_iff.mp hr
    by_cases hid : i < d
    · have hik : i < P.rowStart k + P.rowLen k := by split_ifs at h₁ <;> omega
      have hil : i < P.rowStart l + P.rowLen l := by split_ifs at h₂ <;> omega
      exact Finset.disjoint_left.mp (P.pairwise_disjoint hkl)
        (show (i, j) ∈ _ from Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨h₁.1.1, hik⟩, Finset.mem_Ico.mpr h₁.2⟩)
        (show (i, j) ∈ _ from Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨h₂.1.1, hil⟩, Finset.mem_Ico.mpr h₂.2⟩)
    · have hk_bot : P.rowStart k + P.rowLen k = d := by
        by_contra hne; simp only [hne, ↓reduceIte] at h₁; have := P.row_bound k; omega
      have hl_bot : P.rowStart l + P.rowLen l = d := by
        by_contra hne; simp only [hne, ↓reduceIte] at h₂; have := P.row_bound l; omega
      have hk_pos := P.rowLen_pos k
      have hl_pos := P.rowLen_pos l
      exact Finset.disjoint_left.mp (P.pairwise_disjoint hkl)
        (show (d - 1, j) ∈ _ from Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr h₁.2⟩)
        (show (d - 1, j) ∈ _ from Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr h₂.2⟩)
  cover i hi j hj := by
    obtain ⟨hd, _⟩ := P.r_pos_iff.mp hr
    by_cases hid : i < d
    · obtain ⟨k, hik, hjk⟩ := P.cover i hid j hj
      rw [Finset.mem_Ico] at hik
      exact ⟨k, Finset.mem_Ico.mpr ⟨hik.1, by split_ifs <;> omega⟩, hjk⟩
    · obtain ⟨k, hik, hjk⟩ := P.cover (d - 1) (by omega) j hj
      rw [Finset.mem_Ico] at hik
      have hbot : P.rowStart k + P.rowLen k = d := by have := P.row_bound k; omega
      exact ⟨k, by simp only [hbot, ↓reduceIte, Finset.mem_Ico]; omega, hjk⟩

@[simp]
theorem padRowsBottom_r {d d' : ℕ} (P : BlockPartition d d') (hr : 0 < P.r) (hdd' : d ≤ d') :
    (P.padRowsBottom hr hdd').r = P.r :=
  rfl

@[simp]
theorem padRowsBottom_rowStart {d d' : ℕ} (P : BlockPartition d d') (hr : 0 < P.r)
    (hdd' : d ≤ d') :
    (P.padRowsBottom hr hdd').rowStart = P.rowStart :=
  rfl

@[simp]
theorem padRowsBottom_colStart {d d' : ℕ} (P : BlockPartition d d') (hr : 0 < P.r)
    (hdd' : d ≤ d') :
    (P.padRowsBottom hr hdd').colStart = P.colStart :=
  rfl

@[simp]
theorem padRowsBottom_colLen {d d' : ℕ} (P : BlockPartition d d') (hr : 0 < P.r)
    (hdd' : d ≤ d') :
    (P.padRowsBottom hr hdd').colLen = P.colLen :=
  rfl

theorem padRowsBottom_rowLen_of_eq {d d' : ℕ} (P : BlockPartition d d') (hr : 0 < P.r)
    (hdd' : d ≤ d') {k : Fin P.r} (hk : P.rowStart k + P.rowLen k = d) :
    (P.padRowsBottom hr hdd').rowLen k = P.rowLen k + (d' - d) := by
  simp [padRowsBottom, hk]

theorem padRowsBottom_rowLen_of_ne {d d' : ℕ} (P : BlockPartition d d') (hr : 0 < P.r)
    (hdd' : d ≤ d') {k : Fin P.r} (hk : P.rowStart k + P.rowLen k ≠ d) :
    (P.padRowsBottom hr hdd').rowLen k = P.rowLen k := by
  simp [padRowsBottom, hk]

theorem rowLen_le_padRowsBottom_rowLen {d d' : ℕ} (P : BlockPartition d d') (hr : 0 < P.r)
    (hdd' : d ≤ d') (k : Fin P.r) :
    P.rowLen k ≤ (P.padRowsBottom hr hdd').rowLen k := by
  dsimp only [padRowsBottom]
  split_ifs <;> omega

@[simp, grind =]
theorem isColCompatible_padRowsBottom_iff {d d' : ℕ} (P : BlockPartition d d') (hr : 0 < P.r)
    (hdd' : d ≤ d') :
    (P.padRowsBottom hr hdd').IsColCompatible ↔ P.IsColCompatible := by
  simp only [isColCompatible_iff_colStart_colLen, padRowsBottom_r, padRowsBottom_colStart,
    padRowsBottom_colLen]

@[simp, grind =]
theorem isRowCompatible_padRowsBottom_iff {d d' : ℕ} (P : BlockPartition d d') (hr : 0 < P.r)
    (hdd' : d ≤ d') :
    (P.padRowsBottom hr hdd').IsRowCompatible ↔ P.IsRowCompatible := by
  simp only [isRowCompatible_iff_rowStart_rowLen, padRowsBottom_r, padRowsBottom_rowStart]
  constructor
  · intro h k l
    have hk_bd := P.row_bound k
    have hl_bd := P.row_bound l
    rcases h k l with ⟨hs, hlen⟩ | (hle | hle)
    · refine Or.inl ⟨hs, ?_⟩
      dsimp only [padRowsBottom] at hlen
      split_ifs at hlen <;> omega
    · refine Or.inr (Or.inl ?_)
      dsimp only [padRowsBottom] at hle
      split_ifs at hle <;> omega
    · refine Or.inr (Or.inr ?_)
      dsimp only [padRowsBottom] at hle
      split_ifs at hle <;> omega
  · intro h k l
    rcases h k l with ⟨hs, hlen⟩ | (hle | hle)
    · exact Or.inl ⟨hs, by dsimp only [padRowsBottom]; rw [hs, hlen]⟩
    · refine Or.inr (Or.inl ?_)
      have hl_pos := P.rowLen_pos l
      have hl_bd := P.row_bound l
      have hne : P.rowStart k + P.rowLen k ≠ d := by omega
      dsimp only [padRowsBottom]
      simp only [hne, ↓reduceIte]
      exact hle
    · refine Or.inr (Or.inr ?_)
      have hk_pos := P.rowLen_pos k
      have hk_bd := P.row_bound k
      have hne : P.rowStart l + P.rowLen l ≠ d := by omega
      dsimp only [padRowsBottom]
      simp only [hne, ↓reduceIte]
      exact hle

/-- Every block of the bottom-row-padded matrix `padRows d' A` under `P.padRowsBottom hr hdd'` is
the corresponding block `P.block A k` padded at the bottom to height
`(P.padRowsBottom hr hdd').rowLen k`. -/
@[simp]
theorem padRowsBottom_block_padRows {d d' : ℕ} {R : Type*} [Zero R] (P : BlockPartition d d')
    (hr : 0 < P.r) (hdd' : d ≤ d') (A : Matrix (Fin d) (Fin d') R) (k : Fin P.r) :
    (P.padRowsBottom hr hdd').block (padRows d' A) k =
      padRows ((P.padRowsBottom hr hdd').rowLen k) (P.block A k) := by
  refine Matrix.ext fun i j ↦ ?_
  change (if hi : (((P.padRowsBottom hr hdd').rowEmb k i : Fin d') : ℕ) < d then
      A ⟨_, hi⟩ ((P.padRowsBottom hr hdd').colEmb k j) else 0) =
    (if hi : (i : ℕ) < P.rowLen k then P.block A k ⟨i, hi⟩ j else 0)
  have hi_lt := i.isLt
  have hk_bd := P.row_bound k
  have hiff : P.rowStart k + (i : ℕ) < d ↔ (i : ℕ) < P.rowLen k := by
    dsimp only [padRowsBottom] at hi_lt
    split_ifs at hi_lt <;> omega
  by_cases hlt : (i : ℕ) < P.rowLen k
  · have hlt' : (((P.padRowsBottom hr hdd').rowEmb k i : Fin d') : ℕ) < d := hiff.mpr hlt
    simp only [hlt', hlt, ↓reduceDIte]
    rfl
  · have hge' : ¬ (((P.padRowsBottom hr hdd').rowEmb k i : Fin d') : ℕ) < d :=
      fun h ↦ hlt (hiff.mp h)
    simp only [hge', hlt, ↓reduceDIte]

/-- Concrete `5 × 5` block partition into 4 blocks (`[0, 5) × [0, 2)`, `[0, 2) × [2, 5)`,
`[2, 5) × [2, 4)`, `[2, 5) × [4, 5)`) that is neither row-compatible nor column-compatible. -/
def fiveByFiveFourBlocks : BlockPartition 5 5 where
  r := 4
  rowStart := ![0, 0, 2, 2]
  rowLen := ![5, 2, 3, 3]
  colStart := ![0, 2, 2, 4]
  colLen := ![2, 3, 2, 1]
  rowLen_pos k := by fin_cases k <;> decide
  colLen_pos k := by fin_cases k <;> decide
  row_bound k := by fin_cases k <;> decide
  col_bound k := by fin_cases k <;> decide
  pairwise_disjoint k l hkl := by
    dsimp only
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_Ico] at h₁ h₂
    fin_cases k <;> fin_cases l <;> simp_all <;> omega
  cover i hi j hj := by
    by_cases hj2 : j < 2
    · exact ⟨0, by simp [hi], by simp [hj2]⟩
    · by_cases hi2 : i < 2
      · exact ⟨1, by simp [hi2], by simp; omega⟩
      · by_cases hj4 : j < 4
        · exact ⟨2, by simp; omega, by simp; omega⟩
        · exact ⟨3, by simp; omega, by simp; omega⟩

@[simp]
theorem fiveByFiveFourBlocks_r : fiveByFiveFourBlocks.r = 4 := rfl

/-- The `5 × 5` four-block example is not row-compatible. -/
theorem not_isRowCompatible_fiveByFiveFourBlocks : ¬ fiveByFiveFourBlocks.IsRowCompatible := by
  rw [isRowCompatible_iff_rowStart_rowLen]
  intro h
  have h01 := h (0 : Fin 4) (1 : Fin 4)
  simp [fiveByFiveFourBlocks] at h01

/-- The `5 × 5` four-block example is not column-compatible. -/
theorem not_isColCompatible_fiveByFiveFourBlocks : ¬ fiveByFiveFourBlocks.IsColCompatible := by
  rw [isColCompatible_iff_colStart_colLen]
  intro h
  have h12 := h (1 : Fin 4) (2 : Fin 4)
  simp [fiveByFiveFourBlocks] at h12

end Constructors

end BlockPartition

/-! ### 2. Hyperplane Compression -/

section HyperplaneCompression

open scoped InnerProductSpace

/-- Compression of a complex `d × d` matrix `A` onto a subspace
`S ≤ EuclideanSpace ℂ (Fin d)`, defined as `P_S ∘ A ∘ ι_S : ↥S →ₗ[ℂ] ↥S`. -/
noncomputable def hyperplaneCompression {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin d))) : ↥S →ₗ[ℂ] ↥S :=
  (S.orthogonalProjectionOnto.toLinearMap.comp A.toEuclideanLin).comp S.subtype

theorem hyperplaneCompression_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    hyperplaneCompression A S =
      (S.orthogonalProjectionOnto.toLinearMap.comp A.toEuclideanLin).comp S.subtype :=
  rfl

theorem hyperplaneCompression_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (x : ↥S) :
    hyperplaneCompression A S x =
      S.orthogonalProjectionOnto (A.toEuclideanLin (x : EuclideanSpace ℂ (Fin d))) :=
  rfl

/-- Matrix elements of `hyperplaneCompression A S` on `↥S` agree with those of `A.toEuclideanLin`
in the ambient space `EuclideanSpace ℂ (Fin d)`. -/
theorem inner_hyperplaneCompression_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (x y : ↥S) :
    ⟪x, hyperplaneCompression A S y⟫_ℂ =
      ⟪(x : EuclideanSpace ℂ (Fin d)), A.toEuclideanLin (y : EuclideanSpace ℂ (Fin d))⟫_ℂ := by
  rw [hyperplaneCompression_apply, Submodule.coe_inner,
    Submodule.coe_orthogonalProjectionOnto_apply]
  have horth : ⟪(x : EuclideanSpace ℂ (Fin d)),
      A.toEuclideanLin (y : EuclideanSpace ℂ (Fin d)) -
        S.starProjection (A.toEuclideanLin (y : EuclideanSpace ℂ (Fin d)))⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero _ _ x.2)
  rw [inner_sub_right, sub_eq_zero] at horth
  exact horth.symm

@[simp]
theorem adjoint_hyperplaneCompression {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    LinearMap.adjoint (hyperplaneCompression A S) = hyperplaneCompression Aᴴ S := by
  refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_left, inner_hyperplaneCompression_apply,
    ← inner_conj_symm (hyperplaneCompression Aᴴ S x) y, inner_hyperplaneCompression_apply,
    inner_conj_symm, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Upper singular value interlacing for subspace compressions: every singular value of
`hyperplaneCompression A S` is at most the corresponding singular value of `A`. -/
theorem singularValues_hyperplaneCompression_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (j : ℕ) :
    (hyperplaneCompression A S).singularValues j ≤ A.toEuclideanLin.singularValues j := by
  have hproj : ∀ z : EuclideanSpace ℂ (Fin d), ‖S.orthogonalProjectionOnto z‖ ≤ 1 * ‖z‖ := by
    intro z
    set w := S.orthogonalProjectionOnto z
    have hinner : ⟪w, w⟫_ℂ = ⟪(w : EuclideanSpace ℂ (Fin d)), z⟫_ℂ := by
      have horth : ⟪(w : EuclideanSpace ℂ (Fin d)), z - S.starProjection z⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero z w.1 w.2)
      rw [inner_sub_right, sub_eq_zero] at horth
      exact horth.symm
    have hsq : ‖w‖ ^ 2 ≤ ‖w‖ * ‖z‖ := by
      calc ‖w‖ ^ 2 = ‖⟪w, w⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
        _ = ‖⟪(w : EuclideanSpace ℂ (Fin d)), z⟫_ℂ‖ := by rw [hinner]
        _ ≤ ‖(w : EuclideanSpace ℂ (Fin d))‖ * ‖z‖ := norm_inner_le_norm _ _
        _ = ‖w‖ * ‖z‖ := rfl
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hwpos
    · rw [← hw0]; positivity
    · nlinarith
  have hadj_sub : ∀ z : EuclideanSpace ℂ (Fin d), ‖LinearMap.adjoint S.subtype z‖ ≤ 1 * ‖z‖ := by
    intro z
    set u := LinearMap.adjoint S.subtype z
    have hu_inner : ⟪u, u⟫_ℂ = ⟪(u : EuclideanSpace ℂ (Fin d)), z⟫_ℂ :=
      LinearMap.adjoint_inner_right S.subtype u z
    have hsq : ‖u‖ ^ 2 ≤ ‖u‖ * ‖z‖ := by
      calc ‖u‖ ^ 2 = ‖⟪u, u⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
        _ = ‖⟪(u : EuclideanSpace ℂ (Fin d)), z⟫_ℂ‖ := by rw [hu_inner]
        _ ≤ ‖(u : EuclideanSpace ℂ (Fin d))‖ * ‖z‖ := norm_inner_le_norm _ _
        _ = ‖u‖ * ‖z‖ := rfl
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
    · rw [← hu0]; positivity
    · nlinarith
  have h1 := LinearMap.singularValues_comp_le S.orthogonalProjectionOnto.toLinearMap
    (A.toEuclideanLin.comp S.subtype) hproj j
  have h2 : (A.toEuclideanLin.comp S.subtype).singularValues j ≤
      A.toEuclideanLin.singularValues j := by
    rw [← LinearMap.singularValues_adjoint (A.toEuclideanLin.comp S.subtype),
      LinearMap.adjoint_comp, ← LinearMap.singularValues_adjoint A.toEuclideanLin]
    simpa only [one_mul] using LinearMap.singularValues_comp_le (LinearMap.adjoint S.subtype)
      (LinearMap.adjoint A.toEuclideanLin) hadj_sub j
  calc (hyperplaneCompression A S).singularValues j
      = (S.orthogonalProjectionOnto.toLinearMap.comp
          (A.toEuclideanLin.comp S.subtype)).singularValues j := by
        rw [hyperplaneCompression_def, LinearMap.comp_assoc]
    _ ≤ 1 * (A.toEuclideanLin.comp S.subtype).singularValues j := h1
    _ = (A.toEuclideanLin.comp S.subtype).singularValues j := one_mul _
    _ ≤ A.toEuclideanLin.singularValues j := h2

private lemma inner_basisFun_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    ⟪EuclideanSpace.basisFun (Fin n) ℂ i,
      M.toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℂ j)⟫_ℂ = M i j := by
  rw [toEuclideanLin_eq_toLin_orthonormal, ← (EuclideanSpace.basisFun (Fin n) ℂ).coe_toBasis,
    Matrix.toLin_self, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [inner_smul_right, (EuclideanSpace.basisFun (Fin n) ℂ).coe_toBasis,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal]
    simp
  · intro x _ hxi
    rw [inner_smul_right, (EuclideanSpace.basisFun (Fin n) ℂ).coe_toBasis,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal]
    simp [Ne.symm hxi]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Unitary basis reduction sending a unit normal vector `h` of a hyperplane `(ℂ ∙ h)ᗮ` in
`EuclideanSpace ℂ (Fin (m + 1))` to the last canonical basis vector `Fin.last m`, identifying the
singular values of `hyperplaneCompression A (ℂ ∙ h)ᗮ` with those of the leading `m × m`
principal submatrix of `A' := Qᴴ * A * Q` and computing the squared norms of the border row,
border column, and bottom-right corner entry of `A'`. -/
theorem exists_unitary_hyperplane_reduction {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (h : EuclideanSpace ℂ (Fin (m + 1))) (hh : ‖h‖ = 1) :
    ∃ Q : unitaryGroup (Fin (m + 1)) ℂ,
      let A' := (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ * A *
        (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      A'.toEuclideanLin.singularValues = A.toEuclideanLin.singularValues ∧
        (hyperplaneCompression A (ℂ ∙ h)ᗮ).singularValues =
          (A'.submatrix Fin.castSucc Fin.castSucc).toEuclideanLin.singularValues ∧
        ∑ i : Fin m, ‖A' i.castSucc (Fin.last m)‖ ^ 2 =
          ‖A.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 ∧
        ∑ j : Fin m, ‖A' (Fin.last m) j.castSucc‖ ^ 2 =
          ‖Aᴴ.toEuclideanLin h‖ ^ 2 - ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 ∧
        ‖A' (Fin.last m) (Fin.last m)‖ ^ 2 = ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 := by
  let s : Set (Fin (m + 1)) := {Fin.last m}
  have hs : Orthonormal ℂ (s.domRestrict fun _ : Fin (m + 1) ↦ h) := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    have hij : i = j := Subtype.ext (i.2.trans j.2.symm)
    subst hij
    simp [inner_self_eq_norm_sq_to_K, hh]
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb_last : b (Fin.last m) = h := hb (Fin.last m) rfl
  let e := EuclideanSpace.basisFun (Fin (m + 1)) ℂ
  let U : EuclideanSpace ℂ (Fin (m + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1)) :=
    e.equiv b (Equiv.refl _)
  let Q : unitaryGroup (Fin (m + 1)) ℂ :=
    ⟨U.toMatrix e.toBasis e.toBasis, U.toMatrix_mem_unitaryGroup e e⟩
  refine ⟨Q, ?_⟩
  intro A'
  have hQ_lin : (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).toEuclideanLin =
      U.toLinearEquiv.toLinearMap := by
    simp [Q, e, toEuclideanLin_eq_toLin_orthonormal]
  have hQ_apply : ∀ k : Fin (m + 1),
      (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).toEuclideanLin (e k) = b k := by
    intro k
    rw [hQ_lin]
    simp [U]
  have hA'_entry : ∀ i j : Fin (m + 1), A' i j = ⟪b i, A.toEuclideanLin (b j)⟫_ℂ := by
    intro i j
    rw [← inner_basisFun_toEuclideanLin A' i j]
    change ⟪e i, (((Q : Matrix _ _ ℂ)ᴴ * A * (Q : Matrix _ _ ℂ)).toEuclideanLin) (e j)⟫_ℂ = _
    rw [Matrix.mul_assoc, toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul (EuclideanSpace.basisFun _ _).toBasis (EuclideanSpace.basisFun _ _).toBasis,
      Matrix.toLin_mul (EuclideanSpace.basisFun _ _).toBasis (EuclideanSpace.basisFun _ _).toBasis]
    simp only [← toEuclideanLin_eq_toLin_orthonormal, LinearMap.comp_apply,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hQ_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hstar : ((Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ) =
        ((star Q : unitaryGroup (Fin (m + 1)) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := rfl
    dsimp only [A']
    rw [hstar, singularValues_toEuclideanLin_mul_unitary,
      singularValues_toEuclideanLin_unitary_mul]
  · rw [← hb_last]
    set S := (ℂ ∙ b (Fin.last m))ᗮ
    let em := EuclideanSpace.basisFun (Fin m) ℂ
    let W : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] ↥S := em.equiv b.orthogonalLast (Equiv.refl _)
    have hW_apply : ∀ i : Fin m, W (em i) = b.orthogonalLast i := fun i ↦ by simp [W]
    have hcomp : hyperplaneCompression A S =
        (W : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] ↥S).comp
          (((A'.submatrix Fin.castSucc Fin.castSucc).toEuclideanLin).comp
            (W.symm : ↥S →ₗ[ℂ] EuclideanSpace ℂ (Fin m))) := by
      refine b.orthogonalLast.toBasis.ext fun j ↦ b.orthogonalLast.repr.injective ?_
      ext i
      have hWj : W.symm (b.orthogonalLast j) = em j := W.symm_apply_eq.mpr (hW_apply j).symm
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply,
        LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, hWj,
        OrthonormalBasis.repr_apply_apply]
      rw [← hW_apply i, W.inner_map_map, inner_basisFun_toEuclideanLin, submatrix_apply,
        hA'_entry, inner_hyperplaneCompression_apply, hW_apply i, b.coe_orthogonalLast_apply,
        b.coe_orthogonalLast_apply]
    rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  · have hparseval := b.sum_sq_norm_inner_right (A.toEuclideanLin h)
    rw [Fin.sum_univ_castSucc, hb_last] at hparseval
    have hsum : ∑ i : Fin m, ‖A' i.castSucc (Fin.last m)‖ ^ 2 =
        ∑ i : Fin m, ‖⟪b i.castSucc, A.toEuclideanLin h⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hA'_entry, hb_last]
    rw [hsum]
    linarith
  · have hparseval := b.sum_sq_norm_inner_right (Aᴴ.toEuclideanLin h)
    rw [Fin.sum_univ_castSucc, hb_last] at hparseval
    have hnorm_adj : ∀ k : Fin (m + 1),
        ‖⟪h, A.toEuclideanLin (b k)⟫_ℂ‖ = ‖⟪b k, Aᴴ.toEuclideanLin h⟫_ℂ‖ := fun k ↦ by
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
        ← inner_conj_symm (b k), RCLike.norm_conj]
    have hsum : ∑ j : Fin m, ‖A' (Fin.last m) j.castSucc‖ ^ 2 =
        ∑ j : Fin m, ‖⟪b j.castSucc, Aᴴ.toEuclideanLin h⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hA'_entry, hb_last, hnorm_adj]
    have hlast := hnorm_adj (Fin.last m)
    rw [hb_last] at hlast
    rw [hsum]
    linarith [show ‖⟪h, Aᴴ.toEuclideanLin h⟫_ℂ‖ ^ 2 = ‖⟪h, A.toEuclideanLin h⟫_ℂ‖ ^ 2 by
      rw [hlast]]
  · rw [hA'_entry, hb_last]

end HyperplaneCompression

end Papers.arxiv_2011_13261
