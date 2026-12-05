module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victoria Hernández-Mederos,
Dimas Martínez-Morera, Jorge Estrada-Sarlabous, Valia Guerra-Ones,
"Farthest sampling segmentation of triangulated surfaces",
arXiv:2012.00478 (v1), https://arxiv.org/abs/2012.00478v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2012_00478.SpectralEmbedding

/-!
# Nyström Low-Rank Approximation and Column-Space Projection Equivalence

This module formalizes the Nyström block-permuted affinity matrix decomposition, Nyström
approximated eigenvectors, Schur-complement low-rank approximation, Proposition 1 (column-space
orthogonal projector coincidence), Remark 1 (projection coincidence $H^k = F^k$), and Section 5.1
Frobenius approximation error equality and Eckart–Young comparison from Victoria Hernández-Mederos,
Dimas Martínez-Morera, Jorge Estrada-Sarlabous, and Valia Guerra-Ones, *"Farthest sampling
segmentation of triangulated surfaces"* (`arXiv:2012.00478v1`,
https://arxiv.org/abs/2012.00478v1), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Block permutation & sampled columns**: `Papers.arxiv_2012_00478.permMatrix`,
  `Papers.arxiv_2012_00478.permMatrix_mul_transpose`,
  `Papers.arxiv_2012_00478.permMatrix_transpose_mul`,
  `Papers.arxiv_2012_00478.permutedMatrix`,
  `Papers.arxiv_2012_00478.permutedMatrix_eq_fromBlocks`,
  `Papers.arxiv_2012_00478.nystromSampleCols`,
  `Papers.arxiv_2012_00478.permMatrix_mul_nystromSampleCols_eq_fromRows`.
- **Nyström approximated eigenvectors & Schur-complement bridge**:
  `Papers.arxiv_2012_00478.nystromApproxEigen`,
  `Papers.arxiv_2012_00478.nystromProj`,
  `Papers.arxiv_2012_00478.nystromPermApprox`,
  `Papers.arxiv_2012_00478.nystromPermApprox_eq_fromBlocks`,
  `Papers.arxiv_2012_00478.transpose_mul_nystromPermApprox_mul_eq_nystromApprox`.
- **Proposition 1**:
  `Papers.arxiv_2012_00478.nystromSampleCols_rangeProj_eq`,
  `Papers.arxiv_2012_00478.nystromSampleCols_mul_pinv_eq`,
  `Papers.arxiv_2012_00478.proposition1_nystrom_projector_eq`.
- **Remark 1 & Section 5.1 Frobenius error**:
  `Papers.arxiv_2012_00478.sampleColProj`,
  `Papers.arxiv_2012_00478.sampleColProj_eq_nystromProj`,
  `Papers.arxiv_2012_00478.frobeniusAbsError_sampleColProj_eq_nystromProj`,
  `Papers.arxiv_2012_00478.frobeniusAbsError_truncatedSVD_le_sampleColProj`,
  `Papers.arxiv_2012_00478.frobeniusAbsError_truncatedSVD_le_nystromProj`.
- **Concrete witness**: `Papers.arxiv_2012_00478.exists_nystrom_witness_fin_three`.
-/

public section

namespace Papers.arxiv_2012_00478

open Matrix

/-! ### 1. Block-Permuted Affinity Matrix and Sampled Columns -/

section BlockPermutation

/-- The permutation matrix `Matrix α β ℝ` induced by an equivalence `e : α ≃ β`. -/
@[expose] def permMatrix {α β : Type*} [DecidableEq β] (e : α ≃ β) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ if e i = j then 1 else 0

/-- Definitional formula for `permMatrix`. -/
theorem permMatrix_def {α β : Type*} [DecidableEq β] (e : α ≃ β) :
    permMatrix e = Matrix.of fun i j ↦ if e i = j then 1 else 0 := rfl

/-- Entrywise evaluation of `permMatrix`. -/
@[simp, grind =]
theorem permMatrix_apply {α β : Type*} [DecidableEq β] (e : α ≃ β) (i : α) (j : β) :
    permMatrix e i j = if e i = j then 1 else 0 := rfl

/-- Row orthogonality `permMatrix e * (permMatrix e)ᵀ = 1`. -/
theorem permMatrix_mul_transpose {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) :
    permMatrix e * (permMatrix e)ᵀ = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [transpose_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (e i₁)]
  · by_cases h : i₁ = i₂
    · subst h; simp
    · have hne : e i₂ ≠ e i₁ := fun heq ↦ h (e.injective heq.symm)
      simp [h, hne]
  · intro j _ hj
    simp [hj.symm]
  · intro h
    exact absurd (Finset.mem_univ (e i₁)) h

/-- Column orthogonality `(permMatrix e)ᵀ * permMatrix e = 1`. -/
theorem permMatrix_transpose_mul {α β : Type*} [Fintype α] [DecidableEq β] (e : α ≃ β) :
    (permMatrix e)ᵀ * permMatrix e = 1 := by
  classical
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [transpose_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (e.symm j₁)]
  · by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h]
  · intro i _ hi
    have hne : e i ≠ j₁ := fun heq ↦ hi (e.symm_apply_eq.mpr heq.symm).symm
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ (e.symm j₁)) h

/-- The block-permuted affinity matrix `permMatrix e * W * (permMatrix e)ᵀ` associated to a
symmetric matrix `W : Matrix n n ℝ` and index partition `e : k ⊕ m ≃ n`. -/
@[expose] def permutedMatrix {n k m : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) : Matrix (k ⊕ m) (k ⊕ m) ℝ :=
  permMatrix e * W * (permMatrix e)ᵀ

/-- Definitional formula for `permutedMatrix`. -/
theorem permutedMatrix_def {n k m : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) :
    permutedMatrix W e = permMatrix e * W * (permMatrix e)ᵀ := rfl

/-- Entrywise evaluation of `permutedMatrix`: `permutedMatrix W e i j = W (e i) (e j)`. -/
@[simp, grind =]
theorem permutedMatrix_apply {n k m : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) (i j : k ⊕ m) :
    permutedMatrix W e i j = W (e i) (e j) := by
  rw [permutedMatrix_def, Matrix.mul_apply]
  rw [Finset.sum_eq_single (e j)]
  · simp only [transpose_apply, permMatrix_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single (e i)]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro h
      exact absurd (Finset.mem_univ (e i)) h
  · intro a _ ha
    simp [transpose_apply, permMatrix_apply, ha.symm]
  · intro h
    exact absurd (Finset.mem_univ (e j)) h

/-- Permuting the zero matrix yields zero. -/
@[simp, grind =]
theorem permutedMatrix_zero {n k m : Type*} [Fintype n] [DecidableEq n] (e : k ⊕ m ≃ n) :
    permutedMatrix (0 : Matrix n n ℝ) e = 0 := by
  ext i j
  simp

/-- Permuting a symmetric matrix preserves symmetry. -/
theorem isSymm_permutedMatrix {n k m : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.IsSymm) (e : k ⊕ m ≃ n) :
    (permutedMatrix W e).IsSymm := by
  ext i j
  simp only [transpose_apply, permutedMatrix_apply]
  exact hW.apply (e i) (e j)

/-- Inverse conjugation identity: `(permMatrix e)ᵀ * permutedMatrix W e * permMatrix e = W`. -/
theorem transpose_mul_permutedMatrix_mul {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) :
    (permMatrix e)ᵀ * permutedMatrix W e * permMatrix e = W := by
  calc (permMatrix e)ᵀ * permutedMatrix W e * permMatrix e
      = (permMatrix e)ᵀ * (permMatrix e * W * (permMatrix e)ᵀ) * permMatrix e := by
          rw [permutedMatrix_def]
    _ = ((permMatrix e)ᵀ * permMatrix e) * W * ((permMatrix e)ᵀ * permMatrix e) := by
          simp only [Matrix.mul_assoc]
    _ = W := by rw [permMatrix_transpose_mul, Matrix.one_mul, Matrix.mul_one]

/-- Block decomposition `permutedMatrix W e = Matrix.fromBlocks A B Bᵀ C` for symmetric `W`. -/
theorem permutedMatrix_eq_fromBlocks {n k m : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.IsSymm) (e : k ⊕ m ≃ n) :
    permutedMatrix W e =
      Matrix.fromBlocks
        (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
        (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr))
        (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr))ᵀ
        (W.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp
  · simp
  · simp only [permutedMatrix_apply, fromBlocks_apply₂₁, transpose_apply, submatrix_apply,
      Function.comp_apply]
    exact hW.apply (e (Sum.inl j)) (e (Sum.inr i))
  · simp

/-- The `n × k` submatrix `W.submatrix id (e ∘ Sum.inl)` of sampled columns of `W` selected by the
first block of `e : k ⊕ m ≃ n`. -/
@[expose] def nystromSampleCols {n k m : Type*} (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) :
    Matrix n k ℝ :=
  W.submatrix id (e ∘ Sum.inl)

/-- Definitional formula for `nystromSampleCols`. -/
theorem nystromSampleCols_def {n k m : Type*} (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) :
    nystromSampleCols W e = W.submatrix id (e ∘ Sum.inl) := rfl

/-- Compatibility of `nystromSampleCols` with `selectedCols`. -/
theorem nystromSampleCols_eq_selectedCols {n k m : Type*}
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) :
    nystromSampleCols W e = selectedCols W (e ∘ Sum.inl) := by
  rw [nystromSampleCols_def, selectedCols_def]
  rfl

/-- Entrywise evaluation of `nystromSampleCols`. -/
@[simp, grind =]
theorem nystromSampleCols_apply {n k m : Type*}
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) (i : n) (r : k) :
    nystromSampleCols W e i r = W i (e (Sum.inl r)) := rfl

/-- Sampled columns of the zero matrix vanish. -/
@[simp, grind =]
theorem nystromSampleCols_zero {n k m : Type*} (e : k ⊕ m ≃ n) :
    nystromSampleCols (0 : Matrix n n ℝ) e = 0 := rfl

/-- Applying `permMatrix e` on the left to `nystromSampleCols W e` recovers the stacked block
`Matrix.fromRows A Bᵀ` when `W` is symmetric. -/
theorem permMatrix_mul_nystromSampleCols_eq_fromRows {n k m : Type*}
    [Fintype n] [DecidableEq n] {W : Matrix n n ℝ} (hW : W.IsSymm) (e : k ⊕ m ≃ n) :
    permMatrix e * nystromSampleCols W e =
      Matrix.fromRows
        (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
        (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr))ᵀ := by
  ext i r
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp only [permMatrix_apply, ↓reduceIte, one_mul, nystromSampleCols_apply]
    rcases i with i₁ | i₂
    · simp
    · simp only [fromRows_apply_inr, transpose_apply, submatrix_apply, Function.comp_apply]
      exact hW.apply (e (Sum.inl r)) (e (Sum.inr i₂))
  · intro j _ hj
    simp [permMatrix_apply, hj.symm]
  · intro h
    exact absurd (Finset.mem_univ (e i)) h

/-- Factoring `nystromSampleCols W e` as `(permMatrix e)ᵀ * Matrix.fromRows A Bᵀ` for symmetric
`W`. -/
theorem nystromSampleCols_eq_transpose_mul_fromRows {n k m : Type*}
    [Fintype k] [Fintype m] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.IsSymm) (e : k ⊕ m ≃ n) :
    nystromSampleCols W e =
      (permMatrix e)ᵀ *
        Matrix.fromRows
          (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
          (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr))ᵀ := by
  have : Fintype n := Fintype.ofEquiv (k ⊕ m) e
  calc nystromSampleCols W e
      = ((permMatrix e)ᵀ * permMatrix e) * nystromSampleCols W e := by
          rw [permMatrix_transpose_mul, Matrix.one_mul]
    _ = (permMatrix e)ᵀ * (permMatrix e * nystromSampleCols W e) := Matrix.mul_assoc _ _ _
    _ = (permMatrix e)ᵀ *
          Matrix.fromRows
            (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
            (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr))ᵀ := by
          rw [permMatrix_mul_nystromSampleCols_eq_fromRows hW e]

end BlockPermutation

/-! ### 2. Nyström Approximated Eigenvectors and Cross-Approximation Bridge -/

section NystromApproximation

/-- The Nyström approximated eigenvector matrix `Matrix.fromRows UA (Bᵀ * UA * LamA⁻¹)` in
block-permuted coordinates. -/
@[expose] noncomputable def nystromApproxEigen {k m : Type*} [Fintype k] [DecidableEq k]
    (B : Matrix k m ℝ) (UA LamA : Matrix k k ℝ) : Matrix (k ⊕ m) k ℝ :=
  Matrix.fromRows UA (Bᵀ * UA * LamA⁻¹)

/-- Definitional formula for `nystromApproxEigen`. -/
theorem nystromApproxEigen_def {k m : Type*} [Fintype k] [DecidableEq k]
    (B : Matrix k m ℝ) (UA LamA : Matrix k k ℝ) :
    nystromApproxEigen B UA LamA = Matrix.fromRows UA (Bᵀ * UA * LamA⁻¹) := rfl

/-- First-block evaluation of `nystromApproxEigen`. -/
@[simp, grind =]
theorem nystromApproxEigen_apply_inl {k m : Type*} [Fintype k] [DecidableEq k]
    (B : Matrix k m ℝ) (UA LamA : Matrix k k ℝ) (i j : k) :
    nystromApproxEigen B UA LamA (Sum.inl i) j = UA i j := rfl

/-- Second-block evaluation of `nystromApproxEigen`. -/
@[simp, grind =]
theorem nystromApproxEigen_apply_inr {k m : Type*} [Fintype k] [DecidableEq k]
    (B : Matrix k m ℝ) (UA LamA : Matrix k k ℝ) (i : m) (j : k) :
    nystromApproxEigen B UA LamA (Sum.inr i) j = (Bᵀ * UA * LamA⁻¹) i j := rfl

/-- Nyström approximated eigenvectors vanish when `UA = 0`. -/
@[simp, grind =]
theorem nystromApproxEigen_zero_mid {k m : Type*} [Fintype k] [DecidableEq k]
    (B : Matrix k m ℝ) (LamA : Matrix k k ℝ) :
    nystromApproxEigen B (0 : Matrix k k ℝ) LamA = 0 := by
  rw [nystromApproxEigen_def, Matrix.mul_zero, Matrix.zero_mul, Matrix.fromRows_zero]

/-- The Nyström orthogonal projection `colSpaceProj ((permMatrix e)ᵀ * Nk) W`. -/
@[expose] noncomputable def nystromProj {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) (Nk : Matrix (k ⊕ m) k ℝ) : Matrix n n ℝ :=
  colSpaceProj ((permMatrix e)ᵀ * Nk) W

/-- Definitional formula for `nystromProj`. -/
theorem nystromProj_def {n k m : Type*} [Fintype n] [Fintype k] [Fintype m] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) (Nk : Matrix (k ⊕ m) k ℝ) :
    nystromProj W e Nk = colSpaceProj ((permMatrix e)ᵀ * Nk) W := rfl

/-- Range-projector expansion of `nystromProj`. -/
theorem nystromProj_eq_rangeProj_mul {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) (Nk : Matrix (k ⊕ m) k ℝ) :
    nystromProj W e Nk = rangeProj ((permMatrix e)ᵀ * Nk) * W := by
  rw [nystromProj_def, colSpaceProj_eq_rangeProj_mul]

/-- Entrywise expansion of `nystromProj`. -/
@[simp, grind =]
theorem nystromProj_apply {n k m : Type*} [Fintype n] [Fintype k] [Fintype m] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) (Nk : Matrix (k ⊕ m) k ℝ) (i j : n) :
    nystromProj W e Nk i j =
      ∑ l : n, (((permMatrix e)ᵀ * Nk) * ((permMatrix e)ᵀ * Nk).pinv) i l * W l j := by
  rw [nystromProj_def, colSpaceProj_apply]

/-- `nystromProj` vanishes when `W = 0`. -/
@[simp, grind =]
theorem nystromProj_zero_left {n k m : Type*} [Fintype n] [Fintype k] [Fintype m] [DecidableEq n]
    (e : k ⊕ m ≃ n) (Nk : Matrix (k ⊕ m) k ℝ) :
    nystromProj (0 : Matrix n n ℝ) e Nk = 0 := by
  rw [nystromProj_def, colSpaceProj_zero_right]

/-- `nystromProj` vanishes when `Nk = 0`. -/
@[simp, grind =]
theorem nystromProj_zero_right {n k m : Type*} [Fintype n] [Fintype k] [Fintype m] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) :
    nystromProj W e (0 : Matrix (k ⊕ m) k ℝ) = 0 := by
  rw [nystromProj_def, Matrix.mul_zero, colSpaceProj_zero_left]

/-- The matrix rank of `nystromProj W e Nk` is at most `Fintype.card k`. -/
theorem rank_nystromProj_le {n k m : Type*} [Fintype n] [Fintype k] [Fintype m] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) (Nk : Matrix (k ⊕ m) k ℝ) :
    (nystromProj W e Nk).rank ≤ Fintype.card k :=
  rank_colSpaceProj_le _ _

/-- The Nyström permuted approximation `Nk * LamA * Nkᵀ`. -/
@[expose] noncomputable def nystromPermApprox {k m : Type*} [Fintype k]
    (Nk : Matrix (k ⊕ m) k ℝ) (LamA : Matrix k k ℝ) : Matrix (k ⊕ m) (k ⊕ m) ℝ :=
  Nk * LamA * Nkᵀ

/-- Definitional formula for `nystromPermApprox`. -/
theorem nystromPermApprox_def {k m : Type*} [Fintype k]
    (Nk : Matrix (k ⊕ m) k ℝ) (LamA : Matrix k k ℝ) :
    nystromPermApprox Nk LamA = Nk * LamA * Nkᵀ := rfl

/-- `nystromPermApprox` vanishes when `Nk = 0`. -/
@[simp, grind =]
theorem nystromPermApprox_zero_left {k m : Type*} [Fintype k] (LamA : Matrix k k ℝ) :
    nystromPermApprox (0 : Matrix (k ⊕ m) k ℝ) LamA = 0 := by
  rw [nystromPermApprox_def, Matrix.zero_mul, Matrix.zero_mul]

/-- `nystromPermApprox` vanishes when `LamA = 0`. -/
@[simp, grind =]
theorem nystromPermApprox_zero_right {k m : Type*} [Fintype k] (Nk : Matrix (k ⊕ m) k ℝ) :
    nystromPermApprox Nk (0 : Matrix k k ℝ) = 0 := by
  rw [nystromPermApprox_def, Matrix.mul_zero, Matrix.zero_mul]

/-- When `LamA` is symmetric, `nystromPermApprox Nk LamA` is symmetric. -/
theorem isSymm_nystromPermApprox {k m : Type*} [Fintype k]
    (Nk : Matrix (k ⊕ m) k ℝ) {LamA : Matrix k k ℝ} (hLamSymm : LamA.IsSymm) :
    (nystromPermApprox Nk LamA).IsSymm := by
  rw [IsSymm, nystromPermApprox_def, transpose_mul, transpose_mul, transpose_transpose,
    hLamSymm.eq, Matrix.mul_assoc]

/-- The Moore–Penrose pseudoinverse of an invertible square matrix equals its nonsingular inverse.
-/
theorem pinv_eq_nonsing_inv {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsUnit A.det) :
    A.pinv = A⁻¹ :=
  ((Matrix.isUnit_iff_isUnit_det A).mpr hA).pinv_eq_inv

/-- Invertibility and explicit inverse formula `A⁻¹ = UA * LamA⁻¹ * UAᵀ` from an orthogonal
spectral decomposition `A = UA * LamA * UAᵀ` with `UAᵀ * UA = 1` and invertible `LamA`. -/
theorem inv_eq_of_spectral_decomp {k : Type*} [Fintype k] [DecidableEq k]
    {A UA LamA : Matrix k k ℝ} (hA : A = UA * LamA * UAᵀ)
    (hUA : UAᵀ * UA = 1) (hLam : IsUnit LamA.det) :
    IsUnit A.det ∧ A⁻¹ = UA * LamA⁻¹ * UAᵀ := by
  have hUA' : UA * UAᵀ = 1 := _root_.mul_eq_one_comm.mp hUA
  have hright : A * (UA * LamA⁻¹ * UAᵀ) = 1 := by
    calc A * (UA * LamA⁻¹ * UAᵀ)
        = (UA * LamA * UAᵀ) * (UA * LamA⁻¹ * UAᵀ) := by rw [hA]
      _ = UA * LamA * (UAᵀ * UA) * LamA⁻¹ * UAᵀ := by simp only [Matrix.mul_assoc]
      _ = UA * (LamA * LamA⁻¹) * UAᵀ := by
          rw [hUA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = UA * UAᵀ := by rw [mul_nonsing_inv LamA hLam, Matrix.mul_one]
      _ = 1 := hUA'
  have hleft : (UA * LamA⁻¹ * UAᵀ) * A = 1 := _root_.mul_eq_one_comm.mp hright
  have hunit : IsUnit A := ⟨⟨A, UA * LamA⁻¹ * UAᵀ, hright, hleft⟩, rfl⟩
  exact ⟨(isUnit_iff_isUnit_det A).mp hunit, inv_eq_right_inv hright⟩

private lemma isSymm_of_spectral_decomp {k : Type*} [Fintype k] [DecidableEq k]
    {A UA LamA : Matrix k k ℝ} (hAsymm : A.IsSymm)
    (hA : A = UA * LamA * UAᵀ) (hUA : UAᵀ * UA = 1) :
    LamA.IsSymm := by
  have hLam : LamA = UAᵀ * A * UA := by
    calc LamA = (UAᵀ * UA) * LamA * (UAᵀ * UA) := by rw [hUA, Matrix.one_mul, Matrix.mul_one]
      _ = UAᵀ * (UA * LamA * UAᵀ) * UA := by simp only [Matrix.mul_assoc]
      _ = UAᵀ * A * UA := by rw [← hA]
  rw [IsSymm, hLam, transpose_mul, transpose_mul, transpose_transpose, hAsymm.eq,
    Matrix.mul_assoc]

/-- **Nyström block formula**: under `A = UA * LamA * UAᵀ` with `UAᵀ * UA = 1`,
`IsUnit LamA.det`, and `LamA.IsSymm`, the permuted Nyström approximation equals
`Matrix.fromBlocks A B Bᵀ (Bᵀ * A⁻¹ * B)`. -/
theorem nystromPermApprox_eq_fromBlocks {k m : Type*} [Fintype k] [DecidableEq k]
    {A UA LamA : Matrix k k ℝ} {B : Matrix k m ℝ}
    (hA : A = UA * LamA * UAᵀ) (hUA : UAᵀ * UA = 1)
    (hLam : IsUnit LamA.det) (hLamSymm : LamA.IsSymm) :
    nystromPermApprox (nystromApproxEigen B UA LamA) LamA =
      Matrix.fromBlocks A B Bᵀ (Bᵀ * A⁻¹ * B) := by
  have hUA' : UA * UAᵀ = 1 := _root_.mul_eq_one_comm.mp hUA
  have hinvA : A⁻¹ = UA * LamA⁻¹ * UAᵀ := (inv_eq_of_spectral_decomp hA hUA hLam).2
  have hLamInvSymm : (LamA⁻¹)ᵀ = LamA⁻¹ := by
    rw [transpose_nonsing_inv, hLamSymm.eq]
  have hleft :
      nystromApproxEigen B UA LamA * LamA = Matrix.fromRows (UA * LamA) (Bᵀ * UA) := by
    rw [nystromApproxEigen_def, fromRows_mul, Matrix.mul_assoc (Bᵀ * UA) LamA⁻¹ LamA,
      nonsing_inv_mul LamA hLam, Matrix.mul_one]
  have hright :
      (nystromApproxEigen B UA LamA)ᵀ = Matrix.fromCols UAᵀ (LamA⁻¹ * UAᵀ * B) := by
    rw [nystromApproxEigen_def, transpose_fromRows, transpose_mul, transpose_mul,
      transpose_transpose, hLamInvSymm, Matrix.mul_assoc]
  rw [nystromPermApprox_def, hleft, hright, fromRows_mul_fromCols]
  have h11 : UA * LamA * UAᵀ = A := hA.symm
  have h12 : UA * LamA * (LamA⁻¹ * UAᵀ * B) = B := by
    calc UA * LamA * (LamA⁻¹ * UAᵀ * B)
        = UA * (LamA * LamA⁻¹) * (UAᵀ * B) := by simp only [Matrix.mul_assoc]
      _ = (UA * UAᵀ) * B := by
          rw [mul_nonsing_inv LamA hLam, Matrix.mul_one, Matrix.mul_assoc]
      _ = B := by rw [hUA', Matrix.one_mul]
  have h21 : Bᵀ * UA * UAᵀ = Bᵀ := by
    rw [Matrix.mul_assoc, hUA', Matrix.mul_one]
  have h22 : Bᵀ * UA * (LamA⁻¹ * UAᵀ * B) = Bᵀ * A⁻¹ * B := by
    rw [hinvA]
    simp only [Matrix.mul_assoc]
  rw [h11, h12, h21, h22]

/-- **Canonical `PaperLib.LinearAlgebra.Matrix.CrossApproximation` bridge**: conjugating the
permuted Nyström approximation `nystromPermApprox (nystromApproxEigen B UA LamA) LamA` by
`permMatrix e` recovers `W.nystromApprox (e ∘ Sum.inl)`. -/
theorem transpose_mul_nystromPermApprox_mul_eq_nystromApprox {n k m : Type*}
    [Fintype k] [Fintype m] [DecidableEq n] [DecidableEq k]
    {W : Matrix n n ℝ} (hW : W.IsSymm) (e : k ⊕ m ≃ n)
    {UA LamA : Matrix k k ℝ}
    (hA : W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = UA * LamA * UAᵀ)
    (hUA : UAᵀ * UA = 1) (hLam : IsUnit LamA.det) :
    (permMatrix e)ᵀ *
        nystromPermApprox
          (nystromApproxEigen (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) UA LamA)
          LamA *
        permMatrix e =
      W.nystromApprox (e ∘ Sum.inl) := by
  classical
  let A : Matrix k k ℝ := W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let B : Matrix k m ℝ := W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  have hAsymm : A.IsSymm := hW.submatrix (e ∘ Sum.inl)
  have hLamSymm : LamA.IsSymm := isSymm_of_spectral_decomp hAsymm hA hUA
  have hAdet : IsUnit A.det := (inv_eq_of_spectral_decomp hA hUA hLam).1
  rw [nystromPermApprox_eq_fromBlocks hA hUA hLam hLamSymm,
    Matrix.nystromApprox_eq_transpose, pinv_eq_nonsing_inv hAdet]
  ext i j
  have hL :
      ((permMatrix e)ᵀ * Matrix.fromBlocks A B Bᵀ (Bᵀ * A⁻¹ * B) * permMatrix e) i j =
        Matrix.fromBlocks A B Bᵀ (Bᵀ * A⁻¹ * B) (e.symm i) (e.symm j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j)]
    · simp only [permMatrix_apply, Equiv.apply_symm_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (e.symm i)]
      · simp
      · intro b _ hb
        have hne : e b ≠ i := fun heq ↦ hb (e.symm_apply_eq.mpr heq.symm).symm
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ (e.symm i)) h
    · intro a _ ha
      have hne : e a ≠ j := fun heq ↦ ha (e.symm_apply_eq.mpr heq.symm).symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ (e.symm j)) h
  rw [hL]
  obtain ⟨u, rfl⟩ := e.surjective i
  obtain ⟨v, rfl⟩ := e.surjective j
  simp only [Equiv.symm_apply_apply]
  rcases u with u | u <;> rcases v with v | v
  · have hmul : (A * A⁻¹ * Aᵀ) u v = A u v := by
      rw [mul_nonsing_inv A hAdet, Matrix.one_mul, hAsymm.eq]
    simpa [A, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc] using hmul.symm
  · have hmul : (A * A⁻¹ * B) u v = B u v := by
      rw [mul_nonsing_inv A hAdet, Matrix.one_mul]
    have hsym : ∀ s : k, W (e (Sum.inr v)) (e (Sum.inl s)) = B s v := fun s ↦
      hW.apply (e (Sum.inl s)) (e (Sum.inr v))
    simpa [A, B, hsym, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc] using hmul.symm
  · have hmul : (Bᵀ * A⁻¹ * Aᵀ) u v = Bᵀ u v := by
      rw [hAsymm.eq, Matrix.mul_assoc, nonsing_inv_mul A hAdet, Matrix.mul_one]
    have hsym : ∀ r : k, W (e (Sum.inr u)) (e (Sum.inl r)) = B r u := fun r ↦
      hW.apply (e (Sum.inl r)) (e (Sum.inr u))
    simpa [A, B, hsym, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc] using hmul.symm
  · have hsym₁ : ∀ r : k, W (e (Sum.inr u)) (e (Sum.inl r)) = B r u := fun r ↦
      hW.apply (e (Sum.inl r)) (e (Sum.inr u))
    have hsym₂ : ∀ s : k, W (e (Sum.inr v)) (e (Sum.inl s)) = B s v := fun s ↦
      hW.apply (e (Sum.inl s)) (e (Sum.inr v))
    simp [B, hsym₁, hsym₂, Matrix.mul_apply, Finset.sum_mul, mul_assoc]

end NystromApproximation

/-! ### 3. Proposition 1: Column-Space Projector Equivalence -/

section Proposition1

/-- Spectral factorization identity `UA = A * UA * LamA⁻¹` for `A = UA * LamA * UAᵀ` with
`UAᵀ * UA = 1` and invertible `LamA`. -/
theorem eq_mul_mul_inv_of_spectral_decomp {k : Type*} [Fintype k] [DecidableEq k]
    {A UA LamA : Matrix k k ℝ} (hA : A = UA * LamA * UAᵀ)
    (hUA : UAᵀ * UA = 1) (hLam : IsUnit LamA.det) :
    UA = A * UA * LamA⁻¹ := by
  symm
  calc A * UA * LamA⁻¹
      = (UA * LamA * UAᵀ) * UA * LamA⁻¹ := by rw [hA]
    _ = UA * LamA * (UAᵀ * UA) * LamA⁻¹ := by simp only [Matrix.mul_assoc]
    _ = UA * (LamA * LamA⁻¹) := by rw [hUA, Matrix.mul_one, Matrix.mul_assoc]
    _ = UA := by rw [mul_nonsing_inv LamA hLam, Matrix.mul_one]

/-- Block factoring `nystromApproxEigen B UA LamA = Matrix.fromRows A Bᵀ * (UA * LamA⁻¹)`. -/
theorem nystromApproxEigen_eq_fromRows_mul {k m : Type*} [Fintype k] [DecidableEq k]
    {A UA LamA : Matrix k k ℝ} (B : Matrix k m ℝ)
    (hA : A = UA * LamA * UAᵀ) (hUA : UAᵀ * UA = 1) (hLam : IsUnit LamA.det) :
    nystromApproxEigen B UA LamA = Matrix.fromRows A Bᵀ * (UA * LamA⁻¹) := by
  have hUAeq := eq_mul_mul_inv_of_spectral_decomp hA hUA hLam
  symm
  rw [fromRows_mul, ← Matrix.mul_assoc A, ← Matrix.mul_assoc Bᵀ, ← hUAeq, nystromApproxEigen_def]

/-- Lifting `nystromApproxEigen` back to ambient coordinates factors through `nystromSampleCols`:
`(permMatrix e)ᵀ * nystromApproxEigen B UA LamA = nystromSampleCols W e * (UA * LamA⁻¹)`. -/
theorem transpose_mul_nystromApproxEigen_eq {n k m : Type*}
    [Fintype k] [Fintype m] [DecidableEq n] [DecidableEq k]
    {W : Matrix n n ℝ} (hW : W.IsSymm) (e : k ⊕ m ≃ n)
    {UA LamA : Matrix k k ℝ}
    (hA : W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = UA * LamA * UAᵀ)
    (hUA : UAᵀ * UA = 1) (hLam : IsUnit LamA.det) :
    (permMatrix e)ᵀ *
        nystromApproxEigen (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) UA LamA =
      nystromSampleCols W e * (UA * LamA⁻¹) := by
  have : Fintype n := Fintype.ofEquiv (k ⊕ m) e
  rw [nystromApproxEigen_eq_fromRows_mul _ hA hUA hLam,
    ← permMatrix_mul_nystromSampleCols_eq_fromRows hW e, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (permMatrix e)ᵀ, permMatrix_transpose_mul, Matrix.one_mul]

private lemma isUnit_mul_inv_of_spectral {k : Type*} [Fintype k] [DecidableEq k]
    {UA LamA : Matrix k k ℝ} (hUA : UAᵀ * UA = 1) (hLam : IsUnit LamA.det) :
    IsUnit (UA * LamA⁻¹) := by
  have hUA' : UA * UAᵀ = 1 := _root_.mul_eq_one_comm.mp hUA
  have hUnitUA : IsUnit UA := ⟨⟨UA, UAᵀ, hUA', hUA⟩, rfl⟩
  have hUnitLam : IsUnit LamA := (isUnit_iff_isUnit_det LamA).mpr hLam
  exact hUnitUA.mul (isUnit_nonsing_inv_iff.mpr hUnitLam)

/-- **Proposition 1 — projector form**: for a symmetric matrix `W` and
orthogonal eigendecomposition `A = UA * LamA * UAᵀ` of the sampled diagonal block `A`, the
column-space range projector of `nystromSampleCols W e` coincides with that of
`(permMatrix e)ᵀ * nystromApproxEigen B UA LamA`. -/
theorem nystromSampleCols_rangeProj_eq {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n] [DecidableEq k]
    {W : Matrix n n ℝ} (hW : W.IsSymm) (e : k ⊕ m ≃ n)
    {UA LamA : Matrix k k ℝ}
    (hA : W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = UA * LamA * UAᵀ)
    (hUA : UAᵀ * UA = 1) (hLam : IsUnit LamA.det) :
    rangeProj (nystromSampleCols W e) =
      rangeProj ((permMatrix e)ᵀ *
        nystromApproxEigen (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) UA LamA) := by
  rw [transpose_mul_nystromApproxEigen_eq hW e hA hUA hLam]
  exact (rangeProj_eq_of_isUnit_right _ (isUnit_mul_inv_of_spectral hUA hLam)).symm

/-- **Proposition 1 — `Matrix.pinv` form**:
`nystromSampleCols W e * (nystromSampleCols W e).pinv =
((permMatrix e)ᵀ * nystromApproxEigen B UA LamA) *
((permMatrix e)ᵀ * nystromApproxEigen B UA LamA).pinv`. -/
theorem nystromSampleCols_mul_pinv_eq {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n] [DecidableEq k]
    {W : Matrix n n ℝ} (hW : W.IsSymm) (e : k ⊕ m ≃ n)
    {UA LamA : Matrix k k ℝ}
    (hA : W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = UA * LamA * UAᵀ)
    (hUA : UAᵀ * UA = 1) (hLam : IsUnit LamA.det) :
    nystromSampleCols W e * (nystromSampleCols W e).pinv =
      ((permMatrix e)ᵀ *
          nystromApproxEigen (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) UA LamA) *
        ((permMatrix e)ᵀ *
          nystromApproxEigen (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) UA LamA).pinv := by
  simpa only [rangeProj_def] using nystromSampleCols_rangeProj_eq hW e hA hUA hLam

/-- **Proposition 1 — existential spectral statement**: given only a
symmetric matrix `W : Matrix n n ℝ` and an index partition `e : k ⊕ m ≃ n` whose sampled principal
block `A = W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)` is invertible (`IsUnit A.det`), there exist
an orthogonal matrix `UA` (`UAᵀ * UA = 1`) and a diagonal eigenvalue matrix `LamA` with
`A = UA * LamA * UAᵀ`, `IsUnit LamA.det`, and
`rangeProj (nystromSampleCols W e) = rangeProj ((permMatrix e)ᵀ * nystromApproxEigen B UA LamA)`. -/
theorem proposition1_nystrom_projector_eq {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n] [DecidableEq k]
    (W : Matrix n n ℝ) (hW : W.IsSymm) (e : k ⊕ m ≃ n)
    (hA : IsUnit (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det) :
    ∃ (UA LamA : Matrix k k ℝ),
      UAᵀ * UA = 1 ∧
      (∃ lamA : k → ℝ, LamA = diagonal lamA) ∧
      W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = UA * LamA * UAᵀ ∧
      IsUnit LamA.det ∧
      rangeProj (nystromSampleCols W e) =
        rangeProj ((permMatrix e)ᵀ *
          nystromApproxEigen (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) UA LamA) := by
  let A : Matrix k k ℝ := W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  have hAsymm : A.IsSymm := hW.submatrix (e ∘ Sum.inl)
  have hAHerm : A.IsHermitian := IsHermitian.ext fun i j ↦ by simpa using hAsymm.apply i j
  let b : OrthonormalBasis k ℝ (EuclideanSpace ℝ k) := hAHerm.eigenvectorBasis
  let lamA : k → ℝ := hAHerm.eigenvalues
  let UA : Matrix k k ℝ := Matrix.of fun i j ↦ b j i
  let LamA : Matrix k k ℝ := diagonal lamA
  have hUA : UAᵀ * UA = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have horth := (orthonormal_iff_ite.mp b.orthonormal) r s
    rw [PiLp.inner_apply] at horth
    simp only [RCLike.inner_apply', conj_trivial] at horth
    simpa only [transpose_apply, UA, Matrix.of_apply, mul_comm] using horth
  have hUA_mul : UA * UAᵀ = 1 := _root_.mul_eq_one_comm.mp hUA
  have hEig : A * UA = UA * LamA := by
    ext i r
    rw [Matrix.mul_apply, mul_diagonal]
    have heig := congrFun (hAHerm.mulVec_eigenvectorBasis r) i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at heig
    simpa only [UA, LamA, lamA, Matrix.of_apply, mul_comm] using heig
  have hDecomp : A = UA * LamA * UAᵀ := by
    calc A = A * (UA * UAᵀ) := by rw [hUA_mul, Matrix.mul_one]
      _ = (A * UA) * UAᵀ := (Matrix.mul_assoc A UA UAᵀ).symm
      _ = UA * LamA * UAᵀ := by rw [hEig]
  have hdetEq : A.det = LamA.det := by
    calc A.det = (UA * LamA * UAᵀ).det := by rw [hDecomp]
      _ = UA.det * LamA.det * UAᵀ.det := by rw [det_mul, det_mul]
      _ = (UAᵀ.det * UA.det) * LamA.det := by ring
      _ = (UAᵀ * UA).det * LamA.det := by rw [← det_mul]
      _ = LamA.det := by rw [hUA, det_one, one_mul]
  have hLamDet : IsUnit LamA.det := hdetEq ▸ hA
  exact ⟨UA, LamA, hUA, ⟨lamA, rfl⟩, hDecomp, hLamDet,
    nystromSampleCols_rangeProj_eq hW e hDecomp hUA hLamDet⟩

end Proposition1

/-! ### 4. Remark 1 and Section 5.1 Frobenius Error Comparison -/

section Remark1AndFrobeniusError

/-- Orthogonal projection `H^k = W^k * (W^k)⁺ * W` of `W` onto the column space
of `nystromSampleCols W e`. -/
@[expose] noncomputable def sampleColProj {n k m : Type*} [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) : Matrix n n ℝ :=
  colSpaceProj (nystromSampleCols W e) W

/-- Definitional formula for `sampleColProj`. -/
theorem sampleColProj_def {n k m : Type*} [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) :
    sampleColProj W e = colSpaceProj (nystromSampleCols W e) W := rfl

/-- Range-projector expansion of `sampleColProj`. -/
theorem sampleColProj_eq_rangeProj_mul {n k m : Type*} [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) :
    sampleColProj W e = rangeProj (nystromSampleCols W e) * W := by
  rw [sampleColProj_def, colSpaceProj_eq_rangeProj_mul]

/-- Entrywise expansion of `sampleColProj`. -/
@[simp, grind =]
theorem sampleColProj_apply {n k m : Type*} [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) (i j : n) :
    sampleColProj W e i j =
      ∑ l : n, (nystromSampleCols W e * (nystromSampleCols W e).pinv) i l * W l j := by
  rw [sampleColProj_def, colSpaceProj_apply]

/-- `sampleColProj` vanishes on the zero matrix. -/
@[simp, grind =]
theorem sampleColProj_zero {n k m : Type*} [Fintype n] [Fintype k] (e : k ⊕ m ≃ n) :
    sampleColProj (0 : Matrix n n ℝ) e = 0 := by
  rw [sampleColProj_def, colSpaceProj_zero_right]

/-- The matrix rank of `sampleColProj W e` is at most `Fintype.card k`. -/
theorem rank_sampleColProj_le {n k m : Type*} [Fintype n] [Fintype k]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) :
    (sampleColProj W e).rank ≤ Fintype.card k :=
  rank_colSpaceProj_le _ _

/-- **Remark 1**: the orthogonal projection `sampleColProj W e` (`H^k`) onto the
sampled columns coincides with the Nyström projection
`nystromProj W e (nystromApproxEigen B UA LamA)` (`F^k`). -/
theorem sampleColProj_eq_nystromProj {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n] [DecidableEq k]
    {W : Matrix n n ℝ} (hW : W.IsSymm) (e : k ⊕ m ≃ n)
    {UA LamA : Matrix k k ℝ}
    (hA : W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = UA * LamA * UAᵀ)
    (hUA : UAᵀ * UA = 1) (hLam : IsUnit LamA.det) :
    sampleColProj W e =
      nystromProj W e (nystromApproxEigen (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) UA LamA) := by
  rw [sampleColProj_eq_rangeProj_mul, nystromProj_eq_rangeProj_mul,
    nystromSampleCols_rangeProj_eq hW e hA hUA hLam]

private lemma pinv_transpose_mul_eq_of_permMatrix {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n]
    (e : k ⊕ m ≃ n) (N : Matrix (k ⊕ m) k ℝ) :
    ((permMatrix e)ᵀ * N).pinv = N.pinv * permMatrix e := by
  classical
  have hPPt : permMatrix e * (permMatrix e)ᵀ = 1 := permMatrix_mul_transpose e
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc ((permMatrix e)ᵀ * N) * (N.pinv * permMatrix e) * ((permMatrix e)ᵀ * N)
        = (permMatrix e)ᵀ * N * N.pinv * (permMatrix e * (permMatrix e)ᵀ) * N := by
            simp only [Matrix.mul_assoc]
      _ = (permMatrix e)ᵀ * (N * N.pinv * N) := by
            rw [hPPt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (permMatrix e)ᵀ * N := by rw [mul_pinv_mul_self]
  · calc (N.pinv * permMatrix e) * ((permMatrix e)ᵀ * N) * (N.pinv * permMatrix e)
        = N.pinv * (permMatrix e * (permMatrix e)ᵀ) * N * N.pinv * permMatrix e := by
            simp only [Matrix.mul_assoc]
      _ = (N.pinv * N * N.pinv) * permMatrix e := by rw [hPPt, Matrix.mul_one]
      _ = N.pinv * permMatrix e := by rw [pinv_mul_self_mul_pinv]
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    have hsymm : (N * N.pinv)ᵀ = N * N.pinv := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv N).eq
    calc (((permMatrix e)ᵀ * N) * (N.pinv * permMatrix e))ᵀ
        = ((permMatrix e)ᵀ * (N * N.pinv) * permMatrix e)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (permMatrix e)ᵀ * (N * N.pinv)ᵀ * permMatrix e := by
            rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = (permMatrix e)ᵀ * (N * N.pinv) * permMatrix e := by rw [hsymm]
      _ = ((permMatrix e)ᵀ * N) * (N.pinv * permMatrix e) := by simp only [Matrix.mul_assoc]
  · have hGM : (N.pinv * permMatrix e) * ((permMatrix e)ᵀ * N) = N.pinv * N := by
      calc (N.pinv * permMatrix e) * ((permMatrix e)ᵀ * N)
          = N.pinv * (permMatrix e * (permMatrix e)ᵀ) * N := by simp only [Matrix.mul_assoc]
        _ = N.pinv * N := by rw [hPPt, Matrix.mul_one]
    rw [hGM]
    exact isHermitian_pinv_mul N

/-- Permuted-block expansion of `nystromProj`:
`nystromProj W e Nk = (permMatrix e)ᵀ * rangeProj Nk * permutedMatrix W e * permMatrix e`. -/
theorem nystromProj_eq_transpose_mul_rangeProj_mul_permutedMatrix {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) (Nk : Matrix (k ⊕ m) k ℝ) :
    nystromProj W e Nk =
      (permMatrix e)ᵀ * rangeProj Nk * permutedMatrix W e * permMatrix e := by
  rw [nystromProj_eq_rangeProj_mul, rangeProj_def, rangeProj_def,
    pinv_transpose_mul_eq_of_permMatrix e Nk, permutedMatrix_def]
  calc ((permMatrix e)ᵀ * Nk) * (Nk.pinv * permMatrix e) * W
      = (permMatrix e)ᵀ * (Nk * Nk.pinv) * (permMatrix e * W * (1 : Matrix n n ℝ)) := by
          simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = (permMatrix e)ᵀ * (Nk * Nk.pinv) *
          (permMatrix e * W * ((permMatrix e)ᵀ * permMatrix e)) := by
          rw [permMatrix_transpose_mul]
    _ = (permMatrix e)ᵀ * (Nk * Nk.pinv) * (permMatrix e * W * (permMatrix e)ᵀ) * permMatrix e := by
          simp only [Matrix.mul_assoc]

/-- Fixed-point identity for the Nyström approximation under its column-space range projector. -/
theorem rangeProj_transpose_mul_nystromPermApprox {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n]
    (e : k ⊕ m ≃ n) (Nk : Matrix (k ⊕ m) k ℝ) (LamA : Matrix k k ℝ) :
    rangeProj ((permMatrix e)ᵀ * Nk) *
        ((permMatrix e)ᵀ * nystromPermApprox Nk LamA * permMatrix e) =
      (permMatrix e)ᵀ * nystromPermApprox Nk LamA * permMatrix e := by
  calc rangeProj ((permMatrix e)ᵀ * Nk) *
          ((permMatrix e)ᵀ * nystromPermApprox Nk LamA * permMatrix e)
      = (rangeProj ((permMatrix e)ᵀ * Nk) * ((permMatrix e)ᵀ * Nk)) *
          (LamA * Nkᵀ * permMatrix e) := by
          rw [nystromPermApprox_def]
          simp only [Matrix.mul_assoc]
    _ = ((permMatrix e)ᵀ * Nk) * (LamA * Nkᵀ * permMatrix e) := by
          rw [rangeProj_mul_eq_self]
    _ = (permMatrix e)ᵀ * nystromPermApprox Nk LamA * permMatrix e := by
          rw [nystromPermApprox_def]
          simp only [Matrix.mul_assoc]

/-- **Section 5.1 Frobenius error equality (, line 634)**:
`frobeniusAbsError W (sampleColProj W e) =
frobeniusAbsError W (nystromProj W e (nystromApproxEigen B UA LamA))`. -/
theorem frobeniusAbsError_sampleColProj_eq_nystromProj {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n] [DecidableEq k]
    {W : Matrix n n ℝ} (hW : W.IsSymm) (e : k ⊕ m ≃ n)
    {UA LamA : Matrix k k ℝ}
    (hA : W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = UA * LamA * UAᵀ)
    (hUA : UAᵀ * UA = 1) (hLam : IsUnit LamA.det) :
    frobeniusAbsError W (sampleColProj W e) =
      frobeniusAbsError W
        (nystromProj W e (nystromApproxEigen (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) UA LamA))
          := by
  rw [sampleColProj_eq_nystromProj hW e hA hUA hLam]

/-- **Eckart–Young comparison against sampled-column projection**:
`frobeniusAbsError W (W.truncatedSVD (Fintype.card k)) ≤
  frobeniusAbsError W (sampleColProj W e)`. -/
theorem frobeniusAbsError_truncatedSVD_le_sampleColProj {n k m : Type*}
    [Fintype n] [Fintype k] [DecidableEq n]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n) :
    frobeniusAbsError W (W.truncatedSVD (Fintype.card k)) ≤
      frobeniusAbsError W (sampleColProj W e) :=
  frobeniusAbsError_truncatedSVD_le_of_rank_le W (rank_sampleColProj_le W e)

/-- **Section 5.1 Eckart–Young comparison against Nyström projection**:
`frobeniusAbsError W (W.truncatedSVD (Fintype.card k)) ≤
frobeniusAbsError W (nystromProj W e (nystromApproxEigen B UA LamA))`. -/
theorem frobeniusAbsError_truncatedSVD_le_nystromProj {n k m : Type*}
    [Fintype n] [Fintype k] [Fintype m] [DecidableEq n] [DecidableEq k]
    (W : Matrix n n ℝ) (e : k ⊕ m ≃ n)
    (B : Matrix k m ℝ) (UA LamA : Matrix k k ℝ) :
    frobeniusAbsError W (W.truncatedSVD (Fintype.card k)) ≤
      frobeniusAbsError W (nystromProj W e (nystromApproxEigen B UA LamA)) :=
  frobeniusAbsError_truncatedSVD_le_of_rank_le W (rank_nystromProj_le W e _)

end Remark1AndFrobeniusError

/-! ### 5. Concrete Non-Vacuity Witness on `Fin 3` -/

section ConcreteWitness

private def witnessEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3 where
  toFun
    | Sum.inl _ => 1
    | Sum.inr 0 => 0
    | Sum.inr 1 => 2
  invFun
    | 0 => Sum.inr 0
    | 1 => Sum.inl 0
    | 2 => Sum.inr 1
  left_inv x := by
    rcases x with i | j
    · fin_cases i; rfl
    · fin_cases j <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- **Concrete `3 × 3` Nyström non-vacuity witness**: for the symmetric positive definite matrix
`W = Matrix.of ![![5, 2, 1], ![2, 4, 0], ![1, 0, 3]]` and index partition
`Fin 1 ⊕ Fin 2 ≃ Fin 3` selecting the middle column, all hypotheses and conclusions of
Proposition 1, Remark 1, and the Schur-complement / `Matrix.nystromApprox` bridge hold
nontrivially. -/
theorem exists_nystrom_witness_fin_three :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 1 ⊕ Fin 2 ≃ Fin 3)
      (UA LamA : Matrix (Fin 1) (Fin 1) ℝ),
      let A := W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
      let B := W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
      let C := W.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
      W.PosDef ∧ W.IsSymm ∧ IsUnit A.det ∧
      permutedMatrix W e = Matrix.fromBlocks A B Bᵀ C ∧
      A = UA * LamA * UAᵀ ∧ UAᵀ * UA = 1 ∧ IsUnit LamA.det ∧ LamA.IsSymm ∧
      rangeProj (nystromSampleCols W e) =
        rangeProj ((permMatrix e)ᵀ * nystromApproxEigen B UA LamA) ∧
      sampleColProj W e = nystromProj W e (nystromApproxEigen B UA LamA) ∧
      frobeniusAbsError W (sampleColProj W e) =
        frobeniusAbsError W (nystromProj W e (nystromApproxEigen B UA LamA)) ∧
      nystromPermApprox (nystromApproxEigen B UA LamA) LamA =
        Matrix.fromBlocks A B Bᵀ (Bᵀ * A⁻¹ * B) ∧
      (permMatrix e)ᵀ * nystromPermApprox (nystromApproxEigen B UA LamA) LamA * permMatrix e =
        W.nystromApprox (e ∘ Sum.inl) ∧
      nystromPermApprox (nystromApproxEigen B UA LamA) LamA ≠ permutedMatrix W e ∧
      rangeProj (nystromSampleCols W e) ≠ 0 := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![5, 2, 1], ![2, 4, 0], ![1, 0, 3]]
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := witnessEquiv
  let UA : Matrix (Fin 1) (Fin 1) ℝ := 1
  let LamA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![4]]
  have hW_herm : W.IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [W]
  have hW_symm : W.IsSymm := hW_herm.isSymm
  have hW_pos : W.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hW_herm fun x hx ↦ ?_
    rw [star_trivial]
    have hquad :
        dotProduct x (W *ᵥ x) =
          (2 * x 0 + x 1) ^ 2 + (x 0 + x 2) ^ 2 + 3 * (x 1) ^ 2 + 2 * (x 2) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_three, W]
      ring
    rw [hquad]
    by_contra hle
    push Not at hle
    have hx1 : x 1 = 0 := by
      nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 2)]
    have hx2 : x 2 = 0 := by
      nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := by
      have hsq : (x 0 + x 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 1), sq_nonneg (x 2)]
      rw [hx2, add_zero] at hsq
      exact sq_eq_zero_iff.mp hsq
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hA_eq : W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = Matrix.of ![![4]] := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hAdet : IsUnit (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det := by
    rw [hA_eq, det_fin_one]
    norm_num
  have hWp :
      permutedMatrix W e =
        Matrix.fromBlocks
          (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
          (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr))
          (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr))ᵀ
          (W.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) :=
    permutedMatrix_eq_fromBlocks hW_symm e
  have hA : W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = UA * LamA * UAᵀ := by
    simp [UA, transpose_one, hA_eq]
    rfl
  have hUA : UAᵀ * UA = 1 := by
    simp [UA]
  have hLam : IsUnit LamA.det := by
    rw [det_fin_one]
    dsimp [LamA]
    norm_num
  have hLamSymm : LamA.IsSymm := by
    ext i j
    fin_cases i; fin_cases j; rfl
  have hproj := nystromSampleCols_rangeProj_eq hW_symm e hA hUA hLam
  have hHk := sampleColProj_eq_nystromProj hW_symm e hA hUA hLam
  have hErr := frobeniusAbsError_sampleColProj_eq_nystromProj hW_symm e hA hUA hLam
  have hWponda := nystromPermApprox_eq_fromBlocks
    (B := W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) hA hUA hLam hLamSymm
  have hCross := transpose_mul_nystromPermApprox_mul_eq_nystromApprox hW_symm e hA hUA hLam
  have hne_Wp :
      nystromPermApprox
          (nystromApproxEigen (W.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) UA LamA) LamA ≠
        permutedMatrix W e := by
    intro heq
    have h22 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ ↦
      M (Sum.inr 0) (Sum.inr 0)) (hWponda.symm.trans (heq.trans hWp))
    simp [W, e, witnessEquiv, Matrix.mul_apply] at h22
    norm_num at h22
  have hne_proj : rangeProj (nystromSampleCols W e) ≠ 0 := by
    intro h0
    have hfix := congrArg (· * nystromSampleCols W e) h0
    rw [rangeProj_mul_eq_self, Matrix.zero_mul] at hfix
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 1) ℝ ↦ M 1 0) hfix
    simp [W, e, witnessEquiv] at h10
  exact ⟨W, e, UA, LamA, hW_pos, hW_symm, hAdet, hWp, hA, hUA, hLam, hLamSymm,
    hproj, hHk, hErr, hWponda, hCross, hne_Wp, hne_proj⟩

end ConcreteWitness

end Papers.arxiv_2012_00478
