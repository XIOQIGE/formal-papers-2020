module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Frank de Hoog, "Low rank
   approximation of positive semi-definite symmetric matrices using Gaussian elimination and
   volume sampling", arXiv:2011.14626, https://arxiv.org/abs/2011.14626. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Papers.arxiv_2011_14626.Defs

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Volume-Sampling CUR Approximation and Expected Nuclear-Norm Error

Section 1 and Section 2 structural and probabilistic results for volume-sampling CUR low-rank
approximation of real symmetric positive semidefinite matrices (`arXiv:2011.14626v1`,
`arXiv:2011.14626`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.14626».permMatrix_transpose_mul_self`,
  `Papers.«arxiv-2011.14626».permMatrix_mul_transpose_self`: Orthogonality of permutation
  matrices `ω.permMatrix ℝ`.
* `Papers.«arxiv-2011.14626».permConj_eq_reindex_fromBlocks`,
  `Papers.«arxiv-2011.14626».eq_permMatrix_mul_fromBlocks`: Block decomposition of `M(ω)` and `M`
  into `blockA`, `blockB`, and `blockC`.
* `Papers.«arxiv-2011.14626».curApprox_rank_eq`,
  `Papers.«arxiv-2011.14626».nuclearNorm_curApprox_sub_eq`: Exact rank `k` of `curApprox k M ω`
  when `(blockA hk M ω).det ≠ 0` and equality of the nuclear-norm error `(curApprox k M ω - M)`
  with the Schur-complement nuclear norm.
* `Papers.«arxiv-2011.14626».det_fromBlocks_col_row_eq_zero`: Vanishing determinant of a
  positive semidefinite matrix bordered by a single column/row around a singular leading block.
* `Papers.«arxiv-2011.14626».sum_det_blockA_eq`,
  `Papers.«arxiv-2011.14626».principalMinorSum_pos_iff_le_rank`,
  `Papers.«arxiv-2011.14626».sum_volSampleProb_eq_one`,
  `Papers.«arxiv-2011.14626».volSampleProb_eq_zero_iff_det_eq_zero`: Principal-minor counting
  identity `∑_ω det A(ω) = k!(n - k)! c_k(M)` and probability-measure properties of volume
  sampling for `k ≤ M.rank`.
* `Papers.«arxiv-2011.14626».expectedCurError_eq_mul_principalMinorSum_div`: Exact formula
  `expectedCurError k M = (k + 1) * M.principalMinorSum (k + 1) / M.principalMinorSum k` for the
  expected nuclear-norm error of volume-sampling CUR approximation.

## Source correspondence

* `main.tex` (`arXiv:2011.14626v1`), Section 1 (Eqs. (2)–(3)) and Section 2 (Eqs. (6)–(7),
  Theorem 1 / Eq. (8), Lemma 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14626

open Matrix BigOperators

private theorem isHermitian_apply {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (i j : Fin n) : M i j = M j i := by
  simpa using congr_fun (congr_fun hM j) i

/-! ### Permutation-matrix orthogonality and block reconstruction -/

/-- The permutation matrix `ω.permMatrix ℝ` has orthonormal columns: `P_ωᵀ * P_ω = 1`. -/
theorem permMatrix_transpose_mul_self {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    (ω.permMatrix ℝ)ᵀ * ω.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- The permutation matrix `ω.permMatrix ℝ` has orthonormal rows: `P_ω * P_ωᵀ = 1`. -/
theorem permMatrix_mul_transpose_self {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.permMatrix ℝ * (ω.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Conjugating a symmetric matrix `M` by `ω.permMatrix ℝ` preserves symmetry (`IsHermitian`). -/
theorem permConj_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (ω : Equiv.Perm (Fin n)) : (permConj M ω).IsHermitian := by
  rw [permConj_eq_submatrix]; exact hM.submatrix ω

/-- Conjugating a positive semidefinite matrix `M` by `ω.permMatrix ℝ` preserves positive
semidefiniteness. -/
theorem permConj_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (ω : Equiv.Perm (Fin n)) : (permConj M ω).PosSemidef := by
  rw [permConj_eq_submatrix]; exact hM.submatrix ω

/-- The leading `k × k` block `blockA hk M ω` of a symmetric matrix `M` is symmetric. -/
theorem blockA_isHermitian {n k : ℕ} (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (ω : Equiv.Perm (Fin n)) : (blockA hk M ω).IsHermitian := by
  rw [blockA_def]; exact (permConj_isHermitian hM ω).submatrix _

/-- The leading `k × k` block `blockA hk M ω` of a positive semidefinite matrix `M` is positive
semidefinite. -/
theorem blockA_posSemidef {n k : ℕ} (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (ω : Equiv.Perm (Fin n)) : (blockA hk M ω).PosSemidef := by
  rw [blockA_def]; exact (permConj_posSemidef hM ω).submatrix _

/-- For a positive semidefinite matrix `M`, every leading minor `(blockA hk M ω).det` is
nonnegative. -/
theorem det_blockA_nonneg {n k : ℕ} (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (ω : Equiv.Perm (Fin n)) : 0 ≤ (blockA hk M ω).det :=
  (blockA_posSemidef hk hM ω).det_nonneg

/-- For a symmetric matrix `M` and `k ≤ n`, `permConj M ω` decomposes into the `2 × 2` block
matrix `[blockA, blockBᵀ; blockB, blockC]` along `finSumSplit hk`. -/
theorem permConj_eq_reindex_fromBlocks {n k : ℕ} (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (ω : Equiv.Perm (Fin n)) :
    permConj M ω = Matrix.reindex (finSumSplit hk) (finSumSplit hk)
      (Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ (blockB hk M ω) (blockC hk M ω)) := by
  ext i j
  obtain ⟨a, rfl⟩ := (finSumSplit hk).surjective i
  obtain ⟨b, rfl⟩ := (finSumSplit hk).surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  · simp
  · simp only [finSumSplit_inl, finSumSplit_inr, permConj_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.transpose_apply, blockB_apply]
    exact isHermitian_apply hM _ _
  · simp
  · simp

/-- Block representation `M = P_ωᵀ * [blockA, blockBᵀ; blockB, blockC] * P_ω` of a symmetric
matrix `M` along `finSumSplit hk`. -/
theorem eq_permMatrix_mul_fromBlocks {n k : ℕ} (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (ω : Equiv.Perm (Fin n)) :
    M = (ω.permMatrix ℝ)ᵀ * Matrix.reindex (finSumSplit hk) (finSumSplit hk)
      (Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ (blockB hk M ω) (blockC hk M ω)) *
      ω.permMatrix ℝ := by
  rw [← permConj_eq_reindex_fromBlocks hk hM ω, permConj_def]
  calc M = ((ω.permMatrix ℝ)ᵀ * ω.permMatrix ℝ) * M * ((ω.permMatrix ℝ)ᵀ * ω.permMatrix ℝ) := by
        rw [permMatrix_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
    _ = (ω.permMatrix ℝ)ᵀ * (ω.permMatrix ℝ * M * (ω.permMatrix ℝ)ᵀ) * ω.permMatrix ℝ := by
        simp [Matrix.mul_assoc]

/-! ### Rank and nuclear-norm error congruence of the CUR approximation -/

private theorem conj_permMatrix_reindex_eq_submatrix {n k : ℕ} (hk : k ≤ n)
    (ω : Equiv.Perm (Fin n)) (Z : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℝ) :
    (ω.permMatrix ℝ)ᵀ * Matrix.reindex (finSumSplit hk) (finSumSplit hk) Z * ω.permMatrix ℝ =
      Z.submatrix (ω⁻¹.trans (finSumSplit hk).symm) (ω⁻¹.trans (finSumSplit hk).symm) := by
  have heq : (ω.permMatrix ℝ)ᵀ * Matrix.reindex (finSumSplit hk) (finSumSplit hk) Z *
      ω.permMatrix ℝ = permConj (Matrix.reindex (finSumSplit hk) (finSumSplit hk) Z) ω⁻¹ := by
    rw [permConj_def, Matrix.transpose_permMatrix, Matrix.transpose_permMatrix, inv_inv]
  rw [heq]; ext i j; simp

/-- Symmetry (`IsHermitian`) of the CUR approximation `curApprox k M ω` for symmetric `M`. -/
theorem curApprox_isHermitian {n : ℕ} (k : ℕ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (ω : Equiv.Perm (Fin n)) : (curApprox k M ω).IsHermitian := by
  rw [curApprox_def]
  split_ifs with hk
  · rw [conj_permMatrix_reindex_eq_submatrix hk ω]
    refine Matrix.IsHermitian.submatrix ?_ _
    change (Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ (blockB hk M ω)
      (blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ))ᵀ = _
    have hA : (blockA hk M ω)ᵀ = blockA hk M ω := blockA_isHermitian hk hM ω
    have hAinv : ((blockA hk M ω)⁻¹)ᵀ = (blockA hk M ω)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hA]
    simp [Matrix.fromBlocks_transpose, Matrix.transpose_mul, Matrix.mul_assoc, hA, hAinv]
  · exact hM

/-- When `k ≤ n` and `blockA hk M ω` is nonsingular, `curApprox k M ω` has rank at most `k`. -/
theorem curApprox_rank_le {n k : ℕ} (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    {ω : Equiv.Perm (Fin n)} (hdet : (blockA hk M ω).det ≠ 0) :
    (curApprox k M ω).rank ≤ k := by
  rw [curApprox_of_le hk M ω, conj_permMatrix_reindex_eq_submatrix hk ω, Matrix.rank_submatrix]
  let L : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) ℝ := Matrix.of fun r j ↦ Sum.elim
    (fun i ↦ (1 : Matrix (Fin k) (Fin k) ℝ) i j) (fun i ↦ (blockB hk M ω * (blockA hk M ω)⁻¹) i j) r
  let R : Matrix (Fin k) (Fin k ⊕ Fin (n - k)) ℝ := Matrix.of fun i c ↦ Sum.elim
    (fun j ↦ blockA hk M ω i j) (fun j ↦ (blockB hk M ω)ᵀ i j) c
  have hinv : (blockA hk M ω)⁻¹ * blockA hk M ω = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hfac : Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ (blockB hk M ω)
      (blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ) = L * R := by
    ext r c
    rcases r with i | i <;> rcases c with j | j
    · change blockA hk M ω i j = ((1 : Matrix (Fin k) (Fin k) ℝ) * blockA hk M ω) i j
      rw [Matrix.one_mul]
    · change (blockB hk M ω)ᵀ i j = ((1 : Matrix (Fin k) (Fin k) ℝ) * (blockB hk M ω)ᵀ) i j
      rw [Matrix.one_mul]
    · change blockB hk M ω i j = (blockB hk M ω * (blockA hk M ω)⁻¹ * blockA hk M ω) i j
      rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    · rfl
  rw [hfac]
  exact (Matrix.rank_mul_le_left L R).trans
    ((Matrix.rank_le_card_width L).trans (Fintype.card_fin k).le)

/-- When `k ≤ n` and `blockA hk M ω` is nonsingular, `curApprox k M ω` has rank equal to `k`. -/
theorem curApprox_rank_eq {n k : ℕ} (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    {ω : Equiv.Perm (Fin n)} (hdet : (blockA hk M ω).det ≠ 0) :
    (curApprox k M ω).rank = k := by
  refine le_antisymm (curApprox_rank_le hk hdet) ?_
  rw [curApprox_of_le hk M ω, conj_permMatrix_reindex_eq_submatrix hk ω, Matrix.rank_submatrix]
  have hunit : IsUnit (blockA hk M ω) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hArank : (blockA hk M ω).rank = k := by
    simpa using Matrix.rank_of_isUnit (blockA hk M ω) hunit
  have hsub : blockA hk M ω =
      (Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ (blockB hk M ω)
        (blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ)).submatrix Sum.inl Sum.inl := by
    ext; rfl
  calc k = (blockA hk M ω).rank := hArank.symm
    _ ≤ _ := by rw [hsub]; exact Matrix.rank_submatrix_le _ Sum.inl Sum.inl

/-- For a symmetric matrix `M` and `k ≤ n`, the nuclear-norm error `(curApprox k M ω - M)` equals
the nuclear norm of the Schur complement `blockC - blockB * blockA⁻¹ * blockBᵀ`. -/
theorem nuclearNorm_curApprox_sub_eq {n k : ℕ} (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (ω : Equiv.Perm (Fin n)) :
    (curApprox k M ω - M).nuclearNorm =
      (blockC hk M ω - blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ).nuclearNorm := by
  let S : Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
    blockC hk M ω - blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ
  let J : Matrix (Fin n) (Fin (n - k)) ℝ :=
    Matrix.of fun i j ↦ if i = ⟨k + j, by omega⟩ then 1 else 0
  let W : Matrix (Fin n) (Fin (n - k)) ℝ := (ω.permMatrix ℝ)ᵀ * J
  have hinr : ∀ x y : Fin (n - k), (⟨k + x, by omega⟩ : Fin n) = ⟨k + y, by omega⟩ ↔ x = y := by
    intro x y; simp [Fin.ext_iff]
  have hinl : ∀ (i : Fin k) (x : Fin (n - k)), Fin.castLE hk i ≠ ⟨k + x, by omega⟩ := by
    intro i x h; have hv := congr_arg Fin.val h; dsimp at hv; omega
  have hJ : Jᵀ * J = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hinr]
  have hW : Wᵀ * W = 1 := by
    calc Wᵀ * W = Jᵀ * (ω.permMatrix ℝ * (ω.permMatrix ℝ)ᵀ) * J := by
          simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [permMatrix_mul_transpose_self, Matrix.mul_one, hJ]
  have hJSJ : Matrix.reindex (finSumSplit hk) (finSumSplit hk)
      (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 0 0 S) = J * S * Jᵀ := by
    ext a b
    obtain ⟨a', rfl⟩ := (finSumSplit hk).surjective a
    obtain ⟨b', rfl⟩ := (finSumSplit hk).surjective b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply]
    rcases a' with i | i <;> rcases b' with j | j
    · simp only [finSumSplit_inl, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, hinl, ↓reduceIte,
        zero_mul, Finset.sum_const_zero]
    · simp only [finSumSplit_inl, finSumSplit_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        hinl, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · simp only [finSumSplit_inr, finSumSplit_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        hinl, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · simp only [finSumSplit_inr, Matrix.fromBlocks_apply₂₂, hinr, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdiff : M - curApprox k M ω = W * S * Wᵀ := by
    have hMblock := eq_permMatrix_mul_fromBlocks hk hM ω
    rw [curApprox_of_le hk M ω]
    calc M - _
        = (ω.permMatrix ℝ)ᵀ * (Matrix.reindex (finSumSplit hk) (finSumSplit hk)
            (Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ
              (blockB hk M ω) (blockC hk M ω)) -
          Matrix.reindex (finSumSplit hk) (finSumSplit hk)
            (Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ (blockB hk M ω)
              (blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ))) * ω.permMatrix ℝ := by
          rw [mul_sub, sub_mul]; exact congr_arg (· - _) hMblock
      _ = (ω.permMatrix ℝ)ᵀ * Matrix.reindex (finSumSplit hk) (finSumSplit hk)
            (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 0 0 S) * ω.permMatrix ℝ := by
          congr 2; ext a b
          obtain ⟨r, rfl⟩ := (finSumSplit hk).surjective a
          obtain ⟨c, rfl⟩ := (finSumSplit hk).surjective b
          simp only [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply]
          rcases r with i | i <;> rcases c with j | j <;> simp [S]
      _ = W * S * Wᵀ := by rw [hJSJ]; simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.nuclearNorm_neg, neg_sub, hdiff, Matrix.mul_assoc,
    Matrix.nuclearNorm_mul_left_of_transpose_mul_self hW,
    Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hW]

/-! ### Bordered singular positive semidefinite determinant -/

/-- If a symmetric block matrix `[A, b; bᵀ, γ]` bordered by a single column `b` and scalar `γ` is
positive semidefinite and `A.det = 0`, then the determinant of `[A, b; bᵀ, γ]` is zero. -/
theorem det_fromBlocks_col_row_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {b : m → ℝ} {γ : ℝ}
    (hpsd : (Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) b)
      (Matrix.replicateRow (Fin 1) b) (Matrix.of fun _ _ : Fin 1 ↦ γ)).PosSemidef)
    (hdet : A.det = 0) :
    (Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) b)
      (Matrix.replicateRow (Fin 1) b) (Matrix.of fun _ _ : Fin 1 ↦ γ)).det = 0 := by
  obtain ⟨x, hx_ne, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let B := Matrix.fromBlocks A (Matrix.replicateCol (Fin 1) b)
    (Matrix.replicateRow (Fin 1) b) (Matrix.of fun _ _ : Fin 1 ↦ γ)
  have hquad : ∀ η : ℝ, 0 ≤ 2 * η * (x ⬝ᵥ b) + η ^ 2 * γ := by
    intro η
    let v : m ⊕ Fin 1 → ℝ := Sum.elim x (fun _ ↦ η)
    have hv := hpsd.dotProduct_mulVec_nonneg v
    have hmul : B *ᵥ v = Sum.elim (fun i ↦ b i * η) (fun _ ↦ b ⬝ᵥ x + γ * η) := by
      rw [Matrix.fromBlocks_mulVec]
      simp only [v, Sum.elim_comp_inl, Sum.elim_comp_inr, hAx, zero_add]
      ext r; rcases r with i | ⟨_, _⟩ <;> simp [Matrix.mulVec, dotProduct]
    rw [star_trivial, hmul] at hv
    simp only [v, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fin.sum_univ_one] at hv
    have hd1 : (∑ i : m, x i * (b i * η)) = η * (∑ i : m, x i * b i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hd2 : (∑ i : m, b i * x i) = ∑ i : m, x i * b i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hd1, hd2] at hv
    change 0 ≤ 2 * η * (∑ i : m, x i * b i) + η ^ 2 * γ
    linarith
  have hxb : x ⬝ᵥ b = 0 := by
    set d := x ⬝ᵥ b
    by_cases hγ : γ ≤ 0
    · have h1 := hquad (-d)
      have h2 : d ^ 2 * γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hγ
      nlinarith [sq_nonneg d]
    · push Not at hγ
      have h1 := hquad (-d / γ)
      have h2 : 2 * (-d / γ) * d + (-d / γ) ^ 2 * γ = -(d ^ 2) / γ := by field_simp; ring
      rw [h2] at h1
      have h3 : 0 ≤ -(d ^ 2) / γ * γ := mul_nonneg h1 hγ.le
      rw [div_mul_cancel₀ _ hγ.ne'] at h3
      nlinarith [sq_nonneg d]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨Sum.elim x 0, ?_, ?_⟩
  · intro h0; apply hx_ne; ext i; exact congr_fun h0 (Sum.inl i)
  · rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hAx, Matrix.mulVec_zero, add_zero]
    ext r; rcases r with i | ⟨_, _⟩
    · rfl
    · simp [Matrix.mulVec, dotProduct_comm b x, hxb]

/-! ### Principal-minor counting and volume-sampling probability distribution -/

private def firstCols {n k : ℕ} (hk : k ≤ n) (ω : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.map ⟨fun i : Fin k ↦ ω (Fin.castLE hk i), ω.injective.comp (Fin.castLE_injective hk)⟩

private theorem firstCols_mem_powersetCard {n k : ℕ} (hk : k ≤ n) (ω : Equiv.Perm (Fin n)) :
    firstCols hk ω ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
  simp [firstCols, Finset.mem_powersetCard]

private theorem det_blockA_eq_principalMinor {n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (ω : Equiv.Perm (Fin n)) :
    (blockA hk M ω).det = M.principalMinor (firstCols hk ω) := by
  let s := firstCols hk ω
  let f : Fin k → s := fun i ↦
    ⟨ω (Fin.castLE hk i), Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j h ↦ Fin.castLE_injective hk (ω.injective (congr_arg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩; rcases Finset.mem_map.mp hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  let e : Fin k ≃ s := Equiv.ofBijective f hf_bij
  have hsub : blockA hk M ω =
      (M.submatrix (Subtype.val : s → Fin n) Subtype.val).submatrix e e := by
    ext i j; simp [e, f]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.principalMinor_def]

private theorem card_filter_firstCols_eq {n k : ℕ} (hk : k ≤ n) {s : Finset (Fin n)}
    (hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ firstCols hk ω = s)).card =
      k.factorial * (n - k).factorial := by
  have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  have hcs : Fintype.card {x : Fin n // x ∈ s} = Fintype.card (Fin k) := by
    rw [Fintype.card_coe, hscard, Fintype.card_fin]
  have hcc : Fintype.card {x : Fin n // x ∉ s} = Fintype.card (Fin (n - k)) := by
    have h1 : Fintype.card {x : Fin n // x ∉ s} = (sᶜ : Finset (Fin n)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm)
    rw [h1, Finset.card_compl, Fintype.card_fin, hscard, Fintype.card_fin]
  let es : Fin k ≃ {x : Fin n // x ∈ s} := (Fintype.equivOfCardEq hcs).symm
  let ec : Fin (n - k) ≃ {x : Fin n // x ∉ s} := (Fintype.equivOfCardEq hcc).symm
  let φ : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)) → Equiv.Perm (Fin n) := fun p ↦
    (finSumSplit hk).symm.trans
      ((Equiv.sumCongr (p.1.trans es) (p.2.trans ec)).trans (Equiv.sumCompl (· ∈ s)))
  have hφ_mem : ∀ p, firstCols hk (φ p) = s := by
    intro p
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_map.mp hy with ⟨i, _, rfl⟩
      have hsymm : (finSumSplit hk).symm (Fin.castLE hk i) = Sum.inl i :=
        (finSumSplit hk).symm_apply_eq.mpr (finSumSplit_inl hk i).symm
      change (Equiv.sumCompl (· ∈ s)) (Equiv.sumCongr (p.1.trans es) (p.2.trans ec)
        ((finSumSplit hk).symm (Fin.castLE hk i))) ∈ s
      rw [hsymm]
      exact ((p.1.trans es) i).2
    · rw [hscard]; simp [firstCols]
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hsum : Equiv.sumCongr (p.1.trans es) (p.2.trans ec) =
        Equiv.sumCongr (q.1.trans es) (q.2.trans ec) := by
      ext x
      have hx := Equiv.congr_fun hpq (finSumSplit hk x)
      simpa [φ] using (Equiv.sumCompl (· ∈ s)).injective hx
    refine Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun i ↦ ?_)
    · have hi := Equiv.congr_fun hsum (Sum.inl i)
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq, Equiv.trans_apply] at hi
      exact es.injective hi
    · have hj := Equiv.congr_fun hsum (Sum.inr i)
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq, Equiv.trans_apply] at hj
      exact ec.injective hj
  have hφ_surj : ∀ ω : Equiv.Perm (Fin n), firstCols hk ω = s → ∃ p, φ p = ω := by
    intro ω hω
    have hin : ∀ i : Fin k, ω (Fin.castLE hk i) ∈ s := fun i ↦
      hω ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hout : ∀ j : Fin (n - k), ω ⟨k + j, by omega⟩ ∉ s := by
      intro j hmem
      have hmem' : ω ⟨k + j, by omega⟩ ∈ firstCols hk ω := hω ▸ hmem
      rcases Finset.mem_map.mp hmem' with ⟨i, _, hi⟩
      have hval := congr_arg Fin.val (ω.injective hi); dsimp at hval; omega
    let f₁ : Fin k → {x : Fin n // x ∈ s} := fun i ↦ ⟨ω (Fin.castLE hk i), hin i⟩
    have hf₁ : Function.Bijective f₁ := (Fintype.bijective_iff_injective_and_card f₁).mpr
      ⟨fun a b h ↦ Fin.castLE_injective hk (ω.injective (congr_arg Subtype.val h)), hcs.symm⟩
    let f₂ : Fin (n - k) → {x : Fin n // x ∉ s} := fun j ↦ ⟨ω ⟨k + j, by omega⟩, hout j⟩
    have hf₂ : Function.Bijective f₂ := (Fintype.bijective_iff_injective_and_card f₂).mpr
      ⟨fun a b h ↦ by
        have hv := congr_arg Fin.val (ω.injective (congr_arg Subtype.val h))
        dsimp at hv; ext; omega, hcc.symm⟩
    refine ⟨((Equiv.ofBijective f₁ hf₁).trans es.symm,
      (Equiv.ofBijective f₂ hf₂).trans ec.symm), Equiv.ext fun x ↦ ?_⟩
    obtain ⟨r, rfl⟩ := (finSumSplit hk).surjective x
    have hsymm : (finSumSplit hk).symm (finSumSplit hk r) = r := Equiv.symm_apply_apply _ _
    change (Equiv.sumCompl (· ∈ s)) (Equiv.sumCongr
      (((Equiv.ofBijective f₁ hf₁).trans es.symm).trans es)
      (((Equiv.ofBijective f₂ hf₂).trans ec.symm).trans ec)
      ((finSumSplit hk).symm (finSumSplit hk r))) = ω (finSumSplit hk r)
    rw [hsymm]
    rcases r with i | j <;> simp [f₁, f₂]
  have himg : Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ firstCols hk ω = s) =
      Finset.univ.map ⟨φ, hφ_inj⟩ := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨hφ_surj ω, fun ⟨p, hp⟩ ↦ hp ▸ hφ_mem p⟩
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- Summing `(blockA hk M ω).det` over all permutations `ω ∈ Sₙ` yields
`k! (n - k)! * M.principalMinorSum k`. -/
theorem sum_det_blockA_eq {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ ω : Equiv.Perm (Fin n), (blockA hk M ω).det =
      (k.factorial * (n - k).factorial : ℝ) * M.principalMinorSum k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := firstCols hk)
    (t := (Finset.univ : Finset (Fin n)).powersetCard k)
    (fun ω _ ↦ firstCols_mem_powersetCard hk ω), Matrix.principalMinorSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hcongr : ∑ ω ∈ Finset.univ.filter (fun ω ↦ firstCols hk ω = s), (blockA hk M ω).det =
      ∑ _ω ∈ Finset.univ.filter (fun ω ↦ firstCols hk ω = s), M.principalMinor s :=
    Finset.sum_congr rfl fun ω hω ↦ by
      rw [det_blockA_eq_principalMinor, (Finset.mem_filter.mp hω).2]
  rw [hcongr, Finset.sum_const, card_filter_firstCols_eq hk hs, nsmul_eq_mul, Nat.cast_mul]

private theorem principalMinorSum_eq_esymmVec_sortedEigenvalues {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (k : ℕ) :
    M.principalMinorSum k = esymmVec k (sortedEigenvalues hM) := by
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨sortedEigenvectorOrthogonal hM, (sortedEigenvectorOrthogonal hM)ᵀ,
      sortedEigenvectorOrthogonal_mul_transpose_self hM,
      sortedEigenvectorOrthogonal_transpose_mul_self hM⟩
  have hconj : M.principalMinorSum k = (diagonal (sortedEigenvalues hM)).principalMinorSum k := by
    conv_lhs => rw [spectral_decomp_sorted hM]
    exact Matrix.principalMinorSum_units_conj u (diagonal (sortedEigenvalues hM)) k
  rw [hconj, Matrix.principalMinorSum_def, esymmVec_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.principalMinor_def, Matrix.det_submatrix_diagonal _ Subtype.val_injective,
    Finset.prod_coe_sort]

/-- For a positive semidefinite matrix `M`, every order-`k` principal minor sum is nonnegative. -/
theorem principalMinorSum_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (k : ℕ) : 0 ≤ M.principalMinorSum k := by
  rw [Matrix.principalMinorSum_def]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [Matrix.principalMinor_def]
  exact (hM.submatrix (Subtype.val : s → Fin n)).det_nonneg

/-- For a positive semidefinite matrix `M`, `0 < M.principalMinorSum k` holds if and only if
`k ≤ M.rank`. -/
theorem principalMinorSum_pos_iff_le_rank {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (k : ℕ) : 0 < M.principalMinorSum k ↔ k ≤ M.rank := by
  rw [principalMinorSum_eq_esymmVec_sortedEigenvalues hM.1 k, esymmVec_eq_sum_powersetCard]
  have hprod_nn : ∀ s : Finset (Fin n), 0 ≤ ∏ i ∈ s, sortedEigenvalues hM.1 i :=
    fun s ↦ Finset.prod_nonneg fun i _ ↦ sortedEigenvalues_nonneg hM i
  constructor
  · intro hpos
    obtain ⟨s, hs, hspos⟩ := (Finset.sum_pos_iff_of_nonneg fun s _ ↦ hprod_nn s).mp hpos
    have hsub : s ⊆ Finset.univ.filter (fun i : Fin n ↦ sortedEigenvalues hM.1 i ≠ 0) :=
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hz ↦
        hspos.ne' (Finset.prod_eq_zero hi hz)⟩
    rw [rank_eq_card_sortedEigenvalues_ne_zero hM.1, ← (Finset.mem_powersetCard.mp hs).2]
    exact Finset.card_le_card hsub
  · intro hk
    have hk_le : k ≤ n := hk.trans ((Matrix.rank_le_width M).trans (by simp))
    let s : Finset (Fin n) := Finset.univ.map ⟨Fin.castLE hk_le, Fin.castLE_injective hk_le⟩
    have hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
      simp [s, Finset.mem_powersetCard]
    refine Finset.sum_pos' (fun t _ ↦ hprod_nn t) ⟨s, hs, Finset.prod_pos fun i hi ↦ ?_⟩
    rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
    exact (sortedEigenvalues_pos_iff_lt_rank hM (Fin.castLE hk_le j)).mpr (lt_of_lt_of_le j.isLt hk)

private theorem sum_det_blockA_pos {n k : ℕ} (hk_le : k ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hk : k ≤ M.rank) :
    0 < ∑ ξ : Equiv.Perm (Fin n), (blockA hk_le M ξ).det := by
  rw [sum_det_blockA_eq hk_le M]
  exact mul_pos (by positivity) ((principalMinorSum_pos_iff_le_rank hM k).mpr hk)

/-- For a positive semidefinite matrix `M` and `k ≤ M.rank`, there exists a permutation `ω` whose
leading `k × k` block `blockA hk_le M ω` has strictly positive determinant (and hence is
invertible). -/
theorem exists_det_blockA_pos_of_le_rank {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hk : k ≤ M.rank) :
    ∃ (hk_le : k ≤ n) (ω : Equiv.Perm (Fin n)), 0 < (blockA hk_le M ω).det := by
  have hk_le : k ≤ n := hk.trans ((Matrix.rank_le_width M).trans (by simp))
  refine ⟨hk_le, ?_⟩
  have hsum := sum_det_blockA_pos hk_le hM hk
  by_contra hall; push Not at hall
  linarith [Finset.sum_nonpos (s := Finset.univ) fun ω _ ↦ hall ω]

/-- Explicit formula `pₖ(ω) = det A(ω) / (k! (n - k)! cₖ(M))` for `volSampleProb` when `k ≤ n`. -/
theorem volSampleProb_eq_div_principalMinorSum {n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (ω : Equiv.Perm (Fin n)) :
    volSampleProb k M ω =
      (blockA hk M ω).det / ((k.factorial * (n - k).factorial : ℝ) * M.principalMinorSum k) := by
  rw [volSampleProb_of_le hk M ω, sum_det_blockA_eq hk M]

/-- Volume-sampling weights `volSampleProb k M ω` are nonnegative for every positive semidefinite
matrix `M`. -/
theorem volSampleProb_nonneg {n : ℕ} (k : ℕ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (ω : Equiv.Perm (Fin n)) : 0 ≤ volSampleProb k M ω := by
  rw [volSampleProb_def]
  split_ifs with hk
  · exact div_nonneg (det_blockA_nonneg hk hM ω)
      (Finset.sum_nonneg fun ξ _ ↦ det_blockA_nonneg hk hM ξ)
  · exact le_rfl

/-- For a positive semidefinite matrix `M` and `k ≤ M.rank`, the volume-sampling probabilities
`volSampleProb k M ω` sum to `1` over `Sₙ`. -/
theorem sum_volSampleProb_eq_one {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hk : k ≤ M.rank) :
    ∑ ω : Equiv.Perm (Fin n), volSampleProb k M ω = 1 := by
  have hk_le : k ≤ n := hk.trans ((Matrix.rank_le_width M).trans (by simp))
  simp_rw [volSampleProb_of_le hk_le M, ← Finset.sum_div]
  exact div_self (sum_det_blockA_pos hk_le hM hk).ne'

/-- For a positive semidefinite matrix `M` with `k ≤ M.rank` and `hk_le : k ≤ n`, a permutation `ω`
has volume-sampling probability zero if and only if `blockA hk_le M ω` is singular. -/
theorem volSampleProb_eq_zero_iff_det_eq_zero {n k : ℕ} (hk_le : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hk : k ≤ M.rank)
    (ω : Equiv.Perm (Fin n)) :
    volSampleProb k M ω = 0 ↔ (blockA hk_le M ω).det = 0 := by
  rw [volSampleProb_of_le hk_le M ω, div_eq_zero_iff]
  exact or_iff_left (sum_det_blockA_pos hk_le hM hk).ne'

/-! ### Schur-complement trace, double-sum minor identity, and expected CUR error -/

private abbrev borderedBlock {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) (i : Fin (n - k)) : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (blockA hk M ω) (Matrix.replicateCol (Fin 1) (fun j ↦ blockB hk M ω i j))
    (Matrix.replicateRow (Fin 1) (fun j ↦ blockB hk M ω i j))
    (Matrix.of fun _ _ : Fin 1 ↦ blockC hk M ω i i)

/-- When `M` is positive semidefinite and `(blockA hk M ω).det ≠ 0`, the Schur complement
`blockC hk M ω - blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ` is positive semidefinite. -/
theorem schurComplement_posSemidef_of_det_ne_zero {n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {ω : Equiv.Perm (Fin n)}
    (hdet : (blockA hk M ω).det ≠ 0) :
    (blockC hk M ω - blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ).PosSemidef := by
  have hA_pd : (blockA hk M ω).PosDef :=
    (blockA_posSemidef hk hM ω).posDef_iff_det_ne_zero.mpr hdet
  have hfb_psd : (Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ
      ((blockB hk M ω)ᵀ)ᴴ (blockC hk M ω)).PosSemidef := by
    have heq : Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ
        ((blockB hk M ω)ᵀ)ᴴ (blockC hk M ω) =
        (permConj M ω).submatrix (finSumSplit hk) (finSumSplit hk) := by
      rw [permConj_eq_reindex_fromBlocks hk hM.1 ω]; ext; simp
    rw [heq]; exact (permConj_posSemidef hM ω).submatrix (finSumSplit hk)
  simpa using (Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hA_pd
    (blockB hk M ω)ᵀ (blockC hk M ω)).mp hfb_psd

/-- For a positive semidefinite matrix `M` and nonsingular `blockA hk M ω`, the nuclear norm of
`blockC - blockB * blockA⁻¹ * blockBᵀ` equals the sum of `(k + 1) × (k + 1)` bordered determinants
divided by `(blockA hk M ω).det`. -/
theorem nuclearNorm_schurComplement_eq_sum_det_div {n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {ω : Equiv.Perm (Fin n)}
    (hdet : (blockA hk M ω).det ≠ 0) :
    (blockC hk M ω - blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ).nuclearNorm =
      (∑ i : Fin (n - k),
        (Matrix.fromBlocks (blockA hk M ω)
          (Matrix.replicateCol (Fin 1) (fun j ↦ blockB hk M ω i j))
          (Matrix.replicateRow (Fin 1) (fun j ↦ blockB hk M ω i j))
          (Matrix.of fun _ _ : Fin 1 ↦ blockC hk M ω i i)).det) /
        (blockA hk M ω).det := by
  have hpsd := schurComplement_posSemidef_of_det_ne_zero hk hM hdet
  rw [nuclearNorm_posSemidef_eq_trace hpsd, Matrix.trace, eq_div_iff hdet, Finset.sum_mul]
  let _ : Invertible (blockA hk M ω) :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)).invertible
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one, mul_comm]
  congr 1

/-- For every permutation `ω ∈ Sₙ` and positive semidefinite matrix `M`, multiplying
`(blockA hk M ω).det` by the Schur-complement nuclear norm equals the sum of the `(k + 1) × (k + 1)`
bordered determinants, vanishing on both sides when `(blockA hk M ω).det = 0`. -/
theorem det_mul_nuclearNorm_schurComplement_eq {n k : ℕ} (hk : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (ω : Equiv.Perm (Fin n)) :
    (blockA hk M ω).det *
      (blockC hk M ω - blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ).nuclearNorm =
      ∑ i : Fin (n - k),
        (Matrix.fromBlocks (blockA hk M ω)
          (Matrix.replicateCol (Fin 1) (fun j ↦ blockB hk M ω i j))
          (Matrix.replicateRow (Fin 1) (fun j ↦ blockB hk M ω i j))
          (Matrix.of fun _ _ : Fin 1 ↦ blockC hk M ω i i)).det := by
  by_cases hdet : (blockA hk M ω).det = 0
  · rw [hdet, zero_mul]; symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let emb : Fin k ⊕ Fin 1 → Fin n :=
      Sum.elim (fun j ↦ finSumSplit hk (Sum.inl j)) (fun _ ↦ finSumSplit hk (Sum.inr i))
    have hsub : borderedBlock hk M ω i = (permConj M ω).submatrix emb emb := by
      ext a b; rcases a with j₁ | ⟨_, _⟩ <;> rcases b with j₂ | ⟨_, _⟩
      · simp [emb]
      · simp only [borderedBlock, Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply,
          blockB_apply, Matrix.submatrix_apply, emb, Sum.elim_inl, Sum.elim_inr, finSumSplit_inl,
          finSumSplit_inr, permConj_apply]
        exact isHermitian_apply hM.1 _ _
      · simp [emb]
      · simp [emb]
    have hpsd : (borderedBlock hk M ω i).PosSemidef := by
      rw [hsub]; exact (permConj_posSemidef hM ω).submatrix emb
    exact det_fromBlocks_col_row_eq_zero hpsd hdet
  · rw [nuclearNorm_schurComplement_eq_sum_det_div hk hM hdet, mul_div_cancel₀ _ hdet]

/-- Double-sum identity: summing the `(k + 1) × (k + 1)` bordered determinants over all `ω ∈ Sₙ`
and `i : Fin (n - k)` yields `(k + 1)! (n - k)! * M.principalMinorSum (k + 1)`. -/
theorem sum_sum_det_bordered_eq {n k : ℕ} (hk : k ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    ∑ ω : Equiv.Perm (Fin n), ∑ i : Fin (n - k),
      (Matrix.fromBlocks (blockA hk M ω)
        (Matrix.replicateCol (Fin 1) (fun j ↦ blockB hk M ω i j))
        (Matrix.replicateRow (Fin 1) (fun j ↦ blockB hk M ω i j))
        (Matrix.of fun _ _ : Fin 1 ↦ blockC hk M ω i i)).det =
      ((k + 1).factorial * (n - k).factorial : ℝ) * M.principalMinorSum (k + 1) := by
  by_cases hkn : k = n
  · subst hkn
    have hemp : IsEmpty (Fin (k - k)) := by simp
    rw [Matrix.principalMinorSum_eq_zero_of_card_lt M (by simp), mul_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun i _ ↦ hemp.elim i
  · have hk1 : k + 1 ≤ n := by omega
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin (n - k), ∑ ω : Equiv.Perm (Fin n), (borderedBlock hk M ω i).det =
        ((k + 1).factorial * (n - (k + 1)).factorial : ℝ) * M.principalMinorSum (k + 1) := by
      intro i
      let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨k, by omega⟩ ⟨k + i, by omega⟩
      have hτ_lt : ∀ j : Fin k, τ (Fin.castLE hk1 (Fin.castAdd 1 j)) = Fin.castLE hk j := by
        intro j
        have h1 : Fin.castLE hk1 (Fin.castAdd 1 j) ≠ ⟨k, by omega⟩ := by
          intro h; have hv := congr_arg Fin.val h; simp at hv; omega
        have h2 : Fin.castLE hk1 (Fin.castAdd 1 j) ≠ ⟨k + i, by omega⟩ := by
          intro h; have hv := congr_arg Fin.val h; simp at hv; omega
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; ext; simp
      have hτ_eq : ∀ u : Fin 1, τ (Fin.castLE hk1 (Fin.natAdd k u)) = ⟨k + i, by omega⟩ := by
        intro u
        have hu : Fin.castLE hk1 (Fin.natAdd k u) = ⟨k, by omega⟩ := by ext; fin_cases u; simp
        rw [hu, Equiv.swap_apply_left]
      have hdet_eq : ∀ ω : Equiv.Perm (Fin n),
          (borderedBlock hk M ω i).det = (blockA hk1 M (ω * τ)).det := by
        intro ω
        have hmat : borderedBlock hk M ω i =
            (blockA hk1 M (ω * τ)).submatrix finSumFinEquiv finSumFinEquiv := by
          ext a b; rcases a with j₁ | u₁ <;> rcases b with j₂ | u₂
          · simp [Equiv.Perm.mul_apply, hτ_lt]
          · simp only [borderedBlock, Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply,
              blockB_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
              finSumFinEquiv_apply_right, blockA_apply, Equiv.Perm.mul_apply, hτ_lt, hτ_eq]
            exact isHermitian_apply hM _ _
          · simp [Equiv.Perm.mul_apply, hτ_lt, hτ_eq]
          · simp [Equiv.Perm.mul_apply, hτ_eq]
        rw [hmat, Matrix.det_submatrix_equiv_self]
      simp_rw [hdet_eq]
      have hcomp := Equiv.sum_comp (Equiv.mulRight τ) (fun x ↦ (blockA hk1 M x).det)
      dsimp at hcomp
      rw [hcomp, sum_det_blockA_eq hk1 M]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfac : (n - k) * (n - (k + 1)).factorial = (n - k).factorial := by
      have hsucc : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsucc, Nat.factorial_succ]
    have hfacR : ((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ) = ((n - k).factorial : ℝ) := by
      exact_mod_cast hfac
    calc ((n - k : ℕ) : ℝ) *
          (((k + 1).factorial * (n - (k + 1)).factorial : ℝ) * M.principalMinorSum (k + 1))
        = ((k + 1).factorial : ℝ) * (((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ)) *
            M.principalMinorSum (k + 1) := by ring
      _ = ((k + 1).factorial * (n - k).factorial : ℝ) * M.principalMinorSum (k + 1) := by
          rw [hfacR]

/-- For a symmetric matrix `M`, `expectedCurError k M` equals the expected nuclear-norm error
`∑_{pₖ(ω) ≠ 0} pₖ(ω) * ‖curApprox k M ω - M‖_*`. -/
theorem expectedCurError_eq_sum_curApprox_sub {n : ℕ} (k : ℕ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    expectedCurError k M =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ volSampleProb k M ω ≠ 0),
        volSampleProb k M ω * (curApprox k M ω - M).nuclearNorm := by
  by_cases hk : k ≤ n
  · rw [expectedCurError_of_le hk M]
    exact Finset.sum_congr rfl fun ω _ ↦ by rw [nuclearNorm_curApprox_sub_eq hk hM ω]
  · have hp : ∀ ω : Equiv.Perm (Fin n), volSampleProb k M ω = 0 := fun ω ↦ by
      simp [volSampleProb_def, hk]
    simp [expectedCurError_def, hk, hp]

/-- Expected nuclear-norm error of volume-sampling CUR low-rank approximation: for a real symmetric
positive semidefinite `n × n` matrix `M` and `k ≤ M.rank`,
`expectedCurError k M = (k + 1) * M.principalMinorSum (k + 1) / M.principalMinorSum k`. -/
theorem expectedCurError_eq_mul_principalMinorSum_div {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hk : k ≤ M.rank) :
    expectedCurError k M =
      (k + 1 : ℝ) * M.principalMinorSum (k + 1) / M.principalMinorSum k := by
  have hk_le : k ≤ n := hk.trans (Matrix.rank_le_width M)
  have hpm_pos : 0 < M.principalMinorSum k := (principalMinorSum_pos_iff_le_rank hM k).mpr hk
  let Z : ℝ := (k.factorial * (n - k).factorial : ℝ) * M.principalMinorSum k
  let S : Equiv.Perm (Fin n) → Matrix (Fin (n - k)) (Fin (n - k)) ℝ := fun ω ↦
    blockC hk_le M ω - blockB hk_le M ω * (blockA hk_le M ω)⁻¹ * (blockB hk_le M ω)ᵀ
  rw [expectedCurError_of_le hk_le M]
  have hprob : ∀ ω : Equiv.Perm (Fin n),
      volSampleProb k M ω * (S ω).nuclearNorm =
        ((blockA hk_le M ω).det * (S ω).nuclearNorm) / Z := fun ω ↦ by
    rw [volSampleProb_eq_div_principalMinorSum hk_le M ω, div_mul_eq_mul_div]
  change ∑ ω ∈ Finset.univ.filter (fun ω ↦ volSampleProb k M ω ≠ 0),
    volSampleProb k M ω * (S ω).nuclearNorm = _
  simp_rw [hprob, ← Finset.sum_div]
  have hunfilter :
      ∑ ω ∈ Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ volSampleProb k M ω ≠ 0),
        (blockA hk_le M ω).det * (S ω).nuclearNorm =
      ∑ ω : Equiv.Perm (Fin n), (blockA hk_le M ω).det * (S ω).nuclearNorm := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ω _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not] at hnot
    rw [(volSampleProb_eq_zero_iff_det_eq_zero hk_le hM hk ω).mp hnot, zero_mul]
  rw [hunfilter]
  dsimp only [S]
  simp_rw [det_mul_nuclearNorm_schurComplement_eq hk_le hM]
  rw [sum_sum_det_bordered_eq hk_le hM.1]
  have hkf : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hpm_ne : M.principalMinorSum k ≠ 0 := hpm_pos.ne'
  dsimp [Z]; rw [hkf]; field_simp

end Papers.arxiv_2011_14626
