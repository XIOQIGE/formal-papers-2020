

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Melvyn Tyloo, "Network
   Inference using Sinusoidal Probing", arXiv:2002.00490v2, https://arxiv.org/abs/2002.00490, DOI:
   https://doi.org/10.1016/j.ifacol.2021.06.131. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import PaperLib.Analysis.Matrix.LinearPerturbation
import Mathlib.Analysis.Normed.Field.Instances
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Graph Laplacian Spectral Theory, Moore–Penrose Pseudoinverse, and Resolvent Stability

Spectral theory of real Hermitian matrices and weighted graph Laplacians for finite resistor
networks (`ElectricalNetwork.ResistorNetwork`), supporting sinusoidal network probing and Laplacian
reconstruction (`arXiv:2002.00490v2`):

1. **Hermitian Moore–Penrose pseudoinverse and spectral expansion**: identification of
   `Matrix.pinv` with `Matrix.hermitianPseudoInverse` on real Hermitian matrices, entrywise and
   filtered spectral expansions, action on orthonormal eigenvectors, and the Cauchy–Schwarz bound
   `∑ k, |U i k * U j k| ≤ 1`.
2. **Connected Laplacian eigenmodes and spectral gap**: action on `Matrix.consensusUnitVec` and
   `ElectricalNetwork.allOnesMatrix`, nonnegativity of Laplacian eigenvalues, uniqueness of the
   zero eigenmode on connected networks, exact outer product `U i k * U j k = |V|⁻¹` on the zero
   mode, and positive spectral gap `spectralGap` (`λ₂ > 0`) together with the largest eigenvalue
   `maxLaplacianEigenvalue` (`λ_max`).
3. **Consensus projection shift invariance and exact reconstruction**: annihilation of
   `allOnesMatrix` by `Matrix.consensusProjMatrix`, invariance of `L_N` and `L_N.pinv` under
   consensus projection, cancellation of arbitrary constant shifts `κ • J` on `L_N.pinv`,
   action on nonzero eigenvectors, matrix symmetrization `symmetrizeMatrix`, and exact
   reconstruction `reconstructLaplacian`.
4. **Resolvent bridge and quantitative stability**: exact formula `(P * M * P).pinv = (P * M * P +
   E)⁻¹ - E`, positive definiteness of `L_N.pinv + |V|⁻¹ • J`, `L²` operator-norm bound
   `‖reconstructLaplacian M - L_N‖` via inverse perturbation stability, and Frobenius/entrywise
   error bounds.

## Main declarations

* `Papers.arxiv_2002_00490.pinv_eq_hermitianPseudoInverse`,
  `Papers.arxiv_2002_00490.pinv_apply_eq_sum_eigenvalues`,
  `Papers.arxiv_2002_00490.pinv_apply_eq_sum_filter_ne_zero`,
  `Papers.arxiv_2002_00490.pinv_mulVec_eigenvectorBasis`,
  `Papers.arxiv_2002_00490.sum_abs_eigenvectorUnitary_mul_le_one`: spectral formulas for the
  Moore–Penrose pseudoinverse of a real Hermitian matrix.
* `Papers.arxiv_2002_00490.laplacianMatrix_mulVec_consensusUnitVec`,
  `Papers.arxiv_2002_00490.laplacianMatrix_pinv_mulVec_const`,
  `Papers.arxiv_2002_00490.laplacianMatrix_pinv_mul_allOnes`,
  `Papers.arxiv_2002_00490.allOnes_mul_laplacianMatrix_pinv`,
  `Papers.arxiv_2002_00490.spectralGap`,
  `Papers.arxiv_2002_00490.spectralGap_def`,
  `Papers.arxiv_2002_00490.spectralGap_pos`,
  `Papers.arxiv_2002_00490.maxLaplacianEigenvalue`,
  `Papers.arxiv_2002_00490.maxLaplacianEigenvalue_def`,
  `Papers.arxiv_2002_00490.spectralGap_le_maxLaplacianEigenvalue`,
  `Papers.arxiv_2002_00490.eigenvalues_le_maxLaplacianEigenvalue`,
  `Papers.arxiv_2002_00490.eigenvalues_laplacianMatrix_nonneg`,
  `Papers.arxiv_2002_00490.existsUnique_eigenvalues_laplacianMatrix_eq_zero`,
  `Papers.arxiv_2002_00490.eigenvectorUnitary_mul_of_eigenvalue_zero`,
  `Papers.arxiv_2002_00490.sum_filter_eigenvalues_zero_eigenvectorUnitary_mul`,
  `Papers.arxiv_2002_00490.spectralGap_le_eigenvalue_of_ne_zero`: Laplacian eigenmodes,
  zero-mode uniqueness, and spectral gap bounds.
* `Papers.arxiv_2002_00490.consensusProjMatrix_mul_allOnes`,
  `Papers.arxiv_2002_00490.allOnes_mul_consensusProjMatrix`,
  `Papers.arxiv_2002_00490.consensusProjMatrix_mul_laplacianMatrix`,
  `Papers.arxiv_2002_00490.laplacianMatrix_mul_consensusProjMatrix`,
  `Papers.arxiv_2002_00490.consensusProjMatrix_mul_pinv_laplacianMatrix`,
  `Papers.arxiv_2002_00490.pinv_laplacianMatrix_mul_consensusProjMatrix`,
  `Papers.arxiv_2002_00490.consensusProjMatrix_conj_pinv_add_smul_allOnes`,
  `Papers.arxiv_2002_00490.pinv_add_smul_allOnes_mulVec_const`,
  `Papers.arxiv_2002_00490.pinv_add_smul_allOnes_mulVec_of_eigenvector`,
  `Papers.arxiv_2002_00490.symmetrizeMatrix`, `Papers.arxiv_2002_00490.symmetrizeMatrix_def`,
  `Papers.arxiv_2002_00490.symmetrizeMatrix_apply`,
  `Papers.arxiv_2002_00490.isHermitian_symmetrizeMatrix`,
  `Papers.arxiv_2002_00490.symmetrizeMatrix_eq_self`,
  `Papers.arxiv_2002_00490.symmetrizeMatrix_sub`,
  `Papers.arxiv_2002_00490.l2_opNorm_symmetrizeMatrix_le`,
  `Papers.arxiv_2002_00490.reconstructLaplacian`,
  `Papers.arxiv_2002_00490.reconstructLaplacian_def`,
  `Papers.arxiv_2002_00490.isHermitian_reconstructLaplacian`,
  `Papers.arxiv_2002_00490.isHermitian_pinv_add_smul_allOnes`,
  `Papers.arxiv_2002_00490.reconstructLaplacian_pinv_add_smul_allOnes`: consensus projection shift
  invariance and exact Laplacian reconstruction.
* `Papers.arxiv_2002_00490.pinv_proj_eq_inv_add_sub`,
  `Papers.arxiv_2002_00490.l2_opNorm_consensusProjMatrix_le_one`,
  `Papers.arxiv_2002_00490.l2_opNorm_consensusProjMatrix_conj_le`,
  `Papers.arxiv_2002_00490.sqrt_sum_sq_le_sqrt_card_mul_l2_opNorm`,
  `Papers.arxiv_2002_00490.sqrt_sum_sq_le_card_mul_l2_opNorm`,
  `Papers.arxiv_2002_00490.posDef_pinv_add_consensus_of_connected`,
  `Papers.arxiv_2002_00490.inv_pinv_add_consensus_of_connected`,
  `Papers.arxiv_2002_00490.reconstructLaplacian_posDef_and_l2_opNorm_sub_le`,
  `Papers.arxiv_2002_00490.sqrt_sum_sq_sub_laplacian_le`,
  `Papers.arxiv_2002_00490.abs_reconstructLaplacian_sub_laplacianMatrix_le`: resolvent bridge and
  quantitative operator-norm/Frobenius/entrywise stability bounds.

## Source correspondence

* `ntw_inf.tex` (`arXiv:2002.00490v2`):
  * Section 2 (Eq. (3)): real symmetric nonnegative-semidefinite Laplacian, zero mode
    `u₁ = n^{-1/2} (1, ..., 1)ᵀ`, and ordered spectrum `0 = λ₁ ≤ λ₂ ≤ ... ≤ λₙ`.
  * Section 3 (Eq. (7)): Moore–Penrose spectral sum over nonzero eigenmodes.
  * Section 6 (Eq. (12)): consensus-projection shift invariance, zero-mode replacement,
    eigenvalue inversion, and Frobenius error estimation.
-/

public section

noncomputable section

open Matrix ElectricalNetwork ElectricalNetwork.ResistorNetwork
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2002_00490

/-! ### 1. Hermitian `Matrix.pinv` and Spectral Expansions -/

section HermitianPinv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a real Hermitian matrix `A`, the algebraic Moore–Penrose pseudoinverse `Matrix.pinv`
coincides with the functional-calculus pseudoinverse `Matrix.hermitianPseudoInverse`. -/
theorem pinv_eq_hermitianPseudoInverse {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.pinv = A.hermitianPseudoInverse :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨mul_hermitianPseudoInverse_mul hA, hermitianPseudoInverse_mul_self_mul A,
      isHermitian_mul_hermitianPseudoInverse A, isHermitian_hermitianPseudoInverse_mul A⟩

private lemma spectral_theorem_real {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix V V ℝ) * diagonal hA.eigenvalues *
      star (hA.eigenvectorUnitary : Matrix V V ℝ) := by
  simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
    using hA.spectral_theorem

private lemma pinv_eq_eigenvectorUnitary_mul_diagonal {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.pinv = (hA.eigenvectorUnitary : Matrix V V ℝ) *
      diagonal (fun k ↦ if hA.eigenvalues k = 0 then 0 else (hA.eigenvalues k)⁻¹) *
      star (hA.eigenvectorUnitary : Matrix V V ℝ) := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let d : V → ℝ := fun k ↦ if hA.eigenvalues k = 0 then 0 else (hA.eigenvalues k)⁻¹
  let G : Matrix V V ℝ := U * diagonal d * star U
  have hspec : A = U * diagonal hA.eigenvalues * star U := spectral_theorem_real hA
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAG : A * G = U * diagonal (fun k ↦ hA.eigenvalues k * d k) * star U := by
    calc A * G
        = (U * diagonal hA.eigenvalues * star U) * (U * diagonal d * star U) := by
          conv_lhs => rw [hspec]
      _ = U * diagonal hA.eigenvalues * (star U * U) * diagonal d * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal hA.eigenvalues * diagonal d) * star U := by
          simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * diagonal (fun k ↦ hA.eigenvalues k * d k) * star U := by
          rw [diagonal_mul_diagonal]
  have hGA : G * A = U * diagonal (fun k ↦ d k * hA.eigenvalues k) * star U := by
    calc G * A
        = (U * diagonal d * star U) * (U * diagonal hA.eigenvalues * star U) := by
          conv_lhs => rw [hspec]
      _ = U * diagonal d * (star U * U) * diagonal hA.eigenvalues * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal d * diagonal hA.eigenvalues) * star U := by
          simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * diagonal (fun k ↦ d k * hA.eigenvalues k) * star U := by
          rw [diagonal_mul_diagonal]
  have h1 : A * G * A = A := by
    calc A * G * A
        = (U * diagonal (fun k ↦ hA.eigenvalues k * d k) * star U) * A := by rw [hAG]
      _ = (U * diagonal (fun k ↦ hA.eigenvalues k * d k) * star U) *
            (U * diagonal hA.eigenvalues * star U) := by
          conv_lhs => arg 2; rw [hspec]
      _ = U * diagonal (fun k ↦ hA.eigenvalues k * d k) * (star U * U) *
            diagonal hA.eigenvalues * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun k ↦ hA.eigenvalues k * d k) * diagonal hA.eigenvalues) * star U := by
          simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * diagonal (fun k ↦ hA.eigenvalues k * d k * hA.eigenvalues k) * star U := by
          rw [diagonal_mul_diagonal]
      _ = A := by
          have hdiag : (fun k ↦ hA.eigenvalues k * d k * hA.eigenvalues k) = hA.eigenvalues := by
            funext k; by_cases hk : hA.eigenvalues k = 0 <;> simp [d, hk]
          rw [hdiag, ← hspec]
  have h2 : G * A * G = G := by
    calc G * A * G
        = U * diagonal (fun k ↦ d k * hA.eigenvalues k) * (star U * U) *
            diagonal d * star U := by
          rw [hGA]; simp only [G, Matrix.mul_assoc]
      _ = U * (diagonal (fun k ↦ d k * hA.eigenvalues k) * diagonal d) * star U := by
          simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * diagonal (fun k ↦ d k * hA.eigenvalues k * d k) * star U := by
          rw [diagonal_mul_diagonal]
      _ = G := by
          have hdiag : (fun k ↦ d k * hA.eigenvalues k * d k) = d := by
            funext k; by_cases hk : hA.eigenvalues k = 0 <;> simp [d, hk]
          rw [hdiag]
  have hsymm_conj (w : V → ℝ) : (U * diagonal w * star U).IsHermitian := by
    have hdiag : (diagonal w).IsHermitian := by
      ext a b; by_cases h : a = b <;> simp [conjTranspose_apply, h, eq_comm]
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose,
      conjTranspose_conjTranspose, hdiag.eq, Matrix.mul_assoc]
  exact pinv_eq_iff_isMoorePenroseInverse.mpr ⟨h1, h2, hAG ▸ hsymm_conj _, hGA ▸ hsymm_conj _⟩

/-- Entrywise spectral expansion of the Moore–Penrose pseudoinverse of a real Hermitian matrix. -/
theorem pinv_apply_eq_sum_eigenvalues {A : Matrix V V ℝ} (hA : A.IsHermitian) (i j : V) :
    A.pinv i j = ∑ k, (if hA.eigenvalues k = 0 then 0 else (hA.eigenvalues k)⁻¹) *
      (hA.eigenvectorUnitary : Matrix V V ℝ) i k *
      (hA.eigenvectorUnitary : Matrix V V ℝ) j k := by
  rw [pinv_eq_eigenvectorUnitary_mul_diagonal hA, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_diagonal, star_apply, star_trivial]
  ring

/-- Filtered entrywise spectral expansion of `A.pinv` restricted to nonzero eigenvalues. -/
theorem pinv_apply_eq_sum_filter_ne_zero {A : Matrix V V ℝ} (hA : A.IsHermitian) (i j : V) :
    A.pinv i j = ∑ k ∈ Finset.univ.filter (fun k ↦ hA.eigenvalues k ≠ 0),
      (hA.eigenvalues k)⁻¹ * (hA.eigenvectorUnitary : Matrix V V ℝ) i k *
        (hA.eigenvectorUnitary : Matrix V V ℝ) j k := by
  rw [pinv_apply_eq_sum_eigenvalues hA, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : hA.eigenvalues k = 0 <;> simp [hk]

/-- Action of `A.pinv` on an eigenvector from `hA.eigenvectorBasis`. -/
theorem pinv_mulVec_eigenvectorBasis {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : V) :
    A.pinv *ᵥ ⇑(hA.eigenvectorBasis k) =
      (if hA.eigenvalues k = 0 then 0 else (hA.eigenvalues k)⁻¹) • ⇑(hA.eigenvectorBasis k) := by
  have hsingle (c : ℝ) : Pi.single k (c * 1) = c • (Pi.single k (1 : ℝ) : V → ℝ) := by
    ext x; by_cases hx : x = k <;> simp [hx]
  rw [pinv_eq_eigenvectorUnitary_mul_diagonal hA, ← mulVec_mulVec, ← mulVec_mulVec,
    hA.star_eigenvectorUnitary_mulVec, diagonal_mulVec_single, hsingle, mulVec_smul,
    hA.eigenvectorUnitary_mulVec]

/-- Cauchy–Schwarz bound `∑ k, |U i k * U j k| ≤ 1` for the orthogonal eigenvector matrix `U` of
a real Hermitian matrix. -/
theorem sum_abs_eigenvectorUnitary_mul_le_one {A : Matrix V V ℝ} (hA : A.IsHermitian) (i j : V) :
    ∑ k, |(hA.eigenvectorUnitary : Matrix V V ℝ) i k *
      (hA.eigenvectorUnitary : Matrix V V ℝ) j k| ≤ 1 := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hrow_sq (x : V) : ∑ k, U x k ^ 2 = 1 := by
    have hmul : (U * star U) x x = (1 : Matrix V V ℝ) x x := by
      rw [Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2]
    simpa [Matrix.mul_apply, star_apply, conjTranspose_apply, star_trivial, sq] using hmul
  have hpair : 2 * ∑ k, |U i k * U j k| ≤ ∑ k, (U i k ^ 2 + U j k ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [abs_mul]
    nlinarith [sq_abs (U i k), sq_abs (U j k), sq_nonneg (|U i k| - |U j k|)]
  rw [Finset.sum_add_distrib, hrow_sq i, hrow_sq j] at hpair
  linarith

end HermitianPinv

/-! ### 2. Consensus Projection Algebra, Symmetrization, and Operator Bounds -/

section ConsensusAndSymmetrize

/-- Entrywise symmetrization `(1 / 2) • (M + Mᵀ)` of a real square matrix. -/
def symmetrizeMatrix {V : Type*} (M : Matrix V V ℝ) : Matrix V V ℝ := (1 / 2 : ℝ) • (M + Mᵀ)

theorem symmetrizeMatrix_def {V : Type*} (M : Matrix V V ℝ) :
    symmetrizeMatrix M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl

@[simp, grind =]
theorem symmetrizeMatrix_apply {V : Type*} (M : Matrix V V ℝ) (i j : V) :
    symmetrizeMatrix M i j = (1 / 2 : ℝ) * (M i j + M j i) := by rfl

/-- The symmetrization of any real square matrix is Hermitian. -/
theorem isHermitian_symmetrizeMatrix {V : Type*} (M : Matrix V V ℝ) :
    (symmetrizeMatrix M).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, symmetrizeMatrix_apply, add_comm]

/-- A real Hermitian matrix equals its own symmetrization. -/
theorem symmetrizeMatrix_eq_self {V : Type*} {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    symmetrizeMatrix M = M := by
  rw [symmetrizeMatrix_def, hM.isSymm, ← two_smul ℝ M, smul_smul]
  norm_num

/-- Symmetrization distributes over subtraction. -/
theorem symmetrizeMatrix_sub {V : Type*} (A B : Matrix V V ℝ) :
    symmetrizeMatrix (A - B) = symmetrizeMatrix A - symmetrizeMatrix B := by
  ext i j; simp only [Matrix.sub_apply, symmetrizeMatrix_apply]; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetrization is nonexpansive in the Euclidean `ℓ²` operator norm. -/
theorem l2_opNorm_symmetrizeMatrix_le (M : Matrix V V ℝ) :
    ‖symmetrizeMatrix M‖ ≤ ‖M‖ := by
  rw [symmetrizeMatrix_def, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hT : ‖Mᵀ‖ = ‖M‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose M
  linarith [norm_add_le M Mᵀ, hT]

/-- `Matrix.consensusProjMatrix V * ElectricalNetwork.allOnesMatrix V = 0`. -/
@[simp, grind =]
theorem consensusProjMatrix_mul_allOnes :
    consensusProjMatrix V * ElectricalNetwork.allOnesMatrix V = 0 := by
  cases isEmpty_or_nonempty V with
  | inl _ => ext i; exact isEmptyElim i
  | inr _ =>
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [consensusProjMatrix_def, ElectricalNetwork.allOnesMatrix_def, Matrix.sub_mul,
      Matrix.one_mul, Matrix.smul_mul]
    change ElectricalNetwork.allOnesMatrix V - (Fintype.card V : ℝ)⁻¹ •
      (ElectricalNetwork.allOnesMatrix V * ElectricalNetwork.allOnesMatrix V) = 0
    rw [ElectricalNetwork.allOnesMatrix_mul_allOnesMatrix, smul_smul, inv_mul_cancel₀ hn,
      one_smul, sub_self]

/-- `ElectricalNetwork.allOnesMatrix V * Matrix.consensusProjMatrix V = 0`. -/
@[simp, grind =]
theorem allOnes_mul_consensusProjMatrix :
    ElectricalNetwork.allOnesMatrix V * consensusProjMatrix V = 0 := by
  have h := congrArg Matrix.transpose (consensusProjMatrix_mul_allOnes (V := V))
  have hJ : (ElectricalNetwork.allOnesMatrix V)ᵀ = ElectricalNetwork.allOnesMatrix V := by
    ext _ _; rfl
  rwa [Matrix.transpose_mul, Matrix.transpose_zero, transpose_consensusProjMatrix, hJ] at h

/-- The consensus projection matrix has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_consensusProjMatrix_le_one : ‖consensusProjMatrix V‖ ≤ 1 := by
  have hsq : ‖consensusProjMatrix V‖ * ‖consensusProjMatrix V‖ = ‖consensusProjMatrix V‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, isHermitian_consensusProjMatrix.eq,
      consensusProjMatrix_mul_self]
  nlinarith [norm_nonneg (consensusProjMatrix V)]

/-- Conjugating by the consensus projection matrix does not increase the `ℓ²` operator norm. -/
theorem l2_opNorm_consensusProjMatrix_conj_le (D : Matrix V V ℝ) :
    ‖consensusProjMatrix V * D * consensusProjMatrix V‖ ≤ ‖D‖ := by
  calc ‖consensusProjMatrix V * D * consensusProjMatrix V‖
      ≤ ‖consensusProjMatrix V * D‖ * ‖consensusProjMatrix V‖ := l2_opNorm_mul _ _
    _ ≤ (‖consensusProjMatrix V‖ * ‖D‖) * ‖consensusProjMatrix V‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖D‖) * 1 := by
        gcongr <;> exact l2_opNorm_consensusProjMatrix_le_one
    _ = ‖D‖ := by ring

/-- Laplacian reconstruction operator `M ↦ (P * M * P).pinv` on `Matrix V V ℝ`, where `P` is the
consensus orthogonal projection `Matrix.consensusProjMatrix V`. -/
def reconstructLaplacian (M : Matrix V V ℝ) : Matrix V V ℝ :=
  (consensusProjMatrix V * M * consensusProjMatrix V).pinv

theorem reconstructLaplacian_def (M : Matrix V V ℝ) :
    reconstructLaplacian M = (consensusProjMatrix V * M * consensusProjMatrix V).pinv := by rfl

/-- Reconstructing a Laplacian from a real Hermitian matrix produces a Hermitian matrix. -/
theorem isHermitian_reconstructLaplacian {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    (reconstructLaplacian M).IsHermitian := by
  have hP := isHermitian_consensusProjMatrix (ι := V)
  have hPM : (consensusProjMatrix V * M * consensusProjMatrix V).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hP.eq, hM.eq, Matrix.mul_assoc]
  rw [reconstructLaplacian_def, IsHermitian, ← pinv_conjTranspose, hPM.eq]

/-- Resolvent bridge: if `P * M * P + E` is invertible (where `E = |V|⁻¹ • J`), then
`(P * M * P).pinv = (P * M * P + E)⁻¹ - E`. -/
theorem pinv_proj_eq_inv_add_sub {M : Matrix V V ℝ}
    (hu : IsUnit (consensusProjMatrix V * M * consensusProjMatrix V +
      (Fintype.card V : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix V)) :
    (consensusProjMatrix V * M * consensusProjMatrix V).pinv =
      (consensusProjMatrix V * M * consensusProjMatrix V +
        (Fintype.card V : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix V)⁻¹ -
      (Fintype.card V : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix V := by
  cases isEmpty_or_nonempty V with
  | inl _ => ext i; exact isEmptyElim i
  | inr _ =>
    let P := consensusProjMatrix V
    let J := ElectricalNetwork.allOnesMatrix V
    let E := (Fintype.card V : ℝ)⁻¹ • J
    let A := P * M * P
    let B := A + E
    let G := B⁻¹ - E
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hPE : P * E = 0 := by
      simp only [E, Matrix.mul_smul, P, J, consensusProjMatrix_mul_allOnes, smul_zero]
    have hEP : E * P = 0 := by
      simp only [E, Matrix.smul_mul, P, J, allOnes_mul_consensusProjMatrix, smul_zero]
    have hEE : E * E = E := by
      simp only [E, J, Matrix.smul_mul, Matrix.mul_smul,
        ElectricalNetwork.allOnesMatrix_mul_allOnesMatrix, smul_smul]
      rw [inv_mul_cancel₀ hn, mul_one]
    have hAE : A * E = 0 := by
      simp only [A, Matrix.mul_assoc, hPE, Matrix.mul_zero]
    have hEA : E * A = 0 := by
      simp only [A, ← Matrix.mul_assoc, hEP, Matrix.zero_mul]
    have hPE_sum : P + E = 1 := by
      dsimp only [P, E, J]
      rw [consensusProjMatrix_def, ← ElectricalNetwork.allOnesMatrix_def, sub_add_cancel]
    have hB_left : B⁻¹ * B = 1 := nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hu)
    have hB_right : B * B⁻¹ = 1 := mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hu)
    have hBE : B * E = E := by simp only [B, Matrix.add_mul, hAE, hEE, zero_add]
    have hEB : E * B = E := by simp only [B, Matrix.mul_add, hEA, hEE, zero_add]
    have hBinvE : B⁻¹ * E = E := by
      calc B⁻¹ * E = B⁻¹ * (B * E) := by rw [hBE]
        _ = (B⁻¹ * B) * E := by rw [Matrix.mul_assoc]
        _ = E := by rw [hB_left, Matrix.one_mul]
    have hEBinv : E * B⁻¹ = E := by
      calc E * B⁻¹ = (E * B) * B⁻¹ := by rw [hEB]
        _ = E * (B * B⁻¹) := by rw [Matrix.mul_assoc]
        _ = E := by rw [hB_right, Matrix.mul_one]
    have hEG : E * G = 0 := by
      dsimp only [G]
      rw [Matrix.mul_sub, hEBinv, hEE, sub_self]
    have hGE : G * E = 0 := by
      dsimp only [G]
      rw [Matrix.sub_mul, hBinvE, hEE, sub_self]
    have hAG : A * G = P := by
      have hBG : B * G = P := by
        dsimp only [G]
        rw [Matrix.mul_sub, hB_right, hBE, ← hPE_sum, add_sub_cancel_right]
      calc A * G = (B - E) * G := by simp only [B, add_sub_cancel_right]
        _ = B * G - E * G := Matrix.sub_mul B E G
        _ = P := by rw [hBG, hEG, sub_zero]
    have hGA : G * A = P := by
      have hGB : G * B = P := by
        dsimp only [G]
        rw [Matrix.sub_mul, hB_left, hEB, ← hPE_sum, add_sub_cancel_right]
      calc G * A = G * (B - E) := by simp only [B, add_sub_cancel_right]
        _ = G * B - G * E := Matrix.mul_sub G B E
        _ = P := by rw [hGB, hGE, sub_zero]
    have hPA : P * A = A := by
      simp only [A, P, ← Matrix.mul_assoc, consensusProjMatrix_mul_self]
    have hPG : P * G = G := by
      have hP1 : P = 1 - E := by rw [← hPE_sum, add_sub_cancel_right]
      rw [hP1, Matrix.sub_mul, Matrix.one_mul, hEG, sub_zero]
    exact pinv_eq_iff_isMoorePenroseInverse.mpr
      ⟨by rw [hAG, hPA], by rw [hGA, hPG], hAG ▸ isHermitian_consensusProjMatrix,
        hGA ▸ isHermitian_consensusProjMatrix⟩

/-- Frobenius-to-operator comparison with `√|V|` factor:
`√(∑ i, ∑ j, A i j ^ 2) ≤ √|V| * ‖A‖`. -/
theorem sqrt_sum_sq_le_sqrt_card_mul_l2_opNorm (A : Matrix V V ℝ) :
    Real.sqrt (∑ i : V, ∑ j : V, A i j ^ 2) ≤ Real.sqrt (Fintype.card V : ℝ) * ‖A‖ := by
  simpa only [l2_opNorm_toEuclideanCLM] using sqrt_sum_sq_le_sqrt_card_mul_norm_toEuclideanCLM A

/-- Frobenius-to-operator comparison with `|V|` factor:
`√(∑ i, ∑ j, A i j ^ 2) ≤ |V| * ‖A‖`. -/
theorem sqrt_sum_sq_le_card_mul_l2_opNorm (A : Matrix V V ℝ) :
    Real.sqrt (∑ i : V, ∑ j : V, A i j ^ 2) ≤ (Fintype.card V : ℝ) * ‖A‖ := by
  have hle : Real.sqrt (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · simp [h0]
    · rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hpos
      nlinarith
  exact (sqrt_sum_sq_le_sqrt_card_mul_l2_opNorm A).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg A))

end ConsensusAndSymmetrize

section LaplacianEigenmodes

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 3. Connected Graph Laplacian Eigenmodes and Spectral Gap -/

section Eigenmodes

/-- The unit consensus vector `Matrix.consensusUnitVec V` lies in `ker(L_N)`. -/
theorem laplacianMatrix_mulVec_consensusUnitVec (N : ResistorNetwork V) :
    N.laplacianMatrix *ᵥ consensusUnitVec V = 0 := by
  rw [consensusUnitVec_def, mulVec_smul, N.laplacianMatrix_mulVec_const, smul_zero]

/-- Constant vectors lie in `ker(L_N.pinv)`. -/
theorem laplacianMatrix_pinv_mulVec_const (N : ResistorNetwork V) (c : ℝ) :
    N.laplacianMatrix.pinv *ᵥ (fun _ ↦ c) = 0 := by
  rw [pinv_eq_hermitianPseudoInverse N.isHermitian_laplacianMatrix]
  set L := N.laplacianMatrix
  calc L.hermitianPseudoInverse *ᵥ (fun _ ↦ c)
      = (L.hermitianPseudoInverse * L * L.hermitianPseudoInverse) *ᵥ (fun _ ↦ c) := by
        rw [hermitianPseudoInverse_mul_self_mul]
    _ = (L.hermitianPseudoInverse * (L * L.hermitianPseudoInverse)) *ᵥ (fun _ ↦ c) := by
        rw [Matrix.mul_assoc]
    _ = (L.hermitianPseudoInverse * (L.hermitianPseudoInverse * L)) *ᵥ (fun _ ↦ c) := by
        rw [(commute_hermitianPseudoInverse L).eq]
    _ = (L.hermitianPseudoInverse * L.hermitianPseudoInverse) *ᵥ (L *ᵥ (fun _ ↦ c)) := by
        rw [← Matrix.mul_assoc, ← mulVec_mulVec]
    _ = 0 := by rw [N.laplacianMatrix_mulVec_const, mulVec_zero]

/-- `L_N.pinv * J = 0`. -/
@[simp, grind =]
theorem laplacianMatrix_pinv_mul_allOnes (N : ResistorNetwork V) :
    N.laplacianMatrix.pinv * allOnesMatrix V = 0 := by
  rw [pinv_eq_hermitianPseudoInverse N.isHermitian_laplacianMatrix]
  exact N.hermitianPseudoInverse_laplacianMatrix_mul_allOnes

/-- `J * L_N.pinv = 0`. -/
@[simp, grind =]
theorem allOnes_mul_laplacianMatrix_pinv (N : ResistorNetwork V) :
    allOnesMatrix V * N.laplacianMatrix.pinv = 0 := by
  rw [pinv_eq_hermitianPseudoInverse N.isHermitian_laplacianMatrix]
  exact N.allOnes_mul_hermitianPseudoInverse_laplacianMatrix

/-- Spectral gap (algebraic connectivity / Fiedler value `λ₂`) of a resistor network with at least
two vertices. -/
def spectralGap (N : ResistorNetwork V) (hcard : 2 ≤ Fintype.card V) : ℝ :=
  secondSmallestEigenvalue N.isHermitian_laplacianMatrix hcard

theorem spectralGap_def (N : ResistorNetwork V) (hcard : 2 ≤ Fintype.card V) :
    spectralGap N hcard = secondSmallestEigenvalue N.isHermitian_laplacianMatrix hcard := by rfl

/-- On a connected network with at least two vertices, the spectral gap `λ₂` is strictly
positive. -/
theorem spectralGap_pos {N : ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) : 0 < spectralGap N hcard := by
  have : Nonempty V := hconn.nonempty
  exact secondSmallestEigenvalue_pos N.posSemidef_laplacianMatrix
    (N.laplacianMatrix_mulVec_const 1)
    (fun x hx i j ↦ (N.laplacianMatrix_mulVec_eq_zero_iff x).mp hx i j (hconn.preconnected i j))
    hcard

/-- Largest eigenvalue `λ_max` of the graph Laplacian on a nonempty vertex set. -/
def maxLaplacianEigenvalue (N : ResistorNetwork V) [Nonempty V] : ℝ :=
  largestEigenvalue N.isHermitian_laplacianMatrix

theorem maxLaplacianEigenvalue_def (N : ResistorNetwork V) [Nonempty V] :
    maxLaplacianEigenvalue N = largestEigenvalue N.isHermitian_laplacianMatrix := by rfl

/-- The spectral gap `λ₂` is at most the largest Laplacian eigenvalue `λ_max`. -/
theorem spectralGap_le_maxLaplacianEigenvalue (N : ResistorNetwork V) [Nonempty V]
    (hcard : 2 ≤ Fintype.card V) : spectralGap N hcard ≤ maxLaplacianEigenvalue N :=
  secondSmallestEigenvalue_le_largestEigenvalue N.isHermitian_laplacianMatrix hcard

/-- Every eigenvalue of `N.laplacianMatrix` is at most `maxLaplacianEigenvalue N`. -/
theorem eigenvalues_le_maxLaplacianEigenvalue (N : ResistorNetwork V) [Nonempty V] (k : V) :
    N.isHermitian_laplacianMatrix.eigenvalues k ≤ maxLaplacianEigenvalue N := by
  rw [maxLaplacianEigenvalue_def, largestEigenvalue_def, ← IsHermitian.maxEigenvalue_def]
  exact N.isHermitian_laplacianMatrix.eigenvalues_le_maxEigenvalue k

/-- Every eigenvalue of `N.laplacianMatrix` is nonnegative. -/
theorem eigenvalues_laplacianMatrix_nonneg (N : ResistorNetwork V) (k : V) :
    0 ≤ N.isHermitian_laplacianMatrix.eigenvalues k :=
  N.posSemidef_laplacianMatrix.eigenvalues_nonneg k

/-- A connected resistor network has a unique eigenvalue index `k : V` with eigenvalue `0`. -/
theorem existsUnique_eigenvalues_laplacianMatrix_eq_zero {N : ResistorNetwork V}
    (hconn : N.Connected) : ∃! k : V, N.isHermitian_laplacianMatrix.eigenvalues k = 0 := by
  have : Nonempty V := hconn.nonempty
  let hL := N.isHermitian_laplacianMatrix
  have hrank : N.laplacianMatrix.rank = Fintype.card V - 1 :=
    N.rank_laplacianMatrix_of_connected hconn
  rw [hL.rank_eq_card_non_zero_eigs] at hrank
  have hsum := Fintype.card_subtype_compl (fun i : V ↦ hL.eigenvalues i = 0)
  have hle := Fintype.card_subtype_le (fun i : V ↦ hL.eigenvalues i = 0)
  have hcard_zero : Fintype.card {i : V // hL.eigenvalues i = 0} = 1 := by
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    simp only [ne_eq] at hrank
    omega
  obtain ⟨⟨k₀, hk₀⟩, hk_uniq⟩ := Fintype.card_eq_one_iff.mp hcard_zero
  exact ⟨k₀, hk₀, fun k hk ↦ congrArg Subtype.val (hk_uniq ⟨k, hk⟩)⟩

/-- On a connected network, for the zero-eigenvalue mode `k` of `L_N`, the outer product of
eigenvector entries is `U i k * U j k = |V|⁻¹`. -/
theorem eigenvectorUnitary_mul_of_eigenvalue_zero {N : ResistorNetwork V} (hconn : N.Connected)
    {k : V} (hk : N.isHermitian_laplacianMatrix.eigenvalues k = 0) (i j : V) :
    (N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) i k *
      (N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) j k =
      (Fintype.card V : ℝ)⁻¹ := by
  have : Nonempty V := hconn.nonempty
  let hL := N.isHermitian_laplacianMatrix
  let v : V → ℝ := ⇑(hL.eigenvectorBasis k)
  have hLv : N.laplacianMatrix *ᵥ v = 0 := by
    rw [hL.mulVec_eigenvectorBasis k, hk, zero_smul]
  obtain ⟨c, hc⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn v).mp hLv
  have hv_sq : ∑ x : V, v x ^ 2 = 1 := by
    have h1 := hL.eigenvectorBasis.orthonormal.1 k
    have h1sq : ‖hL.eigenvectorBasis k‖ ^ 2 = 1 := by rw [h1, one_pow]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h1sq
  have hcard_c : c ^ 2 * (Fintype.card V : ℝ) = 1 := by
    simpa only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hv_sq
  have hc_sq : c ^ 2 = (Fintype.card V : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left hcard_c
  calc (hL.eigenvectorUnitary : Matrix V V ℝ) i k * (hL.eigenvectorUnitary : Matrix V V ℝ) j k
      = v i * v j := by simp only [IsHermitian.eigenvectorUnitary_apply, v]
    _ = c ^ 2 := by rw [hc i, hc j, sq]
    _ = (Fintype.card V : ℝ)⁻¹ := hc_sq

/-- Summing `U i k * U j k` over the zero-eigenvalue modes of a connected Laplacian yields `|V|⁻¹`.
-/
theorem sum_filter_eigenvalues_zero_eigenvectorUnitary_mul {N : ResistorNetwork V}
    (hconn : N.Connected) (i j : V) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ N.isHermitian_laplacianMatrix.eigenvalues k = 0),
      (N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) i k *
        (N.isHermitian_laplacianMatrix.eigenvectorUnitary : Matrix V V ℝ) j k =
      (Fintype.card V : ℝ)⁻¹ := by
  obtain ⟨k₀, hk₀, hk_uniq⟩ := existsUnique_eigenvalues_laplacianMatrix_eq_zero hconn
  have hfilt :
      Finset.univ.filter (fun k ↦ N.isHermitian_laplacianMatrix.eigenvalues k = 0) = {k₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk ↦ hk_uniq k hk, fun hk ↦ hk ▸ hk₀⟩
  rw [hfilt, Finset.sum_singleton]
  exact eigenvectorUnitary_mul_of_eigenvalue_zero hconn hk₀ i j

/-- On a connected network with `2 ≤ |V|`, every nonzero Laplacian eigenvalue is at least
`spectralGap N hcard`. -/
theorem spectralGap_le_eigenvalue_of_ne_zero {N : ResistorNetwork V} (hconn : N.Connected)
    (hcard : 2 ≤ Fintype.card V) {k : V}
    (hk : N.isHermitian_laplacianMatrix.eigenvalues k ≠ 0) :
    spectralGap N hcard ≤ N.isHermitian_laplacianMatrix.eigenvalues k := by
  have hL : N.laplacianMatrix.IsHermitian := N.isHermitian_laplacianMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let m : Fin (Fintype.card V) := e.symm k
  have hm_eq : hL.eigenvalues k = hL.eigenvalues₀ m := by
    rw [← Equiv.apply_symm_apply e k, hL.eigenvalues_apply_equivOfCardEq]
  by_cases hm : m.val ≤ Fintype.card V - 2
  · rw [spectralGap_def, secondSmallestEigenvalue_def, hm_eq]
    exact hL.eigenvalues₀_antitone hm
  · exfalso
    have hm_last : m.val = Fintype.card V - 1 := by omega
    obtain ⟨k₀, hk₀, _⟩ := existsUnique_eigenvalues_laplacianMatrix_eq_zero hconn
    let m₀ : Fin (Fintype.card V) := e.symm k₀
    have hm₀_eq : hL.eigenvalues k₀ = hL.eigenvalues₀ m₀ := by
      rw [← Equiv.apply_symm_apply e k₀, hL.eigenvalues_apply_equivOfCardEq]
    have hm₀_le : m₀ ≤ m := by
      change m₀.val ≤ m.val
      omega
    have hle0 : hL.eigenvalues k ≤ 0 := by
      rw [hm_eq, ← hk₀, hm₀_eq]
      exact hL.eigenvalues₀_antitone hm₀_le
    exact hk (le_antisymm hle0 (eigenvalues_laplacianMatrix_nonneg N k))

end Eigenmodes

/-! ### 4. Consensus Projection Shift Invariance and Exact Reconstruction -/

section ShiftInvariance

/-- `Matrix.consensusProjMatrix V * N.laplacianMatrix = N.laplacianMatrix`. -/
@[simp]
theorem consensusProjMatrix_mul_laplacianMatrix (N : ResistorNetwork V) :
    consensusProjMatrix V * N.laplacianMatrix = N.laplacianMatrix := by
  rw [consensusProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  change N.laplacianMatrix - (Fintype.card V : ℝ)⁻¹ •
    (allOnesMatrix V * N.laplacianMatrix) = N.laplacianMatrix
  rw [N.allOnes_mul_laplacianMatrix, smul_zero, sub_zero]

/-- `N.laplacianMatrix * Matrix.consensusProjMatrix V = N.laplacianMatrix`. -/
@[simp]
theorem laplacianMatrix_mul_consensusProjMatrix (N : ResistorNetwork V) :
    N.laplacianMatrix * consensusProjMatrix V = N.laplacianMatrix := by
  rw [consensusProjMatrix_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  change N.laplacianMatrix - (Fintype.card V : ℝ)⁻¹ •
    (N.laplacianMatrix * allOnesMatrix V) = N.laplacianMatrix
  rw [N.laplacianMatrix_mul_allOnes, smul_zero, sub_zero]

/-- `Matrix.consensusProjMatrix V * N.laplacianMatrix.pinv = N.laplacianMatrix.pinv`. -/
@[simp]
theorem consensusProjMatrix_mul_pinv_laplacianMatrix (N : ResistorNetwork V) :
    consensusProjMatrix V * N.laplacianMatrix.pinv = N.laplacianMatrix.pinv := by
  rw [consensusProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  change N.laplacianMatrix.pinv - (Fintype.card V : ℝ)⁻¹ •
    (allOnesMatrix V * N.laplacianMatrix.pinv) = N.laplacianMatrix.pinv
  rw [allOnes_mul_laplacianMatrix_pinv N, smul_zero, sub_zero]

/-- `N.laplacianMatrix.pinv * Matrix.consensusProjMatrix V = N.laplacianMatrix.pinv`. -/
@[simp]
theorem pinv_laplacianMatrix_mul_consensusProjMatrix (N : ResistorNetwork V) :
    N.laplacianMatrix.pinv * consensusProjMatrix V = N.laplacianMatrix.pinv := by
  rw [consensusProjMatrix_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  change N.laplacianMatrix.pinv - (Fintype.card V : ℝ)⁻¹ •
    (N.laplacianMatrix.pinv * allOnesMatrix V) = N.laplacianMatrix.pinv
  rw [laplacianMatrix_pinv_mul_allOnes N, smul_zero, sub_zero]

/-- Consensus projection annihilates arbitrary constant-matrix shifts `κ • J` on `L_N.pinv`:
`P * (L_N.pinv + κ • J) * P = L_N.pinv`. -/
@[simp]
theorem consensusProjMatrix_conj_pinv_add_smul_allOnes (N : ResistorNetwork V) (κ : ℝ) :
    consensusProjMatrix V * (N.laplacianMatrix.pinv + κ • allOnesMatrix V) *
      consensusProjMatrix V = N.laplacianMatrix.pinv := by
  rw [Matrix.mul_add, Matrix.mul_smul, consensusProjMatrix_mul_pinv_laplacianMatrix N,
    consensusProjMatrix_mul_allOnes, smul_zero, add_zero,
    pinv_laplacianMatrix_mul_consensusProjMatrix N]

/-- Action of `L_N.pinv + κ • J` on a constant vector: `(L_N.pinv + κ • J) *ᵥ c = (κ * |V|) • c`.
-/
theorem pinv_add_smul_allOnes_mulVec_const (N : ResistorNetwork V) (κ c : ℝ) :
    (N.laplacianMatrix.pinv + κ • allOnesMatrix V) *ᵥ (fun _ ↦ c) =
      (κ * (Fintype.card V : ℝ)) • (fun _ ↦ c) := by
  rw [add_mulVec, smul_mulVec, laplacianMatrix_pinv_mulVec_const N, zero_add]
  funext i
  simp only [Pi.smul_apply, allOnesMatrix_mulVec, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- Action of `L_N.pinv + κ • J` on a nonzero eigenvector of `L_N`: if `L_N *ᵥ v = μ • v` with
`μ ≠ 0`, then `(L_N.pinv + κ • J) *ᵥ v = μ⁻¹ • v`. -/
theorem pinv_add_smul_allOnes_mulVec_of_eigenvector (N : ResistorNetwork V) (κ : ℝ) {v : V → ℝ}
    {μ : ℝ} (hμ : μ ≠ 0) (hv : N.laplacianMatrix *ᵥ v = μ • v) :
    (N.laplacianMatrix.pinv + κ • allOnesMatrix V) *ᵥ v = μ⁻¹ • v := by
  have hsum_zero : ∑ i : V, v i = 0 := by
    have h0 : μ * ∑ i : V, v i = 0 := by
      calc μ * ∑ i : V, v i = ∑ i : V, (μ • v) i := by
            rw [Finset.mul_sum]; rfl
        _ = ∑ i : V, (N.laplacianMatrix *ᵥ v) i := by rw [hv]
        _ = 0 := N.sum_laplacianMatrix_mulVec_eq_zero v
    exact (mul_eq_zero.mp h0).resolve_left hμ
  have hJv : allOnesMatrix V *ᵥ v = 0 := by
    funext i; rw [allOnesMatrix_mulVec, hsum_zero]; rfl
  have hLpinv : N.laplacianMatrix.pinv *ᵥ v = μ⁻¹ • v := by
    set L := N.laplacianMatrix
    have hL_comm : L.hermitianPseudoInverse * L * L = L := by
      rw [← (commute_hermitianPseudoInverse L).eq, mul_hermitianPseudoInverse_mul
        N.isHermitian_laplacianMatrix]
    have hLLv : (L.hermitianPseudoInverse * L) *ᵥ v = v := by
      calc (L.hermitianPseudoInverse * L) *ᵥ v
          = (L.hermitianPseudoInverse * L) *ᵥ (μ⁻¹ • (L *ᵥ v)) := by
            rw [hv, smul_smul, inv_mul_cancel₀ hμ, one_smul]
        _ = μ⁻¹ • ((L.hermitianPseudoInverse * L * L) *ᵥ v) := by
            rw [mulVec_smul, mulVec_mulVec]
        _ = μ⁻¹ • (μ • v) := by rw [hL_comm, hv]
        _ = v := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    calc L.pinv *ᵥ v = L.hermitianPseudoInverse *ᵥ v := by
          rw [pinv_eq_hermitianPseudoInverse N.isHermitian_laplacianMatrix]
      _ = L.hermitianPseudoInverse *ᵥ (μ⁻¹ • (L *ᵥ v)) := by
          rw [hv, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • ((L.hermitianPseudoInverse * L) *ᵥ v) := by
          rw [mulVec_smul, mulVec_mulVec]
      _ = μ⁻¹ • v := by rw [hLLv]
  rw [add_mulVec, smul_mulVec, hJv, smul_zero, add_zero, hLpinv]

/-- Any constant shift `L_N.pinv + κ • J` is Hermitian. -/
theorem isHermitian_pinv_add_smul_allOnes (N : ResistorNetwork V) (κ : ℝ) :
    (N.laplacianMatrix.pinv + κ • allOnesMatrix V).IsHermitian := by
  have hLpinv : N.laplacianMatrix.pinv.IsHermitian := by
    rw [pinv_eq_hermitianPseudoInverse N.isHermitian_laplacianMatrix]
    exact isHermitian_hermitianPseudoInverse N.laplacianMatrix
  have hK : (κ • allOnesMatrix V).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, isHermitian_allOnesMatrix.eq]
  exact hLpinv.add hK

/-- Exact reconstruction of `N.laplacianMatrix` from any constant-shifted pseudoinverse
`L_N.pinv + κ • J`. -/
@[simp]
theorem reconstructLaplacian_pinv_add_smul_allOnes (N : ResistorNetwork V) (κ : ℝ) :
    reconstructLaplacian (N.laplacianMatrix.pinv + κ • allOnesMatrix V) = N.laplacianMatrix := by
  rw [reconstructLaplacian_def, consensusProjMatrix_conj_pinv_add_smul_allOnes, pinv_pinv]

end ShiftInvariance

/-! ### 5. Positive-Definite Shifted Pseudoinverse and Quantitative Stability -/

section ResolventStability

private lemma shiftedLaplacian_inv_consensus_eq {N : ResistorNetwork V} (hconn : N.Connected) :
    (N.shiftedLaplacian (Fintype.card V : ℝ)⁻¹)⁻¹ =
      N.laplacianMatrix.pinv + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
  have : Nonempty V := hconn.nonempty
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_ne : n⁻¹ ≠ 0 := inv_ne_zero hn_ne
  rw [N.shiftedLaplacian_inv_eq_hermitianPseudoInverse_add hconn hc_ne,
    pinv_eq_hermitianPseudoInverse N.isHermitian_laplacianMatrix]
  have hcoeff : (n⁻¹ * n ^ 2)⁻¹ = n⁻¹ := by field_simp [hn_ne]
  rw [hcoeff]

/-- For a connected resistor network, `A₀ := L_N.pinv + |V|⁻¹ • J` is positive definite. -/
theorem posDef_pinv_add_consensus_of_connected {N : ResistorNetwork V} (hconn : N.Connected) :
    (N.laplacianMatrix.pinv + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V).PosDef := by
  have : Nonempty V := hconn.nonempty
  have hc_pos : 0 < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hS_pd : (N.shiftedLaplacian (Fintype.card V : ℝ)⁻¹).PosDef :=
    (N.posDef_shiftedLaplacian_iff hc_pos).mpr hconn
  exact (shiftedLaplacian_inv_consensus_eq hconn) ▸ hS_pd.inv

/-- For a connected resistor network, the inverse of `L_N.pinv + |V|⁻¹ • J` is
`L_N + |V|⁻¹ • J`. -/
theorem inv_pinv_add_consensus_of_connected {N : ResistorNetwork V} (hconn : N.Connected) :
    (N.laplacianMatrix.pinv + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V)⁻¹ =
      N.laplacianMatrix + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
  have : Nonempty V := hconn.nonempty
  have hc_pos : 0 < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hS_pd : (N.shiftedLaplacian (Fintype.card V : ℝ)⁻¹).PosDef :=
    (N.posDef_shiftedLaplacian_iff hc_pos).mpr hconn
  have hmul : (N.laplacianMatrix.pinv + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) *
      N.shiftedLaplacian (Fintype.card V : ℝ)⁻¹ = 1 := by
    rw [← shiftedLaplacian_inv_consensus_eq hconn]
    exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS_pd.isUnit)
  exact (inv_eq_right_inv hmul).trans (N.shiftedLaplacian_def (Fintype.card V : ℝ)⁻¹)

private lemma isHermitian_proj_conj_add_consensus {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    (consensusProjMatrix V * M * consensusProjMatrix V +
      (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V).IsHermitian := by
  have hP := isHermitian_consensusProjMatrix (ι := V)
  have hPM : (consensusProjMatrix V * M * consensusProjMatrix V).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hP.eq, hM.eq, Matrix.mul_assoc]
  have hE : ((Fintype.card V : ℝ)⁻¹ • allOnesMatrix V).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, isHermitian_allOnesMatrix.eq]
  exact hPM.add hE

/-- Quantitative `ℓ²` operator-norm stability of `reconstructLaplacian`: if the projected
perturbation `P * (M - (L_N.pinv + κ • J)) * P` has operator norm at most `b * λ_min(A₀)` with
`b < 1`, then `P * M * P + |V|⁻¹ • J` is positive definite and `‖reconstructLaplacian M - L_N‖` is
bounded linearly in `‖P * (M - (L_N.pinv + κ • J)) * P‖`. -/
theorem reconstructLaplacian_posDef_and_l2_opNorm_sub_le [Nonempty V] {N : ResistorNetwork V}
    (hconn : N.Connected) {M : Matrix V V ℝ} (hM : M.IsHermitian) (κ : ℝ) {b : ℝ} (hb : b < 1)
    (hbound : ‖consensusProjMatrix V * (M - (N.laplacianMatrix.pinv + κ • allOnesMatrix V)) *
      consensusProjMatrix V‖ ≤
      b * (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue) :
    (consensusProjMatrix V * M * consensusProjMatrix V +
      (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V).PosDef ∧
      ‖reconstructLaplacian M - N.laplacianMatrix‖ ≤
        ‖consensusProjMatrix V * (M - (N.laplacianMatrix.pinv + κ • allOnesMatrix V)) *
          consensusProjMatrix V‖ /
          ((1 - b) *
            (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue ^ 2) := by
  let P := consensusProjMatrix V
  let J := allOnesMatrix V
  let E := (Fintype.card V : ℝ)⁻¹ • J
  let A₀ := N.laplacianMatrix.pinv + E
  let B := P * M * P + E
  have hA₀ : A₀.PosDef := posDef_pinv_add_consensus_of_connected hconn
  have hB : B.IsHermitian := isHermitian_proj_conj_add_consensus hM
  have hsub_eq : A₀ - B = -(P * (M - (N.laplacianMatrix.pinv + κ • J)) * P) := by
    have hconj := consensusProjMatrix_conj_pinv_add_smul_allOnes N κ
    calc A₀ - B = N.laplacianMatrix.pinv - P * M * P := by
          simp only [A₀, B]; abel
      _ = P * (N.laplacianMatrix.pinv + κ • J) * P - P * M * P := by rw [hconj]
      _ = -(P * (M - (N.laplacianMatrix.pinv + κ • J)) * P) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, neg_sub]
  have hnorm_eq : ‖A₀ - B‖ = ‖P * (M - (N.laplacianMatrix.pinv + κ • J)) * P‖ := by
    rw [hsub_eq, norm_neg]
  have hAB : ‖A₀ - B‖ ≤ b * hA₀.isHermitian.minEigenvalue := by
    rw [hnorm_eq]; exact hbound
  have hB_pd : B.PosDef := hA₀.posDef_of_l2_opNorm_sub_le hB hb hAB
  have hrec : reconstructLaplacian M = B⁻¹ - E := by
    rw [reconstructLaplacian_def]
    exact pinv_proj_eq_inv_add_sub hB_pd.isUnit
  have hL : N.laplacianMatrix = A₀⁻¹ - E := by
    rw [inv_pinv_add_consensus_of_connected hconn]
    dsimp only [E, J]
    rw [add_sub_cancel_right]
  have hdiff : reconstructLaplacian M - N.laplacianMatrix = B⁻¹ - A₀⁻¹ := by
    rw [hrec, hL]; abel
  refine ⟨hB_pd, ?_⟩
  rw [hdiff, ← hnorm_eq]
  exact hA₀.l2_opNorm_inv_sub_inv_le hB hb hAB

/-- Quantitative Frobenius-norm (`√(∑ i, ∑ j, (reconstructLaplacian M i j - L_N i j) ^ 2)`)
stability of `reconstructLaplacian` for connected networks. -/
theorem sqrt_sum_sq_sub_laplacian_le [Nonempty V] {N : ResistorNetwork V}
    (hconn : N.Connected) {M : Matrix V V ℝ} (hM : M.IsHermitian) (κ : ℝ) {b : ℝ} (hb : b < 1)
    (hbound : ‖consensusProjMatrix V * (M - (N.laplacianMatrix.pinv + κ • allOnesMatrix V)) *
      consensusProjMatrix V‖ ≤
      b * (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue) :
    Real.sqrt (∑ i : V, ∑ j : V, (reconstructLaplacian M i j - N.laplacianMatrix i j) ^ 2) ≤
      Real.sqrt (Fintype.card V : ℝ) *
        (‖consensusProjMatrix V * (M - (N.laplacianMatrix.pinv + κ • allOnesMatrix V)) *
          consensusProjMatrix V‖ /
          ((1 - b) *
            (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue ^ 2)) := by
  have hnorm := (reconstructLaplacian_posDef_and_l2_opNorm_sub_le hconn hM κ hb hbound).2
  have hfrob : Real.sqrt (∑ i : V, ∑ j : V,
        (reconstructLaplacian M i j - N.laplacianMatrix i j) ^ 2) ≤
      Real.sqrt (Fintype.card V : ℝ) * ‖reconstructLaplacian M - N.laplacianMatrix‖ := by
    simpa only [Matrix.sub_apply] using
      sqrt_sum_sq_le_sqrt_card_mul_l2_opNorm (reconstructLaplacian M - N.laplacianMatrix)
  exact hfrob.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))

/-- Entrywise error bound `|reconstructLaplacian M i j - L_N i j|` under the spectral-ball
stability hypothesis. -/
theorem abs_reconstructLaplacian_sub_laplacianMatrix_le [Nonempty V] {N : ResistorNetwork V}
    (hconn : N.Connected) {M : Matrix V V ℝ} (hM : M.IsHermitian) (κ : ℝ) {b : ℝ} (hb : b < 1)
    (hbound : ‖consensusProjMatrix V * (M - (N.laplacianMatrix.pinv + κ • allOnesMatrix V)) *
      consensusProjMatrix V‖ ≤
      b * (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue)
    (i j : V) :
    |reconstructLaplacian M i j - N.laplacianMatrix i j| ≤
      ‖consensusProjMatrix V * (M - (N.laplacianMatrix.pinv + κ • allOnesMatrix V)) *
        consensusProjMatrix V‖ /
        ((1 - b) *
          (posDef_pinv_add_consensus_of_connected hconn).isHermitian.minEigenvalue ^ 2) := by
  have hnorm := (reconstructLaplacian_posDef_and_l2_opNorm_sub_le hconn hM κ hb hbound).2
  have hent := norm_apply_le_l2_opNorm (reconstructLaplacian M - N.laplacianMatrix) i j
  rw [Matrix.sub_apply, Real.norm_eq_abs] at hent
  exact hent.trans hnorm

end ResolventStability

end LaplacianEigenmodes

end Papers.arxiv_2002_00490

end
