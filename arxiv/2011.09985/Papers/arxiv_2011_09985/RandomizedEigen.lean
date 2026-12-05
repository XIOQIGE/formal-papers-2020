module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedRangeFinder
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2011_09985.Defs
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Generalized Eigenvalue Decomposition, Double-Pass Randomized Eigensolver, and PDE Solve Counts

This module formalizes the discrete generalized eigenvalue problem `(H, C⁻¹)` for the prior-
preconditioned Hessian, bridges to the Banach-space operators `IsGenEigenpair` and
`IsCInvOrthonormal` in `Defs`, the double-pass randomized eigensolver (Algorithm 1) including
`C⁻¹`-orthonormal `QR` factorization and whitened range-projector equivalence, its spectral and
Frobenius projection error properties including the Halko–Martinsson–Tropp high-probability tail
bound, and the exact PDE solve complexity counts for Algorithm 3.

## Main declarations

- **Prior square root, generalized eigenpairs, and dual-operator bridges**:
  `Papers.arxiv_2011_09985.covMat`, `Papers.arxiv_2011_09985.covSqrt`,
  `Papers.arxiv_2011_09985.precondHessian`, `Papers.arxiv_2011_09985.isSymm_covSqrt`,
  `Papers.arxiv_2011_09985.posDef_covSqrt`, `Papers.arxiv_2011_09985.covSqrt_mul_covSqrt`,
  `Papers.arxiv_2011_09985.covSqrt_inv_mul_covSqrt_inv`,
  `Papers.arxiv_2011_09985.isSymm_precondHessian`,
  `Papers.arxiv_2011_09985.genEigenpair_iff_precondHessian`,
  `Papers.arxiv_2011_09985.dotProduct_mulVec_covInv_eq`,
  `Papers.arxiv_2011_09985.genEigenvector_orthog_of_ne`,
  `Papers.arxiv_2011_09985.matrixToDualCLM`,
  `Papers.arxiv_2011_09985.isGenEigenpair_matrixToDualCLM_iff`,
  `Papers.arxiv_2011_09985.isCInvOrthonormal_matrixToDualCLM_iff`.
- **Full generalized spectral decomposition and truncation bounds**:
  `Papers.arxiv_2011_09985.exists_genEigen_spectral_decomp`,
  `Papers.arxiv_2011_09985.abs_trace_sub_sum_le`,
  `Papers.arxiv_2011_09985.abs_quadForm_sub_sum_le`,
  `Papers.arxiv_2011_09985.abs_quadForm_sub_sum_le_mul_covInv_quadForm`.
- **Double-pass randomized eigensolver**:
  `Papers.arxiv_2011_09985.exists_covInv_qr`,
  `Papers.arxiv_2011_09985.projectedHessian`,
  `Papers.arxiv_2011_09985.isSymm_projectedHessian`,
  `Papers.arxiv_2011_09985.exists_doublePassRitz`,
  `Papers.arxiv_2011_09985.ritzVectors_covInv_orthonormal`,
  `Papers.arxiv_2011_09985.ritzVectors_submatrix_covInv_orthonormal`,
  `Papers.arxiv_2011_09985.ritzVectors_diagonalize_hessian`,
  `Papers.arxiv_2011_09985.precondBasis_orthonormal`,
  `Papers.arxiv_2011_09985.projectedHessian_eq_precond`,
  `Papers.arxiv_2011_09985.precond_sketch_eq`,
  `Papers.arxiv_2011_09985.whitenedProjector_eq_rangeProjector_of_qr`,
  `Papers.arxiv_2011_09985.doublePassRitz_exact_of_invariant_range`,
  `Papers.arxiv_2011_09985.frobenius_norm_sq_sub_ritzProjector`,
  `Papers.arxiv_2011_09985.frobenius_norm_sq_sub_ritzProjector_le`,
  `Papers.arxiv_2011_09985.posSemidef_ritz_trace_bounds`,
  `Papers.arxiv_2011_09985.measureReal_frobenius_doublePass_ritz_gt_le_hmt`.
- **PDE solve complexity counts**:
  `Papers.arxiv_2011_09985.saaTotalPDESolves`,
  `Papers.arxiv_2011_09985.doublePassHessianActions`,
  `Papers.arxiv_2011_09985.doublePassLinearizedPDESolves`,
  `Papers.arxiv_2011_09985.taylorCostLinearizedPDESolvesActual`,
  `Papers.arxiv_2011_09985.taylorCostLinearizedPDESolvesStated`,
  `Papers.arxiv_2011_09985.taylorGradLinearizedPDESolves`,
  `Papers.arxiv_2011_09985.taylorCostLinearizedPDESolvesActual_eq_stated_add`,
  `Papers.arxiv_2011_09985.taylorGradLinearizedPDESolves_eq`.

## Source correspondence

- `arXiv:2011.09985v1` (`article.tex`):
  - Section 3.3, , , ,
    , , :
    `covMat`, `covSqrt`, `precondHessian`, `genEigenpair_iff_precondHessian`,
    `dotProduct_mulVec_covInv_eq`, `genEigenvector_orthog_of_ne`, `matrixToDualCLM`,
    `isGenEigenpair_matrixToDualCLM_iff`, `isCInvOrthonormal_matrixToDualCLM_iff`,
    `exists_genEigen_spectral_decomp`, `abs_trace_sub_sum_le`,
    `abs_quadForm_sub_sum_le`, `abs_quadForm_sub_sum_le_mul_covInv_quadForm`.
  - Section 3.3, Algorithm 1:
    `exists_covInv_qr`, `projectedHessian`, `exists_doublePassRitz`,
    `ritzVectors_covInv_orthonormal`, `ritzVectors_submatrix_covInv_orthonormal`,
    `ritzVectors_diagonalize_hessian`, `precondBasis_orthonormal`, `projectedHessian_eq_precond`,
    `precond_sketch_eq`, `whitenedProjector_eq_rangeProjector_of_qr`,
    `doublePassRitz_exact_of_invariant_range`, `frobenius_norm_sq_sub_ritzProjector`,
    `frobenius_norm_sq_sub_ritzProjector_le`, `posSemidef_ritz_trace_bounds`,
    `measureReal_frobenius_doublePass_ritz_gt_le_hmt`.
  - Section 4.4.2 and Algorithm 3:
    `saaTotalPDESolves`, `doublePassHessianActions`, `doublePassLinearizedPDESolves`,
    `taylorCostLinearizedPDESolvesActual`, `taylorCostLinearizedPDESolvesStated`,
    `taylorGradLinearizedPDESolves`, `taylorCostLinearizedPDESolvesActual_eq_stated_add`,
    `taylorGradLinearizedPDESolves_eq`.

## Formalization Notes

- `arXiv:2011.09985v1`, Section 4.4.2 and Algorithm 3: each Hessian
  action in Algorithm 1 requires 2 linearized PDE solves (incremental state and incremental
  adjoint), so `2 * (N + c)` Hessian actions require `4 * (N + c)` linearized PDE solves. The
  summary in Section 4.4.2 and comments in Steps 5–6 of Algorithm 3 state `2 * (Nq + c)` and
  `2 * (Nf + c)` linearized PDE solves (total `2 * (Nq + c) + 2 * (Nf + c) + 2`), omitting the
  factor of `2` per Hessian action; the actual count is `4 * (Nq + c) + 4 * (Nf + c) + 2`,
  exceeding the stated count by `2 * (Nq + Nf + 2 * c)` (see
  `taylorCostLinearizedPDESolvesActual_eq_stated_add` and `taylorCost_stated_lt_actual_example`).
-/

public section

noncomputable section

open Matrix
open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2011_09985

/-! ### 1. Prior Square Root, Generalized Eigenpairs, and Dual-Operator Bridges -/

section GeneralizedEigen

variable {n : ℕ}

/-- The discrete covariance matrix `C := Cinv⁻¹` associated to a precision matrix `Cinv`. -/
def covMat (Cinv : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Cinv⁻¹

/-- Definitional unfolding of `covMat`. -/
theorem covMat_def (Cinv : Matrix (Fin n) (Fin n) ℝ) : covMat Cinv = Cinv⁻¹ := by
  rfl

/-- The symmetric positive definite square root `C^{1/2} := CFC.sqrt (Cinv⁻¹)`. -/
def covSqrt (Cinv : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt (covMat Cinv)

/-- Definitional unfolding of `covSqrt`. -/
theorem covSqrt_def (Cinv : Matrix (Fin n) (Fin n) ℝ) :
    covSqrt Cinv = CFC.sqrt (covMat Cinv) := by
  rfl

/-- The prior-preconditioned Hessian `C^{1/2} H C^{1/2}`. -/
def precondHessian (H Cinv : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  covSqrt Cinv * H * covSqrt Cinv

/-- Definitional unfolding of `precondHessian`. -/
theorem precondHessian_def (H Cinv : Matrix (Fin n) (Fin n) ℝ) :
    precondHessian H Cinv = covSqrt Cinv * H * covSqrt Cinv := by
  rfl

/-- When `Cinv` is positive definite, `covMat Cinv = Cinv⁻¹` is positive definite. -/
theorem posDef_covMat {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef) :
    (covMat Cinv).PosDef :=
  hCinv.inv

/-- `covSqrt Cinv` is always symmetric (`(covSqrt Cinv)ᵀ = covSqrt Cinv`). -/
theorem isSymm_covSqrt (Cinv : Matrix (Fin n) (Fin n) ℝ) : (covSqrt Cinv).IsSymm := by
  rw [covSqrt_def]
  simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (covMat Cinv))).isHermitian.eq

/-- Transpose simplification for `covSqrt Cinv`. -/
@[simp, grind =]
theorem transpose_covSqrt (Cinv : Matrix (Fin n) (Fin n) ℝ) :
    (covSqrt Cinv)ᵀ = covSqrt Cinv :=
  (isSymm_covSqrt Cinv).eq

/-- `covSqrt Cinv * covSqrt Cinv = covMat Cinv` whenever `Cinv` is positive definite. -/
theorem covSqrt_mul_covSqrt {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef) :
    covSqrt Cinv * covSqrt Cinv = covMat Cinv :=
  CFC.sqrt_mul_sqrt_self (covMat Cinv) (posDef_covMat hCinv).posSemidef.nonneg

/-- `covSqrt Cinv` is positive definite whenever `Cinv` is positive definite. -/
theorem posDef_covSqrt {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef) :
    (covSqrt Cinv).PosDef := by
  have hC : (covMat Cinv).PosDef := posDef_covMat hCinv
  have hpsd : (covSqrt Cinv).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (covMat Cinv))
  have hunit : IsUnit (covSqrt Cinv) := hC.isStrictlyPositive.isUnit_cfcSqrt (covMat Cinv)
  exact hpsd.posDef_iff_isUnit.mpr hunit

/-- `(covSqrt Cinv)⁻¹` is symmetric. -/
theorem isSymm_covSqrt_inv (Cinv : Matrix (Fin n) (Fin n) ℝ) :
    (covSqrt Cinv)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, transpose_covSqrt]

/-- Transpose simplification for `(covSqrt Cinv)⁻¹`. -/
@[simp, grind =]
theorem transpose_covSqrt_inv (Cinv : Matrix (Fin n) (Fin n) ℝ) :
    (covSqrt Cinv)⁻¹ᵀ = (covSqrt Cinv)⁻¹ :=
  (isSymm_covSqrt_inv Cinv).eq

/-- `covSqrt Cinv * (covSqrt Cinv)⁻¹ = 1` when `Cinv` is positive definite. -/
theorem covSqrt_mul_covSqrt_inv {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef) :
    covSqrt Cinv * (covSqrt Cinv)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (posDef_covSqrt hCinv).isUnit)

/-- `(covSqrt Cinv)⁻¹ * covSqrt Cinv = 1` when `Cinv` is positive definite. -/
theorem covSqrt_inv_mul_covSqrt {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef) :
    (covSqrt Cinv)⁻¹ * covSqrt Cinv = 1 :=
  Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (posDef_covSqrt hCinv).isUnit)

/-- `(covSqrt Cinv)⁻¹ * (covSqrt Cinv)⁻¹ = Cinv` whenever `Cinv` is positive definite. -/
theorem covSqrt_inv_mul_covSqrt_inv {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef) :
    (covSqrt Cinv)⁻¹ * (covSqrt Cinv)⁻¹ = Cinv := by
  have hinv_inv : (covMat Cinv)⁻¹ = Cinv := by
    let _ := hCinv.isUnit.invertible
    exact Matrix.inv_inv_of_invertible Cinv
  calc (covSqrt Cinv)⁻¹ * (covSqrt Cinv)⁻¹
      = (covSqrt Cinv * covSqrt Cinv)⁻¹ := (Matrix.mul_inv_rev _ _).symm
    _ = (covMat Cinv)⁻¹ := by rw [covSqrt_mul_covSqrt hCinv]
    _ = Cinv := hinv_inv

/-- `covMat Cinv * Cinv = 1` when `Cinv` is positive definite. -/
theorem covMat_mul_covInv {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef) :
    covMat Cinv * Cinv = 1 :=
  Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hCinv.isUnit)

/-- `Cinv * covMat Cinv = 1` when `Cinv` is positive definite. -/
theorem covInv_mul_covMat {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef) :
    Cinv * covMat Cinv = 1 :=
  Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hCinv.isUnit)

/-- `covSqrt Cinv * Cinv = (covSqrt Cinv)⁻¹` when `Cinv` is positive definite. -/
theorem covSqrt_mul_covInv {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef) :
    covSqrt Cinv * Cinv = (covSqrt Cinv)⁻¹ := by
  calc covSqrt Cinv * Cinv
      = covSqrt Cinv * ((covSqrt Cinv)⁻¹ * (covSqrt Cinv)⁻¹) := by
          rw [covSqrt_inv_mul_covSqrt_inv hCinv]
    _ = (covSqrt Cinv * (covSqrt Cinv)⁻¹) * (covSqrt Cinv)⁻¹ := by rw [Matrix.mul_assoc]
    _ = (covSqrt Cinv)⁻¹ := by rw [covSqrt_mul_covSqrt_inv hCinv, Matrix.one_mul]

/-- `(covSqrt Cinv)⁻¹ * covMat Cinv = covSqrt Cinv` when `Cinv` is positive definite. -/
theorem covSqrt_inv_mul_covMat {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef) :
    (covSqrt Cinv)⁻¹ * covMat Cinv = covSqrt Cinv := by
  calc (covSqrt Cinv)⁻¹ * covMat Cinv
      = (covSqrt Cinv)⁻¹ * (covSqrt Cinv * covSqrt Cinv) := by rw [covSqrt_mul_covSqrt hCinv]
    _ = ((covSqrt Cinv)⁻¹ * covSqrt Cinv) * covSqrt Cinv := by rw [Matrix.mul_assoc]
    _ = covSqrt Cinv := by rw [covSqrt_inv_mul_covSqrt hCinv, Matrix.one_mul]

/-- If `H` is symmetric, the prior-preconditioned Hessian `C^{1/2} H C^{1/2}` is symmetric. -/
theorem isSymm_precondHessian {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (Cinv : Matrix (Fin n) (Fin n) ℝ) : (precondHessian H Cinv).IsSymm := by
  rw [Matrix.IsSymm, precondHessian_def, Matrix.transpose_mul, Matrix.transpose_mul,
    transpose_covSqrt, hH.eq, Matrix.mul_assoc]

/-- If `H` is positive semidefinite, then `precondHessian H Cinv` is positive semidefinite. -/
theorem posSemidef_precondHessian {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    (Cinv : Matrix (Fin n) (Fin n) ℝ) : (precondHessian H Cinv).PosSemidef := by
  rw [precondHessian_def]
  have hEq : covSqrt Cinv * H * covSqrt Cinv = (covSqrt Cinv)ᴴ * H * covSqrt Cinv := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_covSqrt]
  rw [hEq]
  exact hH.conjTranspose_mul_mul_same (covSqrt Cinv)

/-- Equivalence of the generalized eigenvalue problem `H ψ = λ C⁻¹ ψ` with the symmetric standard
eigenvalue problem `(C^{1/2} H C^{1/2}) (C^{-1/2} ψ) = λ (C^{-1/2} ψ)`. -/
theorem genEigenpair_iff_precondHessian {H Cinv : Matrix (Fin n) (Fin n) ℝ}
    (hCinv : Cinv.PosDef) (lam : ℝ) (ψ : Fin n → ℝ) :
    H *ᵥ ψ = lam • (Cinv *ᵥ ψ) ↔
      precondHessian H Cinv *ᵥ ((covSqrt Cinv)⁻¹ *ᵥ ψ) = lam • ((covSqrt Cinv)⁻¹ *ᵥ ψ) := by
  have hS : covSqrt Cinv * (covSqrt Cinv)⁻¹ = 1 := covSqrt_mul_covSqrt_inv hCinv
  have hSi : (covSqrt Cinv)⁻¹ * covSqrt Cinv = 1 := covSqrt_inv_mul_covSqrt hCinv
  have hSCinv : covSqrt Cinv * Cinv = (covSqrt Cinv)⁻¹ := covSqrt_mul_covInv hCinv
  have hLHS : precondHessian H Cinv *ᵥ ((covSqrt Cinv)⁻¹ *ᵥ ψ) = covSqrt Cinv *ᵥ (H *ᵥ ψ) := by
    rw [precondHessian_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, hS, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hRHS : lam • ((covSqrt Cinv)⁻¹ *ᵥ ψ) = covSqrt Cinv *ᵥ (lam • (Cinv *ᵥ ψ)) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hSCinv]
  rw [hLHS, hRHS]
  constructor
  · intro h; rw [h]
  · intro h
    have h' := congrArg ((covSqrt Cinv)⁻¹ *ᵥ ·) h
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hSi, Matrix.one_mul,
      Matrix.one_mulVec] using h'

/-- `C⁻¹`-inner product invariance under the whitening map `ψ ↦ C^{-1/2} ψ`. -/
theorem dotProduct_mulVec_covInv_eq {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef)
    (ψ₁ ψ₂ : Fin n → ℝ) :
    ψ₁ ⬝ᵥ (Cinv *ᵥ ψ₂) = ((covSqrt Cinv)⁻¹ *ᵥ ψ₁) ⬝ᵥ ((covSqrt Cinv)⁻¹ *ᵥ ψ₂) := by
  have hC : Cinv = (covSqrt Cinv)⁻¹ * (covSqrt Cinv)⁻¹ :=
    (covSqrt_inv_mul_covSqrt_inv hCinv).symm
  calc ψ₁ ⬝ᵥ (Cinv *ᵥ ψ₂)
      = ψ₁ ⬝ᵥ (((covSqrt Cinv)⁻¹ * (covSqrt Cinv)⁻¹) *ᵥ ψ₂) := by nth_rw 1 [hC]
    _ = ψ₁ ⬝ᵥ ((covSqrt Cinv)⁻¹ *ᵥ ((covSqrt Cinv)⁻¹ *ᵥ ψ₂)) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (ψ₁ ᵥ* (covSqrt Cinv)⁻¹) ⬝ᵥ ((covSqrt Cinv)⁻¹ *ᵥ ψ₂) := by
          rw [Matrix.dotProduct_mulVec]
    _ = ((covSqrt Cinv)⁻¹ *ᵥ ψ₁) ⬝ᵥ ((covSqrt Cinv)⁻¹ *ᵥ ψ₂) := by
          congr 1
          rw [← Matrix.mulVec_transpose, transpose_covSqrt_inv]

/-- Generalized eigenvectors corresponding to distinct eigenvalues are `C⁻¹`-orthogonal. -/
theorem genEigenvector_orthog_of_ne {H Cinv : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hCinv : Cinv.PosDef) {lam₁ lam₂ : ℝ} {ψ₁ ψ₂ : Fin n → ℝ}
    (h₁ : H *ᵥ ψ₁ = lam₁ • (Cinv *ᵥ ψ₁)) (h₂ : H *ᵥ ψ₂ = lam₂ • (Cinv *ᵥ ψ₂))
    (hne : lam₁ ≠ lam₂) :
    ψ₁ ⬝ᵥ (Cinv *ᵥ ψ₂) = 0 := by
  have h1 : lam₁ * (ψ₁ ⬝ᵥ (Cinv *ᵥ ψ₂)) = ψ₁ ⬝ᵥ (H *ᵥ ψ₂) := by
    calc lam₁ * (ψ₁ ⬝ᵥ (Cinv *ᵥ ψ₂))
        = (lam₁ • (Cinv *ᵥ ψ₁)) ⬝ᵥ ψ₂ := by
            rw [smul_dotProduct, smul_eq_mul, Matrix.dotProduct_mulVec,
              ← Matrix.vecMul_transpose, hCinv.isHermitian.isSymm.eq, dotProduct_comm]
      _ = (H *ᵥ ψ₁) ⬝ᵥ ψ₂ := by rw [h₁]
      _ = ψ₁ ⬝ᵥ (H *ᵥ ψ₂) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hH.eq, dotProduct_comm]
  have h2 : lam₂ * (ψ₁ ⬝ᵥ (Cinv *ᵥ ψ₂)) = ψ₁ ⬝ᵥ (H *ᵥ ψ₂) := by
    rw [h₂, dotProduct_smul, smul_eq_mul]
  have hsub : (lam₁ - lam₂) * (ψ₁ ⬝ᵥ (Cinv *ᵥ ψ₂)) = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Trace equality `(precondHessian H Cinv).trace = (covMat Cinv * H).trace`. -/
theorem trace_precondHessian_eq_trace_covMat_mul {H Cinv : Matrix (Fin n) (Fin n) ℝ}
    (hCinv : Cinv.PosDef) :
    (precondHessian H Cinv).trace = (covMat Cinv * H).trace := by
  rw [precondHessian_def, covSqrt_def,
    (posDef_covMat hCinv).posSemidef.trace_sqrt_mul_mul_sqrt H, Matrix.trace_mul_comm]

/-- Full spectral decomposition of the generalized eigenvalue problem `(H, C⁻¹)` for symmetric
`H` and positive definite `Cinv`: there exist eigenvalues `lam : Fin n → ℝ` and `C⁻¹`-orthonormal
generalized eigenvectors `ψ : Fin n → (Fin n → ℝ)` recovering both the exact trace
`trace(C H) = ∑ i, lam i` and the exact quadratic form
`x ⬝ᵥ (H *ᵥ x) = ∑ i, lam i * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2`. -/
theorem exists_genEigen_spectral_decomp {H Cinv : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hCinv : Cinv.PosDef) :
    ∃ (lam : Fin n → ℝ) (ψ : Fin n → (Fin n → ℝ)),
      (∀ i, H *ᵥ ψ i = lam i • (Cinv *ᵥ ψ i)) ∧
      (∀ i j, ψ i ⬝ᵥ (Cinv *ᵥ ψ j) = if i = j then 1 else 0) ∧
      ((precondHessian H Cinv).trace = (covMat Cinv * H).trace ∧
        (covMat Cinv * H).trace = ∑ i : Fin n, lam i) ∧
      (∀ x : Fin n → ℝ, x ⬝ᵥ (H *ᵥ x) = ∑ i : Fin n, lam i * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2) := by
  have hHt : (precondHessian H Cinv).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_precondHessian hH Cinv)
  let lam : Fin n → ℝ := hHt.eigenvalues
  let v : Fin n → (Fin n → ℝ) := fun i ↦ ⇑(hHt.eigenvectorBasis i)
  let ψ : Fin n → (Fin n → ℝ) := fun i ↦ covSqrt Cinv *ᵥ v i
  have hv_recover (i : Fin n) : (covSqrt Cinv)⁻¹ *ᵥ ψ i = v i := by
    simp only [ψ, Matrix.mulVec_mulVec, covSqrt_inv_mul_covSqrt hCinv, Matrix.one_mulVec]
  have hv_orth (i j : Fin n) : v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    have hinner := orthonormal_iff_ite.mp hHt.eigenvectorBasis.orthonormal i j
    simpa only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      mul_comm] using hinner
  refine ⟨lam, ψ, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [genEigenpair_iff_precondHessian hCinv, hv_recover]
    exact hHt.mulVec_eigenvectorBasis i
  · intro i j
    rw [dotProduct_mulVec_covInv_eq hCinv, hv_recover, hv_recover, hv_orth]
  · refine ⟨trace_precondHessian_eq_trace_covMat_mul hCinv, ?_⟩
    rw [← trace_precondHessian_eq_trace_covMat_mul hCinv]
    simpa only [lam, RCLike.ofReal_real_eq_id, id_eq] using hHt.trace_eq_sum_eigenvalues
  · intro x
    let y : Fin n → ℝ := (covSqrt Cinv)⁻¹ *ᵥ x
    have hx_eq : x = covSqrt Cinv *ᵥ y := by
      simp only [y, Matrix.mulVec_mulVec, covSqrt_mul_covSqrt_inv hCinv, Matrix.one_mulVec]
    have hquad_y : x ⬝ᵥ (H *ᵥ x) = y ⬝ᵥ (precondHessian H Cinv *ᵥ y) := by
      calc x ⬝ᵥ (H *ᵥ x)
          = (covSqrt Cinv *ᵥ y) ⬝ᵥ (H *ᵥ (covSqrt Cinv *ᵥ y)) := by rw [hx_eq]
        _ = y ⬝ᵥ ((covSqrt Cinv)ᵀ *ᵥ (H *ᵥ (covSqrt Cinv *ᵥ y))) := by
              rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
        _ = y ⬝ᵥ (precondHessian H Cinv *ᵥ y) := by
              rw [transpose_covSqrt, precondHessian_def, Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hcoeff (i : Fin n) : x ⬝ᵥ (Cinv *ᵥ ψ i) = y ⬝ᵥ v i := by
      rw [dotProduct_mulVec_covInv_eq hCinv, hv_recover]
    rw [hquad_y]
    simp_rw [hcoeff]
    let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
    have hy_repr : yE = ∑ i : Fin n, (y ⬝ᵥ v i) • hHt.eigenvectorBasis i := by
      have hsum := hHt.eigenvectorBasis.sum_repr' yE
      refine hsum.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp only [yE, v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    have hy_vec : y = ∑ i : Fin n, (y ⬝ᵥ v i) • v i := by
      ext j
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hy_repr
      have hsum_apply :
          (∑ i : Fin n, (y ⬝ᵥ v i) • hHt.eigenvectorBasis i).ofLp j =
            ∑ i : Fin n, (y ⬝ᵥ v i) * v i j := by
        simp [v]
      simpa only [yE, hsum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hHy : precondHessian H Cinv *ᵥ y = ∑ i : Fin n, (lam i * (y ⬝ᵥ v i)) • v i := by
      conv_lhs => rw [hy_vec]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, hHt.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
    rw [hHy, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
    ring

/-- Rank-`S` trace truncation error bound: if `trace(C H) = ∑ i, lam i`, then for any index subset
`S : Finset (Fin n)`, `|(C * H).trace - ∑ i ∈ S, lam i| ≤ ∑ i ∈ Sᶜ, |lam i|`. -/
theorem abs_trace_sub_sum_le {H Cinv : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (htrace : (covMat Cinv * H).trace = ∑ i : Fin n, lam i) (S : Finset (Fin n)) :
    |(covMat Cinv * H).trace - ∑ i ∈ S, lam i| ≤ ∑ i ∈ Sᶜ, |lam i| := by
  have hsplit : ∑ i : Fin n, lam i = (∑ i ∈ S, lam i) + ∑ i ∈ Sᶜ, lam i :=
    (Finset.sum_add_sum_compl S lam).symm
  rw [htrace, hsplit, add_sub_cancel_left]
  exact Finset.abs_sum_le_sum_abs lam Sᶜ

/-- Rank-`S` quadratic form truncation error bound in terms of tail eigenvalues. -/
theorem abs_quadForm_sub_sum_le {H Cinv : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {ψ : Fin n → (Fin n → ℝ)}
    (hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ (H *ᵥ x) = ∑ i : Fin n, lam i * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2)
    (S : Finset (Fin n)) (x : Fin n → ℝ) :
    |x ⬝ᵥ (H *ᵥ x) - ∑ i ∈ S, lam i * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2| ≤
      ∑ i ∈ Sᶜ, |lam i| * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2 := by
  let f : Fin n → ℝ := fun i ↦ lam i * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2
  have hsplit : ∑ i : Fin n, f i = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, f i :=
    (Finset.sum_add_sum_compl S f).symm
  rw [hquad x, show (∑ i : Fin n, lam i * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2) = ∑ i : Fin n, f i from rfl,
    hsplit, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs f Sᶜ).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f]
  rw [abs_mul, abs_of_nonneg (sq_nonneg (x ⬝ᵥ (Cinv *ᵥ ψ i)))]

/-- Parseval identity in the `C⁻¹`-norm for a `C⁻¹`-orthonormal basis of `Fin n → ℝ`. -/
theorem sum_sq_dotProduct_covInv_eq {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef)
    {ψ : Fin n → (Fin n → ℝ)} (horth : ∀ i j, ψ i ⬝ᵥ (Cinv *ᵥ ψ j) = if i = j then 1 else 0)
    (x : Fin n → ℝ) :
    ∑ i : Fin n, (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2 = x ⬝ᵥ (Cinv *ᵥ x) := by
  let v : Fin n → (Fin n → ℝ) := fun i ↦ (covSqrt Cinv)⁻¹ *ᵥ ψ i
  let y : Fin n → ℝ := (covSqrt Cinv)⁻¹ *ᵥ x
  have hv_orth : Orthonormal ℝ (fun i : Fin n ↦ WithLp.toLp 2 (v i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := horth i j
    rw [dotProduct_mulVec_covInv_eq hCinv] at h
    simpa only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      mul_comm] using h
  have htop : Submodule.span ℝ (Set.range fun i : Fin n ↦ WithLp.toLp 2 (v i)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card hv_orth.linearIndependent, finrank_euclideanSpace]
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hv_orth (by rw [htop, Submodule.top_orthogonal_eq_bot])
  have hparseval := b.sum_sq_norm_inner_right (WithLp.toLp 2 y)
  have hlhs : ∑ i : Fin n, (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2 =
      ∑ i : Fin n, ‖⟪b i, WithLp.toLp 2 y⟫‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_mulVec_covInv_eq hCinv, Real.norm_eq_abs, sq_abs]
    congr 1
    have hbi : b i = WithLp.toLp 2 (v i) := by simp [b]
    rw [hbi]
    simp only [v, y, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  have hrhs : ‖WithLp.toLp 2 y‖ ^ 2 = x ⬝ᵥ (Cinv *ᵥ x) := by
    rw [dotProduct_mulVec_covInv_eq hCinv, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hlhs, hparseval, hrhs]

/-- Uniform tail-eigenvalue bound on the rank-`S` quadratic form truncation error: if
`|lam i| ≤ M` for all `i ∈ Sᶜ`, then
`|x ⬝ᵥ (H *ᵥ x) - ∑ i ∈ S, lam i * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2| ≤ M * (x ⬝ᵥ (Cinv *ᵥ x))`. -/
theorem abs_quadForm_sub_sum_le_mul_covInv_quadForm {H Cinv : Matrix (Fin n) (Fin n) ℝ}
    (hCinv : Cinv.PosDef) {lam : Fin n → ℝ} {ψ : Fin n → (Fin n → ℝ)}
    (horth : ∀ i j, ψ i ⬝ᵥ (Cinv *ᵥ ψ j) = if i = j then 1 else 0)
    (hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ (H *ᵥ x) = ∑ i : Fin n, lam i * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2)
    (S : Finset (Fin n)) {M : ℝ} (hM : ∀ i ∈ Sᶜ, |lam i| ≤ M) (hM0 : 0 ≤ M) (x : Fin n → ℝ) :
    |x ⬝ᵥ (H *ᵥ x) - ∑ i ∈ S, lam i * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2| ≤
      M * (x ⬝ᵥ (Cinv *ᵥ x)) := by
  calc |x ⬝ᵥ (H *ᵥ x) - ∑ i ∈ S, lam i * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2|
      ≤ ∑ i ∈ Sᶜ, |lam i| * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2 :=
        abs_quadForm_sub_sum_le hquad S x
    _ ≤ ∑ i ∈ Sᶜ, M * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2 :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hM i hi) (sq_nonneg _)
    _ ≤ ∑ i : Fin n, M * (x ⬝ᵥ (Cinv *ᵥ ψ i)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
          mul_nonneg hM0 (sq_nonneg _)
    _ = M * (x ⬝ᵥ (Cinv *ᵥ x)) := by
        rw [← Finset.mul_sum, sum_sq_dotProduct_covInv_eq hCinv horth x]

/-- Continuous linear operator from `EuclideanSpace ℝ (Fin n)` to its strong dual induced by a
matrix `A : Matrix (Fin n) (Fin n) ℝ` via `(u, v) ↦ v.ofLp ⬝ᵥ (A *ᵥ u.ofLp)`. -/
def matrixToDualCLM (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A)

/-- Definitional unfolding of `matrixToDualCLM`. -/
theorem matrixToDualCLM_def (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixToDualCLM A =
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  rfl

/-- Pointwise evaluation of `matrixToDualCLM A` as the Euclidean bilinear pairing
`(u, v) ↦ v.ofLp ⬝ᵥ (A *ᵥ u.ofLp)`. -/
@[simp, grind =]
theorem matrixToDualCLM_apply_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    matrixToDualCLM A u v = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
  rw [matrixToDualCLM_def, ContinuousLinearMap.comp_apply]
  change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A u, v⟫ = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp)
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]

/-- When `A` is symmetric, `matrixToDualCLM A` defines a symmetric bilinear pairing on
`EuclideanSpace ℝ (Fin n)`. -/
theorem matrixToDualCLM_symm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    matrixToDualCLM A u v = matrixToDualCLM A v u := by
  rw [matrixToDualCLM_apply_apply, matrixToDualCLM_apply_apply, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, hA.eq, dotProduct_comm]

/-- Equivalence between the matrix generalized eigenvalue equation `H *ᵥ ψ = lam • (Cinv *ᵥ ψ)` and
`IsGenEigenpair (matrixToDualCLM H) (matrixToDualCLM Cinv) lam (WithLp.toLp 2 ψ)`. -/
theorem isGenEigenpair_matrixToDualCLM_iff (H Cinv : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (ψ : Fin n → ℝ) :
    IsGenEigenpair (matrixToDualCLM H) (matrixToDualCLM Cinv) lam (WithLp.toLp 2 ψ) ↔
      H *ᵥ ψ = lam • (Cinv *ᵥ ψ) := by
  rw [isGenEigenpair_iff, matrixToDualCLM_def, matrixToDualCLM_def]
  constructor
  · intro h
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) H (WithLp.toLp 2 ψ) =
        lam • Matrix.toEuclideanCLM (𝕜 := ℝ) Cinv (WithLp.toLp 2 ψ) := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      simpa [map_smul] using h
    have h2 := congrArg WithLp.ofLp h1
    simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_toLp, WithLp.ofLp_smul] using h2
  · intro h
    ext v
    change matrixToDualCLM H (WithLp.toLp 2 ψ) v =
      (lam • matrixToDualCLM Cinv (WithLp.toLp 2 ψ)) v
    simp [h, dotProduct_smul]

/-- Equivalence between matrix `C⁻¹`-orthonormality `Ψᵀ * Cinv * Ψ = 1` and
`IsCInvOrthonormal (matrixToDualCLM Cinv) (fun i ↦ WithLp.toLp 2 (Ψ.col i))`. -/
theorem isCInvOrthonormal_matrixToDualCLM_iff {r : ℕ} (Cinv : Matrix (Fin n) (Fin n) ℝ)
    (Ψ : Matrix (Fin n) (Fin r) ℝ) :
    IsCInvOrthonormal (matrixToDualCLM Cinv) (fun i : Fin r ↦ WithLp.toLp 2 (Ψ.col i)) ↔
      Ψᵀ * Cinv * Ψ = 1 := by
  have hentry (i j : Fin r) :
      (Ψᵀ * Cinv * Ψ) i j = Ψ.col i ⬝ᵥ (Cinv *ᵥ Ψ.col j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [isCInvOrthonormal_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [matrixToDualCLM_apply_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, ← hentry i j,
    Matrix.one_apply]

end GeneralizedEigen

/-! ### 2. Double-Pass Randomized Generalized Eigensolver -/

section DoublePassRandomizedSVD

variable {n r : ℕ}

/-- Existence of a `C⁻¹`-orthonormal `QR` factorization: for any positive definite precision matrix
`Cinv : Matrix (Fin n) (Fin n) ℝ`, `r ≤ n`, and sketch matrix `Y : Matrix (Fin n) (Fin r) ℝ`,
there exist `Q : Matrix (Fin n) (Fin r) ℝ` and an upper-triangular matrix
`R : Matrix (Fin r) (Fin r) ℝ` (`∀ i j, j < i → R i j = 0`) such that `Y = Q * R` and
`Qᵀ * Cinv * Q = 1`. -/
theorem exists_covInv_qr {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef)
    (hr : r ≤ n) (Y : Matrix (Fin n) (Fin r) ℝ) :
    ∃ (Q : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ),
      (∀ i j : Fin r, j < i → R i j = 0) ∧ Y = Q * R ∧ Qᵀ * Cinv * Q = 1 := by
  let Ytilde : Matrix (Fin n) (Fin r) ℝ := (covSqrt Cinv)⁻¹ * Y
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : (k : ℕ) < r then WithLp.toLp 2 (Ytilde.col ⟨k, hk⟩) else 0
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  let Qtilde : Matrix (Fin n) (Fin r) ℝ :=
    Matrix.of fun i j ↦ (b (Fin.castLE hr j)).ofLp i
  let R : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j ↦ ⟪b (Fin.castLE hr i), f (Fin.castLE hr j)⟫
  let Q : Matrix (Fin n) (Fin r) ℝ := covSqrt Cinv * Qtilde
  have hR_tri : ∀ i j : Fin r, j < i → R i j = 0 := fun i j hij ↦
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hdim f
      (Fin.lt_def.mpr (Fin.lt_def.mp hij))
  have hQt_orth : Qtildeᵀ * Qtilde = 1 := by
    ext i j
    have hb := orthonormal_iff_ite.mp b.orthonormal (Fin.castLE hr i) (Fin.castLE hr j)
    rw [PiLp.inner_apply] at hb
    simpa only [Qtilde, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      RCLike.inner_apply, conj_trivial, mul_comm, Fin.castLE_inj, Matrix.one_apply] using hb
  have hYtilde_eq : Ytilde = Qtilde * R := by
    ext i j
    have hfj : f (Fin.castLE hr j) = WithLp.toLp 2 (Ytilde.col j) := by
      simp only [f, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
    have hexp := b.sum_repr' (f (Fin.castLE hr j))
    have hsub : ∑ k : Fin n, ⟪b k, f (Fin.castLE hr j)⟫ • b k =
        ∑ l : Fin r, ⟪b (Fin.castLE hr l), f (Fin.castLE hr j)⟫ • b (Fin.castLE hr l) := by
      have hmap : ∑ l : Fin r, ⟪b (Fin.castLE hr l), f (Fin.castLE hr j)⟫ • b (Fin.castLE hr l) =
          ∑ k ∈ Finset.univ.map (Fin.castLEEmb hr), ⟪b k, f (Fin.castLE hr j)⟫ • b k := by
        rw [Finset.sum_map]; rfl
      rw [hmap]
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_).symm
      have hjk : Fin.castLE hr j < k := by
        have hkr : ¬ (k : ℕ) < r := fun hlt ↦
          hk_not (Finset.mem_map.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, rfl⟩)
        exact Fin.lt_def.mpr (lt_of_lt_of_le j.isLt (not_lt.mp hkr))
      rw [InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hdim f hjk, zero_smul]
    rw [hsub] at hexp
    conv_rhs at hexp => rw [hfj]
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hexp.symm
    simpa only [WithLp.ofLp_toLp, Matrix.col_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Qtilde, R, Matrix.of_apply,
      mul_comm] using hi
  refine ⟨Q, R, hR_tri, ?_, ?_⟩
  · calc Y = 1 * Y := (Matrix.one_mul Y).symm
      _ = (covSqrt Cinv * (covSqrt Cinv)⁻¹) * Y := by rw [covSqrt_mul_covSqrt_inv hCinv]
      _ = covSqrt Cinv * Ytilde := by simp only [Ytilde, Matrix.mul_assoc]
      _ = Q * R := by simp only [Q, hYtilde_eq, Matrix.mul_assoc]
  · calc Qᵀ * Cinv * Q
        = Qtildeᵀ * ((covSqrt Cinv * Cinv) * covSqrt Cinv) * Qtilde := by
            simp only [Q, Matrix.transpose_mul, transpose_covSqrt, Matrix.mul_assoc]
      _ = Qtildeᵀ * Qtilde := by
            rw [covSqrt_mul_covInv hCinv, covSqrt_inv_mul_covSqrt hCinv, Matrix.mul_one]
      _ = 1 := hQt_orth

/-- The projected `r × r` Rayleigh–Ritz matrix `T := Qᵀ * H * Q` associated to a Hessian matrix
`H` and basis matrix `Q`. -/
def projectedHessian (H : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Qᵀ * H * Q

/-- Definitional unfolding of `projectedHessian`. -/
theorem projectedHessian_def (H : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin r) ℝ) :
    projectedHessian H Q = Qᵀ * H * Q := by
  rfl

/-- If `H` is symmetric, then the projected matrix `projectedHessian H Q = Qᵀ * H * Q` is
symmetric. -/
theorem isSymm_projectedHessian {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (Q : Matrix (Fin n) (Fin r) ℝ) : (projectedHessian H Q).IsSymm := by
  rw [Matrix.IsSymm, projectedHessian_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]

/-- Existence of an orthogonal eigendecomposition `projectedHessian H Q = S * diagonal Λ * Sᵀ`
with `Sᵀ * S = 1` and `S * Sᵀ = 1` whenever `H` is symmetric. -/
theorem exists_doublePassRitz {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (Q : Matrix (Fin n) (Fin r) ℝ) :
    ∃ (S : Matrix (Fin r) (Fin r) ℝ) (Λ : Fin r → ℝ),
      Sᵀ * S = 1 ∧ S * Sᵀ = 1 ∧ projectedHessian H Q = S * Matrix.diagonal Λ * Sᵀ := by
  have hT : (projectedHessian H Q).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_projectedHessian hH Q)
  refine ⟨(hT.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ), hT.eigenvalues, ?_, ?_, ?_⟩
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hT.eigenvectorUnitary
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hT.eigenvectorUnitary
  · simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hT.spectral_theorem

/-- Exact `C⁻¹`-orthonormality of the Ritz vectors `Ψ = Q * S`: if `Qᵀ * Cinv * Q = 1` and
`Sᵀ * S = 1`, then `(Q * S)ᵀ * Cinv * (Q * S) = 1`. -/
theorem ritzVectors_covInv_orthonormal {Cinv : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Qᵀ * Cinv * Q = 1) (hS : Sᵀ * S = 1) :
    (Q * S)ᵀ * Cinv * (Q * S) = 1 := by
  calc (Q * S)ᵀ * Cinv * (Q * S)
      = Sᵀ * (Qᵀ * Cinv * Q) * S := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Sᵀ * 1 * S := by rw [hQ]
    _ = 1 := by rw [Matrix.mul_one, hS]

/-- Exact `C⁻¹`-orthonormality of the truncated Ritz matrix
`Ψ_k = (Q * S).submatrix id (Fin.castLE hk)` for `k ≤ r` whenever `Qᵀ * Cinv * Q = 1` and
`Sᵀ * S = 1`. -/
theorem ritzVectors_submatrix_covInv_orthonormal {k : ℕ} (hk : k ≤ r)
    {Cinv : Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Qᵀ * Cinv * Q = 1) (hS : Sᵀ * S = 1) :
    let Ψk : Matrix (Fin n) (Fin k) ℝ := (Q * S).submatrix id (Fin.castLE hk)
    Ψkᵀ * Cinv * Ψk = 1 := by
  intro Ψk
  have hfull : (Q * S)ᵀ * Cinv * (Q * S) = 1 := ritzVectors_covInv_orthonormal hQ hS
  ext i j
  have hij := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M (Fin.castLE hk i) (Fin.castLE hk j))
    hfull
  simpa only [Ψk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, Fin.castLE_inj] using hij

/-- Rayleigh–Ritz diagonalization: if `T = Qᵀ H Q = S * diagonal Λ * Sᵀ` with `Sᵀ * S = 1`, then
`(Q * S)ᵀ * H * (Q * S) = diagonal Λ`. -/
theorem ritzVectors_diagonalize_hessian {H : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ} {Λ : Fin r → ℝ}
    (hS : Sᵀ * S = 1) (hT : projectedHessian H Q = S * Matrix.diagonal Λ * Sᵀ) :
    (Q * S)ᵀ * H * (Q * S) = Matrix.diagonal Λ := by
  calc (Q * S)ᵀ * H * (Q * S)
      = Sᵀ * projectedHessian H Q * S := by
          simp only [projectedHessian_def, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Sᵀ * S) * Matrix.diagonal Λ * (Sᵀ * S) := by
          rw [hT]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal Λ := by rw [hS, Matrix.one_mul, Matrix.mul_one]

/-- Whitened basis `Qtilde := C^{-1/2} * Q` has Euclidean orthonormal columns whenever
`Qᵀ C⁻¹ Q = 1`. -/
theorem precondBasis_orthonormal {Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef)
    {Q : Matrix (Fin n) (Fin r) ℝ} (hQ : Qᵀ * Cinv * Q = 1) :
    ((covSqrt Cinv)⁻¹ * Q)ᵀ * ((covSqrt Cinv)⁻¹ * Q) = 1 := by
  calc ((covSqrt Cinv)⁻¹ * Q)ᵀ * ((covSqrt Cinv)⁻¹ * Q)
      = Qᵀ * ((covSqrt Cinv)⁻¹ * (covSqrt Cinv)⁻¹) * Q := by
          simp only [Matrix.transpose_mul, transpose_covSqrt_inv, Matrix.mul_assoc]
    _ = Qᵀ * Cinv * Q := by rw [covSqrt_inv_mul_covSqrt_inv hCinv]
    _ = 1 := hQ

/-- Whitened representation of the projected Hessian:
`projectedHessian H Q = Qtildeᵀ * Htilde * Qtilde` where `Qtilde = (covSqrt Cinv)⁻¹ * Q` and
`Htilde = precondHessian H Cinv`. -/
theorem projectedHessian_eq_precond {H Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef)
    (Q : Matrix (Fin n) (Fin r) ℝ) :
    projectedHessian H Q =
      ((covSqrt Cinv)⁻¹ * Q)ᵀ * precondHessian H Cinv * ((covSqrt Cinv)⁻¹ * Q) := by
  have hS : covSqrt Cinv * (covSqrt Cinv)⁻¹ = 1 := covSqrt_mul_covSqrt_inv hCinv
  have hSi : (covSqrt Cinv)⁻¹ * covSqrt Cinv = 1 := covSqrt_inv_mul_covSqrt hCinv
  symm
  calc ((covSqrt Cinv)⁻¹ * Q)ᵀ * precondHessian H Cinv * ((covSqrt Cinv)⁻¹ * Q)
      = Qᵀ * ((covSqrt Cinv)⁻¹ * covSqrt Cinv) * H * (covSqrt Cinv * (covSqrt Cinv)⁻¹) * Q := by
          simp only [precondHessian_def, Matrix.transpose_mul, transpose_covSqrt_inv,
            Matrix.mul_assoc]
    _ = projectedHessian H Q := by
          rw [hSi, hS, Matrix.mul_one, Matrix.mul_one, projectedHessian_def]

/-- Whitening identity for the covariance-preconditioned sketch `Y = covMat Cinv * (H * Ω)`:
`(covSqrt Cinv)⁻¹ * (covMat Cinv * (H * Ω)) = precondHessian H Cinv * ((covSqrt Cinv)⁻¹ * Ω)`. -/
theorem precond_sketch_eq {H Cinv : Matrix (Fin n) (Fin n) ℝ} (hCinv : Cinv.PosDef)
    (Ω : Matrix (Fin n) (Fin r) ℝ) :
    (covSqrt Cinv)⁻¹ * (covMat Cinv * (H * Ω)) =
      precondHessian H Cinv * ((covSqrt Cinv)⁻¹ * Ω) := by
  have hS : covSqrt Cinv * (covSqrt Cinv)⁻¹ = 1 := covSqrt_mul_covSqrt_inv hCinv
  have hSiC : (covSqrt Cinv)⁻¹ * covMat Cinv = covSqrt Cinv := covSqrt_inv_mul_covMat hCinv
  calc (covSqrt Cinv)⁻¹ * (covMat Cinv * (H * Ω))
      = ((covSqrt Cinv)⁻¹ * covMat Cinv) * H * Ω := by simp only [Matrix.mul_assoc]
    _ = covSqrt Cinv * H * ((1 : Matrix (Fin n) (Fin n) ℝ) * Ω) := by rw [hSiC, Matrix.one_mul]
    _ = covSqrt Cinv * H * ((covSqrt Cinv * (covSqrt Cinv)⁻¹) * Ω) := by rw [hS]
    _ = precondHessian H Cinv * ((covSqrt Cinv)⁻¹ * Ω) := by
          simp only [precondHessian_def, Matrix.mul_assoc]

/-- **Whitened range-projector bridge**: if `Y = covMat Cinv * (H * Ω)` is factored as `Y = Q * R`
with `Qᵀ * Cinv * Q = 1` and invertible `R` (`IsUnit R`), then for `Ωtilde = (covSqrt Cinv)⁻¹ * Ω`,
`Htilde = precondHessian H Cinv`, and `Qtilde = (covSqrt Cinv)⁻¹ * Q`, the whitened projector
`Qtilde * Qtildeᵀ` equals the orthogonal range projector `(Htilde * Ωtilde).rangeProjector`. -/
theorem whitenedProjector_eq_rangeProjector_of_qr {H Cinv : Matrix (Fin n) (Fin n) ℝ}
    (hCinv : Cinv.PosDef) {Ω Y Q : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin r) ℝ}
    (hY : Y = covMat Cinv * (H * Ω)) (hQR : Y = Q * R) (hQ : Qᵀ * Cinv * Q = 1)
    (hR : IsUnit R) :
    let Ωtilde : Matrix (Fin n) (Fin r) ℝ := (covSqrt Cinv)⁻¹ * Ω
    let Htilde : Matrix (Fin n) (Fin n) ℝ := precondHessian H Cinv
    let Qtilde : Matrix (Fin n) (Fin r) ℝ := (covSqrt Cinv)⁻¹ * Q
    Qtilde * Qtildeᵀ = (Htilde * Ωtilde).rangeProjector := by
  intro Ωtilde Htilde Qtilde
  have hQt : Qtildeᵀ * Qtilde = 1 := precondBasis_orthonormal hCinv hQ
  have hHO : Htilde * Ωtilde = Qtilde * R := by
    calc Htilde * Ωtilde
        = (covSqrt Cinv)⁻¹ * (covMat Cinv * (H * Ω)) := (precond_sketch_eq hCinv Ω).symm
      _ = (covSqrt Cinv)⁻¹ * (Q * R) := by rw [← hY, hQR]
      _ = Qtilde * R := by simp only [Qtilde, Matrix.mul_assoc]
  rw [hHO, Matrix.rangeProjector_eq_of_isUnit_right Qtilde hR]
  have hPQ : Qtilde.rangeProjector * (Qtilde * Qtildeᵀ) = Qtilde * Qtildeᵀ := by
    rw [← Matrix.mul_assoc, Matrix.rangeProjector_mul_eq_self]
  have hQP : (Qtilde * Qtildeᵀ) * Qtilde.rangeProjector = Qtilde * Qtildeᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_rangeProjector, Matrix.mul_assoc] using congrArg Matrix.transpose hPQ
  have hQP' : (Qtilde * Qtildeᵀ) * Qtilde.rangeProjector = Qtilde.rangeProjector := by
    calc (Qtilde * Qtildeᵀ) * Qtilde.rangeProjector
        = Qtilde * (Qtildeᵀ * Qtilde) * Qtilde.pinv := by
            simp only [Matrix.rangeProjector_def, Matrix.mul_assoc]
      _ = Qtilde.rangeProjector := by
            rw [hQt, Matrix.mul_one, ← Matrix.rangeProjector_def]
  exact hQP.symm.trans hQP'

/-- Exact recovery on an invariant range: if `Qᵀ * Cinv * Q = 1` and the whitened projector
`P := Qtilde * Qtildeᵀ` captures the full range of `Htilde = precondHessian H Cinv`
(`P * Htilde = Htilde`), then every Ritz pair `(Λ i, (Q * S).col i)` is an exact generalized
eigenpair of `(H, Cinv)`, `H = (Cinv * Ψ) * diagonal Λ * (Cinv * Ψ)ᵀ`, and
`(covMat Cinv * H).trace = ∑ i, Λ i`. -/
theorem doublePassRitz_exact_of_invariant_range {H Cinv : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hCinv : Cinv.PosDef) {Q : Matrix (Fin n) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} {Λ : Fin r → ℝ}
    (hQ : Qᵀ * Cinv * Q = 1) (hS₁ : Sᵀ * S = 1)
    (hT : projectedHessian H Q = S * Matrix.diagonal Λ * Sᵀ)
    (hinv : (((covSqrt Cinv)⁻¹ * Q) * ((covSqrt Cinv)⁻¹ * Q)ᵀ) * precondHessian H Cinv =
      precondHessian H Cinv) :
    let Ψ : Matrix (Fin n) (Fin r) ℝ := Q * S
    (∀ i : Fin r, H *ᵥ Ψ.col i = Λ i • (Cinv *ᵥ Ψ.col i)) ∧
      H = (Cinv * Ψ) * Matrix.diagonal Λ * (Cinv * Ψ)ᵀ ∧
      (covMat Cinv * H).trace = ∑ i : Fin r, Λ i := by
  intro Ψ
  set Qtilde : Matrix (Fin n) (Fin r) ℝ := (covSqrt Cinv)⁻¹ * Q
  set Htilde : Matrix (Fin n) (Fin n) ℝ := precondHessian H Cinv
  set P : Matrix (Fin n) (Fin n) ℝ := Qtilde * Qtildeᵀ
  have hQtilde : Qtildeᵀ * Qtilde = 1 := precondBasis_orthonormal hCinv hQ
  have hHtilde_symm : Htildeᵀ = Htilde := (isSymm_precondHessian hH Cinv).eq
  have hP_symm : Pᵀ = P := by
    simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hHtildeP : Htilde * P = Htilde := by
    have ht := congrArg Matrix.transpose hinv
    simpa only [Matrix.transpose_mul, hHtilde_symm, hP_symm] using ht
  have hHtilde_eq : Htilde = Qtilde * (S * Matrix.diagonal Λ * Sᵀ) * Qtildeᵀ := by
    calc Htilde = P * Htilde * P := by rw [hinv, hHtildeP]
      _ = Qtilde * (Qtildeᵀ * Htilde * Qtilde) * Qtildeᵀ := by simp only [P, Matrix.mul_assoc]
      _ = Qtilde * projectedHessian H Q * Qtildeᵀ := by rw [← projectedHessian_eq_precond hCinv Q]
      _ = Qtilde * (S * Matrix.diagonal Λ * Sᵀ) * Qtildeᵀ := by rw [hT]
  have hQtildeS_orth : (Qtilde * S)ᵀ * (Qtilde * S) = 1 := by
    calc (Qtilde * S)ᵀ * (Qtilde * S)
        = Sᵀ * (Qtildeᵀ * Qtilde) * S := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQtilde, Matrix.mul_one, hS₁]
  have hHtilde_fact : Htilde = (Qtilde * S) * Matrix.diagonal Λ * (Qtilde * S)ᵀ := by
    rw [hHtilde_eq]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hCinvΨ : (covSqrt Cinv)⁻¹ * (Qtilde * S) = Cinv * Ψ := by
    simp only [Qtilde, Ψ, ← Matrix.mul_assoc, covSqrt_inv_mul_covSqrt_inv hCinv]
  have hH_rec : H = (Cinv * Ψ) * Matrix.diagonal Λ * (Cinv * Ψ)ᵀ := by
    have hconj : (covSqrt Cinv)⁻¹ * Htilde * (covSqrt Cinv)⁻¹ = H := by
      calc (covSqrt Cinv)⁻¹ * Htilde * (covSqrt Cinv)⁻¹
          = ((covSqrt Cinv)⁻¹ * covSqrt Cinv) * H * (covSqrt Cinv * (covSqrt Cinv)⁻¹) := by
              simp only [Htilde, precondHessian_def, Matrix.mul_assoc]
        _ = H := by
              rw [covSqrt_inv_mul_covSqrt hCinv, covSqrt_mul_covSqrt_inv hCinv,
                Matrix.one_mul, Matrix.mul_one]
    calc H = (covSqrt Cinv)⁻¹ * Htilde * (covSqrt Cinv)⁻¹ := hconj.symm
      _ = ((covSqrt Cinv)⁻¹ * (Qtilde * S)) * Matrix.diagonal Λ *
            ((covSqrt Cinv)⁻¹ * (Qtilde * S))ᵀ := by
          rw [hHtilde_fact]
          simp only [Matrix.transpose_mul, transpose_covSqrt_inv, Matrix.mul_assoc]
      _ = (Cinv * Ψ) * Matrix.diagonal Λ * (Cinv * Ψ)ᵀ := by rw [hCinvΨ]
  refine ⟨?_, hH_rec, ?_⟩
  · intro i
    have hΨcol : (covSqrt Cinv)⁻¹ *ᵥ Ψ.col i = (Qtilde * S).col i := by
      ext j
      simp only [Matrix.col_apply, Matrix.mulVec, dotProduct, Qtilde, Ψ, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [genEigenpair_iff_precondHessian hCinv, hΨcol]
    have hmul : Htilde * (Qtilde * S) = (Qtilde * S) * Matrix.diagonal Λ := by
      calc Htilde * (Qtilde * S)
          = (Qtilde * S) * Matrix.diagonal Λ * ((Qtilde * S)ᵀ * (Qtilde * S)) := by
              rw [hHtilde_fact]; simp only [Matrix.mul_assoc]
        _ = (Qtilde * S) * Matrix.diagonal Λ := by rw [hQtildeS_orth, Matrix.mul_one]
    ext j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin r) ℝ ↦ M j i) hmul
    change (Htilde *ᵥ (Qtilde * S).col i) j = Λ i * (Qtilde * S) j i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
      Matrix.diagonal_apply, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_comm] using hij
  · rw [← trace_precondHessian_eq_trace_covMat_mul hCinv]
    change Htilde.trace = ∑ i : Fin r, Λ i
    calc Htilde.trace
        = ((Qtilde * S) * Matrix.diagonal Λ * (Qtilde * S)ᵀ).trace := by rw [hHtilde_fact]
      _ = ((Qtilde * S)ᵀ * ((Qtilde * S) * Matrix.diagonal Λ)).trace := Matrix.trace_mul_comm _ _
      _ = (((Qtilde * S)ᵀ * (Qtilde * S)) * Matrix.diagonal Λ).trace := by rw [← Matrix.mul_assoc]
      _ = (Matrix.diagonal Λ).trace := by rw [hQtildeS_orth, Matrix.one_mul]
      _ = ∑ i : Fin r, Λ i := Matrix.trace_diagonal Λ

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_trace_mul_transpose {a b : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  have h1 : ‖A‖ ^ 2 = ⟪A, A⟫ := (real_inner_self_eq_norm_sq A).symm
  rw [h1, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

open scoped Matrix.Norms.Frobenius in
/-- **Exact Pythagorean Frobenius decomposition for symmetric Ritz projection**: for any symmetric
matrix `Htilde` and orthogonal projector `P` (`Pᵀ = P`, `P * P = P`) with complementary projector
`P_perp = 1 - P`, `‖Htilde - P * Htilde * P‖_F ^ 2 = 2 * ‖P_perp * Htilde * P‖_F ^ 2 +
‖P_perp * Htilde * P_perp‖_F ^ 2`. -/
theorem frobenius_norm_sq_sub_ritzProjector {Htilde P : Matrix (Fin n) (Fin n) ℝ}
    (hHtilde : Htilde.IsSymm) (hPsymm : P.IsSymm) (hPidem : P * P = P) :
    let P_perp := 1 - P
    ‖Htilde - P * Htilde * P‖ ^ 2 =
      2 * ‖P_perp * Htilde * P‖ ^ 2 + ‖P_perp * Htilde * P_perp‖ ^ 2 := by
  intro P_perp
  have hP_t : Pᵀ = P := hPsymm.eq
  have hH_t : Htildeᵀ = Htilde := hHtilde.eq
  have hPp_t : P_perpᵀ = P_perp := by
    simp only [P_perp, Matrix.transpose_sub, Matrix.transpose_one, hP_t]
  have hPPp : P * P_perp = 0 := by
    simp only [P_perp, Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self]
  have hPpP : P_perp * P = 0 := by
    simp only [P_perp, Matrix.sub_mul, Matrix.one_mul, hPidem, sub_self]
  have hsplit : Htilde - P * Htilde * P =
      P_perp * Htilde * P + P * Htilde * P_perp + P_perp * Htilde * P_perp := by
    have hHdecomp : Htilde =
        P * Htilde * P + P_perp * Htilde * P + P * Htilde * P_perp +
          P_perp * Htilde * P_perp := by
      calc Htilde = (P + P_perp) * Htilde * (P + P_perp) := by
              simp only [P_perp, add_sub_cancel, Matrix.one_mul, Matrix.mul_one]
        _ = P * Htilde * P + P_perp * Htilde * P + P * Htilde * P_perp +
              P_perp * Htilde * P_perp := by
              simp only [Matrix.add_mul, Matrix.mul_add]
              abel
    conv_lhs => enter [1]; rw [hHdecomp]
    abel
  have hnorm_sym : ‖P * Htilde * P_perp‖ ^ 2 = ‖P_perp * Htilde * P‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose, frobenius_norm_sq_eq_trace_mul_transpose]
    have h1 : (P * Htilde * P_perp)ᵀ = P_perp * Htilde * P := by
      simp only [Matrix.transpose_mul, hPp_t, hH_t, hP_t, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    congr 1
    simp only [Matrix.transpose_mul, hPp_t, hH_t, hP_t, Matrix.mul_assoc]
  have horth12 : ⟪P_perp * Htilde * P, P * Htilde * P_perp⟫ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hmul : (P_perp * Htilde * P)ᵀ * (P * Htilde * P_perp) =
        P * Htilde * (P_perp * P) * Htilde * P_perp := by
      simp only [Matrix.transpose_mul, hP_t, hH_t, hPp_t, Matrix.mul_assoc]
    rw [hmul, hPpP, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  have horth13 : ⟪P_perp * Htilde * P, P_perp * Htilde * P_perp⟫ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
    have hmul : (P_perp * Htilde * P_perp) * (P_perp * Htilde * P)ᵀ =
        P_perp * Htilde * (P_perp * P) * Htilde * P_perp := by
      simp only [Matrix.transpose_mul, hP_t, hH_t, hPp_t, Matrix.mul_assoc]
    rw [hmul, hPpP, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  have horth23 : ⟪P * Htilde * P_perp, P_perp * Htilde * P_perp⟫ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hmul : (P * Htilde * P_perp)ᵀ * (P_perp * Htilde * P_perp) =
        P_perp * Htilde * (P * P_perp) * Htilde * P_perp := by
      simp only [Matrix.transpose_mul, hP_t, hH_t, hPp_t, Matrix.mul_assoc]
    rw [hmul, hPPp, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  have h12 : ‖P_perp * Htilde * P + P * Htilde * P_perp‖ ^ 2 =
      ‖P_perp * Htilde * P‖ ^ 2 + ‖P * Htilde * P_perp‖ ^ 2 := by
    rw [norm_add_sq_real, horth12]; ring
  have horth12_3 : ⟪P_perp * Htilde * P + P * Htilde * P_perp, P_perp * Htilde * P_perp⟫ = 0 := by
    rw [inner_add_left, horth13, horth23, add_zero]
  rw [hsplit, norm_add_sq_real, horth12_3, h12, hnorm_sym]
  ring

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Frobenius Ritz projection bound**: for symmetric `Htilde` and orthogonal
projector `P` with `P_perp = 1 - P`, `‖Htilde - P * Htilde * P‖_F ^ 2 ≤
2 * ‖P_perp * Htilde‖_F ^ 2`. -/
theorem frobenius_norm_sq_sub_ritzProjector_le {Htilde P : Matrix (Fin n) (Fin n) ℝ}
    (hHtilde : Htilde.IsSymm) (hPsymm : P.IsSymm) (hPidem : P * P = P) :
    let P_perp := 1 - P
    ‖Htilde - P * Htilde * P‖ ^ 2 ≤ 2 * ‖P_perp * Htilde‖ ^ 2 := by
  intro P_perp
  have hP_t : Pᵀ = P := hPsymm.eq
  have hPp_t : P_perpᵀ = P_perp := by
    simp only [P_perp, Matrix.transpose_sub, Matrix.transpose_one, hP_t]
  have hpyth_row : ‖P_perp * Htilde‖ ^ 2 =
      ‖P_perp * Htilde * P‖ ^ 2 + ‖P_perp * Htilde * P_perp‖ ^ 2 := by
    have hsum : P_perp * Htilde = P_perp * Htilde * P + P_perp * Htilde * P_perp := by
      rw [← Matrix.mul_add, show P + P_perp = 1 by simp only [P_perp, add_sub_cancel],
        Matrix.mul_one]
    have horth : ⟪P_perp * Htilde * P, P_perp * Htilde * P_perp⟫ = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
      have hmul : (P_perp * Htilde * P_perp) * (P_perp * Htilde * P)ᵀ =
          P_perp * Htilde * (P_perp * P) * Htildeᵀ * P_perp := by
        simp only [Matrix.transpose_mul, hP_t, hPp_t, Matrix.mul_assoc]
      have hPpP : P_perp * P = 0 := by
        simp only [P_perp, Matrix.sub_mul, Matrix.one_mul, hPidem, sub_self]
      rw [hmul, hPpP, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
    conv_lhs => rw [hsum]
    rw [norm_add_sq_real, horth]; ring
  rw [frobenius_norm_sq_sub_ritzProjector hHtilde hPsymm hPidem, hpyth_row]
  linarith [sq_nonneg ‖P_perp * Htilde * P_perp‖]

/-- **Positive semidefinite trace monotonicity and exact trace gap**: if `H` is positive
semidefinite, `Cinv` is positive definite, `Qᵀ * Cinv * Q = 1`, and
`projectedHessian H Q = S * diagonal Λ * Sᵀ` with `Sᵀ * S = 1`, then
`0 ≤ ∑ i, Λ i ≤ (covMat Cinv * H).trace` and
`(covMat Cinv * H).trace - ∑ i, Λ i = (P_perp * precondHessian H Cinv * P_perp).trace` where
`P_perp = 1 - Qtilde * Qtildeᵀ` and `Qtilde = (covSqrt Cinv)⁻¹ * Q`. -/
theorem posSemidef_ritz_trace_bounds {H Cinv : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hCinv : Cinv.PosDef) {Q : Matrix (Fin n) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} {Λ : Fin r → ℝ}
    (hQ : Qᵀ * Cinv * Q = 1) (hS₁ : Sᵀ * S = 1)
    (hT : projectedHessian H Q = S * Matrix.diagonal Λ * Sᵀ) :
    let Qtilde : Matrix (Fin n) (Fin r) ℝ := (covSqrt Cinv)⁻¹ * Q
    let P_perp : Matrix (Fin n) (Fin n) ℝ := 1 - Qtilde * Qtildeᵀ
    0 ≤ ∑ i : Fin r, Λ i ∧
      ∑ i : Fin r, Λ i ≤ (covMat Cinv * H).trace ∧
      (covMat Cinv * H).trace - ∑ i : Fin r, Λ i =
        (P_perp * precondHessian H Cinv * P_perp).trace := by
  intro Qtilde P_perp
  set Htilde : Matrix (Fin n) (Fin n) ℝ := precondHessian H Cinv
  set P : Matrix (Fin n) (Fin n) ℝ := Qtilde * Qtildeᵀ
  have hQtilde : Qtildeᵀ * Qtilde = 1 := precondBasis_orthonormal hCinv hQ
  have hP_symm : Pᵀ = P := by
    simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_idem : P * P = P := by
    calc P * P = Qtilde * (Qtildeᵀ * Qtilde) * Qtildeᵀ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hQtilde, Matrix.mul_one]
  have hPp_eq : P_perp = 1 - P := rfl
  have hPp_symm : P_perpᵀ = P_perp := by
    rw [hPp_eq, Matrix.transpose_sub, Matrix.transpose_one, hP_symm]
  have hPp_idem : P_perp * P_perp = P_perp := by
    simp only [hPp_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_idem]
    abel
  have hHtilde_psd : Htilde.PosSemidef := posSemidef_precondHessian hH Cinv
  have hT_psd : (projectedHessian H Q).PosSemidef := by
    rw [projectedHessian_def]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.conjTranspose_mul_mul_same Q
  have hsum_eq : ∑ i : Fin r, Λ i = (projectedHessian H Q).trace := by
    calc ∑ i : Fin r, Λ i
        = (Matrix.diagonal Λ).trace := (Matrix.trace_diagonal Λ).symm
      _ = (Sᵀ * S * Matrix.diagonal Λ).trace := by rw [hS₁, Matrix.one_mul]
      _ = (S * Matrix.diagonal Λ * Sᵀ).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (projectedHessian H Q).trace := by rw [hT]
  have hsum_P : ∑ i : Fin r, Λ i = (P * Htilde * P).trace := by
    rw [hsum_eq, projectedHessian_eq_precond hCinv Q]
    calc (Qtildeᵀ * Htilde * Qtilde).trace
        = (Qtilde * (Qtildeᵀ * Htilde)).trace := by rw [Matrix.trace_mul_comm]
      _ = (P * Htilde).trace := by simp only [P, Matrix.mul_assoc]
      _ = (P * (P * Htilde)).trace := by rw [← Matrix.mul_assoc, hP_idem]
      _ = (P * Htilde * P).trace := Matrix.trace_mul_comm _ _
  have hgap : (covMat Cinv * H).trace - ∑ i : Fin r, Λ i =
      (P_perp * Htilde * P_perp).trace := by
    rw [← trace_precondHessian_eq_trace_covMat_mul hCinv, hsum_P]
    have htrP : (P * Htilde * P).trace = (P * Htilde).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP_idem]
    have htrPp : (P_perp * Htilde * P_perp).trace = (P_perp * Htilde).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPp_idem]
    rw [htrP, htrPp]
    have hsub : Htilde - P * Htilde = P_perp * Htilde := by
      rw [hPp_eq, Matrix.sub_mul, Matrix.one_mul]
    rw [← Matrix.trace_sub, hsub]
  have hPpHtildePp_psd : (P_perp * Htilde * P_perp).PosSemidef := by
    have hEq : P_perp * Htilde * P_perp = P_perpᴴ * Htilde * P_perp := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPp_symm]
    rw [hEq]
    exact hHtilde_psd.conjTranspose_mul_mul_same P_perp
  refine ⟨?_, ?_, hgap⟩
  · rw [hsum_eq]; exact hT_psd.trace_nonneg
  · linarith [hPpHtildePp_psd.trace_nonneg]

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp Frobenius tail bound for double-pass Ritz projection**: for symmetric
`H`, under a standard Gaussian test matrix `Ωtilde ~ stdGaussianMatrix n (k + c)` with `1 ≤ k`,
`4 ≤ c`, `1 ≤ t`, and `1 ≤ s`, letting `Htilde = precondHessian H Cinv` and
`P(Ωtilde) = (Htilde * Ωtilde).rangeProjector`, the double-pass Ritz approximation
`P(Ωtilde) * Htilde * P(Ωtilde)` satisfies
`P(‖Htilde - P(Ωtilde) * Htilde * P(Ωtilde)‖_F >
   √2 * √(1 + 15 k / (c + 1) * t² s²) * ‖Htilde - Htilde.truncatedSVD k‖_F)
  ≤ t ^ (-c) + exp (-s²)`. -/
theorem measureReal_frobenius_doublePass_ritz_gt_le_hmt
    {k c : ℕ} (hk : 1 ≤ k) (hc : 4 ≤ c)
    {H Cinv : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    let Htilde := precondHessian H Cinv
    (TauCeti.Probability.stdGaussianMatrix n (k + c)).real
        {Ωtilde : Matrix (Fin n) (Fin (k + c)) ℝ |
          Real.sqrt 2 *
              Real.sqrt (1 + 15 * (k : ℝ) / ((c : ℝ) + 1) * t ^ 2 * s ^ 2) *
              ‖Htilde - Htilde.truncatedSVD k‖ <
            ‖Htilde - (Htilde * Ωtilde).rangeProjector * Htilde *
              (Htilde * Ωtilde).rangeProjector‖} ≤
      t ^ (-(c : ℝ)) + Real.exp (-s ^ 2) := by
  intro Htilde
  have hHtilde : Htilde.IsSymm := isSymm_precondHessian hH Cinv
  have hsub :
      {Ωtilde : Matrix (Fin n) (Fin (k + c)) ℝ |
        Real.sqrt 2 *
            Real.sqrt (1 + 15 * (k : ℝ) / ((c : ℝ) + 1) * t ^ 2 * s ^ 2) *
            ‖Htilde - Htilde.truncatedSVD k‖ <
          ‖Htilde - (Htilde * Ωtilde).rangeProjector * Htilde *
            (Htilde * Ωtilde).rangeProjector‖} ⊆
      {Ωtilde : Matrix (Fin n) (Fin (k + c)) ℝ |
        Real.sqrt (1 + 15 * (k : ℝ) / ((c : ℝ) + 1) * t ^ 2 * s ^ 2) *
            ‖Htilde - Htilde.truncatedSVD k‖ <
          ‖(Htilde * Ωtilde).complRangeProjector * Htilde‖} := by
    intro Ωtilde hΩtilde
    simp only [Set.mem_ofPred_eq] at hΩtilde ⊢
    have hritz_sq := frobenius_norm_sq_sub_ritzProjector_le hHtilde
      (Matrix.isSymm_rangeProjector (Htilde * Ωtilde))
      (Matrix.rangeProjector_mul_self (Htilde * Ωtilde))
    have hritz :
        ‖Htilde - (Htilde * Ωtilde).rangeProjector * Htilde *
            (Htilde * Ωtilde).rangeProjector‖ ≤
          Real.sqrt 2 * ‖(Htilde * Ωtilde).complRangeProjector * Htilde‖ := by
      have hsq :
          ‖Htilde - (Htilde * Ωtilde).rangeProjector * Htilde *
              (Htilde * Ωtilde).rangeProjector‖ ^ 2 ≤
            (Real.sqrt 2 * ‖(Htilde * Ωtilde).complRangeProjector * Htilde‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        simpa only [Matrix.complRangeProjector_eq_one_sub] using hritz_sq
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    have hlt := lt_of_lt_of_le hΩtilde hritz
    rw [mul_assoc] at hlt
    exact lt_of_mul_lt_mul_left hlt (Real.sqrt_nonneg 2)
  exact (MeasureTheory.measureReal_mono hsub).trans
    (Matrix.measureReal_frobenius_complRangeProjector_mul_gt_le_hmt hk hc Htilde ht hs)

end DoublePassRandomizedSVD

/-! ### 3. Linearized PDE Solve Complexity Counts -/

section PDESolveCounts

/-- Total state and adjoint PDE solves `2 * (Mq + Mf)` per optimization step for direct sample
average approximation with `Mq` objective samples and `Mf` constraint samples. -/
def saaTotalPDESolves (Mq Mf : ℕ) : ℕ := 2 * (Mq + Mf)

/-- Definitional unfolding of `saaTotalPDESolves`. -/
theorem saaTotalPDESolves_def (Mq Mf : ℕ) : saaTotalPDESolves Mq Mf = 2 * (Mq + Mf) := by rfl

/-- Total number of Hessian-vector actions `2 * (N + c)` required by the double-pass randomized
eigensolver for target rank `N` and oversampling parameter `c`. -/
def doublePassHessianActions (N c : ℕ) : ℕ := 2 * (N + c)

/-- Definitional unfolding of `doublePassHessianActions`. -/
theorem doublePassHessianActions_def (N c : ℕ) :
    doublePassHessianActions N c = 2 * (N + c) := by rfl

/-- Number of linearized PDE solves required by the double-pass randomized eigensolver when each
Hessian action requires 2 linearized PDE solves (incremental state + incremental adjoint). -/
def doublePassLinearizedPDESolves (N c : ℕ) : ℕ := 2 * doublePassHessianActions N c

/-- Definitional unfolding of `doublePassLinearizedPDESolves`. -/
theorem doublePassLinearizedPDESolves_def (N c : ℕ) :
    doublePassLinearizedPDESolves N c = 2 * doublePassHessianActions N c := by rfl

/-- Double-pass randomized eigensolver requires `4 * (N + c)` linearized PDE solves. -/
theorem doublePassLinearizedPDESolves_eq (N c : ℕ) :
    doublePassLinearizedPDESolves N c = 4 * (N + c) := by
  rw [doublePassLinearizedPDESolves_def, doublePassHessianActions_def]; ring

/-- Actual linearized PDE solve count to evaluate the low-rank quadratic Taylor cost functional:
2 adjoint solves plus `doublePassLinearizedPDESolves Nq c + doublePassLinearizedPDESolves Nf c`
linearized solves for the two double-pass generalized eigensolvers. -/
def taylorCostLinearizedPDESolvesActual (Nq Nf c : ℕ) : ℕ :=
  doublePassLinearizedPDESolves Nq c + doublePassLinearizedPDESolves Nf c + 2

/-- Definitional unfolding of `taylorCostLinearizedPDESolvesActual`. -/
theorem taylorCostLinearizedPDESolvesActual_def (Nq Nf c : ℕ) :
    taylorCostLinearizedPDESolvesActual Nq Nf c =
      doublePassLinearizedPDESolves Nq c + doublePassLinearizedPDESolves Nf c + 2 := by rfl

/-- Nominal linearized PDE solve count
`doublePassHessianActions Nq c + doublePassHessianActions Nf c + 2`, counting one solve per
Hessian action rather than two linearized PDE solves per Hessian action. -/
def taylorCostLinearizedPDESolvesStated (Nq Nf c : ℕ) : ℕ :=
  doublePassHessianActions Nq c + doublePassHessianActions Nf c + 2

/-- Definitional unfolding of `taylorCostLinearizedPDESolvesStated`. -/
theorem taylorCostLinearizedPDESolvesStated_def (Nq Nf c : ℕ) :
    taylorCostLinearizedPDESolvesStated Nq Nf c =
      doublePassHessianActions Nq c + doublePassHessianActions Nf c + 2 := by rfl

/-- Linearized PDE solve count `2 * Nq + 2 * Nf + 1 + 1 + 1` to evaluate the reduced gradient of
the quadratic Taylor approximation (`2 * Nq` and `2 * Nf` incremental solves plus 3 adjoint
solves). -/
def taylorGradLinearizedPDESolves (Nq Nf : ℕ) : ℕ := 2 * Nq + 2 * Nf + 1 + 1 + 1

/-- Definitional unfolding of `taylorGradLinearizedPDESolves`. -/
theorem taylorGradLinearizedPDESolves_def (Nq Nf : ℕ) :
    taylorGradLinearizedPDESolves Nq Nf = 2 * Nq + 2 * Nf + 1 + 1 + 1 := by rfl

/-- Exact formula for `taylorGradLinearizedPDESolves`: `2 * Nq + 2 * Nf + 3`. -/
theorem taylorGradLinearizedPDESolves_eq (Nq Nf : ℕ) :
    taylorGradLinearizedPDESolves Nq Nf = 2 * Nq + 2 * Nf + 3 := by
  rw [taylorGradLinearizedPDESolves_def]

/-- Exact closed form of `taylorCostLinearizedPDESolvesActual`:
`4 * (Nq + c) + 4 * (Nf + c) + 2`. -/
theorem taylorCostLinearizedPDESolvesActual_eq (Nq Nf c : ℕ) :
    taylorCostLinearizedPDESolvesActual Nq Nf c = 4 * (Nq + c) + 4 * (Nf + c) + 2 := by
  rw [taylorCostLinearizedPDESolvesActual_def, doublePassLinearizedPDESolves_eq,
    doublePassLinearizedPDESolves_eq]

/-- Exact closed form of `taylorCostLinearizedPDESolvesStated`:
`2 * (Nq + c) + 2 * (Nf + c) + 2`. -/
theorem taylorCostLinearizedPDESolvesStated_eq (Nq Nf c : ℕ) :
    taylorCostLinearizedPDESolvesStated Nq Nf c = 2 * (Nq + c) + 2 * (Nf + c) + 2 := by
  rw [taylorCostLinearizedPDESolvesStated_def, doublePassHessianActions_def,
    doublePassHessianActions_def]

/-- Exact discrepancy between `taylorCostLinearizedPDESolvesActual` and
`taylorCostLinearizedPDESolvesStated`: they differ by `2 * (Nq + Nf + 2 * c)`. -/
theorem taylorCostLinearizedPDESolvesActual_eq_stated_add (Nq Nf c : ℕ) :
    taylorCostLinearizedPDESolvesActual Nq Nf c =
      taylorCostLinearizedPDESolvesStated Nq Nf c + 2 * (Nq + Nf + 2 * c) := by
  rw [taylorCostLinearizedPDESolvesActual_eq, taylorCostLinearizedPDESolvesStated_eq]
  ring

/-- Concrete numerical evaluation comparing nominal Hessian-action counts and actual linearized PDE
solve counts against direct sample average approximation: at `Nq = 5, Nf = 5, c = 5`, nominal cost
is strictly less than actual cost; with a single eigensolver of rank `10` and `c = 5`, nominal cost
plus gradient is `55` vs actual `85`, whereas direct sample average approximation with `1024`
samples uses `2048` PDE solves. -/
theorem taylorCost_stated_lt_actual_example :
    doublePassHessianActions 10 5 + 2 + taylorGradLinearizedPDESolves 0 10 = 55 ∧
      doublePassLinearizedPDESolves 10 5 + 2 + taylorGradLinearizedPDESolves 0 10 = 85 ∧
      taylorCostLinearizedPDESolvesStated 5 5 5 <
        taylorCostLinearizedPDESolvesActual 5 5 5 ∧
      saaTotalPDESolves 0 1024 = 2048 := by
  rw [doublePassHessianActions_def, doublePassLinearizedPDESolves_eq,
    taylorCostLinearizedPDESolvesStated_eq, taylorCostLinearizedPDESolvesActual_eq,
    taylorGradLinearizedPDESolves_eq, saaTotalPDESolves_def]
  norm_num

end PDESolveCounts

end Papers.arxiv_2011_09985
