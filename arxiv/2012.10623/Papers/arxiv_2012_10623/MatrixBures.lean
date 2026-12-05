module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Tong, Kei Kobayashi,
   "Entropy-regularized optimal transport on multivariate normal and q-normal distributions",
   arXiv:2012.10623, https://arxiv.org/abs/2012.10623. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2012_10623.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Matrix Bures--Riccati Algebra, Block Precision, and Eigenvalue Monotonicity

This module develops the matrix analysis of `buresInnerMatrix`, `symCrossCovOpt`, `crossCovOpt`,
and `jointCovOpt` for Qijun Tong and Kei Kobayashi, *Entropy-regularized optimal transport on
multivariate normal and $q$-normal distributions* (`arXiv:2012.10623v1`), under standard Lean
axioms.

## Main declarations

- `posDef_cfc_sqrt`, `posDef_sqrt_mul_mul_sqrt`, `posDef_buresInnerMatrix`,
  `buresInnerMatrix_sq`, `posDef_symCrossCovOpt`: positive definiteness and square-root identities
  for the Bures sandwich and symmetrized cross-covariance.
- `conj_crossCovOpt_eq_symCrossCovOpt`, `crossCovOpt_eq_conj_symCrossCovOpt`,
  `charpoly_crossCovOpt`, `det_crossCovOpt`, `trace_crossCovOpt_eq_symCrossCovOpt`,
  `trace_crossCovOpt`, `inv_mul_crossCovOpt_eq`, `inv_mul_crossCovOpt_isSymm`,
  `posDef_inv_mul_crossCovOpt`: similarity, characteristic polynomial, determinant, trace, and
  symmetry/positivity of `S₁⁻¹ * crossCovOpt lam S₁ S₂`.
- `schurComplement_jointCovOpt`, `posDef_schurComplement_jointCovOpt`, `posDef_jointCovOpt`,
  `det_jointCovOpt`, `jointCovOpt_inv_eq_fromBlocks`, `toBlocks₁₂_jointCovOpt_inv`,
  `toBlocks₂₁_jointCovOpt_inv`, `jointInvQuadLeft`, `jointInvQuadRight`,
  `inner_fromBlocks_sumEquivProd_symm`, `inner_jointCovOpt_inv_eq_sub_inner`,
  `inner_jointCovOpt_inv_sumEquivProd_symm`: Schur complement, determinant, explicit block
  precision matrix, and decoupled quadratic-form decomposition.
- `unique_crossCov_of_riccati_of_posSemidef`, `unique_crossCov_of_riccati`: polar-square-root
  uniqueness of the matrix Riccati solution.
- `eigenvaluesInc_buresInnerMatrix`, `eigenvaluesInc_symCrossCovOpt`,
  `charpoly_crossCovOpt_eq_prod_eigenvaluesInc`, `strictAntiOn_eigenvaluesInc_symCrossCovOpt`,
  `antitoneOn_eigenvaluesInc_symCrossCovOpt`, `tendsto_crossCovOpt_nhdsWithin_zero`,
  `tendsto_crossCovOpt_atTop`, `tendsto_two_mul_smul_crossCovOpt_atTop`: ascending eigenvalue
  formulas, strict monotonicity in `lam`, and zero- and infinite-noise asymptotics.

## Source correspondence

- `paper_eng.tex`, Section 3, proof of Theorem `\label{main}` (L346--411, `\label{optsigma}`,
  `\label{siki:tenkai}`, `\label{eq:sym}`, `\label{eq:quad}`, `\label{eq:orth}`):
  `schurComplement_jointCovOpt`, `jointCovOpt_inv_eq_fromBlocks`, `toBlocks₁₂_jointCovOpt_inv`,
  `inner_jointCovOpt_inv_sumEquivProd_symm`, `unique_crossCov_of_riccati`.
- `paper_eng.tex`, Section 3, Corollary `\label{cor:mono}` and asymptotic remarks (L416--440):
  `eigenvaluesInc_symCrossCovOpt`, `charpoly_crossCovOpt_eq_prod_eigenvaluesInc`,
  `strictAntiOn_eigenvaluesInc_symCrossCovOpt`, `tendsto_crossCovOpt_nhdsWithin_zero`,
  `tendsto_crossCovOpt_atTop`, `tendsto_two_mul_smul_crossCovOpt_atTop`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Matrix Polynomial Real Set
open scoped BigOperators MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2012_10623

/-! ### 1. Positive Definiteness and Similarity Algebra of Bures Cross-Covariances -/

section BuresAlgebra

section SqrtPosDef
attribute [local instance] Classical.decEq

variable {ι : Type*} [Fintype ι]

/-- The matrix square root `CFC.sqrt S` of a positive definite real matrix `S` is positive
definite. -/
theorem posDef_cfc_sqrt {S : Matrix ι ι ℝ} (hS : S.PosDef) : (CFC.sqrt S).PosDef :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).posDef_iff_isUnit.mpr
    (hS.isStrictlyPositive.isUnit_cfcSqrt S)

private lemma cfc_sqrt_transpose {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S :=
  (posDef_cfc_sqrt hS).isHermitian.eq

/-- Sandwiching a positive definite matrix `S₂` by `CFC.sqrt S₁` of a positive definite matrix `S₁`
produces a positive definite matrix. -/
theorem posDef_sqrt_mul_mul_sqrt {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).PosDef := by
  have hconj := (posDef_cfc_sqrt hS₁).isUnit.posDef_star_left_conjugate_iff (x := S₂)
  rw [show star (CFC.sqrt S₁) = CFC.sqrt S₁ from cfc_sqrt_transpose hS₁] at hconj
  exact hconj.mpr hS₂

end SqrtPosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma cfc_sqrt_inv_transpose {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ᵀ = (CFC.sqrt S)⁻¹ :=
  (posDef_cfc_sqrt hS).inv.isHermitian.eq

private lemma cfc_sqrt_mul_inv {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_cfc_sqrt hS).isUnit)

private lemma cfc_sqrt_inv_mul {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_cfc_sqrt hS).isUnit)

private lemma cfc_sqrt_inv_mul_self {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  conv_rhs => rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  rw [Matrix.mul_inv_rev]

private lemma posDef_buresRadicand (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ + (lam ^ 2) • (1 : Matrix ι ι ℝ)).PosDef :=
  (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).add_posSemidef (PosSemidef.one.smul (sq_nonneg lam))

/-- The regularized Bures square-root matrix `buresInnerMatrix lam S₁ S₂` is positive definite for
all `lam : ℝ` whenever `S₁` and `S₂` are positive definite. -/
theorem posDef_buresInnerMatrix (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) : (buresInnerMatrix lam S₁ S₂).PosDef := by
  rw [buresInnerMatrix_def]; exact posDef_cfc_sqrt (posDef_buresRadicand lam hS₁ hS₂)

/-- Squaring `buresInnerMatrix lam S₁ S₂` recovers `S₁^{1/2} S₂ S₁^{1/2} + λ² I`. -/
theorem buresInnerMatrix_sq (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    buresInnerMatrix lam S₁ S₂ * buresInnerMatrix lam S₁ S₂ =
      CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ + (lam ^ 2) • (1 : Matrix ι ι ℝ) := by
  rw [buresInnerMatrix_def]
  exact CFC.sqrt_mul_sqrt_self _ (posDef_buresRadicand lam hS₁ hS₂).posSemidef.nonneg

/-- For all `lam : ℝ`, `symCrossCovOpt lam S₁ S₂` is symmetric (`IsHermitian`). -/
theorem isHermitian_symCrossCovOpt (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) : (symCrossCovOpt lam S₁ S₂).IsHermitian := by
  rw [symCrossCovOpt_def, IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial,
    conjTranspose_one, (posDef_buresInnerMatrix lam hS₁ hS₂).isHermitian.eq]

private lemma buresInnerMatrix_eq_spectral (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let hM := (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian
    let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
    buresInnerMatrix lam S₁ S₂ =
      U * diagonal (fun j ↦ Real.sqrt (hM.eigenvalues j + lam ^ 2)) * Uᵀ := by
  intro hM U
  set d : ι → ℝ := fun j ↦ Real.sqrt (hM.eigenvalues j + lam ^ 2)
  set W : Matrix ι ι ℝ := U * diagonal d * Uᵀ
  have hU_mul : Uᵀ * U = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU_mul' : U * Uᵀ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hM_spec : CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, U] using hM.spectral_theorem
  have hW_psd : W.PosSemidef :=
    (PosSemidef.diagonal fun j ↦ Real.sqrt_nonneg _).mul_mul_conjTranspose_same U
  have hW_sq : W * W = CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ + (lam ^ 2) • (1 : Matrix ι ι ℝ) := by
    have hdiag_sq : diagonal d * diagonal d =
        diagonal hM.eigenvalues + (lam ^ 2) • (1 : Matrix ι ι ℝ) := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos : 0 ≤ hM.eigenvalues i + lam ^ 2 :=
          add_nonneg ((posDef_sqrt_mul_mul_sqrt hS₁ hS₂).posSemidef.eigenvalues_nonneg i)
            (sq_nonneg lam)
        simp only [mul_diagonal, diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
          one_apply_eq, smul_eq_mul, mul_one, d, ← sq, Real.sq_sqrt hpos]
      · simp [hij]
    calc W * W = U * (diagonal d * (Uᵀ * U) * diagonal d) * Uᵀ := by simp only [W, Matrix.mul_assoc]
      _ = U * (diagonal d * diagonal d) * Uᵀ := by rw [hU_mul, Matrix.mul_one]
      _ = U * diagonal hM.eigenvalues * Uᵀ + (lam ^ 2) • (U * 1 * Uᵀ) := by
            rw [hdiag_sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ + (lam ^ 2) • (1 : Matrix ι ι ℝ) := by
            rw [← hM_spec, Matrix.mul_one, hU_mul']
  rw [buresInnerMatrix_def]; exact CFC.sqrt_unique hW_sq hW_psd.nonneg

private lemma symCrossCovOpt_eq_spectral (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let hM := (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian
    let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
    symCrossCovOpt lam S₁ S₂ =
      U * diagonal (fun j ↦ Real.sqrt (hM.eigenvalues j + lam ^ 2) - lam) * Uᵀ := by
  intro hM U
  have hU_mul' : U * Uᵀ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hdiag : diagonal (fun j ↦ Real.sqrt (hM.eigenvalues j + lam ^ 2) - lam) =
      diagonal (fun j ↦ Real.sqrt (hM.eigenvalues j + lam ^ 2)) - lam • (1 : Matrix ι ι ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [symCrossCovOpt_def, buresInnerMatrix_eq_spectral lam hS₁ hS₂, hdiag,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul']

/-- For `0 ≤ lam` and positive definite `S₁, S₂`, the symmetrized cross-covariance
`symCrossCovOpt lam S₁ S₂` is positive definite. -/
theorem posDef_symCrossCovOpt {lam : ℝ} (hlam : 0 ≤ lam) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) : (symCrossCovOpt lam S₁ S₂).PosDef := by
  let hM := (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian
  have hU : IsUnit (hM.eigenvectorUnitary : Matrix ι ι ℝ) :=
    Unitary.isUnit_coe (U := hM.eigenvectorUnitary)
  rw [symCrossCovOpt_eq_spectral lam hS₁ hS₂,
    show ((hM.eigenvectorUnitary : Matrix ι ι ℝ))ᵀ =
      star (hM.eigenvectorUnitary : Matrix ι ι ℝ) from rfl,
    hU.posDef_star_right_conjugate_iff, posDef_diagonal_iff]
  intro j
  have heig : 0 < hM.eigenvalues j := (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).eigenvalues_pos j
  have hlt : lam < Real.sqrt (hM.eigenvalues j + lam ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hlam]; exact Real.sqrt_lt_sqrt (sq_nonneg lam) (by linarith)
  linarith

/-- Similarity identity `S₁^{-1/2} Σ_λ S₁^{1/2} = symCrossCovOpt lam S₁ S₂`. -/
theorem conj_crossCovOpt_eq_symCrossCovOpt (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    (CFC.sqrt S₁)⁻¹ * crossCovOpt lam S₁ S₂ * CFC.sqrt S₁ = symCrossCovOpt lam S₁ S₂ := by
  rw [crossCovOpt_def, symCrossCovOpt_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, cfc_sqrt_inv_mul hS₁]
  congr 1
  calc (CFC.sqrt S₁)⁻¹ * (CFC.sqrt S₁ * buresInnerMatrix lam S₁ S₂ * (CFC.sqrt S₁)⁻¹) * CFC.sqrt S₁
      = ((CFC.sqrt S₁)⁻¹ * CFC.sqrt S₁) * buresInnerMatrix lam S₁ S₂ *
          ((CFC.sqrt S₁)⁻¹ * CFC.sqrt S₁) := by simp only [Matrix.mul_assoc]
    _ = buresInnerMatrix lam S₁ S₂ := by rw [cfc_sqrt_inv_mul hS₁, Matrix.one_mul, Matrix.mul_one]

/-- Conjugation formula `crossCovOpt lam S₁ S₂ = S₁^{1/2} * symCrossCovOpt lam S₁ S₂ * S₁^{-1/2}`.
-/
theorem crossCovOpt_eq_conj_symCrossCovOpt (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    crossCovOpt lam S₁ S₂ = CFC.sqrt S₁ * symCrossCovOpt lam S₁ S₂ * (CFC.sqrt S₁)⁻¹ := by
  rw [crossCovOpt_def, symCrossCovOpt_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, cfc_sqrt_mul_inv hS₁]

/-- `crossCovOpt lam S₁ S₂` and `symCrossCovOpt lam S₁ S₂` have identical characteristic
polynomials. -/
theorem charpoly_crossCovOpt (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    (crossCovOpt lam S₁ S₂).charpoly = (symCrossCovOpt lam S₁ S₂).charpoly := by
  refine Matrix.charpoly_eq_of_mul_eq_mul (posDef_cfc_sqrt hS₁).det_pos.ne' ?_
  rw [crossCovOpt_eq_conj_symCrossCovOpt lam hS₁, Matrix.mul_assoc,
    cfc_sqrt_inv_mul hS₁, Matrix.mul_one]

/-- `crossCovOpt lam S₁ S₂` and `symCrossCovOpt lam S₁ S₂` have equal determinants. -/
theorem det_crossCovOpt (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    (crossCovOpt lam S₁ S₂).det = (symCrossCovOpt lam S₁ S₂).det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff,
    charpoly_crossCovOpt lam hS₁]

/-- `crossCovOpt lam S₁ S₂` and `symCrossCovOpt lam S₁ S₂` have equal traces. -/
theorem trace_crossCovOpt_eq_symCrossCovOpt (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    (crossCovOpt lam S₁ S₂).trace = (symCrossCovOpt lam S₁ S₂).trace := by
  rw [crossCovOpt_eq_conj_symCrossCovOpt lam hS₁, Matrix.trace_mul_cycle,
    cfc_sqrt_inv_mul hS₁, Matrix.one_mul]

/-- Trace expansion `(crossCovOpt lam S₁ S₂).trace = (buresInnerMatrix lam S₁ S₂).trace - λ n`. -/
theorem trace_crossCovOpt (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    (crossCovOpt lam S₁ S₂).trace = (buresInnerMatrix lam S₁ S₂).trace - lam * Fintype.card ι := by
  rw [trace_crossCovOpt_eq_symCrossCovOpt lam hS₁, symCrossCovOpt_def, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]

/-- Explicit symmetric congruence formula
`S₁⁻¹ * crossCovOpt lam S₁ S₂ = S₁^{-1/2} * symCrossCovOpt lam S₁ S₂ * S₁^{-1/2}`. -/
theorem inv_mul_crossCovOpt_eq (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) :
    S₁⁻¹ * crossCovOpt lam S₁ S₂ =
      (CFC.sqrt S₁)⁻¹ * symCrossCovOpt lam S₁ S₂ * (CFC.sqrt S₁)⁻¹ := by
  rw [← cfc_sqrt_inv_mul_self hS₁, crossCovOpt_eq_conj_symCrossCovOpt lam hS₁]
  calc ((CFC.sqrt S₁)⁻¹ * (CFC.sqrt S₁)⁻¹) *
        (CFC.sqrt S₁ * symCrossCovOpt lam S₁ S₂ * (CFC.sqrt S₁)⁻¹)
      = (CFC.sqrt S₁)⁻¹ * ((CFC.sqrt S₁)⁻¹ * CFC.sqrt S₁) *
          symCrossCovOpt lam S₁ S₂ * (CFC.sqrt S₁)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt S₁)⁻¹ * symCrossCovOpt lam S₁ S₂ * (CFC.sqrt S₁)⁻¹ := by
          rw [cfc_sqrt_inv_mul hS₁, Matrix.mul_one]

/-- The matrix `S₁⁻¹ * crossCovOpt lam S₁ S₂` is symmetric for positive definite `S₁, S₂`. -/
theorem inv_mul_crossCovOpt_isSymm (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) : (S₁⁻¹ * crossCovOpt lam S₁ S₂).IsSymm := by
  have hsym : (symCrossCovOpt lam S₁ S₂)ᵀ = symCrossCovOpt lam S₁ S₂ :=
    isHermitian_iff_isSymm.mp (isHermitian_symCrossCovOpt lam hS₁ hS₂)
  rw [inv_mul_crossCovOpt_eq lam hS₁, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    cfc_sqrt_inv_transpose hS₁, hsym, Matrix.mul_assoc]

/-- Symmetry identity `(crossCovOpt lam S₁ S₂)ᵀ * S₁⁻¹ = S₁⁻¹ * crossCovOpt lam S₁ S₂`. -/
theorem transpose_crossCovOpt_mul_inv (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (crossCovOpt lam S₁ S₂)ᵀ * S₁⁻¹ = S₁⁻¹ * crossCovOpt lam S₁ S₂ := by
  have hS₁_symm : (S₁⁻¹)ᵀ = S₁⁻¹ := isHermitian_iff_isSymm.mp hS₁.inv.isHermitian
  calc (crossCovOpt lam S₁ S₂)ᵀ * S₁⁻¹
      = (crossCovOpt lam S₁ S₂)ᵀ * (S₁⁻¹)ᵀ := by rw [hS₁_symm]
    _ = (S₁⁻¹ * crossCovOpt lam S₁ S₂)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = S₁⁻¹ * crossCovOpt lam S₁ S₂ := inv_mul_crossCovOpt_isSymm lam hS₁ hS₂

/-- For `0 ≤ lam` and positive definite `S₁, S₂`, `S₁⁻¹ * crossCovOpt lam S₁ S₂` is positive
definite. -/
theorem posDef_inv_mul_crossCovOpt {lam : ℝ} (hlam : 0 ≤ lam) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) : (S₁⁻¹ * crossCovOpt lam S₁ S₂).PosDef := by
  rw [inv_mul_crossCovOpt_eq lam hS₁]
  have hconj := (posDef_cfc_sqrt hS₁).inv.isUnit.posDef_star_left_conjugate_iff
    (x := symCrossCovOpt lam S₁ S₂)
  rw [show star (CFC.sqrt S₁)⁻¹ = (CFC.sqrt S₁)⁻¹ from cfc_sqrt_inv_transpose hS₁] at hconj
  exact hconj.mpr (posDef_symCrossCovOpt hlam hS₁ hS₂)

end BuresAlgebra

/-! ### 2. Schur Complement, Determinant, Block Precision, and Riccati Uniqueness -/

section JointCovarianceAndRiccati

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Schur complement Riccati identity for `jointCovOpt lam S₁ S₂`:
`S₂ - Σ_λᵀ S₁⁻¹ Σ_λ = (2 λ) • (S₁⁻¹ Σ_λ)`. -/
theorem schurComplement_jointCovOpt (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    S₂ - (crossCovOpt lam S₁ S₂)ᵀ * S₁⁻¹ * crossCovOpt lam S₁ S₂ =
      (2 * lam) • (S₁⁻¹ * crossCovOpt lam S₁ S₂) := by
  let R := CFC.sqrt S₁
  let D := buresInnerMatrix lam S₁ S₂
  let Sym := symCrossCovOpt lam S₁ S₂
  have hSym_sq : Sym * Sym = R * S₂ * R - (2 * lam) • Sym := by
    calc Sym * Sym = (D - lam • 1) * (D - lam • 1) := by dsimp [Sym, D]; rw [symCrossCovOpt_def]
      _ = D * D - (2 * lam) • D + (lam ^ 2) • (1 : Matrix ι ι ℝ) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
            ext i j
            simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, sq]
            ring
      _ = (R * S₂ * R + (lam ^ 2) • 1) - (2 * lam) • D + (lam ^ 2) • 1 := by
            dsimp [R, D]; rw [buresInnerMatrix_sq lam hS₁ hS₂]
      _ = R * S₂ * R - (2 * lam) • (D - lam • 1) := by
            ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, sq]; ring
      _ = R * S₂ * R - (2 * lam) • Sym := by dsimp [Sym, D]; rw [symCrossCovOpt_def]
  have hprod : (crossCovOpt lam S₁ S₂)ᵀ * S₁⁻¹ * crossCovOpt lam S₁ S₂ =
      R⁻¹ * (Sym * Sym) * R⁻¹ := by
    rw [transpose_crossCovOpt_mul_inv lam hS₁ hS₂, inv_mul_crossCovOpt_eq lam hS₁,
      crossCovOpt_eq_conj_symCrossCovOpt lam hS₁]
    calc (R⁻¹ * Sym * R⁻¹) * (R * Sym * R⁻¹)
        = R⁻¹ * Sym * (R⁻¹ * R) * Sym * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (Sym * Sym) * R⁻¹ := by
            dsimp [R]
            rw [cfc_sqrt_inv_mul hS₁, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hS₂_conj : R⁻¹ * (R * S₂ * R) * R⁻¹ = S₂ := by
    calc R⁻¹ * (R * S₂ * R) * R⁻¹ = (R⁻¹ * R) * S₂ * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S₂ := by
            dsimp [R]
            rw [cfc_sqrt_inv_mul hS₁, cfc_sqrt_mul_inv hS₁, Matrix.one_mul, Matrix.mul_one]
  rw [hprod, hSym_sq, Matrix.mul_sub, Matrix.sub_mul, hS₂_conj, Matrix.mul_smul, Matrix.smul_mul,
    ← inv_mul_crossCovOpt_eq lam hS₁, sub_sub_cancel]

/-- For `0 < lam` and positive definite `S₁, S₂`, the Schur complement
`S₂ - (crossCovOpt lam S₁ S₂)ᵀ * S₁⁻¹ * crossCovOpt lam S₁ S₂` is positive definite. -/
theorem posDef_schurComplement_jointCovOpt {lam : ℝ} (hlam : 0 < lam) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (S₂ - (crossCovOpt lam S₁ S₂)ᵀ * S₁⁻¹ * crossCovOpt lam S₁ S₂).PosDef := by
  rw [schurComplement_jointCovOpt lam hS₁ hS₂]
  exact (posDef_inv_mul_crossCovOpt hlam.le hS₁ hS₂).smul (by positivity)

/-- Determinant formula `(jointCovOpt lam S₁ S₂).det = (2 λ)^|ι| * (symCrossCovOpt lam S₁ S₂).det`.
-/
theorem det_jointCovOpt (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (jointCovOpt lam S₁ S₂).det =
      (2 * lam) ^ Fintype.card ι * (symCrossCovOpt lam S₁ S₂).det := by
  let _ : Invertible S₁ := hS₁.isUnit.invertible
  rw [jointCovOpt_def, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    schurComplement_jointCovOpt lam hS₁ hS₂, Matrix.det_smul, Matrix.det_mul,
    det_crossCovOpt lam hS₁]
  have hdet_inv : S₁.det * S₁⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₁.isUnit),
      Matrix.det_one]
  calc S₁.det * ((2 * lam) ^ Fintype.card ι * (S₁⁻¹.det * (symCrossCovOpt lam S₁ S₂).det))
      = (2 * lam) ^ Fintype.card ι * ((S₁.det * S₁⁻¹.det) * (symCrossCovOpt lam S₁ S₂).det) := by
          ring
    _ = (2 * lam) ^ Fintype.card ι * (symCrossCovOpt lam S₁ S₂).det := by rw [hdet_inv, one_mul]

/-- For `0 < lam` and positive definite `S₁, S₂`, the joint covariance `jointCovOpt lam S₁ S₂` is
positive definite. -/
theorem posDef_jointCovOpt {lam : ℝ} (hlam : 0 < lam) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) : (jointCovOpt lam S₁ S₂).PosDef := by
  let _ : Invertible S₁ := hS₁.isUnit.invertible
  have hpsd : (jointCovOpt lam S₁ S₂).PosSemidef := by
    rw [jointCovOpt_def, ← conjTranspose_eq_transpose_of_trivial,
      Matrix.PosDef.fromBlocks₁₁ _ _ hS₁]
    exact (posDef_schurComplement_jointCovOpt hlam hS₁ hS₂).posSemidef
  refine hpsd.posDef_iff_det_ne_zero.mpr ?_
  rw [det_jointCovOpt lam hS₁ hS₂]
  exact mul_ne_zero (pow_ne_zero _ (by positivity))
    (posDef_symCrossCovOpt hlam.le hS₁ hS₂).det_pos.ne'

/-- Explicit block decomposition of the inverse `(jointCovOpt lam S₁ S₂)⁻¹` for `0 < lam`. -/
theorem jointCovOpt_inv_eq_fromBlocks {lam : ℝ} (hlam : 0 < lam) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let K := S₁⁻¹ * crossCovOpt lam S₁ S₂
    (jointCovOpt lam S₁ S₂)⁻¹ =
      Matrix.fromBlocks (S₁⁻¹ + (2 * lam)⁻¹ • K) (-(2 * lam)⁻¹ • 1)
        (-(2 * lam)⁻¹ • 1) ((2 * lam)⁻¹ • K⁻¹) := by
  intro K
  set C := crossCovOpt lam S₁ S₂
  have hS₁_det : IsUnit S₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hS₁.isUnit
  have hK_det : IsUnit K.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_inv_mul_crossCovOpt hlam.le hS₁ hS₂).isUnit
  have hSK : S₁ * K = C := by
    dsimp [K, C]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS₁_det, Matrix.one_mul]
  have hCK : Cᵀ * S₁⁻¹ = K := transpose_crossCovOpt_mul_inv lam hS₁ hS₂
  have hschur : S₂ - Cᵀ * K = (2 * lam) • K := by
    simpa [K, C, Matrix.mul_assoc] using schurComplement_jointCovOpt lam hS₁ hS₂
  have h2lam : (2 * lam : ℝ) ≠ 0 := by positivity
  refine Matrix.inv_eq_right_inv ?_
  rw [jointCovOpt_def, Matrix.fromBlocks_multiply]
  have hb11 : S₁ * (S₁⁻¹ + (2 * lam)⁻¹ • K) + C * (-(2 * lam)⁻¹ • 1) = 1 := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv _ hS₁_det, Matrix.mul_smul, hSK,
      neg_smul, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, add_neg_cancel_right]
  have hb12 : S₁ * (-(2 * lam)⁻¹ • 1) + C * ((2 * lam)⁻¹ • K⁻¹) = 0 := by
    rw [neg_smul, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      ← hSK, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK_det, Matrix.mul_one, neg_add_cancel]
  have hb21 : Cᵀ * (S₁⁻¹ + (2 * lam)⁻¹ • K) + S₂ * (-(2 * lam)⁻¹ • 1) = 0 := by
    have hsub : Cᵀ * K - S₂ = -((2 * lam) • K) := by rw [← hschur, neg_sub]
    calc Cᵀ * (S₁⁻¹ + (2 * lam)⁻¹ • K) + S₂ * (-(2 * lam)⁻¹ • 1)
        = K + (2 * lam)⁻¹ • (Cᵀ * K - S₂) := by
            rw [Matrix.mul_add, hCK, Matrix.mul_smul, neg_smul, Matrix.mul_neg, Matrix.mul_smul,
              Matrix.mul_one]
            ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
      _ = K + (2 * lam)⁻¹ • (-((2 * lam) • K)) := by rw [hsub]
      _ = 0 := by rw [smul_neg, smul_smul, inv_mul_cancel₀ h2lam, one_smul, add_neg_cancel]
  have hb22 : Cᵀ * (-(2 * lam)⁻¹ • 1) + S₂ * ((2 * lam)⁻¹ • K⁻¹) = 1 := by
    have hCT : Cᵀ = Cᵀ * K * K⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK_det, Matrix.mul_one]
    calc Cᵀ * (-(2 * lam)⁻¹ • 1) + S₂ * ((2 * lam)⁻¹ • K⁻¹)
        = (2 * lam)⁻¹ • (S₂ * K⁻¹ - Cᵀ) := by
            rw [neg_smul, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
              smul_sub, sub_eq_neg_add]
      _ = (2 * lam)⁻¹ • ((S₂ - Cᵀ * K) * K⁻¹) := by
            congr 1; rw [Matrix.sub_mul]; nth_rw 1 [hCT]
      _ = 1 := by
            rw [hschur, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hK_det, smul_smul,
              inv_mul_cancel₀ h2lam, one_smul]
  rw [hb11, hb12, hb21, hb22, Matrix.fromBlocks_one]

/-- The `(1, 1)` block of `(jointCovOpt lam S₁ S₂)⁻¹` for `0 < lam`. -/
theorem toBlocks₁₁_jointCovOpt_inv {lam : ℝ} (hlam : 0 < lam) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (jointCovOpt lam S₁ S₂)⁻¹.toBlocks₁₁ =
      S₁⁻¹ + (2 * lam)⁻¹ • (S₁⁻¹ * crossCovOpt lam S₁ S₂) := by
  rw [jointCovOpt_inv_eq_fromBlocks hlam hS₁ hS₂, Matrix.toBlocks_fromBlocks₁₁]

/-- The `(1, 2)` block of `(jointCovOpt lam S₁ S₂)⁻¹` equals `-(2 λ)⁻¹ I` for `0 < lam`. -/
theorem toBlocks₁₂_jointCovOpt_inv {lam : ℝ} (hlam : 0 < lam) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (jointCovOpt lam S₁ S₂)⁻¹.toBlocks₁₂ = -(2 * lam)⁻¹ • (1 : Matrix ι ι ℝ) := by
  rw [jointCovOpt_inv_eq_fromBlocks hlam hS₁ hS₂, Matrix.toBlocks_fromBlocks₁₂]

/-- The `(2, 1)` block of `(jointCovOpt lam S₁ S₂)⁻¹` equals `-(2 λ)⁻¹ I` for `0 < lam`. -/
theorem toBlocks₂₁_jointCovOpt_inv {lam : ℝ} (hlam : 0 < lam) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (jointCovOpt lam S₁ S₂)⁻¹.toBlocks₂₁ = -(2 * lam)⁻¹ • (1 : Matrix ι ι ℝ) := by
  rw [jointCovOpt_inv_eq_fromBlocks hlam hS₁ hS₂, Matrix.toBlocks_fromBlocks₂₁]

/-- The `(2, 2)` block of `(jointCovOpt lam S₁ S₂)⁻¹` for `0 < lam`. -/
theorem toBlocks₂₂_jointCovOpt_inv {lam : ℝ} (hlam : 0 < lam) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (jointCovOpt lam S₁ S₂)⁻¹.toBlocks₂₂ =
      (2 * lam)⁻¹ • (S₁⁻¹ * crossCovOpt lam S₁ S₂)⁻¹ := by
  rw [jointCovOpt_inv_eq_fromBlocks hlam hS₁ hS₂, Matrix.toBlocks_fromBlocks₂₂]

/-- First-marginal quadratic form `φ₁(x) = ⟪x, (Σ̃₁ - (2 λ)⁻¹ I) x⟫` in the decoupled expansion
of `⟪z, (jointCovOpt lam S₁ S₂)⁻¹ z⟫`. -/
def jointInvQuadLeft (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, ((jointCovOpt lam S₁ S₂)⁻¹.toBlocks₁₁ - (2 * lam)⁻¹ • 1).toEuclideanLin x⟫

/-- Definitional unfolding of `jointInvQuadLeft`. -/
theorem jointInvQuadLeft_def (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    jointInvQuadLeft lam S₁ S₂ =
      fun x ↦ ⟪x, ((jointCovOpt lam S₁ S₂)⁻¹.toBlocks₁₁ - (2 * lam)⁻¹ • 1).toEuclideanLin x⟫ := by
  rfl

/-- Evaluation of `jointInvQuadLeft`. -/
@[simp, grind =]
theorem jointInvQuadLeft_apply (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    jointInvQuadLeft lam S₁ S₂ x =
      ⟪x, ((jointCovOpt lam S₁ S₂)⁻¹.toBlocks₁₁ - (2 * lam)⁻¹ • 1).toEuclideanLin x⟫ := by
  rfl

/-- Continuity of `jointInvQuadLeft`. -/
@[fun_prop]
theorem continuous_jointInvQuadLeft (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    Continuous (jointInvQuadLeft lam S₁ S₂) := by rw [jointInvQuadLeft_def]; fun_prop

/-- Measurability of `jointInvQuadLeft`. -/
@[fun_prop]
theorem measurable_jointInvQuadLeft (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    Measurable (jointInvQuadLeft lam S₁ S₂) :=
  (continuous_jointInvQuadLeft lam S₁ S₂).measurable

/-- Second-marginal quadratic form `φ₂(y) = ⟪y, (Σ̃₂ - (2 λ)⁻¹ I) y⟫` in the decoupled expansion
of `⟪z, (jointCovOpt lam S₁ S₂)⁻¹ z⟫`. -/
def jointInvQuadRight (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ⟪y, ((jointCovOpt lam S₁ S₂)⁻¹.toBlocks₂₂ - (2 * lam)⁻¹ • 1).toEuclideanLin y⟫

/-- Definitional unfolding of `jointInvQuadRight`. -/
theorem jointInvQuadRight_def (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    jointInvQuadRight lam S₁ S₂ =
      fun y ↦ ⟪y, ((jointCovOpt lam S₁ S₂)⁻¹.toBlocks₂₂ - (2 * lam)⁻¹ • 1).toEuclideanLin y⟫ := by
  rfl

/-- Evaluation of `jointInvQuadRight`. -/
@[simp, grind =]
theorem jointInvQuadRight_apply (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    jointInvQuadRight lam S₁ S₂ y =
      ⟪y, ((jointCovOpt lam S₁ S₂)⁻¹.toBlocks₂₂ - (2 * lam)⁻¹ • 1).toEuclideanLin y⟫ := by
  rfl

/-- Continuity of `jointInvQuadRight`. -/
@[fun_prop]
theorem continuous_jointInvQuadRight (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    Continuous (jointInvQuadRight lam S₁ S₂) := by rw [jointInvQuadRight_def]; fun_prop

/-- Measurability of `jointInvQuadRight`. -/
@[fun_prop]
theorem measurable_jointInvQuadRight (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    Measurable (jointInvQuadRight lam S₁ S₂) :=
  (continuous_jointInvQuadRight lam S₁ S₂).measurable

/-- Block expansion of `⟪z, (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).toEuclideanLin z⟫` along
`z = EuclideanSpace.sumEquivProd.symm (x, y)`. -/
theorem inner_fromBlocks_sumEquivProd_symm
    (B₁₁ B₁₂ B₂₁ B₂₂ : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    let z := EuclideanSpace.sumEquivProd.symm (x, y)
    ⟪z, (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).toEuclideanLin z⟫ =
      ⟪x, B₁₁.toEuclideanLin x⟫ + ⟪x, B₁₂.toEuclideanLin y⟫ +
        ⟪y, B₂₁.toEuclideanLin x⟫ + ⟪y, B₂₂.toEuclideanLin y⟫ := by
  intro z
  have hz : z.ofLp = Sum.elim x.ofLp y.ofLp := by ext k; rcases k with i | j <;> rfl
  have hlin : ∀ (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι),
      ⟪u, A.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := fun A u v ↦ by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hlin_sum : ⟪z, (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).toEuclideanLin z⟫ =
      z.ofLp ⬝ᵥ ((Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) *ᵥ z.ofLp) := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hlin_sum, hz, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    hlin, hlin, hlin, hlin]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  ring

/-- Bilinear cross-term expansion of `⟪z, (jointCovOpt lam S₁ S₂)⁻¹.toEuclideanLin z⟫` for
`z = EuclideanSpace.sumEquivProd.symm (x, y)` and `0 < lam`. -/
theorem inner_jointCovOpt_inv_eq_sub_inner {lam : ℝ} (hlam : 0 < lam) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (x y : EuclideanSpace ℝ ι) :
    let z := EuclideanSpace.sumEquivProd.symm (x, y)
    ⟪z, (jointCovOpt lam S₁ S₂)⁻¹.toEuclideanLin z⟫ =
      ⟪x, (jointCovOpt lam S₁ S₂)⁻¹.toBlocks₁₁.toEuclideanLin x⟫ +
        ⟪y, (jointCovOpt lam S₁ S₂)⁻¹.toBlocks₂₂.toEuclideanLin y⟫ -
          lam⁻¹ * ⟪x, y⟫ := by
  intro z
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (jointCovOpt lam S₁ S₂)⁻¹]
  rw [inner_fromBlocks_sumEquivProd_symm, toBlocks₁₂_jointCovOpt_inv hlam hS₁ hS₂,
    toBlocks₂₁_jointCovOpt_inv hlam hS₁ hS₂]
  have hone : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, ((-(2 * lam)⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin v)⟫ =
        -(2 * lam)⁻¹ * ⟪u, v⟫ := fun u v ↦ by
    rw [map_smul, toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right]
  have h2 : (2 * lam)⁻¹ * 2 = lam⁻¹ := by
    rw [_root_.mul_inv_rev, inv_mul_cancel_right₀ two_ne_zero]
  rw [hone x y, hone y x, real_inner_comm x y, ← h2]
  ring

/-- Decoupled quadratic-form identity
`⟪z, (jointCovOpt lam S₁ S₂)⁻¹.toEuclideanLin z⟫ = φ₁(x) + φ₂(y) + (2 λ)⁻¹ ‖x - y‖²` for
`z = EuclideanSpace.sumEquivProd.symm (x, y)` and `0 < lam`. -/
theorem inner_jointCovOpt_inv_sumEquivProd_symm {lam : ℝ} (hlam : 0 < lam) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (x y : EuclideanSpace ℝ ι) :
    let z := EuclideanSpace.sumEquivProd.symm (x, y)
    ⟪z, (jointCovOpt lam S₁ S₂)⁻¹.toEuclideanLin z⟫ =
      jointInvQuadLeft lam S₁ S₂ x + jointInvQuadRight lam S₁ S₂ y +
        (2 * lam)⁻¹ * ‖x - y‖ ^ 2 := by
  intro z
  have h2 : (2 * lam)⁻¹ * 2 = lam⁻¹ := by
    rw [_root_.mul_inv_rev, inv_mul_cancel_right₀ two_ne_zero]
  rw [inner_jointCovOpt_inv_eq_sub_inner hlam hS₁ hS₂ x y, jointInvQuadLeft_apply,
    jointInvQuadRight_apply, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    inner_sub_right, inner_sub_right, map_smul, toLpLin_one, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    ← h2]
  ring

/-- Polar-square-root uniqueness of the matrix Riccati equation under positive semidefinite Schur
complement: if `0 < lam`, `(S₂ - Cᵀ * S₁⁻¹ * C).PosSemidef`, and
`(2 * lam) • (S₁⁻¹ * C) = S₂ - Cᵀ * S₁⁻¹ * C`, then `C = crossCovOpt lam S₁ S₂`. -/
theorem unique_crossCov_of_riccati_of_posSemidef {lam : ℝ} (hlam : 0 < lam)
    {S₁ S₂ C : Matrix ι ι ℝ} (hS₁ : S₁.PosDef)
    (hSchur : (S₂ - Cᵀ * S₁⁻¹ * C).PosSemidef)
    (hRic : (2 * lam) • (S₁⁻¹ * C) = S₂ - Cᵀ * S₁⁻¹ * C) :
    C = crossCovOpt lam S₁ S₂ := by
  set R := CFC.sqrt S₁
  set K := S₁⁻¹ * C
  have h2lam : (2 * lam : ℝ) ≠ 0 := by positivity
  have hK_psd : K.PosSemidef := by
    have hK_eq : K = (2 * lam)⁻¹ • (S₂ - Cᵀ * S₁⁻¹ * C) := by
      rw [← hRic, smul_smul, inv_mul_cancel₀ h2lam, one_smul]
    rw [hK_eq]; exact hSchur.smul (by positivity)
  have hCK : Cᵀ * S₁⁻¹ = K := by
    have hS₁_symm : (S₁⁻¹)ᵀ = S₁⁻¹ := isHermitian_iff_isSymm.mp hS₁.inv.isHermitian
    calc Cᵀ * S₁⁻¹ = Cᵀ * (S₁⁻¹)ᵀ := by rw [hS₁_symm]
      _ = Kᵀ := (Matrix.transpose_mul _ _).symm
      _ = K := hK_psd.isHermitian.eq
  have hRR : R * R = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hRS₁_inv : R * S₁⁻¹ = R⁻¹ := by
    rw [← cfc_sqrt_inv_mul_self hS₁, ← Matrix.mul_assoc, cfc_sqrt_mul_inv hS₁, Matrix.one_mul]
  set W := R * K * R + lam • (1 : Matrix ι ι ℝ)
  have hW_psd : W.PosSemidef := by
    have hR : Rᴴ = R := by rw [conjTranspose_eq_transpose_of_trivial]; exact cfc_sqrt_transpose hS₁
    exact (hR ▸ hK_psd.conjTranspose_mul_mul_same R).add (PosSemidef.one.smul hlam.le)
  have hKS₁K : K * S₁ * K = Cᵀ * S₁⁻¹ * C := by
    calc K * S₁ * K = (Cᵀ * S₁⁻¹) * S₁ * (S₁⁻¹ * C) := by nth_rw 1 [← hCK]
      _ = Cᵀ * (S₁⁻¹ * S₁) * S₁⁻¹ * C := by simp only [Matrix.mul_assoc]
      _ = Cᵀ * S₁⁻¹ * C := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₁.isUnit),
              Matrix.mul_one, Matrix.mul_assoc]
  have hW_sq : W * W = R * S₂ * R + (lam ^ 2) • (1 : Matrix ι ι ℝ) := by
    have hsum : Cᵀ * S₁⁻¹ * C + (2 * lam) • K = S₂ := by rw [hRic, add_sub_cancel]
    calc W * W
        = (R * K * R) * (R * K * R) + (2 * lam) • (R * K * R) +
            (lam ^ 2) • (1 : Matrix ι ι ℝ) := by
            dsimp [W]
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
            ext i j; simp [Matrix.add_apply, Matrix.smul_apply, sq]; ring
      _ = R * (K * (R * R) * K + (2 * lam) • K) * R + (lam ^ 2) • (1 : Matrix ι ι ℝ) := by
            congr 1; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
      _ = R * S₂ * R + (lam ^ 2) • (1 : Matrix ι ι ℝ) := by rw [hRR, hKS₁K, hsum]
  have hW_eq : W = buresInnerMatrix lam S₁ S₂ := by
    rw [buresInnerMatrix_def]; exact (CFC.sqrt_unique hW_sq hW_psd.nonneg).symm
  have hRKR_eq : R * K * R = R⁻¹ * C * R := by dsimp [K]; rw [← Matrix.mul_assoc R, hRS₁_inv]
  have hconj : R⁻¹ * C * R = buresInnerMatrix lam S₁ S₂ - lam • 1 := by
    rw [← hRKR_eq, ← hW_eq]; simp [W]
  calc C = (R * R⁻¹) * C * (R * R⁻¹) := by
          rw [cfc_sqrt_mul_inv hS₁, Matrix.one_mul, Matrix.mul_one]
    _ = R * (R⁻¹ * C * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
    _ = R * (buresInnerMatrix lam S₁ S₂ - lam • 1) * R⁻¹ := by rw [hconj]
    _ = crossCovOpt lam S₁ S₂ := by
          rw [← symCrossCovOpt_def, ← crossCovOpt_eq_conj_symCrossCovOpt lam hS₁]

/-- Polar-square-root uniqueness of the matrix Riccati equation under positive definite Schur
complement: if `0 < lam`, `(S₂ - Cᵀ * S₁⁻¹ * C).PosDef`, and
`(2 * lam) • (S₁⁻¹ * C) = S₂ - Cᵀ * S₁⁻¹ * C`, then `C = crossCovOpt lam S₁ S₂`. -/
theorem unique_crossCov_of_riccati {lam : ℝ} (hlam : 0 < lam) {S₁ S₂ C : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hSchur : (S₂ - Cᵀ * S₁⁻¹ * C).PosDef)
    (hRic : (2 * lam) • (S₁⁻¹ * C) = S₂ - Cᵀ * S₁⁻¹ * C) :
    C = crossCovOpt lam S₁ S₂ :=
  unique_crossCov_of_riccati_of_posSemidef hlam hS₁ hSchur.posSemidef hRic

end JointCovarianceAndRiccati

/-! ### 3. Ascending Eigenvalues, Monotonicity, and Noise-Limit Asymptotics -/

section EigenvalueMonotonicity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Decreasing eigenvalues of `buresInnerMatrix lam S₁ S₂` in terms of those of
`CFC.sqrt S₁ * S₂ * CFC.sqrt S₁`. -/
theorem eigenvalues₀_buresInnerMatrix (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hInner : (buresInnerMatrix lam S₁ S₂).IsHermitian :=
      (posDef_buresInnerMatrix lam hS₁ hS₂).isHermitian)
    (hProd : (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian)
    (i : Fin (Fintype.card ι)) :
    hInner.eigenvalues₀ i = Real.sqrt (hProd.eigenvalues₀ i + lam ^ 2) := by
  set D := buresInnerMatrix lam S₁ S₂
  have hD_pos : D.PosDef := posDef_buresInnerMatrix lam hS₁ hS₂
  have hTD := isSymmetric_toEuclideanLin_iff.mpr hInner
  set w := hTD.eigenvectorBasis finrank_euclideanSpace
  set μ : Fin (Fintype.card ι) → ℝ := fun r ↦ hInner.eigenvalues₀ r ^ 2 - lam ^ 2
  have hw : ∀ r, (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).toEuclideanLin (w r) = (μ r) • (w r) := by
    intro r
    have h1 : D.toEuclideanLin (w r) = (hInner.eigenvalues₀ r) • (w r) :=
      hTD.apply_eigenvectorBasis finrank_euclideanSpace r
    have hM_eq : CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ = D * D - (lam ^ 2) • (1 : Matrix ι ι ℝ) := by
      rw [buresInnerMatrix_sq lam hS₁ hS₂, add_sub_cancel_right]
    rw [hM_eq, map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_mul_same,
      LinearMap.comp_apply, ← toEuclideanLin, h1, map_smul, h1, smul_smul, ← sq, map_smul,
      toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, ← sub_smul]
  have hanti : Antitone μ := fun r s hrs ↦ by
    dsimp [μ]
    have hs_nn : 0 ≤ hInner.eigenvalues₀ s := hD_pos.posSemidef.eigenvalues₀_nonneg s
    have hrs' : hInner.eigenvalues₀ s ≤ hInner.eigenvalues₀ r := hInner.eigenvalues₀_antitone hrs
    nlinarith
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hProd) finrank_euclideanSpace w hanti hw
  have hi : hProd.eigenvalues₀ i = hInner.eigenvalues₀ i ^ 2 - lam ^ 2 := congrFun heq i
  rw [hi, sub_add_cancel, Real.sqrt_sq (hD_pos.posSemidef.eigenvalues₀_nonneg i)]

/-- Decreasing eigenvalues of `symCrossCovOpt lam S₁ S₂` in terms of those of
`CFC.sqrt S₁ * S₂ * CFC.sqrt S₁`. -/
theorem eigenvalues₀_symCrossCovOpt (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hSym : (symCrossCovOpt lam S₁ S₂).IsHermitian := isHermitian_symCrossCovOpt lam hS₁ hS₂)
    (hProd : (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian)
    (i : Fin (Fintype.card ι)) :
    hSym.eigenvalues₀ i = Real.sqrt (hProd.eigenvalues₀ i + lam ^ 2) - lam := by
  let hInner := (posDef_buresInnerMatrix lam hS₁ hS₂).isHermitian
  have hTD := isSymmetric_toEuclideanLin_iff.mpr hInner
  set w := hTD.eigenvectorBasis finrank_euclideanSpace
  set μ : Fin (Fintype.card ι) → ℝ := fun r ↦ hInner.eigenvalues₀ r - lam
  have hw : ∀ r, (symCrossCovOpt lam S₁ S₂).toEuclideanLin (w r) = (μ r) • (w r) := fun r ↦ by
    have h1 : (buresInnerMatrix lam S₁ S₂).toEuclideanLin (w r) =
        (hInner.eigenvalues₀ r) • (w r) :=
      hTD.apply_eigenvectorBasis finrank_euclideanSpace r
    rw [symCrossCovOpt_def, map_sub, LinearMap.sub_apply, h1, map_smul, toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, ← sub_smul]
  have hanti : Antitone μ := fun r s hrs ↦ sub_le_sub_right (hInner.eigenvalues₀_antitone hrs) lam
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hSym) finrank_euclideanSpace w hanti hw
  have hi : hSym.eigenvalues₀ i = hInner.eigenvalues₀ i - lam := congrFun heq i
  rw [hi, eigenvalues₀_buresInnerMatrix lam hS₁ hS₂ hInner hProd i]

/-- Ascending eigenvalues of `buresInnerMatrix lam S₁ S₂` in terms of the ascending eigenvalues of
`CFC.sqrt S₁ * S₂ * CFC.sqrt S₁`. -/
theorem eigenvaluesInc_buresInnerMatrix (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hInner : (buresInnerMatrix lam S₁ S₂).IsHermitian :=
      (posDef_buresInnerMatrix lam hS₁ hS₂).isHermitian)
    (hProd : (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian)
    (i : Fin (Fintype.card ι)) :
    hInner.eigenvaluesInc i = Real.sqrt (hProd.eigenvaluesInc i + lam ^ 2) := by
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
    eigenvalues₀_buresInnerMatrix lam hS₁ hS₂ hInner hProd i.rev]

/-- Ascending eigenvalues of `symCrossCovOpt lam S₁ S₂` in terms of the ascending eigenvalues of
`CFC.sqrt S₁ * S₂ * CFC.sqrt S₁`: `ν_{λ,i} = √(ν_{0,i} + λ²) - λ`. -/
theorem eigenvaluesInc_symCrossCovOpt (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hSym : (symCrossCovOpt lam S₁ S₂).IsHermitian := isHermitian_symCrossCovOpt lam hS₁ hS₂)
    (hProd : (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian)
    (i : Fin (Fintype.card ι)) :
    hSym.eigenvaluesInc i = Real.sqrt (hProd.eigenvaluesInc i + lam ^ 2) - lam := by
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
    eigenvalues₀_symCrossCovOpt lam hS₁ hS₂ hSym hProd i.rev]

/-- Trace of `buresInnerMatrix lam S₁ S₂` as the sum of `√(ν_i + λ²)` over decreasing eigenvalues
`ν_i` of `CFC.sqrt S₁ * S₂ * CFC.sqrt S₁`. -/
theorem trace_buresInnerMatrix_eq_sum_eigenvalues₀ (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hProd : (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian) :
    (buresInnerMatrix lam S₁ S₂).trace =
      ∑ i : Fin (Fintype.card ι), Real.sqrt (hProd.eigenvalues₀ i + lam ^ 2) := by
  let hInner := (posDef_buresInnerMatrix lam hS₁ hS₂).isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [hInner.trace_eq_sum_eigenvalues, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_real_eq_id, id_eq, hInner.eigenvalues_apply_equivOfCardEq,
    eigenvalues₀_buresInnerMatrix lam hS₁ hS₂ hInner hProd i]

/-- Determinant of `symCrossCovOpt lam S₁ S₂` as the product of `√(ν_i + λ²) - λ` over decreasing
eigenvalues `ν_i` of `CFC.sqrt S₁ * S₂ * CFC.sqrt S₁`. -/
theorem det_symCrossCovOpt_eq_prod_eigenvalues₀ (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hProd : (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁).IsHermitian :=
      (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian) :
    (symCrossCovOpt lam S₁ S₂).det =
      ∏ i : Fin (Fintype.card ι), (Real.sqrt (hProd.eigenvalues₀ i + lam ^ 2) - lam) := by
  let hSym := isHermitian_symCrossCovOpt lam hS₁ hS₂
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [hSym.det_eq_prod_eigenvalues, ← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_real_eq_id, id_eq, hSym.eigenvalues_apply_equivOfCardEq,
    eigenvalues₀_symCrossCovOpt lam hS₁ hS₂ hSym hProd i]

/-- Characteristic polynomial factorization of `crossCovOpt lam S₁ S₂` over the ascending
eigenvalues of `symCrossCovOpt lam S₁ S₂`. -/
theorem charpoly_crossCovOpt_eq_prod_eigenvaluesInc (lam : ℝ) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hSym : (symCrossCovOpt lam S₁ S₂).IsHermitian := isHermitian_symCrossCovOpt lam hS₁ hS₂) :
    (crossCovOpt lam S₁ S₂).charpoly =
      ∏ i : Fin (Fintype.card ι), (Polynomial.X - Polynomial.C (hSym.eigenvaluesInc i)) := by
  let e := (Fin.revPerm (n := Fintype.card ι)).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))
  rw [charpoly_crossCovOpt lam hS₁, hSym.charpoly_eq, ← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [e, Equiv.trans_apply, Fin.revPerm_apply, RCLike.ofReal_real_eq_id,
    id_eq, hSym.eigenvalues_apply_equivOfCardEq, IsHermitian.eigenvaluesInc_def]

private lemma sqrt_add_sq_sub_eq_div {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    Real.sqrt (a + x ^ 2) - x = a / (Real.sqrt (a + x ^ 2) + x) := by
  have hden : 0 < Real.sqrt (a + x ^ 2) + x :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) hx
  rw [eq_div_iff hden.ne']
  calc (Real.sqrt (a + x ^ 2) - x) * (Real.sqrt (a + x ^ 2) + x)
      = Real.sqrt (a + x ^ 2) ^ 2 - x ^ 2 := by ring
    _ = a + x ^ 2 - x ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    _ = a := by ring

/-- Every ascending eigenvalue `lam ↦ ν_{λ,i}` of `symCrossCovOpt lam S₁ S₂` (and hence of
`crossCovOpt lam S₁ S₂`) is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_eigenvaluesInc_symCrossCovOpt {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (i : Fin (Fintype.card ι)) :
    StrictAntiOn (fun lam : ℝ ↦ (isHermitian_symCrossCovOpt lam hS₁ hS₂).eigenvaluesInc i)
      (Set.Ici 0) := by
  let hProd := (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have ha : 0 < hProd.eigenvaluesInc i := by
    rw [IsHermitian.eigenvaluesInc_def, ← hProd.eigenvalues_apply_equivOfCardEq]
    exact (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).eigenvalues_pos (e i.rev)
  intro x hx y hy hxy
  dsimp only
  rw [eigenvaluesInc_symCrossCovOpt x hS₁ hS₂ _ hProd i,
    eigenvaluesInc_symCrossCovOpt y hS₁ hS₂ _ hProd i,
    sqrt_add_sq_sub_eq_div ha hx, sqrt_add_sq_sub_eq_div ha hy]
  have hden_x : 0 < Real.sqrt (hProd.eigenvaluesInc i + x ^ 2) + x :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) hx
  have hsq : x ^ 2 < y ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])
  exact div_lt_div_of_pos_left ha hden_x
    (add_lt_add (Real.sqrt_lt_sqrt (by positivity) (by linarith)) hxy)

/-- Every ascending eigenvalue `lam ↦ ν_{λ,i}` of `symCrossCovOpt lam S₁ S₂` is antitone on
`[0, ∞)`. -/
theorem antitoneOn_eigenvaluesInc_symCrossCovOpt {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (i : Fin (Fintype.card ι)) :
    AntitoneOn (fun lam : ℝ ↦ (isHermitian_symCrossCovOpt lam hS₁ hS₂).eigenvaluesInc i)
      (Set.Ici 0) :=
  (strictAntiOn_eigenvaluesInc_symCrossCovOpt hS₁ hS₂ i).antitoneOn

/-- Pointwise strict decrease of `(posDef_symCrossCovOpt _ hS₁ hS₂).isHermitian.eigenvaluesInc i`
for `0 ≤ lam₁ < lam₂`. -/
theorem eigenvaluesInc_posDef_symCrossCovOpt_lt {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hlt : lam₁ < lam₂)
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (i : Fin (Fintype.card ι)) :
    (posDef_symCrossCovOpt hlam₂ hS₁ hS₂).isHermitian.eigenvaluesInc i <
      (posDef_symCrossCovOpt hlam₁ hS₁ hS₂).isHermitian.eigenvaluesInc i := by
  rw [IsHermitian.eigenvaluesInc_congr rfl _ (isHermitian_symCrossCovOpt lam₂ hS₁ hS₂),
    IsHermitian.eigenvaluesInc_congr rfl _ (isHermitian_symCrossCovOpt lam₁ hS₁ hS₂)]
  exact strictAntiOn_eigenvaluesInc_symCrossCovOpt hS₁ hS₂ i hlam₁ hlam₂ hlt

omit [Fintype ι] in
private lemma continuous_diagonal_real : Continuous (diagonal : (ι → ℝ) → Matrix ι ι ℝ) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simpa [diagonal_apply_eq] using continuous_apply i
  · simpa [diagonal_apply_ne _ hij] using continuous_const

/-- Zero-noise limit of `buresInnerMatrix lam S₁ S₂` as `lam → 0`. -/
theorem tendsto_buresInnerMatrix_nhds_zero {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Tendsto (fun lam : ℝ ↦ buresInnerMatrix lam S₁ S₂) (𝓝 0)
      (𝓝 (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁))) := by
  have h0 : buresInnerMatrix 0 S₁ S₂ = CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) := by
    simp [buresInnerMatrix_def]
  rw [← h0]; simp_rw [buresInnerMatrix_eq_spectral _ hS₁ hS₂]
  refine Continuous.tendsto ?_ 0
  exact (continuous_const.mul (continuous_diagonal_real.comp (by fun_prop))).mul continuous_const

/-- Zero-noise limit `crossCovOpt lam S₁ S₂ → S₁^{1/2} (S₁^{1/2} S₂ S₁^{1/2})^{1/2} S₁^{-1/2}`
as `lam → 0⁺`. -/
theorem tendsto_crossCovOpt_nhdsWithin_zero {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Tendsto (fun lam : ℝ ↦ crossCovOpt lam S₁ S₂) (𝓝[>] 0)
      (𝓝 (CFC.sqrt S₁ * CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) * (CFC.sqrt S₁)⁻¹)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have hlim : Tendsto (fun lam : ℝ ↦
      CFC.sqrt S₁ * buresInnerMatrix lam S₁ S₂ * (CFC.sqrt S₁)⁻¹ -
        lam • (1 : Matrix ι ι ℝ)) (𝓝 0)
      (𝓝 (CFC.sqrt S₁ * CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) * (CFC.sqrt S₁)⁻¹ -
        (0 : ℝ) • (1 : Matrix ι ι ℝ))) :=
    (((tendsto_const_nhds.mul (tendsto_buresInnerMatrix_nhds_zero hS₁ hS₂)).mul
      tendsto_const_nhds).sub ((continuous_id.smul continuous_const).tendsto 0))
  simpa [crossCovOpt_def] using hlim

/-- Infinite-noise limit `crossCovOpt lam S₁ S₂ → 0` as `lam → ∞`. -/
theorem tendsto_crossCovOpt_atTop {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Tendsto (fun lam : ℝ ↦ crossCovOpt lam S₁ S₂) atTop (𝓝 0) := by
  let hM := (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hvec : Tendsto (fun lam : ℝ ↦ fun j : ι ↦ Real.sqrt (hM.eigenvalues j + lam ^ 2) - lam)
      atTop (𝓝 (fun _ : ι ↦ (0 : ℝ))) := by
    rw [tendsto_pi_nhds]; intro i
    have ha : 0 < hM.eigenvalues i := (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).eigenvalues_pos i
    have hden_top : Tendsto (fun lam : ℝ ↦ Real.sqrt (hM.eigenvalues i + lam ^ 2) + lam)
        atTop atTop :=
      Filter.tendsto_atTop_mono (fun lam ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _))
        Filter.tendsto_id
    have hdiv : Tendsto (fun lam : ℝ ↦ hM.eigenvalues i /
        (Real.sqrt (hM.eigenvalues i + lam ^ 2) + lam)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden_top)
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact (sqrt_add_sq_sub_eq_div ha hlam).symm
  have hsym : Tendsto (fun lam : ℝ ↦ symCrossCovOpt lam S₁ S₂) atTop (𝓝 0) := by
    simp_rw [symCrossCovOpt_eq_spectral _ hS₁ hS₂]
    have h0 : U * diagonal (fun _ : ι ↦ (0 : ℝ)) * Uᵀ = 0 := by simp
    rw [← h0]
    exact (tendsto_const_nhds.mul ((continuous_diagonal_real.tendsto _).comp hvec)).mul
      tendsto_const_nhds
  have hcross : CFC.sqrt S₁ * (0 : Matrix ι ι ℝ) * (CFC.sqrt S₁)⁻¹ = 0 := by simp
  rw [← hcross]; simp_rw [crossCovOpt_eq_conj_symCrossCovOpt _ hS₁]
  exact (tendsto_const_nhds.mul hsym).mul tendsto_const_nhds

/-- First-order infinite-noise asymptotic `(2 * lam) • crossCovOpt lam S₁ S₂ → S₁ * S₂` as
`lam → ∞`. -/
theorem tendsto_two_mul_smul_crossCovOpt_atTop {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Tendsto (fun lam : ℝ ↦ (2 * lam) • crossCovOpt lam S₁ S₂) atTop (𝓝 (S₁ * S₂)) := by
  let hM := (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).isHermitian
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hvec : Tendsto
      (fun lam : ℝ ↦ fun j : ι ↦ (2 * lam) * (Real.sqrt (hM.eigenvalues j + lam ^ 2) - lam))
      atTop (𝓝 hM.eigenvalues) := by
    rw [tendsto_pi_nhds]; intro i
    set a := hM.eigenvalues i
    have ha : 0 < a := (posDef_sqrt_mul_mul_sqrt hS₁ hS₂).eigenvalues_pos i
    have hinv : Tendsto (fun lam : ℝ ↦ a / lam ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero 1)))
    have hden : Tendsto (fun lam : ℝ ↦ Real.sqrt (a / lam ^ 2 + 1) + 1)
        atTop (𝓝 (Real.sqrt (0 + 1) + 1)) :=
      ((Real.continuous_sqrt.tendsto _).comp (hinv.add tendsto_const_nhds)).add tendsto_const_nhds
    have haux : Tendsto (fun lam : ℝ ↦ 2 * a / (Real.sqrt (a / lam ^ 2 + 1) + 1))
        atTop (𝓝 (2 * a / (Real.sqrt (0 + 1) + 1))) :=
      Tendsto.div tendsto_const_nhds hden (ne_of_gt (by positivity))
    have hval : 2 * a / (Real.sqrt (0 + 1) + 1) = a := by norm_num
    rw [hval] at haux
    refine haux.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [sqrt_add_sq_sub_eq_div ha hlam.le]
    have hrad : Real.sqrt (a + lam ^ 2) = lam * Real.sqrt (a / lam ^ 2 + 1) := by
      have hsq : lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam.le).symm
      nth_rw 2 [hsq]
      rw [← Real.sqrt_mul (sq_nonneg lam)]; congr 1; field_simp [hlam.ne']
    rw [hrad]
    have hpos : 0 < Real.sqrt (a / lam ^ 2 + 1) + 1 :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
    field_simp [hlam.ne', hpos.ne']
  have hM_spec : CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, U] using hM.spectral_theorem
  have hsym : Tendsto (fun lam : ℝ ↦ (2 * lam) • symCrossCovOpt lam S₁ S₂)
      atTop (𝓝 (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)) := by
    rw [hM_spec]
    have heq : (fun lam : ℝ ↦ (2 * lam) • symCrossCovOpt lam S₁ S₂) =
        fun lam : ℝ ↦
          U * diagonal (fun j ↦ (2 * lam) * (Real.sqrt (hM.eigenvalues j + lam ^ 2) - lam)) *
            Uᵀ := by
      funext lam
      rw [symCrossCovOpt_eq_spectral lam hS₁ hS₂, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext r s; by_cases hrs : r = s <;> simp [hrs]
    rw [heq]
    exact (tendsto_const_nhds.mul ((continuous_diagonal_real.tendsto _).comp hvec)).mul
      tendsto_const_nhds
  have htarget : CFC.sqrt S₁ * (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) * (CFC.sqrt S₁)⁻¹ = S₁ * S₂ := by
    calc CFC.sqrt S₁ * (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) * (CFC.sqrt S₁)⁻¹
        = (CFC.sqrt S₁ * CFC.sqrt S₁) * S₂ * (CFC.sqrt S₁ * (CFC.sqrt S₁)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = S₁ * S₂ := by
            rw [CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg, cfc_sqrt_mul_inv hS₁,
              Matrix.mul_one]
  rw [← htarget]
  have heq2 : (fun lam : ℝ ↦ (2 * lam) • crossCovOpt lam S₁ S₂) =
      fun lam : ℝ ↦ CFC.sqrt S₁ * ((2 * lam) • symCrossCovOpt lam S₁ S₂) * (CFC.sqrt S₁)⁻¹ := by
    funext lam
    rw [crossCovOpt_eq_conj_symCrossCovOpt lam hS₁, ← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [heq2]; exact (tendsto_const_nhds.mul hsym).mul tendsto_const_nhds

end EigenvalueMonotonicity

end Papers.arxiv_2012_10623
