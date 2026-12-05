module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A new iterative
   method for solving a class of two-by-two block complex linear systems", arXiv:2011.06818v2,
   https://arxiv.org/abs/2011.06818. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2011_06818.RealReformulation

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# The ASSS 4-by-4 Block Splitting and Alternating Iteration Operator

Formalization of the 4-by-4 Kronecker block transformation, alternating-splitting system
reformulations, and two-half-step ASSS iteration operator from Section 2 of Davod Khojasteh
Salkuyeh, *"A new iterative method for solving a class of two-by-two block complex linear
systems"* (`arXiv:2011.06818v2`, Calcolo 2021), proved under standard Lean axioms:

1. **4-by-4 equivalent real system and Kronecker structure**: constructs the scalar parameter
   `etaParam`, the `4 × 4` structural matrices `scalarG1`, `scalarG2`, `scalarG`, and their
   Kronecker block lifts `matG1`, `matG2`, `matG`, `matM`, `matKHat`, `matK`, `matB`, establishing
   the factorization `matG1_mul_matM_add_matG2_mul_matKHat` of `asssRealMatrix`:
   `matG1 ν ω * matM M + etaParam ν ω • (matG2 ν ω * matKHat K) = asssRealMatrix M K ν ω`.
2. **Algebraic identities and transformed system**: proves invertibility of `matG1`, explicit
   inverse formulas for `matG1` and `matG`, `matG ^ 2 = -1`, skew-symmetry `matGᵀ = -matG`,
   commutativity of `matG` with `matM` and `matK`, equivalence between `asssRealMatrix *ᵥ x = b`
   and `matB *ᵥ x = (matG1 ν ω)⁻¹ *ᵥ b`, symmetric positive definiteness of `matM`, `matK`,
   `α • 1 + matM M`, `α • 1 + matK K ν ω`, and positive realness/invertibility of `matB`.
3. **Alternating-splitting reformulations and ASSS iteration operator**: proves the three system
   equivalences `alpha_add_matM_mulVec_eq_iff_matB`, `matG_mul_alpha_add_matK_mulVec_eq_iff_matB`,
   and `alpha_add_matK_mulVec_eq_iff_matB` underlying the two half-steps, and defines
   `asssHalfStep`, `asssStep`, `asssIterMatrix`, and `asssShiftVec`, proving the stationary
   affine form `asssStep_eq_asssIterMatrix_mulVec_add`, fixed-point consistency, and error
   propagation.

## Main declarations

- `Papers.arxiv_2011_06818.etaParam`, `scalarG1`, `scalarG2`, `scalarG`, `matG1`, `matG2`,
  `matG`, `matM`, `matKHat`, `matK`, `matB`, `matG1_mul_matM_add_matG2_mul_matKHat`.
- `isUnit_matG1`, `inv_matG1`, `inv_matG1_mul_matG2`, `matG_mul_self`, `matG_sq`, `isUnit_matG`,
  `inv_matG`, `transpose_matG`, `matM_mul_matG`, `matK_mul_matG`,
  `inv_matG1_mul_asssRealMatrix`, `matB_mulVec_iff_asssRealMatrix`, `matG1_mul_matB`, `posDef_matM`,
  `posDef_matK`, `posSemidef_matK`, `isUnit_alpha_add_matM`, `isUnit_alpha_add_matK`,
  `isUnit_matB`.
- `alpha_add_matM_mulVec_eq_iff_matB`, `matG_mul_alpha_add_matK_mulVec_eq_iff_matB`,
  `alpha_add_matK_mulVec_eq_iff_matB`.
- `asssHalfStep`, `asssStep`, `asssIterMatrix`, `asssShiftVec`,
  `asssStep_eq_asssIterMatrix_mulVec_add`, `asssStep_fixed_of_matB_mulVec`,
  `asssStep_iterate_sub_eq`.

## Source correspondence

- `ASSS-Rev.tex` (`arXiv:2011.06818v2`), Section 2:
  - Eqs. (9)–(10): `asssRealMatrix`, `matG1`, `matG2`, `matM`, `matKHat`,
    `etaParam`, `matG1_mul_matM_add_matG2_mul_matKHat`.
  - Lemma 1 (`ASSS-Rev.tex:374-399`): `isUnit_matG1`, `inv_matG1`, `inv_matG1_mul_matG2`,
    `matG_mul_self`, `matG_sq`, `isUnit_matG`, `inv_matG`, `transpose_matG`, `matM_mul_matG`,
    `matK_mul_matG`.
  - Eq. (11): `matB`, `matK`, `inv_matG1_mul_asssRealMatrix`,
    `matB_mulVec_iff_asssRealMatrix`, `matG1_mul_matB`, `isUnit_matB`.
  - Eqs. (12)–(13) (`ASSS-Rev.tex:409-419`):
    `alpha_add_matM_mulVec_eq_iff_matB`, `matG_mul_alpha_add_matK_mulVec_eq_iff_matB`,
    `alpha_add_matK_mulVec_eq_iff_matB`.
  - Eqs. (14)–(15): `asssHalfStep`, `asssStep`, `asssIterMatrix`,
    `asssShiftVec`, `asssStep_eq_asssIterMatrix_mulVec_add`, `asssStep_fixed_of_matB_mulVec`,
    `asssStep_iterate_sub_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2011_06818

noncomputable section BlockSplitting

open Matrix
open scoped Kronecker Matrix

/-! ### Auxiliary Kronecker invertibility lemmas -/

section Helpers

private lemma kronecker_one_isUnit {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsUnit A) :
    IsUnit (A ⊗ₖ (1 : Matrix I I ℝ)) := by
  refine isUnit_iff_exists_inv.mpr ⟨A⁻¹ ⊗ₖ 1, ?_⟩
  rw [← mul_kronecker_mul, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mul,
    one_kronecker_one]

private lemma kronecker_one_inv {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsUnit A) :
    (A ⊗ₖ (1 : Matrix I I ℝ))⁻¹ = A⁻¹ ⊗ₖ (1 : Matrix I I ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← mul_kronecker_mul, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mul,
    one_kronecker_one]

end Helpers

/-! ### 4-by-4 scalar coefficient matrices, Kronecker blocks, and system decomposition -/

section BlockSetup

/-- Coupling parameter `η = √ν / √(1 + ν ω²)` appearing in the ASSS block transformation. -/
def etaParam (ν ω : ℝ) : ℝ :=
  Real.sqrt ν / Real.sqrt (1 + ν * ω ^ 2)

/-- Definitional expansion of `etaParam`. -/
theorem etaParam_def (ν ω : ℝ) :
    etaParam ν ω = Real.sqrt ν / Real.sqrt (1 + ν * ω ^ 2) := rfl

/-- `etaParam ν ω` is always nonnegative. -/
theorem etaParam_nonneg (ν ω : ℝ) : 0 ≤ etaParam ν ω := by rw [etaParam_def]; positivity

/-- When `0 < ν`, `etaParam ν ω` is strictly positive. -/
theorem etaParam_pos {ν : ℝ} (hν : 0 < ν) (ω : ℝ) : 0 < etaParam ν ω := by
  rw [etaParam_def]; have hpos : 0 < 1 + ν * ω ^ 2 := by nlinarith [sq_nonneg ω]
  positivity

/-- Clearing the denominator: `etaParam ν ω * √(1 + ν ω²) = √ν`. -/
theorem etaParam_mul_sqrt (ν ω : ℝ) :
    etaParam ν ω * Real.sqrt (1 + ν * ω ^ 2) = Real.sqrt ν := by
  by_cases hν : 0 ≤ ν
  · have hpos : 0 < 1 + ν * ω ^ 2 := by nlinarith [sq_nonneg ω]
    rw [etaParam_def, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hpos)]
  · push Not at hν
    rw [etaParam_def, Real.sqrt_eq_zero_of_nonpos hν.le, zero_div, zero_mul]

/-- The `4 × 4` scalar coefficient matrix underlying the block factor `𝒢₁`. -/
def scalarG1 (ν ω : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![ ![1, 0, 0, ω * Real.sqrt ν],
       ![0, 1, -(ω * Real.sqrt ν), 0],
       ![0, -(ω * Real.sqrt ν), -1, 0],
       ![ω * Real.sqrt ν, 0, 0, -1] ]

/-- Definitional expansion of `scalarG1`. -/
theorem scalarG1_def (ν ω : ℝ) :
    scalarG1 ν ω = Matrix.of
      ![ ![1, 0, 0, ω * Real.sqrt ν],
         ![0, 1, -(ω * Real.sqrt ν), 0],
         ![0, -(ω * Real.sqrt ν), -1, 0],
         ![ω * Real.sqrt ν, 0, 0, -1] ] := rfl

/-- Entrywise evaluation of `scalarG1`. -/
theorem scalarG1_apply (ν ω : ℝ) (i j : Fin 4) :
    scalarG1 ν ω i j =
      ![ ![1, 0, 0, ω * Real.sqrt ν],
         ![0, 1, -(ω * Real.sqrt ν), 0],
         ![0, -(ω * Real.sqrt ν), -1, 0],
         ![ω * Real.sqrt ν, 0, 0, -1] ] i j := rfl

/-- The `4 × 4` scalar coefficient matrix underlying the block factor `𝒢₂`. -/
def scalarG2 (ν ω : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Real.sqrt (1 + ν * ω ^ 2) •
    Matrix.of ![ ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0] ]

/-- Definitional expansion of `scalarG2`. -/
theorem scalarG2_def (ν ω : ℝ) :
    scalarG2 ν ω = Real.sqrt (1 + ν * ω ^ 2) •
      Matrix.of ![ ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0] ] := rfl

/-- Entrywise evaluation of `scalarG2`. -/
theorem scalarG2_apply (ν ω : ℝ) (i j : Fin 4) :
    scalarG2 ν ω i j = Real.sqrt (1 + ν * ω ^ 2) *
      ![ ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0] ] i j := rfl

/-- The `4 × 4` skew-symmetric orthogonal scalar matrix underlying `𝒢 = 𝒢₁⁻¹ 𝒢₂`. -/
def scalarG (ν ω : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Real.sqrt (ν * (1 + ν * ω ^ 2)))⁻¹ • Matrix.of
    ![ ![0, ω * ν, Real.sqrt ν, 0],
       ![-(ω * ν), 0, 0, Real.sqrt ν],
       ![-Real.sqrt ν, 0, 0, -(ω * ν)],
       ![0, -Real.sqrt ν, ω * ν, 0] ]

/-- Definitional expansion of `scalarG`. -/
theorem scalarG_def (ν ω : ℝ) :
    scalarG ν ω = (Real.sqrt (ν * (1 + ν * ω ^ 2)))⁻¹ • Matrix.of
      ![ ![0, ω * ν, Real.sqrt ν, 0],
         ![-(ω * ν), 0, 0, Real.sqrt ν],
         ![-Real.sqrt ν, 0, 0, -(ω * ν)],
         ![0, -Real.sqrt ν, ω * ν, 0] ] := rfl

/-- Entrywise evaluation of `scalarG`. -/
theorem scalarG_apply (ν ω : ℝ) (i j : Fin 4) :
    scalarG ν ω i j = (Real.sqrt (ν * (1 + ν * ω ^ 2)))⁻¹ *
      ![ ![0, ω * ν, Real.sqrt ν, 0],
         ![-(ω * ν), 0, 0, Real.sqrt ν],
         ![-Real.sqrt ν, 0, 0, -(ω * ν)],
         ![0, -Real.sqrt ν, ω * ν, 0] ] i j := rfl

theorem isSymm_scalarG1 (ν ω : ℝ) : (scalarG1 ν ω).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scalarG1_apply]

theorem transpose_scalarG (ν ω : ℝ) : (scalarG ν ω)ᵀ = -scalarG ν ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scalarG_apply]

theorem scalarG1_mul_self (ν ω : ℝ) :
    scalarG1 ν ω * scalarG1 ν ω = (1 + (ω * Real.sqrt ν) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarG1_apply, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem isUnit_scalarG1 (ν ω : ℝ) : IsUnit (scalarG1 ν ω) := by
  have hpos : 1 + (ω * Real.sqrt ν) ^ 2 ≠ 0 := by positivity
  refine isUnit_iff_exists_inv.mpr ⟨(1 + (ω * Real.sqrt ν) ^ 2)⁻¹ • scalarG1 ν ω, ?_⟩
  rw [Matrix.mul_smul, scalarG1_mul_self, smul_smul, inv_mul_cancel₀ hpos, one_smul]

theorem inv_scalarG1 (ν ω : ℝ) :
    (scalarG1 ν ω)⁻¹ = (1 + (ω * Real.sqrt ν) ^ 2)⁻¹ • scalarG1 ν ω := by
  have hpos : 1 + (ω * Real.sqrt ν) ^ 2 ≠ 0 := by positivity
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, scalarG1_mul_self, smul_smul, inv_mul_cancel₀ hpos, one_smul]

theorem inv_scalarG1_of_nonneg {ν : ℝ} (hν : 0 ≤ ν) (ω : ℝ) :
    (scalarG1 ν ω)⁻¹ = (1 + ν * ω ^ 2)⁻¹ • scalarG1 ν ω := by
  rw [inv_scalarG1, mul_pow, Real.sq_sqrt hν, mul_comm (ω ^ 2) ν]

theorem inv_scalarG1_mul_scalarG2 {ν : ℝ} (hν : 0 < ν) (ω : ℝ) :
    (scalarG1 ν ω)⁻¹ * scalarG2 ν ω = scalarG ν ω := by
  have h1 : 0 < 1 + ν * ω ^ 2 := by nlinarith [sq_nonneg ω]
  have hsqrt : Real.sqrt (ν * (1 + ν * ω ^ 2)) = Real.sqrt ν * Real.sqrt (1 + ν * ω ^ 2) :=
    Real.sqrt_mul hν.le (1 + ν * ω ^ 2)
  have hs1 : Real.sqrt (1 + ν * ω ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hsν : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
  have hsq1 : Real.sqrt (1 + ν * ω ^ 2) ^ 2 = 1 + ν * ω ^ 2 := Real.sq_sqrt h1.le
  have hsqν : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
  rw [inv_scalarG1_of_nonneg hν.le]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, scalarG1_apply, scalarG2_apply, scalarG_apply,
      hsqrt]
  all_goals field_simp [h1.ne', hs1, hsν]
  all_goals simp only [hsq1, hsqν]
  all_goals ring

theorem scalarG_mul_self {ν : ℝ} (hν : 0 < ν) (ω : ℝ) :
    scalarG ν ω * scalarG ν ω = (-1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have h1 : 0 < 1 + ν * ω ^ 2 := by nlinarith [sq_nonneg ω]
  have hprod : 0 < ν * (1 + ν * ω ^ 2) := mul_pos hν h1
  have hs : Real.sqrt (ν * (1 + ν * ω ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
  have hsq_s : Real.sqrt (ν * (1 + ν * ω ^ 2)) ^ 2 = ν * (1 + ν * ω ^ 2) := Real.sq_sqrt hprod.le
  have hsq_v : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, scalarG_apply]
  all_goals
    field_simp [hprod.ne', hs]
    nlinarith [hsq_s, hsq_v]

theorem isUnit_scalarG {ν : ℝ} (hν : 0 < ν) (ω : ℝ) : IsUnit (scalarG ν ω) := by
  refine isUnit_iff_exists_inv.mpr ⟨-scalarG ν ω, ?_⟩
  rw [Matrix.mul_neg, scalarG_mul_self hν, neg_neg]

theorem inv_scalarG {ν : ℝ} (hν : 0 < ν) (ω : ℝ) : (scalarG ν ω)⁻¹ = -scalarG ν ω := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_neg, scalarG_mul_self hν, neg_neg]

section Matrices

section NoDecidable
variable {I : Type*}

/-- The 4-fold block-diagonal mass matrix `ℳ = I₄ ⊗ₖ M`. -/
def matM (M : Matrix I I ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ M

/-- Definitional expansion of `matM`. -/
theorem matM_def (M : Matrix I I ℝ) :
    matM M = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ M := rfl

/-- Entrywise formula for `matM`. -/
@[simp]
theorem matM_apply (M : Matrix I I ℝ) (i j : Fin 4) (a b : I) :
    matM M (i, a) (j, b) = if i = j then M a b else 0 := by
  simp [matM_def, Matrix.one_apply]

/-- The 4-fold unscaled block-diagonal stiffness matrix `𝒦̂ = I₄ ⊗ₖ K`. -/
def matKHat (K : Matrix I I ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ K

/-- Definitional expansion of `matKHat`. -/
theorem matKHat_def (K : Matrix I I ℝ) :
    matKHat K = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ K := rfl

/-- Entrywise formula for `matKHat`. -/
@[simp]
theorem matKHat_apply (K : Matrix I I ℝ) (i j : Fin 4) (a b : I) :
    matKHat K (i, a) (j, b) = if i = j then K a b else 0 := by
  simp [matKHat_def, Matrix.one_apply]

/-- The scaled block-diagonal stiffness matrix `𝒦 = η • matKHat K`. -/
def matK (K : Matrix I I ℝ) (ν ω : ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  etaParam ν ω • matKHat K

/-- Definitional expansion of `matK`. -/
theorem matK_def (K : Matrix I I ℝ) (ν ω : ℝ) :
    matK K ν ω = etaParam ν ω • matKHat K := rfl

/-- Entrywise formula for `matK`. -/
@[simp]
theorem matK_apply (K : Matrix I I ℝ) (ν ω : ℝ) (i j : Fin 4) (a b : I) :
    matK K ν ω (i, a) (j, b) = if i = j then etaParam ν ω * K a b else 0 := by
  by_cases hij : i = j <;> simp [matK_def, hij]

/-- Kronecker expression `matK K ν ω = I₄ ⊗ₖ (etaParam ν ω • K)`. -/
theorem matK_eq_one_kronecker (K : Matrix I I ℝ) (ν ω : ℝ) :
    matK K ν ω = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (etaParam ν ω • K) := by
  rw [matK_def, matKHat_def, kronecker_smul]

/-- Transposition of `matM M`. -/
@[simp]
theorem transpose_matM (M : Matrix I I ℝ) : (matM M)ᵀ = matM Mᵀ := by
  rw [matM_def, ← kroneckerMap_transpose, transpose_one, matM_def]

/-- Transposition of `matK K ν ω`. -/
@[simp]
theorem transpose_matK (K : Matrix I I ℝ) (ν ω : ℝ) : (matK K ν ω)ᵀ = matK Kᵀ ν ω := by
  rw [matK_def, transpose_smul, matKHat_def, ← kroneckerMap_transpose, transpose_one, matK_def,
    matKHat_def]

/-- If `M` is positive semidefinite, then so is `matM M`. -/
theorem posSemidef_matM [Finite I] {M : Matrix I I ℝ} (hM : M.PosSemidef) :
    (matM M).PosSemidef := by
  rw [matM_def]; exact PosSemidef.one.kronecker hM

/-- If `M` is positive definite, then so is `matM M`. -/
theorem posDef_matM {M : Matrix I I ℝ} (hM : M.PosDef) : (matM M).PosDef := by
  rw [matM_def]; exact PosDef.one_kronecker hM

/-- If `K` is positive semidefinite, then so is `matK K ν ω`. -/
theorem posSemidef_matK [Finite I] {K : Matrix I I ℝ} (hK : K.PosSemidef) (ν ω : ℝ) :
    (matK K ν ω).PosSemidef := by
  rw [matK_def, matKHat_def]; exact (PosSemidef.one.kronecker hK).smul (etaParam_nonneg ν ω)

/-- If `0 < ν` and `K` is positive definite, then `matK K ν ω` is positive definite. -/
theorem posDef_matK {K : Matrix I I ℝ} (hK : K.PosDef) {ν : ℝ} (hν : 0 < ν) (ω : ℝ) :
    (matK K ν ω).PosDef := by
  rw [matK_def, matKHat_def]; exact (PosDef.one_kronecker hK).smul (etaParam_pos hν ω)

end NoDecidable

variable {I : Type*} [DecidableEq I]

/-- The block transformation matrix `𝒢₁ = scalarG1 ν ω ⊗ₖ I`. -/
def matG1 (ν ω : ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  scalarG1 ν ω ⊗ₖ (1 : Matrix I I ℝ)

/-- Definitional expansion of `matG1`. -/
theorem matG1_def (ν ω : ℝ) :
    (matG1 (I := I) ν ω) = scalarG1 ν ω ⊗ₖ (1 : Matrix I I ℝ) := rfl

/-- Entrywise formula for `matG1`. -/
@[simp]
theorem matG1_apply (ν ω : ℝ) (i j : Fin 4) (a b : I) :
    matG1 ν ω (i, a) (j, b) = if a = b then scalarG1 ν ω i j else 0 := by
  simp [matG1_def, Matrix.one_apply]

/-- The block transformation matrix `𝒢₂ = scalarG2 ν ω ⊗ₖ I`. -/
def matG2 (ν ω : ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  scalarG2 ν ω ⊗ₖ (1 : Matrix I I ℝ)

/-- Definitional expansion of `matG2`. -/
theorem matG2_def (ν ω : ℝ) :
    (matG2 (I := I) ν ω) = scalarG2 ν ω ⊗ₖ (1 : Matrix I I ℝ) := rfl

/-- Entrywise formula for `matG2`. -/
@[simp]
theorem matG2_apply (ν ω : ℝ) (i j : Fin 4) (a b : I) :
    matG2 ν ω (i, a) (j, b) = if a = b then scalarG2 ν ω i j else 0 := by
  simp [matG2_def, Matrix.one_apply]

/-- The skew-symmetric orthogonal block matrix `𝒢 = scalarG ν ω ⊗ₖ I`. -/
def matG (ν ω : ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  scalarG ν ω ⊗ₖ (1 : Matrix I I ℝ)

/-- Definitional expansion of `matG`. -/
theorem matG_def (ν ω : ℝ) :
    (matG (I := I) ν ω) = scalarG ν ω ⊗ₖ (1 : Matrix I I ℝ) := rfl

/-- Entrywise formula for `matG`. -/
@[simp]
theorem matG_apply (ν ω : ℝ) (i j : Fin 4) (a b : I) :
    matG ν ω (i, a) (j, b) = if a = b then scalarG ν ω i j else 0 := by
  simp [matG_def, Matrix.one_apply]

/-- `matG ν ω` is skew-symmetric: `𝒢ᵀ = -𝒢`. -/
theorem transpose_matG (ν ω : ℝ) : (matG (I := I) ν ω)ᵀ = -matG ν ω := by
  rw [matG_def, ← kroneckerMap_transpose, transpose_one, transpose_scalarG,
    show (-scalarG ν ω) = (-1 : ℝ) • scalarG ν ω by simp, smul_kronecker, neg_one_smul]

/-- If `0 < α` and `M` is positive semidefinite, `α • 1 + matM M` is positive definite. -/
theorem posDef_alpha_add_matM [Finite I] {M : Matrix I I ℝ} (hM : M.PosSemidef) {α : ℝ}
    (hα : 0 < α) : (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M).PosDef :=
  (PosDef.one.smul hα).add_posSemidef (posSemidef_matM hM)

/-- If `0 < α` and `K` is positive semidefinite, `α • 1 + matK K ν ω` is positive definite. -/
theorem posDef_alpha_add_matK [Finite I] {K : Matrix I I ℝ} (hK : K.PosSemidef) {α : ℝ}
    (hα : 0 < α) (ν ω : ℝ) :
    (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matK K ν ω).PosDef :=
  (PosDef.one.smul hα).add_posSemidef (posSemidef_matK hK ν ω)

section FiniteMatrices

variable [Fintype I]

/-- The transformed positive-real coefficient matrix `ℬ = ℳ + 𝒢 𝒦`. -/
def matB (M K : Matrix I I ℝ) (ν ω : ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  matM M + matG ν ω * matK K ν ω

/-- Definitional expansion of `matB`. -/
theorem matB_def (M K : Matrix I I ℝ) (ν ω : ℝ) :
    matB M K ν ω = matM M + matG ν ω * matK K ν ω := rfl

/-- Kronecker decomposition of the original 4-by-4 block system:
`𝒢₁ ℳ + η 𝒢₂ 𝒦̂ = 𝒜`. -/
theorem matG1_mul_matM_add_matG2_mul_matKHat (M K : Matrix I I ℝ) (ν ω : ℝ) :
    matG1 ν ω * matM M + etaParam ν ω • (matG2 ν ω * matKHat K) =
      asssRealMatrix M K ν ω := by
  have h1 : matG1 ν ω * matM M = scalarG1 ν ω ⊗ₖ M := by
    rw [matG1_def, matM_def, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h2 : matG2 ν ω * matKHat K = scalarG2 ν ω ⊗ₖ K := by
    rw [matG2_def, matKHat_def, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h1, h2]
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;>
    simp [scalarG1_apply, scalarG2_apply, asssRealMatrix_apply, ← mul_assoc, etaParam_mul_sqrt]

end FiniteMatrices

end Matrices

end BlockSetup

/-! ### Block matrix algebra, transformed linear system, and invertibility -/

section BlockAlgebraAndPositivity

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- `matG1 ν ω` is always invertible. -/
theorem isUnit_matG1 (ν ω : ℝ) : IsUnit (matG1 (I := I) ν ω) := by
  rw [matG1_def]; exact kronecker_one_isUnit (isUnit_scalarG1 ν ω)

/-- Explicit inverse of `matG1 ν ω` for `0 ≤ ν`: `(𝒢₁)⁻¹ = (1 + ν ω²)⁻¹ • 𝒢₁`. -/
theorem inv_matG1 {ν : ℝ} (hν : 0 ≤ ν) (ω : ℝ) :
    (matG1 (I := I) ν ω)⁻¹ = (1 + ν * ω ^ 2)⁻¹ • matG1 ν ω := by
  rw [matG1_def, kronecker_one_inv (isUnit_scalarG1 ν ω), inv_scalarG1_of_nonneg hν, smul_kronecker]

/-- For `0 < ν`, `𝒢₁⁻¹ 𝒢₂ = 𝒢`. -/
theorem inv_matG1_mul_matG2 {ν : ℝ} (hν : 0 < ν) (ω : ℝ) :
    (matG1 (I := I) ν ω)⁻¹ * matG2 ν ω = matG ν ω := by
  rw [matG1_def, matG2_def, matG_def, kronecker_one_inv (isUnit_scalarG1 ν ω),
    ← mul_kronecker_mul, Matrix.one_mul, inv_scalarG1_mul_scalarG2 hν]

/-- For `0 < ν`, `𝒢 * 𝒢 = -1`. -/
theorem matG_mul_self {ν : ℝ} (hν : 0 < ν) (ω : ℝ) :
    matG (I := I) ν ω * matG ν ω = -1 := by
  rw [matG_def, ← mul_kronecker_mul, Matrix.one_mul, scalarG_mul_self hν,
    show (-1 : Matrix (Fin 4) (Fin 4) ℝ) = (-1 : ℝ) • 1 by simp,
    smul_kronecker, one_kronecker_one, neg_one_smul]

/-- For `0 < ν`, `𝒢 ^ 2 = -1`. -/
theorem matG_sq {ν : ℝ} (hν : 0 < ν) (ω : ℝ) :
    matG (I := I) ν ω ^ 2 = -1 := by rw [sq, matG_mul_self hν]

/-- For `0 < ν`, `matG ν ω` is invertible. -/
theorem isUnit_matG {ν : ℝ} (hν : 0 < ν) (ω : ℝ) : IsUnit (matG (I := I) ν ω) := by
  refine isUnit_iff_exists_inv.mpr ⟨-matG ν ω, ?_⟩
  rw [Matrix.mul_neg, matG_mul_self hν, neg_neg]

/-- For `0 < ν`, `𝒢⁻¹ = -𝒢`. -/
theorem inv_matG {ν : ℝ} (hν : 0 < ν) (ω : ℝ) :
    (matG (I := I) ν ω)⁻¹ = -matG ν ω := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_neg, matG_mul_self hν, neg_neg]

/-- `matM M` commutes with `matG ν ω`. -/
theorem matM_mul_matG (M : Matrix I I ℝ) (ν ω : ℝ) :
    matM M * matG ν ω = matG ν ω * matM M := by
  rw [matM_def, matG_def, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- `matKHat K` commutes with `matG ν ω`. -/
theorem matKHat_mul_matG (K : Matrix I I ℝ) (ν ω : ℝ) :
    matKHat K * matG ν ω = matG ν ω * matKHat K := matM_mul_matG K ν ω

/-- `matK K ν ω` commutes with `matG ν ω`. -/
theorem matK_mul_matG (K : Matrix I I ℝ) (ν ω : ℝ) :
    matK K ν ω * matG ν ω = matG ν ω * matK K ν ω := by
  rw [matK_def, Matrix.smul_mul, Matrix.mul_smul, matKHat_mul_matG]

/-- Left multiplication of `asssRealMatrix` by `(matG1 ν ω)⁻¹` yields `matB` when `0 < ν`. -/
theorem inv_matG1_mul_asssRealMatrix (M K : Matrix I I ℝ) {ν : ℝ} (hν : 0 < ν) (ω : ℝ) :
    (matG1 ν ω)⁻¹ * asssRealMatrix M K ν ω = matB M K ν ω := by
  have hG1 := (matG1 (I := I) ν ω).isUnit_iff_isUnit_det.mp (isUnit_matG1 ν ω)
  rw [← matG1_mul_matM_add_matG2_mul_matKHat, Matrix.mul_add, ← Matrix.mul_assoc,
    nonsing_inv_mul _ hG1, Matrix.one_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    inv_matG1_mul_matG2 hν, matB_def, matK_def, Matrix.mul_smul]

/-- Equivalence between the transformed linear system `ℬ x = 𝒢₁⁻¹ b̂` and `𝒜 x = b̂`. -/
theorem matB_mulVec_iff_asssRealMatrix (M K : Matrix I I ℝ) {ν : ℝ} (hν : 0 < ν) (ω : ℝ)
    (b x : Fin 4 × I → ℝ) :
    matB M K ν ω *ᵥ x = (matG1 ν ω)⁻¹ *ᵥ b ↔ asssRealMatrix M K ν ω *ᵥ x = b := by
  have hG1 : IsUnit (matG1 (I := I) ν ω) := isUnit_matG1 ν ω
  have hdet := (matG1 (I := I) ν ω).isUnit_iff_isUnit_det.mp hG1
  rw [← inv_matG1_mul_asssRealMatrix M K hν ω]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← mulVec_mulVec, h]⟩
  have hm := congr_arg (matG1 ν ω *ᵥ ·) h
  rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul,
    mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at hm

/-- If `M` and `K` are symmetric, then `ℬᵀ + ℬ = 2 • ℳ`. -/
theorem transpose_matB_add_matB {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ν ω : ℝ) : (matB M K ν ω)ᵀ + matB M K ν ω = (2 : ℝ) • matM M := by
  rw [matB_def, transpose_add, transpose_mul, transpose_matM, hM.eq, transpose_matK, hK.eq,
    transpose_matG, Matrix.mul_neg, matK_mul_matG]
  ext p q
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- If `M` and `K` are symmetric, `x ⬝ᵥ (ℬ *ᵥ x) = x ⬝ᵥ (ℳ *ᵥ x)`. -/
theorem dotProduct_matB_mulVec {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ν ω : ℝ) (x : Fin 4 × I → ℝ) :
    x ⬝ᵥ (matB M K ν ω *ᵥ x) = x ⬝ᵥ (matM M *ᵥ x) := by
  have h1 : x ⬝ᵥ (matB M K ν ω *ᵥ x) = x ⬝ᵥ ((matB M K ν ω)ᵀ *ᵥ x) := by
    rw [dotProduct_mulVec]
    conv_rhs => rw [dotProduct_comm, mulVec_transpose]
  have h2 : x ⬝ᵥ ((matB M K ν ω)ᵀ *ᵥ x) + x ⬝ᵥ (matB M K ν ω *ᵥ x) =
      (2 : ℝ) * (x ⬝ᵥ (matM M *ᵥ x)) := by
    rw [← dotProduct_add, ← add_mulVec, transpose_matB_add_matB hM hK, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  linarith

/-- If `0 < α` and `M` is positive semidefinite, `α • 1 + matM M` is invertible. -/
theorem isUnit_alpha_add_matM {M : Matrix I I ℝ} (hM : M.PosSemidef) {α : ℝ} (hα : 0 < α) :
    IsUnit (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M) :=
  (posDef_alpha_add_matM hM hα).isUnit

/-- If `0 < α` and `K` is positive semidefinite, `α • 1 + matK K ν ω` is invertible. -/
theorem isUnit_alpha_add_matK {K : Matrix I I ℝ} (hK : K.PosSemidef) {α : ℝ} (hα : 0 < α)
    (ν ω : ℝ) : IsUnit (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matK K ν ω) :=
  (posDef_alpha_add_matK hK hα ν ω).isUnit

/-- If `M` is positive definite and `K` is symmetric, `matB M K ν ω` is invertible. -/
theorem isUnit_matB {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.IsSymm) (ν ω : ℝ) :
    IsUnit (matB M K ν ω) := by
  refine mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hmul : matB M K ν ω *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have hquad : (x - y) ⬝ᵥ (matB M K ν ω *ᵥ (x - y)) = 0 := by rw [hmul, dotProduct_zero]
  rw [dotProduct_matB_mulVec hM.isHermitian.isSymm hK] at hquad
  have hpos : 0 < (x - y) ⬝ᵥ (matM M *ᵥ (x - y)) := by
    simpa [star_trivial] using (posDef_matM hM).dotProduct_mulVec_pos hz
  linarith

/-- Forward block factorization `𝒢₁ ℬ = 𝒜` for `0 < ν` (`isUnit_asssRealMatrix` in
`RealReformulation.lean` establishes invertibility of `asssRealMatrix` for all `ν ω : ℝ`). -/
theorem matG1_mul_matB (M K : Matrix I I ℝ) {ν : ℝ} (hν : 0 < ν) (ω : ℝ) :
    matG1 ν ω * matB M K ν ω = asssRealMatrix M K ν ω := by
  have hG1 := isUnit_matG1 (I := I) ν ω
  rw [← inv_matG1_mul_asssRealMatrix M K hν ω, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((matG1 (I := I) ν ω).isUnit_iff_isUnit_det.mp hG1), Matrix.one_mul]

end BlockAlgebraAndPositivity

/-! ### Alternating-splitting reformulations, ASSS sweep, and affine iteration operator -/

section ASSSIteration

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- First alternating-splitting reformulation of `ℬ x = b`:
`(α I + ℳ) x = (α I - 𝒢 𝒦) x + b` holds if and only if `ℬ x = b`. -/
theorem alpha_add_matM_mulVec_eq_iff_matB (M K : Matrix I I ℝ) (ν ω α : ℝ)
    (b x : Fin 4 × I → ℝ) :
    (α • 1 + matM M) *ᵥ x = (α • 1 - matG ν ω * matK K ν ω) *ᵥ x + b ↔
      matB M K ν ω *ᵥ x = b := by
  rw [matB_def, add_mulVec, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext p
    have hp := congr_arg (· p) h
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hp ⊢
    linarith
  · ext p
    have hp := congr_arg (· p) h
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hp ⊢
    linarith

/-- Intermediate `𝒢`-scaled alternating-splitting reformulation of `ℬ x = b`:
`(𝒢 (α I + 𝒦)) x = (α 𝒢 - ℳ) x + b` holds if and only if `ℬ x = b`. -/
theorem matG_mul_alpha_add_matK_mulVec_eq_iff_matB (M K : Matrix I I ℝ) (ν ω α : ℝ)
    (b x : Fin 4 × I → ℝ) :
    (matG ν ω * (α • 1 + matK K ν ω)) *ᵥ x = (α • matG ν ω - matM M) *ᵥ x + b ↔
      matB M K ν ω *ᵥ x = b := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, matB_def, add_mulVec, add_mulVec,
    sub_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext p
    have hp := congr_arg (· p) h
    simp only [Pi.add_apply, Pi.sub_apply] at hp ⊢
    linarith
  · ext p
    have hp := congr_arg (· p) h
    simp only [Pi.add_apply, Pi.sub_apply] at hp ⊢
    linarith

/-- Second alternating-splitting reformulation of `ℬ x = b` for `0 < ν`:
`(α I + 𝒦) x = (α I + 𝒢 ℳ) x - 𝒢 b` holds if and only if `ℬ x = b`. -/
theorem alpha_add_matK_mulVec_eq_iff_matB (M K : Matrix I I ℝ) {ν : ℝ} (hν : 0 < ν)
    (ω α : ℝ) (b x : Fin 4 × I → ℝ) :
    (α • 1 + matK K ν ω) *ᵥ x = (α • 1 + matG ν ω * matM M) *ᵥ x - matG ν ω *ᵥ b ↔
      matB M K ν ω *ᵥ x = b := by
  rw [← matG_mul_alpha_add_matK_mulVec_eq_iff_matB M K ν ω α b x]
  have hG2 : matG (I := I) ν ω * matG ν ω = -1 := matG_mul_self hν ω
  constructor
  · intro h
    have hm := congr_arg (matG ν ω *ᵥ ·) h
    have hrhs : matG ν ω * (α • 1 + matG ν ω * matM M) = α • matG ν ω - matM M := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hG2, neg_one_mul,
        ← sub_eq_add_neg]
    rwa [mulVec_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hG2, neg_mulVec, one_mulVec,
      sub_neg_eq_add, hrhs] at hm
  · intro h
    have hm := congr_arg (fun v ↦ -(matG ν ω *ᵥ v)) h
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hG2, neg_one_mul, neg_mulVec, neg_neg, mulVec_add,
      mulVec_mulVec, Matrix.mul_sub, Matrix.mul_smul, hG2, smul_neg] at hm
    ext p
    have hp := congr_arg (· p) hm
    simp only [add_mulVec, sub_mulVec, neg_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply] at hp ⊢
    linarith

/-- Half-step `x^{(k+1/2)}` of the ASSS alternating splitting iteration. -/
def asssHalfStep (M K : Matrix I I ℝ) (ν ω α : ℝ) (b x : Fin 4 × I → ℝ) : Fin 4 × I → ℝ :=
  (α • 1 + matM M)⁻¹ *ᵥ ((α • 1 - matG ν ω * matK K ν ω) *ᵥ x + b)

/-- Definitional expansion of `asssHalfStep`. -/
theorem asssHalfStep_def (M K : Matrix I I ℝ) (ν ω α : ℝ) (b x : Fin 4 × I → ℝ) :
    asssHalfStep M K ν ω α b x =
      (α • 1 + matM M)⁻¹ *ᵥ ((α • 1 - matG ν ω * matK K ν ω) *ᵥ x + b) := rfl

/-- Full ASSS iteration step `x^{(k)} ↦ x^{(k+1)}`. -/
def asssStep (M K : Matrix I I ℝ) (ν ω α : ℝ) (b x : Fin 4 × I → ℝ) : Fin 4 × I → ℝ :=
  (α • 1 + matK K ν ω)⁻¹ *ᵥ
    ((α • 1 + matG ν ω * matM M) *ᵥ asssHalfStep M K ν ω α b x - matG ν ω *ᵥ b)

/-- Definitional expansion of `asssStep`. -/
theorem asssStep_def (M K : Matrix I I ℝ) (ν ω α : ℝ) (b x : Fin 4 × I → ℝ) :
    asssStep M K ν ω α b x = (α • 1 + matK K ν ω)⁻¹ *ᵥ
      ((α • 1 + matG ν ω * matM M) *ᵥ asssHalfStep M K ν ω α b x - matG ν ω *ᵥ b) := rfl

/-- The ASSS iteration matrix
`𝒯_α = (α I + 𝒦)⁻¹ (α I + 𝒢 ℳ) (α I + ℳ)⁻¹ (α I - 𝒢 𝒦)`. -/
def asssIterMatrix (M K : Matrix I I ℝ) (ν ω α : ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  (α • 1 + matK K ν ω)⁻¹ * (α • 1 + matG ν ω * matM M) * (α • 1 + matM M)⁻¹ *
    (α • 1 - matG ν ω * matK K ν ω)

/-- Definitional expansion of `asssIterMatrix`. -/
theorem asssIterMatrix_def (M K : Matrix I I ℝ) (ν ω α : ℝ) :
    asssIterMatrix M K ν ω α = (α • 1 + matK K ν ω)⁻¹ * (α • 1 + matG ν ω * matM M) *
      (α • 1 + matM M)⁻¹ * (α • 1 - matG ν ω * matK K ν ω) := rfl

/-- The ASSS iteration shift vector `f = α (α I + 𝒦)⁻¹ (I - 𝒢) (α I + ℳ)⁻¹ b`. -/
def asssShiftVec (M K : Matrix I I ℝ) (ν ω α : ℝ) (b : Fin 4 × I → ℝ) : Fin 4 × I → ℝ :=
  α • (((α • 1 + matK K ν ω)⁻¹ * (1 - matG ν ω) * (α • 1 + matM M)⁻¹) *ᵥ b)

/-- Definitional expansion of `asssShiftVec`. -/
theorem asssShiftVec_def (M K : Matrix I I ℝ) (ν ω α : ℝ) (b : Fin 4 × I → ℝ) :
    asssShiftVec M K ν ω α b =
      α • (((α • 1 + matK K ν ω)⁻¹ * (1 - matG ν ω) * (α • 1 + matM M)⁻¹) *ᵥ b) := rfl

private lemma comm_matG_add_matM_inv (M : Matrix I I ℝ) (ν ω α : ℝ)
    (hunit : IsUnit (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M)) :
    (α • 1 + matG ν ω * matM M) * (α • 1 + matM M)⁻¹ - matG ν ω =
      α • (1 - matG ν ω) * (α • 1 + matM M)⁻¹ := by
  let A : Matrix (Fin 4 × I) (Fin 4 × I) ℝ := α • 1 + matM M
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hunit
  have hsum : α • (1 - matG ν ω) * A⁻¹ + matG ν ω = (α • 1 + matG ν ω * matM M) * A⁻¹ := by
    calc α • (1 - matG ν ω) * A⁻¹ + matG ν ω
      _ = (α • (1 - matG ν ω) + matG ν ω * A) * A⁻¹ := by
            rw [Matrix.add_mul, Matrix.mul_assoc, mul_nonsing_inv A hdet, Matrix.mul_one]
      _ = (α • 1 + matG ν ω * matM M) * A⁻¹ := by
            congr 1; simp only [A, smul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]; abel
  exact sub_eq_of_eq_add hsum.symm

/-- Affine representation of the ASSS step when `α • 1 + matM M` is invertible:
`asssStep M K ν ω α b x = asssIterMatrix M K ν ω α *ᵥ x + asssShiftVec M K ν ω α b`. -/
theorem asssStep_eq_asssIterMatrix_mulVec_add_of_isUnit (M K : Matrix I I ℝ) (ν ω α : ℝ)
    (hunit : IsUnit (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M))
    (b x : Fin 4 × I → ℝ) :
    asssStep M K ν ω α b x = asssIterMatrix M K ν ω α *ᵥ x + asssShiftVec M K ν ω α b := by
  let A_M := α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M
  let A_K := α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matK K ν ω
  rw [asssStep_def, asssHalfStep_def]
  calc A_K⁻¹ *ᵥ ((α • 1 + matG ν ω * matM M) *ᵥ
        (A_M⁻¹ *ᵥ ((α • 1 - matG ν ω * matK K ν ω) *ᵥ x + b)) - matG ν ω *ᵥ b)
    _ = A_K⁻¹ *ᵥ ((α • 1 + matG ν ω * matM M) *ᵥ
          (A_M⁻¹ *ᵥ ((α • 1 - matG ν ω * matK K ν ω) *ᵥ x)) +
          ((α • 1 + matG ν ω * matM M) *ᵥ (A_M⁻¹ *ᵥ b) - matG ν ω *ᵥ b)) := by
        rw [mulVec_add, mulVec_add, add_sub_assoc]
    _ = (A_K⁻¹ * (α • 1 + matG ν ω * matM M) * A_M⁻¹ * (α • 1 - matG ν ω * matK K ν ω)) *ᵥ x +
          (A_K⁻¹ * ((α • 1 + matG ν ω * matM M) * A_M⁻¹ - matG ν ω)) *ᵥ b := by
        rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec,
          mulVec_mulVec]
    _ = asssIterMatrix M K ν ω α *ᵥ x + asssShiftVec M K ν ω α b := by
        rw [asssIterMatrix_def, comm_matG_add_matM_inv M ν ω α hunit, Matrix.smul_mul,
          Matrix.mul_smul, smul_mulVec, asssShiftVec_def]
        simp only [A_M, A_K, Matrix.mul_assoc]

/-- Affine representation of the ASSS step for `0 < α` and positive semidefinite `M`. -/
theorem asssStep_eq_asssIterMatrix_mulVec_add {M : Matrix I I ℝ} (hM : M.PosSemidef)
    (K : Matrix I I ℝ) (ν ω : ℝ) {α : ℝ} (hα : 0 < α) (b x : Fin 4 × I → ℝ) :
    asssStep M K ν ω α b x = asssIterMatrix M K ν ω α *ᵥ x + asssShiftVec M K ν ω α b :=
  asssStep_eq_asssIterMatrix_mulVec_add_of_isUnit M K ν ω α (isUnit_alpha_add_matM hM hα) b x

/-- Every exact solution of `ℬ x = b` is a fixed point of `asssStep`. -/
theorem asssStep_fixed_of_matB_mulVec {M K : Matrix I I ℝ} (hM : M.PosSemidef)
    (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ)
    {b x : Fin 4 × I → ℝ} (hx : matB M K ν ω *ᵥ x = b) :
    asssStep M K ν ω α b x = x := by
  have hM_det :=
    (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M).isUnit_iff_isUnit_det.mp
      (isUnit_alpha_add_matM hM hα)
  have hK_det :=
    (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matK K ν ω).isUnit_iff_isUnit_det.mp
      (isUnit_alpha_add_matK hK hα ν ω)
  have hhalf : asssHalfStep M K ν ω α b x = x := by
    rw [asssHalfStep_def, ← (alpha_add_matM_mulVec_eq_iff_matB M K ν ω α b x).mpr hx,
      mulVec_mulVec, nonsing_inv_mul _ hM_det, one_mulVec]
  rw [asssStep_def, hhalf, ← (alpha_add_matK_mulVec_eq_iff_matB M K hν ω α b x).mpr hx,
    mulVec_mulVec, nonsing_inv_mul _ hK_det, one_mulVec]

/-- Error propagation formula for iterates of `asssStep` relative to `x_* = ℬ⁻¹ b`. -/
theorem asssStep_iterate_sub_eq {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.PosSemidef)
    {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) (b x₀ : Fin 4 × I → ℝ) (k : ℕ) :
    (asssStep M K ν ω α b)^[k] x₀ - (matB M K ν ω)⁻¹ *ᵥ b =
      (asssIterMatrix M K ν ω α ^ k) *ᵥ (x₀ - (matB M K ν ω)⁻¹ *ᵥ b) := by
  let xStar := (matB M K ν ω)⁻¹ *ᵥ b
  have hB : IsUnit (matB M K ν ω) := isUnit_matB hM hK.isHermitian.isSymm ν ω
  have hBx : matB M K ν ω *ᵥ xStar = b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((matB M K ν ω).isUnit_iff_isUnit_det.mp hB), one_mulVec]
  have hfix : asssStep M K ν ω α b xStar = xStar :=
    asssStep_fixed_of_matB_mulVec hM.posSemidef hK hν hα ω hBx
  have hstep : ∀ y : Fin 4 × I → ℝ,
      asssStep M K ν ω α b y - xStar = asssIterMatrix M K ν ω α *ᵥ (y - xStar) := fun y ↦ by
    calc asssStep M K ν ω α b y - xStar
      _ = asssStep M K ν ω α b y - asssStep M K ν ω α b xStar := by rw [hfix]
      _ = (asssIterMatrix M K ν ω α *ᵥ y + asssShiftVec M K ν ω α b) -
            (asssIterMatrix M K ν ω α *ᵥ xStar + asssShiftVec M K ν ω α b) := by
          rw [asssStep_eq_asssIterMatrix_mulVec_add hM.posSemidef K ν ω hα b y,
            asssStep_eq_asssIterMatrix_mulVec_add hM.posSemidef K ν ω hα b xStar]
      _ = asssIterMatrix M K ν ω α *ᵥ (y - xStar) := by rw [mulVec_sub]; abel
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hstep, ih, mulVec_mulVec, pow_succ']

end ASSSIteration

end BlockSplitting

end Papers.arxiv_2011_06818
