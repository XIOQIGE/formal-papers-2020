module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Meichen Guo, Claudio De Persis, Pietro
Tesi, "Data-driven stabilization of nonlinear polynomial systems with noisy data",
arXiv:2011.07833v6, https://arxiv.org/abs/2011.07833. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.SumOfSquares.SOSConvex
public import TauCeti.Analysis.MvPolynomial.Jacobian

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial Control Systems, Sampled Data, SOS Matrix Helpers, and Quadratic Lyapunov Stability

This module formalizes Section II (lines 92–192) of
Meichen Guo, Claudio De Persis, and Pietro Tesi,
*Data-driven stabilization of nonlinear polynomial systems with noisy data* (`arXiv:2011.07833v6`,
`Bx_stabilization_v6.tex`), together with the supporting real
polynomial matrix algebra, SOS matrix helpers, smooth calculus on
`EuclideanSpace ℝ (Fin n)`, and global Barbashin–Krasovskii / Lyapunov stability theorems inside
`namespace Papers.arxiv_2011_07833`:

1. **Polynomial evaluation, constant lifting, and SOS matrix helpers**: `constPolyMat`,
   `polyEvalVec`, `polyEvalMat`, pointwise polynomial equivalence over `ℝ`
   (`polyVec_eq_iff_forall_polyEvalVec`, `polyMat_eq_iff_forall_polyEvalMat`), and
   `Optimization.SumOfSquares.IsSOSMatrix` lemmas (`isSOSMatrix_congr_equiv`,
   `IsSOSMatrix.mul_transpose_same`, `IsSOSMatrix.transpose_mul_same`,
   `isSOSMatrix_vecMulVec_self`, `IsSOSMatrix.dotProduct_mulVec_isSumSq`,
   `IsSOSMatrix.diag_isSumSq`, `posSemidef_polyEvalMat_of_isSOSMatrix`).
2. **Formal polynomial Jacobian and smooth calculus**: `polyJacobian`, the bridge
   `polyEvalMat_polyJacobian` to `TauCeti.jacobiMatrixAt`, `ContDiff ℝ (⊤ : ℕ∞)` smoothness,
   `LocallyLipschitzOn Set.univ`, and exact `HasFDerivAt` derivatives on
   `EuclideanSpace ℝ (Fin n)`.
3. **Section II polynomial system, sampled data, feedback, and reduced basis**:
   `polyOpenLoopField`, `polyFeedbackLaw`, `polyClosedLoopField`, experimental sample
   matrices `sampledU₀`, `sampledX₀`, `sampledZ₀`, `sampledUBar₀`, the noisy data
   equation `data_equation_of_samples`, standing equilibrium properties, and the canonical
   sub-vector choice `ZHat (Fin.castLE hnp i) = MvPolynomial.X i` yielding zero characterization,
   norm domination, radial unboundedness, and full column rank of the Jacobian.
4. **Quadratic-in-`ZHat` Lyapunov functions and global stability**: `quadLyapunov`,
   `quadLyapunovFDeriv`, `Matrix.PosDef` inverse properties (`posDef_inv`,
   `isSymm_inv_of_posDef`, `isUnit_of_posDef`, `mul_inv_of_posDef`,
   `inv_mul_of_posDef`), exact Fréchet derivative (`hasFDerivAt_quadLyapunov`) and its
   symmetric matrix form (`quadLyapunovFDeriv_eq_symm`), coercivity, compact sublevel sets,
   `IsGloballyStabilized`, `IsGloballyAsymptoticallyStable`,
   `IsGloballyAsymptoticallyStable.isAsympStableOn`, and the master stability theorems
   `isGloballyStabilized_of_quadLyapunov_le` and
   `isGloballyAsymptoticallyStable_of_quadLyapunov_le`.

## Main declarations

- `constPolyMat`, `polyEvalVec`, `polyEvalMat`,
  `polyVec_eq_iff_forall_polyEvalVec`, `polyMat_eq_iff_forall_polyEvalMat`.
- `isSOSMatrix_congr_equiv`, `IsSOSMatrix.mul_transpose_same`,
  `IsSOSMatrix.transpose_mul_same`, `isSOSMatrix_vecMulVec_self`,
  `IsSOSMatrix.dotProduct_mulVec_isSumSq`,
  `IsSOSMatrix.diag_isSumSq`, `posSemidef_polyEvalMat_of_isSOSMatrix`.
- `polyJacobian`, `polyEvalMat_polyJacobian`, `contDiff_eval_euclidean`,
  `contDiff_polyEvalVec`, `contDiff_toLp_polyEvalVec`,
  `locallyLipschitzOn_toLp_polyEvalVec`, `continuous_polyEvalMat`,
  `contDiff_polyEvalMat_apply`, `contDiff_polyEvalMat`, `polyEvalVecFDeriv`,
  `hasFDerivAt_polyEvalVec`, `toLpPolyEvalVecFDeriv`, `hasFDerivAt_toLp_polyEvalVec`.
- `polyOpenLoopField`, `polyFeedbackLaw`, `polyClosedLoopField`,
  `polyClosedLoopField_eq_toLp_polyEvalVec`, `contDiff_polyClosedLoopField`,
  `locallyLipschitzOn_polyClosedLoopField`, `sampledU₀`, `sampledU₀_def`,
  `sampledX₀`, `sampledX₀_def`, `sampledZ₀`, `sampledUBar₀`,
  `data_equation_of_samples`.
- `polyEvalVec_zero_of_eq_mulVec`, `polyOpenLoopField_zero_of_eq_mulVec`,
  `polyClosedLoopField_zero_of_eq_mulVec`, `polyEvalVec_eq_zero_iff_of_castLE`,
  `norm_le_norm_toLp_polyEvalVec_of_castLE`,
  `tendsto_norm_toLp_polyEvalVec_cocompact_of_castLE`,
  `mulVec_polyEvalMat_polyJacobian_injective_of_castLE`,
  `rank_polyEvalMat_polyJacobian_of_castLE`.
- `posDef_inv`, `isSymm_inv_of_posDef`, `isUnit_of_posDef`,
  `mul_inv_of_posDef`, `inv_mul_of_posDef`, `quadLyapunov`,
  `quadLyapunovFDeriv`, `hasFDerivAt_quadLyapunov`, `quadLyapunovFDeriv_eq_symm`,
  `continuous_quadLyapunov`, `quadLyapunov_zero`, `quadLyapunov_nonneg`,
  `quadLyapunov_pos`, `exists_pos_mul_norm_sq_le_dotProduct_inv`,
  `isCompact_quadLyapunov_sublevel`, `IsGloballyStabilized`,
  `IsGloballyAsymptoticallyStable`, `IsGloballyAsymptoticallyStable.isAsympStableOn`,
  `isGloballyStabilized_of_quadLyapunov_le`,
  `isGloballyAsymptoticallyStable_of_quadLyapunov_le`.

## Source correspondence

- `Bx_stabilization_v6.tex`, Section II (lines 92–192):
  - Eqs. (1)–(2) (lines 113–122):
    `polyOpenLoopField`.
  - Eq. (3) and reduced basis assumptions (lines 133–145):
    `polyEvalVec_zero_of_eq_mulVec`, `polyOpenLoopField_zero_of_eq_mulVec`,
    `polyClosedLoopField_zero_of_eq_mulVec`, `polyEvalVec_eq_zero_iff_of_castLE`,
    `norm_le_norm_toLp_polyEvalVec_of_castLE`,
    `tendsto_norm_toLp_polyEvalVec_cocompact_of_castLE`,
    `mulVec_polyEvalMat_polyJacobian_injective_of_castLE`,
    `rank_polyEvalMat_polyJacobian_of_castLE`.
  - Sampled experimental matrices and Eq. (4) (lines 148–183):
    `sampledU₀`, `sampledX₀`, `sampledZ₀`, `sampledUBar₀`,
    `data_equation_of_samples`.
  - State-feedback controller `u = F(x)\hat{Z}(x)` (Eq. (5)) and global asymptotic stability problem
    (lines 187–191): `polyFeedbackLaw`, `polyClosedLoopField`,
    `IsGloballyStabilized`, `IsGloballyAsymptoticallyStable`,
    `isGloballyStabilized_of_quadLyapunov_le`,
    `isGloballyAsymptoticallyStable_of_quadLyapunov_le`.
-/

@[expose] public section

namespace Papers.arxiv_2011_07833

open Filter Metric ODE Optimization.SumOfSquares Set Topology
open scoped Matrix

/-! ## 1a. SOS Matrix Helpers -/

section SOSMatrixHelpers

variable {σ ι κ : Type*}

/-- Congruence transformation preserves `Optimization.SumOfSquares.IsSOSMatrix`: if `M` is an SOS
matrix, then `L * M * Lᵀ` is an SOS matrix for any polynomial matrix `L`. -/
theorem IsSOSMatrix.mul_transpose_same [Fintype ι]
    {M : Matrix ι ι (MvPolynomial σ ℝ)} (hM : IsSOSMatrix M)
    (L : Matrix κ ι (MvPolynomial σ ℝ)) :
    IsSOSMatrix (L * M * Lᵀ) := by
  obtain ⟨s, V, rfl⟩ := hM
  refine ⟨s, V * Lᵀ, ?_⟩
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Right-congruence transformation preserves `Optimization.SumOfSquares.IsSOSMatrix`: if `M` is
an SOS matrix, then `Lᵀ * M * L` is an SOS matrix for any polynomial matrix `L`. -/
theorem IsSOSMatrix.transpose_mul_same [Fintype ι]
    {M : Matrix ι ι (MvPolynomial σ ℝ)} (hM : IsSOSMatrix M)
    (L : Matrix ι κ (MvPolynomial σ ℝ)) :
    IsSOSMatrix (Lᵀ * M * L) := by
  simpa only [Matrix.transpose_transpose] using IsSOSMatrix.mul_transpose_same hM Lᵀ

/-- Every quadratic form `v ⬝ᵥ (M *ᵥ v)` of an SOS polynomial matrix `M` is a sum of squares in
`MvPolynomial σ ℝ`. -/
theorem IsSOSMatrix.dotProduct_mulVec_isSumSq [Fintype ι]
    {M : Matrix ι ι (MvPolynomial σ ℝ)} (hM : IsSOSMatrix M) (v : ι → MvPolynomial σ ℝ) :
    IsSumSq (v ⬝ᵥ (M *ᵥ v)) := by
  obtain ⟨s, V, rfl⟩ := hM
  have hid : v ⬝ᵥ ((Vᵀ * V) *ᵥ v) = ∑ k : Fin s, (V *ᵥ v) k ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  rw [hid]
  exact IsSumSq.sum_sq Finset.univ (V *ᵥ v)

/-- Every diagonal entry of an SOS polynomial matrix belongs to the sum-of-squares cone `Σ`. -/
theorem IsSOSMatrix.diag_isSumSq {M : Matrix ι ι (MvPolynomial σ ℝ)} (hM : IsSOSMatrix M)
    (i : ι) : IsSumSq (M i i) := by
  obtain ⟨s, V, rfl⟩ := hM
  have hdiag : (Vᵀ * V) i i = ∑ k : Fin s, V k i ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [hdiag]
  exact IsSumSq.sum_sq Finset.univ (fun k ↦ V k i)

end SOSMatrixHelpers

/-! ## 1b. Polynomial Vector/Matrix Evaluation, Constant Lifting, and SOS Matrix Bridges -/

section ConstantMatrixAndEval

variable {σ ι κ μ : Type*}

/-- Lift a constant real matrix `M : Matrix ι κ ℝ` to a matrix of constant polynomials in
`MvPolynomial σ ℝ`. -/
noncomputable def constPolyMat (M : Matrix ι κ ℝ) : Matrix ι κ (MvPolynomial σ ℝ) :=
  M.map MvPolynomial.C

/-- Definitional formula for `constPolyMat`. -/
theorem constPolyMat_def (M : Matrix ι κ ℝ) :
    constPolyMat (σ := σ) M = M.map MvPolynomial.C := rfl

/-- Entry `(i, j)` of `constPolyMat M`. -/
@[simp, grind =] theorem constPolyMat_apply (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    constPolyMat (σ := σ) M i j = MvPolynomial.C (M i j) := rfl

/-- `constPolyMat` maps `0` to `0`. -/
@[simp, grind =] theorem constPolyMat_zero :
    constPolyMat (σ := σ) (0 : Matrix ι κ ℝ) = 0 := by
  ext i j; simp

/-- `constPolyMat` maps `1` to `1`. -/
@[simp, grind =] theorem constPolyMat_one [DecidableEq ι] :
    constPolyMat (σ := σ) (1 : Matrix ι ι ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [constPolyMat_apply, Matrix.one_apply, h]

/-- `constPolyMat` preserves addition. -/
@[simp, grind =] theorem constPolyMat_add (M N : Matrix ι κ ℝ) :
    constPolyMat (σ := σ) (M + N) = constPolyMat M + constPolyMat N := by
  ext i j; simp

/-- `constPolyMat` preserves subtraction. -/
@[simp, grind =] theorem constPolyMat_sub (M N : Matrix ι κ ℝ) :
    constPolyMat (σ := σ) (M - N) = constPolyMat M - constPolyMat N := by
  ext i j; simp

/-- `constPolyMat` preserves negation. -/
@[simp, grind =] theorem constPolyMat_neg (M : Matrix ι κ ℝ) :
    constPolyMat (σ := σ) (-M) = -constPolyMat M := by
  ext i j; simp

/-- `constPolyMat` preserves real scalar multiplication. -/
@[simp, grind =] theorem constPolyMat_smul (c : ℝ) (M : Matrix ι κ ℝ) :
    constPolyMat (σ := σ) (c • M) = c • constPolyMat M := by
  ext i j; simp [MvPolynomial.smul_eq_C_mul]

/-- `constPolyMat` preserves matrix multiplication. -/
@[simp, grind =] theorem constPolyMat_mul [Fintype μ] (M : Matrix ι μ ℝ) (N : Matrix μ κ ℝ) :
    constPolyMat (σ := σ) (M * N) = constPolyMat M * constPolyMat N := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

/-- `constPolyMat` commutes with transpose. -/
@[simp, grind =] theorem constPolyMat_transpose (M : Matrix ι κ ℝ) :
    constPolyMat (σ := σ) Mᵀ = (constPolyMat M)ᵀ := by
  ext i j; simp

/-- `constPolyMat` commutes with `Matrix.fromBlocks`. -/
@[simp, grind =] theorem constPolyMat_fromBlocks {ι₁ ι₂ κ₁ κ₂ : Type*}
    (A : Matrix ι₁ κ₁ ℝ) (B : Matrix ι₁ κ₂ ℝ) (C : Matrix ι₂ κ₁ ℝ) (D : Matrix ι₂ κ₂ ℝ) :
    constPolyMat (σ := σ) (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (constPolyMat A) (constPolyMat B) (constPolyMat C) (constPolyMat D) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

end ConstantMatrixAndEval

section PolyEval

/-- Evaluate a polynomial vector `P : Fin r → MvPolynomial (Fin n) ℝ` at
`x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polyEvalVec {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin r → ℝ :=
  fun i ↦ MvPolynomial.eval x.ofLp (P i)

/-- Definitional formula for `polyEvalVec`. -/
theorem polyEvalVec_def {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalVec P x = fun i ↦ MvPolynomial.eval x.ofLp (P i) := rfl

/-- Coordinate evaluation of `polyEvalVec`. -/
@[simp, grind =] theorem polyEvalVec_apply {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    polyEvalVec P x i = MvPolynomial.eval x.ofLp (P i) := rfl

/-- Evaluate a polynomial matrix `M : Matrix ι κ (MvPolynomial (Fin n) ℝ)` entrywise at
`x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polyEvalMat {n : ℕ} {ι κ : Type*}
    (M : Matrix ι κ (MvPolynomial (Fin n) ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix ι κ ℝ :=
  M.map (MvPolynomial.eval x.ofLp)

/-- Definitional formula for `polyEvalMat`. -/
theorem polyEvalMat_def {n : ℕ} {ι κ : Type*} (M : Matrix ι κ (MvPolynomial (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat M x = M.map (MvPolynomial.eval x.ofLp) := rfl

/-- Entry evaluation of `polyEvalMat`. -/
@[simp, grind =] theorem polyEvalMat_apply {n : ℕ} {ι κ : Type*}
    (M : Matrix ι κ (MvPolynomial (Fin n) ℝ)) (x : EuclideanSpace ℝ (Fin n)) (i : ι) (j : κ) :
    polyEvalMat M x i j = MvPolynomial.eval x.ofLp (M i j) := rfl

/-- Evaluating a lifted constant matrix `constPolyMat M` returns `M`. -/
@[simp, grind =] theorem polyEvalMat_constPolyMat {n : ℕ} {ι κ : Type*} (M : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (constPolyMat M) x = M := by
  ext i j; simp

/-- `polyEvalMat` maps `0` to `0`. -/
@[simp, grind =] theorem polyEvalMat_zero {n : ℕ} {ι κ : Type*}
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (0 : Matrix ι κ (MvPolynomial (Fin n) ℝ)) x = 0 := by
  ext i j; simp

/-- `polyEvalMat` maps `1` to `1`. -/
@[simp, grind =] theorem polyEvalMat_one {n : ℕ} {ι : Type*} [DecidableEq ι]
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (1 : Matrix ι ι (MvPolynomial (Fin n) ℝ)) x = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- `polyEvalMat` preserves addition. -/
@[simp, grind =] theorem polyEvalMat_add {n : ℕ} {ι κ : Type*}
    (M N : Matrix ι κ (MvPolynomial (Fin n) ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (M + N) x = polyEvalMat M x + polyEvalMat N x := by
  ext i j; simp

/-- `polyEvalMat` preserves subtraction. -/
@[simp, grind =] theorem polyEvalMat_sub {n : ℕ} {ι κ : Type*}
    (M N : Matrix ι κ (MvPolynomial (Fin n) ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (M - N) x = polyEvalMat M x - polyEvalMat N x := by
  ext i j; simp

/-- `polyEvalMat` preserves negation. -/
@[simp, grind =] theorem polyEvalMat_neg {n : ℕ} {ι κ : Type*}
    (M : Matrix ι κ (MvPolynomial (Fin n) ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (-M) x = -polyEvalMat M x := by
  ext i j; simp

/-- `polyEvalMat` preserves real scalar multiplication. -/
@[simp, grind =] theorem polyEvalMat_smul {n : ℕ} {ι κ : Type*} (c : ℝ)
    (M : Matrix ι κ (MvPolynomial (Fin n) ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (c • M) x = c • polyEvalMat M x := by
  ext i j; simp [MvPolynomial.smul_eq_C_mul]

/-- `polyEvalMat` maps scalar multiplication by a polynomial `q` to multiplication by
`MvPolynomial.eval x.ofLp q`. -/
@[simp, grind =] theorem polyEvalMat_smul_poly {n : ℕ} {ι κ : Type*}
    (q : MvPolynomial (Fin n) ℝ) (M : Matrix ι κ (MvPolynomial (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (q • M) x = MvPolynomial.eval x.ofLp q • polyEvalMat M x := by
  ext i j; simp

/-- `polyEvalMat` preserves matrix multiplication. -/
@[simp, grind =] theorem polyEvalMat_mul {n : ℕ} {ι μ κ : Type*} [Fintype μ]
    (M : Matrix ι μ (MvPolynomial (Fin n) ℝ)) (N : Matrix μ κ (MvPolynomial (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (M * N) x = polyEvalMat M x * polyEvalMat N x := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

/-- `polyEvalMat` commutes with transpose. -/
@[simp, grind =] theorem polyEvalMat_transpose {n : ℕ} {ι κ : Type*}
    (M : Matrix ι κ (MvPolynomial (Fin n) ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat Mᵀ x = (polyEvalMat M x)ᵀ := by
  ext i j; simp

/-- `polyEvalMat` commutes with `Matrix.fromBlocks`. -/
@[simp, grind =] theorem polyEvalMat_fromBlocks {n : ℕ} {ι₁ ι₂ κ₁ κ₂ : Type*}
    (A : Matrix ι₁ κ₁ (MvPolynomial (Fin n) ℝ)) (B : Matrix ι₁ κ₂ (MvPolynomial (Fin n) ℝ))
    (C : Matrix ι₂ κ₁ (MvPolynomial (Fin n) ℝ)) (D : Matrix ι₂ κ₂ (MvPolynomial (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (Matrix.fromBlocks A B C D) x =
      Matrix.fromBlocks (polyEvalMat A x) (polyEvalMat B x)
        (polyEvalMat C x) (polyEvalMat D x) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

/-- `polyEvalMat` commutes with `Matrix.submatrix`. -/
@[simp, grind =] theorem polyEvalMat_submatrix {n : ℕ} {ι κ ι' κ' : Type*}
    (M : Matrix ι κ (MvPolynomial (Fin n) ℝ)) (e : ι' → ι) (f : κ' → κ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (M.submatrix e f) x = (polyEvalMat M x).submatrix e f := by
  ext i j; simp

/-- `polyEvalMat` commutes with `Matrix.vecMulVec`. -/
@[simp, grind =] theorem polyEvalMat_vecMulVec {n : ℕ} {ι κ : Type*}
    (u : ι → MvPolynomial (Fin n) ℝ) (v : κ → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (Matrix.vecMulVec u v) x =
      Matrix.vecMulVec (fun i ↦ MvPolynomial.eval x.ofLp (u i))
        (fun j ↦ MvPolynomial.eval x.ofLp (v j)) := by
  ext i j; simp [Matrix.vecMulVec_apply]

/-- `polyEvalVec` maps `0` to `0`. -/
@[simp, grind =] theorem polyEvalVec_zero {n r : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalVec (0 : Fin r → MvPolynomial (Fin n) ℝ) x = 0 := by
  ext i; simp

/-- `polyEvalVec` preserves addition. -/
@[simp, grind =] theorem polyEvalVec_add {n r : ℕ}
    (P Q : Fin r → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalVec (P + Q) x = polyEvalVec P x + polyEvalVec Q x := by
  ext i; simp

/-- `polyEvalVec` preserves subtraction. -/
@[simp, grind =] theorem polyEvalVec_sub {n r : ℕ}
    (P Q : Fin r → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalVec (P - Q) x = polyEvalVec P x - polyEvalVec Q x := by
  ext i; simp

/-- `polyEvalVec` preserves negation. -/
@[simp, grind =] theorem polyEvalVec_neg {n r : ℕ}
    (P : Fin r → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalVec (-P) x = -polyEvalVec P x := by
  ext i; simp

/-- `polyEvalVec` preserves real scalar multiplication. -/
@[simp, grind =] theorem polyEvalVec_smul {n r : ℕ} (c : ℝ)
    (P : Fin r → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalVec (c • P) x = c • polyEvalVec P x := by
  ext i; simp [MvPolynomial.smul_eq_C_mul]

/-- `polyEvalVec` is compatible with polynomial matrix-vector multiplication `M *ᵥ P`. -/
@[simp, grind =] theorem polyEvalVec_mulVec {n r k : ℕ}
    (M : Matrix (Fin r) (Fin k) (MvPolynomial (Fin n) ℝ))
    (P : Fin k → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalVec (M *ᵥ P) x = polyEvalMat M x *ᵥ polyEvalVec P x := by
  ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- Dot products of evaluated polynomial vectors agree with evaluating the polynomial
dot product. -/
@[simp, grind =] theorem dotProduct_polyEvalVec {n r : ℕ}
    (P Q : Fin r → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalVec P x ⬝ᵥ polyEvalVec Q x = MvPolynomial.eval x.ofLp (P ⬝ᵥ Q) := by
  simp [dotProduct, map_sum, map_mul]

/-- Two polynomial vectors over `ℝ` are equal if and only if their evaluations coincide on
`EuclideanSpace ℝ (Fin n)`. -/
theorem polyVec_eq_iff_forall_polyEvalVec {n r : ℕ}
    {P Q : Fin r → MvPolynomial (Fin n) ℝ} :
    P = Q ↔ ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec P x = polyEvalVec Q x := by
  refine ⟨fun h x ↦ by rw [h], fun h ↦ funext fun i ↦ MvPolynomial.funext_iff.mpr fun y ↦ ?_⟩
  have hx := congrArg (fun f ↦ f i) (h (WithLp.toLp 2 y))
  simpa only [polyEvalVec_apply] using hx

/-- Two polynomial matrices over `ℝ` are equal if and only if their evaluations coincide on
`EuclideanSpace ℝ (Fin n)`. -/
theorem polyMat_eq_iff_forall_polyEvalMat {n : ℕ} {ι κ : Type*}
    {M N : Matrix ι κ (MvPolynomial (Fin n) ℝ)} :
    M = N ↔ ∀ x : EuclideanSpace ℝ (Fin n), polyEvalMat M x = polyEvalMat N x := by
  refine ⟨fun h x ↦ by rw [h], fun h ↦ Matrix.ext fun i j ↦ MvPolynomial.funext_iff.mpr fun y ↦ ?_⟩
  have hx := congrArg (fun A ↦ A i j) (h (WithLp.toLp 2 y))
  simpa only [polyEvalMat_apply] using hx

end PolyEval

section SOSMatrixBridges

/-- Reindexing both row and column indices by an equivalence preserves
`Optimization.SumOfSquares.IsSOSMatrix`. -/
theorem isSOSMatrix_congr_equiv {σ ι κ : Type*} (e : ι ≃ κ)
    {M : Matrix κ κ (MvPolynomial σ ℝ)} :
    Optimization.SumOfSquares.IsSOSMatrix (M.submatrix e e) ↔
      Optimization.SumOfSquares.IsSOSMatrix M := by
  constructor
  · rintro ⟨s, V, hV⟩
    refine ⟨s, V.submatrix id e.symm, Matrix.ext fun i j ↦ ?_⟩
    have hij := congrFun (congrFun hV (e.symm i)) (e.symm j)
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hij
  · rintro ⟨s, V, rfl⟩
    refine ⟨s, V.submatrix id e, Matrix.ext fun i j ↦ ?_⟩
    simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- Rank-one outer product `Matrix.vecMulVec v v` of any polynomial vector is an SOS matrix. -/
theorem isSOSMatrix_vecMulVec_self {σ ι : Type*} (v : ι → MvPolynomial σ ℝ) :
    Optimization.SumOfSquares.IsSOSMatrix (Matrix.vecMulVec v v) := by
  refine ⟨1, Matrix.of fun _ i ↦ v i, Matrix.ext fun i j ↦ ?_⟩
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply]

/-- Pointwise evaluation of an SOS polynomial matrix at `x : EuclideanSpace ℝ (Fin n)` via
`polyEvalMat` is positive semidefinite. -/
theorem posSemidef_polyEvalMat_of_isSOSMatrix {n : ℕ} {ι : Type*} [Finite ι]
    {M : Matrix ι ι (MvPolynomial (Fin n) ℝ)}
    (hM : Optimization.SumOfSquares.IsSOSMatrix M) (x : EuclideanSpace ℝ (Fin n)) :
    (polyEvalMat M x).PosSemidef :=
  hM.posSemidef_eval x.ofLp

end SOSMatrixBridges

/-! ## 2. Formal Polynomial Jacobian and Smooth Calculus on `EuclideanSpace ℝ (Fin n)` -/

section JacobianAndCalculus

/-- The formal Jacobian matrix `∂P / ∂x` of a polynomial family
`P : Fin p → MvPolynomial (Fin n) ℝ`, with `(i, j)`-entry `MvPolynomial.pderiv j (P i)`. -/
noncomputable def polyJacobian {n p : ℕ} (ZHat : Fin p → MvPolynomial (Fin n) ℝ) :
    Matrix (Fin p) (Fin n) (MvPolynomial (Fin n) ℝ) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv j (ZHat i)

/-- Definitional formula for `polyJacobian`. -/
theorem polyJacobian_def {n p : ℕ} (ZHat : Fin p → MvPolynomial (Fin n) ℝ) :
    polyJacobian ZHat = Matrix.of fun i j ↦ MvPolynomial.pderiv j (ZHat i) := rfl

/-- Entry `(i, j)` of `polyJacobian ZHat`. -/
@[simp, grind =] theorem polyJacobian_apply {n p : ℕ} (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (i : Fin p) (j : Fin n) :
    polyJacobian ZHat i j = MvPolynomial.pderiv j (ZHat i) := rfl

/-- Evaluating `polyJacobian ZHat` at `x : EuclideanSpace ℝ (Fin n)` agrees with
`TauCeti.jacobiMatrixAt ZHat x.ofLp`. -/
@[simp] theorem polyEvalMat_polyJacobian {n p : ℕ} (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMat (polyJacobian ZHat) x = TauCeti.jacobiMatrixAt ZHat x.ofLp := by
  ext i j
  simp only [polyEvalMat_apply, polyJacobian_apply, TauCeti.jacobiMatrixAt_apply]

/-- Evaluation of any multivariate real polynomial on `EuclideanSpace ℝ (Fin n)` is `C^∞`. -/
theorem contDiff_eval_euclidean {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x.ofLp q) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin n → ℝ ↦ MvPolynomial.eval y q) :=
    (AnalyticOnNhd.eval_mvPolynomial q).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap :=
    ContinuousLinearMap.contDiff _
  exact h1.comp h2

/-- Evaluation of any polynomial vector `P` on `EuclideanSpace ℝ (Fin n)` is `C^∞`. -/
theorem contDiff_polyEvalVec {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (polyEvalVec P) :=
  contDiff_pi.mpr fun i ↦ contDiff_eval_euclidean (P i)

/-- The `EuclideanSpace ℝ (Fin r)`-valued polynomial vector field
`x ↦ WithLp.toLp 2 (polyEvalVec P x)` is `C^∞`. -/
theorem contDiff_toLp_polyEvalVec {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (polyEvalVec P x)) :=
  ((EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.contDiff).comp
    (contDiff_polyEvalVec P)

/-- Any polynomial vector field `x ↦ WithLp.toLp 2 (polyEvalVec P x)` on
`EuclideanSpace ℝ (Fin n)` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_toLp_polyEvalVec {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) ℝ) :
    LocallyLipschitzOn Set.univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (polyEvalVec P x)) :=
  ((contDiff_toLp_polyEvalVec P).of_le (by simp)).locallyLipschitz.locallyLipschitzOn

/-- Evaluation of any polynomial matrix `M` on `EuclideanSpace ℝ (Fin n)` is continuous in the
entrywise product topology on `Matrix ι κ ℝ`. -/
theorem continuous_polyEvalMat {n : ℕ} {ι κ : Type*}
    (M : Matrix ι κ (MvPolynomial (Fin n) ℝ)) :
    Continuous (polyEvalMat M) :=
  continuous_matrix fun i j ↦ (contDiff_eval_euclidean (M i j)).continuous

/-- Each entry function `x ↦ polyEvalMat M x i j` on `EuclideanSpace ℝ (Fin n)` is `C^∞`. -/
theorem contDiff_polyEvalMat_apply {n : ℕ} {ι κ : Type*}
    (M : Matrix ι κ (MvPolynomial (Fin n) ℝ)) (i : ι) (j : κ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ polyEvalMat M x i j) :=
  contDiff_eval_euclidean (M i j)

open scoped Matrix.Norms.Elementwise in
/-- Evaluation of a finite polynomial matrix `M` on `EuclideanSpace ℝ (Fin n)` is `C^∞` in the
elementwise matrix norm. -/
theorem contDiff_polyEvalMat {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ (MvPolynomial (Fin n) ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (polyEvalMat M) :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_polyEvalMat_apply M i j

/-- Continuous linear map representing the Fréchet derivative of `polyEvalVec ZHat` at
`x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polyEvalVecFDeriv {n p : ℕ} (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin p → ℝ) :=
  ((polyEvalMat (polyJacobian ZHat) x).mulVecLin.toContinuousLinearMap).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

/-- Definitional formula for `polyEvalVecFDeriv`. -/
theorem polyEvalVecFDeriv_def {n p : ℕ} (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalVecFDeriv ZHat x =
      ((polyEvalMat (polyJacobian ZHat) x).mulVecLin.toContinuousLinearMap).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap := rfl

/-- Directional derivative formula for `polyEvalVecFDeriv`. -/
@[simp, grind =] theorem polyEvalVecFDeriv_apply {n p : ℕ}
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    polyEvalVecFDeriv ZHat x v = polyEvalMat (polyJacobian ZHat) x *ᵥ v.ofLp := rfl

/-- Exact Fréchet derivative of `polyEvalVec ZHat` at `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasFDerivAt_polyEvalVec {n p : ℕ} (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (polyEvalVec ZHat) (polyEvalVecFDeriv ZHat x) x := by
  have hpi :
      HasFDerivAt (polyEvalVec ZHat)
        (ContinuousLinearMap.pi fun i ↦
          (∑ j : Fin n, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j (ZHat i)) •
            (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)).comp
            (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap) x :=
    hasFDerivAt_pi.mpr fun i ↦
      ((ZHat i).hasFDerivAt_eval x.ofLp).comp x
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.hasFDerivAt
  refine hpi.congr_fderiv ?_
  ext v i
  simp [Matrix.mulVec, dotProduct]

/-- Continuous linear map representing the Fréchet derivative of
`y ↦ WithLp.toLp 2 (polyEvalVec ZHat y)` at `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def toLpPolyEvalVecFDeriv {n p : ℕ} (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm.toContinuousLinearMap.comp (polyEvalVecFDeriv ZHat x)

/-- Definitional formula for `toLpPolyEvalVecFDeriv`. -/
theorem toLpPolyEvalVecFDeriv_def {n p : ℕ} (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    toLpPolyEvalVecFDeriv ZHat x =
      (EuclideanSpace.equiv (Fin p) ℝ).symm.toContinuousLinearMap.comp
        (polyEvalVecFDeriv ZHat x) := rfl

/-- Coordinate directional derivative formula for `toLpPolyEvalVecFDeriv`. -/
@[simp, grind =] theorem toLpPolyEvalVecFDeriv_ofLp {n p : ℕ}
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    (toLpPolyEvalVecFDeriv ZHat x v).ofLp = polyEvalMat (polyJacobian ZHat) x *ᵥ v.ofLp := rfl

/-- Exact Fréchet derivative of `y ↦ WithLp.toLp 2 (polyEvalVec ZHat y)` at
`x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasFDerivAt_toLp_polyEvalVec {n p : ℕ} (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (polyEvalVec ZHat y))
      (toLpPolyEvalVecFDeriv ZHat x) x :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hasFDerivAt_polyEvalVec ZHat x)

end JacobianAndCalculus

/-! ## 3. Polynomial Control System, Sampled Data, Feedback, and Reduced Basis -/

section ControlSystemAndData

/-- Open-loop linear-like polynomial vector field Eq. (2):
`A Z(x) + B W(x) u` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polyOpenLoopField {n N q m : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin m → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A *ᵥ polyEvalVec Z x + B *ᵥ (polyEvalMat W x *ᵥ u))

/-- Definitional formula for `polyOpenLoopField`. -/
theorem polyOpenLoopField_def {n N q m : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin m → ℝ) :
    polyOpenLoopField A B Z W x u =
      WithLp.toLp 2 (A *ᵥ polyEvalVec Z x + B *ᵥ (polyEvalMat W x *ᵥ u)) := rfl

/-- Underlying coordinate vector of `polyOpenLoopField`. -/
@[simp, grind =] theorem polyOpenLoopField_ofLp {n N q m : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin m → ℝ) :
    (polyOpenLoopField A B Z W x u).ofLp =
      A *ᵥ polyEvalVec Z x + B *ᵥ (polyEvalMat W x *ᵥ u) := rfl

/-- Polynomial state-feedback control law `u = F(x) \hat{Z}(x)`. -/
noncomputable def polyFeedbackLaw {n m p : ℕ}
    (F : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  polyEvalMat F x *ᵥ polyEvalVec ZHat x

/-- Definitional formula for `polyFeedbackLaw`. -/
theorem polyFeedbackLaw_def {n m p : ℕ}
    (F : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyFeedbackLaw F ZHat x = polyEvalMat F x *ᵥ polyEvalVec ZHat x := rfl

/-- Evaluation formula for `polyFeedbackLaw`. -/
@[simp, grind =] theorem polyFeedbackLaw_apply {n m p : ℕ}
    (F : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyFeedbackLaw F ZHat x = polyEvalMat F x *ᵥ polyEvalVec ZHat x := rfl

/-- Closed-loop polynomial vector field under the state-feedback law `u = F(x) \hat{Z}(x)`. -/
noncomputable def polyClosedLoopField {n N q m p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (F : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  polyOpenLoopField A B Z W x (polyFeedbackLaw F ZHat x)

/-- Definitional formula for `polyClosedLoopField`. -/
theorem polyClosedLoopField_def {n N q m p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (F : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyClosedLoopField A B Z W F ZHat x =
      polyOpenLoopField A B Z W x (polyFeedbackLaw F ZHat x) := rfl

/-- Underlying coordinate vector of `polyClosedLoopField`. -/
@[simp, grind =] theorem polyClosedLoopField_ofLp {n N q m p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (F : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (polyClosedLoopField A B Z W F ZHat x).ofLp =
      A *ᵥ polyEvalVec Z x +
        B *ᵥ (polyEvalMat W x *ᵥ (polyEvalMat F x *ᵥ polyEvalVec ZHat x)) := rfl

/-- Explicit polynomial-vector representation of `polyClosedLoopField`. -/
theorem polyClosedLoopField_eq_toLp_polyEvalVec {n N q m p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (F : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyClosedLoopField A B Z W F ZHat x =
      WithLp.toLp 2
        (polyEvalVec (constPolyMat A *ᵥ Z + constPolyMat B *ᵥ (W *ᵥ (F *ᵥ ZHat))) x) := by
  apply WithLp.ofLp_injective 2
  simp [polyClosedLoopField_ofLp]

/-- `polyClosedLoopField` is `C^∞` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_polyClosedLoopField {n N q m p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (F : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (polyClosedLoopField A B Z W F ZHat) := by
  have heq : polyClosedLoopField A B Z W F ZHat =
      fun x ↦ WithLp.toLp 2
        (polyEvalVec (constPolyMat A *ᵥ Z + constPolyMat B *ᵥ (W *ᵥ (F *ᵥ ZHat))) x) :=
    funext (polyClosedLoopField_eq_toLp_polyEvalVec A B Z W F ZHat)
  rw [heq]
  exact contDiff_toLp_polyEvalVec _

/-- The closed-loop vector field `polyClosedLoopField` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_polyClosedLoopField {n N q m p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (F : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) :
    LocallyLipschitzOn Set.univ (polyClosedLoopField A B Z W F ZHat) :=
  ((contDiff_polyClosedLoopField A B Z W F ZHat).of_le
    (by simp)).locallyLipschitz.locallyLipschitzOn

/-- Sampled input data matrix `U₀` whose `k`-th column is `uSample k`. -/
def sampledU₀ {m T : ℕ} (uSample : Fin T → Fin m → ℝ) : Matrix (Fin m) (Fin T) ℝ :=
  Matrix.of fun i k ↦ uSample k i

/-- Definitional formula for `sampledU₀`. -/
theorem sampledU₀_def {m T : ℕ} (uSample : Fin T → Fin m → ℝ) :
    sampledU₀ uSample = Matrix.of fun i k ↦ uSample k i := rfl

/-- Entry `(i, k)` of `sampledU₀ uSample`. -/
@[simp, grind =] theorem sampledU₀_apply {m T : ℕ} (uSample : Fin T → Fin m → ℝ)
    (i : Fin m) (k : Fin T) :
    sampledU₀ uSample i k = uSample k i := rfl

/-- Sampled state data matrix `X₀` whose `k`-th column is `(xSample k).ofLp`. -/
def sampledX₀ {n T : ℕ} (xSample : Fin T → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i k ↦ (xSample k).ofLp i

/-- Definitional formula for `sampledX₀`. -/
theorem sampledX₀_def {n T : ℕ} (xSample : Fin T → EuclideanSpace ℝ (Fin n)) :
    sampledX₀ xSample = Matrix.of fun i k ↦ (xSample k).ofLp i := rfl

/-- Entry `(i, k)` of `sampledX₀ xSample`. -/
@[simp, grind =] theorem sampledX₀_apply {n T : ℕ} (xSample : Fin T → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (k : Fin T) :
    sampledX₀ xSample i k = (xSample k).ofLp i := rfl

/-- Sampled monomial basis data matrix `Z₀` whose `k`-th column is `polyEvalVec Z (xSample k)`. -/
noncomputable def sampledZ₀ {n N T : ℕ} (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (xSample : Fin T → EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun i k ↦ polyEvalVec Z (xSample k) i

/-- Definitional formula for `sampledZ₀`. -/
theorem sampledZ₀_def {n N T : ℕ} (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (xSample : Fin T → EuclideanSpace ℝ (Fin n)) :
    sampledZ₀ Z xSample = Matrix.of fun i k ↦ polyEvalVec Z (xSample k) i := rfl

/-- Entry `(i, k)` of `sampledZ₀ Z xSample`. -/
@[simp, grind =] theorem sampledZ₀_apply {n N T : ℕ} (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (xSample : Fin T → EuclideanSpace ℝ (Fin n)) (i : Fin N) (k : Fin T) :
    sampledZ₀ Z xSample i k = polyEvalVec Z (xSample k) i := rfl

/-- Sampled input-monomial product matrix `\overline{U}₀` whose `k`-th column is
`polyEvalMat W (xSample k) *ᵥ uSample k`. -/
noncomputable def sampledUBar₀ {n q m T : ℕ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (xSample : Fin T → EuclideanSpace ℝ (Fin n)) (uSample : Fin T → Fin m → ℝ) :
    Matrix (Fin q) (Fin T) ℝ :=
  Matrix.of fun i k ↦ (polyEvalMat W (xSample k) *ᵥ uSample k) i

/-- Definitional formula for `sampledUBar₀`. -/
theorem sampledUBar₀_def {n q m T : ℕ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (xSample : Fin T → EuclideanSpace ℝ (Fin n)) (uSample : Fin T → Fin m → ℝ) :
    sampledUBar₀ W xSample uSample =
      Matrix.of fun i k ↦ (polyEvalMat W (xSample k) *ᵥ uSample k) i := rfl

/-- Entry `(i, k)` of `sampledUBar₀ W xSample uSample`. -/
@[simp, grind =] theorem sampledUBar₀_apply {n q m T : ℕ}
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (xSample : Fin T → EuclideanSpace ℝ (Fin n)) (uSample : Fin T → Fin m → ℝ)
    (i : Fin q) (k : Fin T) :
    sampledUBar₀ W xSample uSample i k = (polyEvalMat W (xSample k) *ᵥ uSample k) i := rfl

/-- Fundamental noisy data equation Eq. (4): if each sampled derivative satisfies
`xDotSample k = (polyOpenLoopField A B Z W (xSample k) (uSample k)).ofLp + dSample k`, then the
stacked data matrices obey `X₁ = A * Z₀ + B * \overline{U}₀ + D₀`. -/
theorem data_equation_of_samples {n N q m T : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    (Z : Fin N → MvPolynomial (Fin n) ℝ)
    (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (xSample : Fin T → EuclideanSpace ℝ (Fin n)) (uSample : Fin T → Fin m → ℝ)
    (xDotSample dSample : Fin T → Fin n → ℝ)
    (hSample : ∀ k : Fin T,
      xDotSample k = (polyOpenLoopField A B Z W (xSample k) (uSample k)).ofLp + dSample k) :
    (Matrix.of fun i k ↦ xDotSample k i) =
      A * sampledZ₀ Z xSample + B * sampledUBar₀ W xSample uSample +
        (Matrix.of fun i k ↦ dSample k i) := by
  ext i k
  have hk := congrFun (hSample k) i
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, sampledZ₀_apply,
    sampledUBar₀_apply, polyOpenLoopField_ofLp, Pi.add_apply, Matrix.mulVec, dotProduct] at hk ⊢
  exact hk

/-- If `Z = H *ᵥ ZHat` and `ZHat` vanishes only at `0`, then `Z` vanishes at `0`. -/
theorem polyEvalVec_zero_of_eq_mulVec {n N p : ℕ}
    {Z : Fin N → MvPolynomial (Fin n) ℝ} {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ} (hZ : Z = H *ᵥ ZHat)
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0) :
    polyEvalVec Z 0 = 0 := by
  rw [hZ, polyEvalVec_mulVec, (hZHat_zero 0).mpr rfl, Matrix.mulVec_zero]

/-- If `Z = H *ᵥ ZHat` and `ZHat` vanishes only at `0`, then `0` is an equilibrium of the
open-loop polynomial system with zero control input `u = 0`. -/
theorem polyOpenLoopField_zero_of_eq_mulVec {n N q m p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ} (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ} (hZ : Z = H *ᵥ ZHat)
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0) :
    polyOpenLoopField A B Z W 0 0 = 0 := by
  apply WithLp.ofLp_injective 2
  simp [polyOpenLoopField_ofLp, polyEvalVec_zero_of_eq_mulVec hZ hZHat_zero]

/-- If `Z = H *ᵥ ZHat` and `ZHat` vanishes only at `0`, then `0` is an equilibrium of the
closed-loop polynomial system `polyClosedLoopField`. -/
theorem polyClosedLoopField_zero_of_eq_mulVec {n N q m p : ℕ}
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
    {Z : Fin N → MvPolynomial (Fin n) ℝ} (W : Matrix (Fin q) (Fin m) (MvPolynomial (Fin n) ℝ))
    (F : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) ℝ))
    {H : Matrix (Fin N) (Fin p) (MvPolynomial (Fin n) ℝ)}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ} (hZ : Z = H *ᵥ ZHat)
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0) :
    polyClosedLoopField A B Z W F ZHat 0 = 0 := by
  apply WithLp.ofLp_injective 2
  simp [polyClosedLoopField_ofLp, polyEvalVec_zero_of_eq_mulVec hZ hZHat_zero,
    (hZHat_zero 0).mpr rfl]

/-- Under the sub-vector choice `ZHat (Fin.castLE hnp i) = MvPolynomial.X i` with
`polyEvalVec ZHat 0 = 0`, `polyEvalVec ZHat x = 0` holds if and only if `x = 0`. -/
theorem polyEvalVec_eq_zero_iff_of_castLE {n p : ℕ} (hnp : n ≤ p)
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ} (hZHat0 : polyEvalVec ZHat 0 = 0)
    (hsub : ∀ i : Fin n, ZHat (Fin.castLE hnp i) = MvPolynomial.X i)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalVec ZHat x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hZHat0⟩
  apply WithLp.ofLp_injective 2
  ext i
  have hi := congrFun hx (Fin.castLE hnp i)
  simpa [polyEvalVec_apply, hsub i] using hi

/-- Under the sub-vector choice `ZHat (Fin.castLE hnp i) = MvPolynomial.X i`, the Euclidean norm
of `x` is dominated by `‖WithLp.toLp 2 (polyEvalVec ZHat x)‖`. -/
theorem norm_le_norm_toLp_polyEvalVec_of_castLE {n p : ℕ} (hnp : n ≤ p)
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hsub : ∀ i : Fin n, ZHat (Fin.castLE hnp i) = MvPolynomial.X i)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖ := by
  have hsq : ‖x‖ ^ 2 ≤ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hcomp : ∑ i : Fin n, (x.ofLp i) ^ 2 =
        ∑ i : Fin n, (polyEvalVec ZHat x (Fin.castLE hnp i)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [polyEvalVec_apply, hsub i]
    rw [hcomp]
    have himg : (∑ i : Fin n, (polyEvalVec ZHat x (Fin.castLE hnp i)) ^ 2) =
        ∑ j ∈ Finset.univ.image (Fin.castLE hnp), (polyEvalVec ZHat x j) ^ 2 :=
      (Finset.sum_image (f := fun j ↦ polyEvalVec ZHat x j ^ 2)
        (fun _ _ _ _ hab ↦ Fin.castLE_injective hnp hab)).symm
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Under the sub-vector choice `ZHat (Fin.castLE hnp i) = MvPolynomial.X i`,
`x ↦ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖` is radially unbounded along `Filter.cocompact`. -/
theorem tendsto_norm_toLp_polyEvalVec_cocompact_of_castLE {n p : ℕ} (hnp : n ≤ p)
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hsub : ∀ i : Fin n, ZHat (Fin.castLE hnp i) = MvPolynomial.X i) :
    Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖)
      (Filter.cocompact _) Filter.atTop :=
  tendsto_atTop_mono (norm_le_norm_toLp_polyEvalVec_of_castLE hnp hsub)
    tendsto_norm_cocompact_atTop

/-- Under the sub-vector choice `ZHat (Fin.castLE hnp i) = MvPolynomial.X i`, multiplication by the
evaluated Jacobian `polyEvalMat (polyJacobian ZHat) x` is injective at every `x`. -/
theorem mulVec_polyEvalMat_polyJacobian_injective_of_castLE {n p : ℕ} (hnp : n ≤ p)
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hsub : ∀ i : Fin n, ZHat (Fin.castLE hnp i) = MvPolynomial.X i)
    (x : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (polyEvalMat (polyJacobian ZHat) x).mulVec := by
  classical
  intro v w hvw
  ext i
  have hi := congrFun hvw (Fin.castLE hnp i)
  have hrow : ∀ u : Fin n → ℝ,
      ((polyEvalMat (polyJacobian ZHat) x) *ᵥ u) (Fin.castLE hnp i) = u i := fun u ↦ by
    simp only [Matrix.mulVec, dotProduct, polyEvalMat_apply, polyJacobian_apply, hsub i,
      MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, map_one, map_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hrow v, hrow w] at hi
  exact hi

/-- Under the sub-vector choice `ZHat (Fin.castLE hnp i) = MvPolynomial.X i`, the evaluated Jacobian
`polyEvalMat (polyJacobian ZHat) x` has full column rank `n` at every `x`. -/
theorem rank_polyEvalMat_polyJacobian_of_castLE {n p : ℕ} (hnp : n ≤ p)
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hsub : ∀ i : Fin n, ZHat (Fin.castLE hnp i) = MvPolynomial.X i)
    (x : EuclideanSpace ℝ (Fin n)) :
    (polyEvalMat (polyJacobian ZHat) x).rank = n := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj
    (mulVec_polyEvalMat_polyJacobian_injective_of_castLE hnp hsub x), Module.finrank_fin_fun]

end ControlSystemAndData

/-! ## 4. Quadratic-in-`ZHat` Lyapunov Functions and Global Stability -/

section QuadLyapunov

/-- The inverse of a real positive-definite matrix is positive definite. -/
theorem posDef_inv {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) : P⁻¹.PosDef :=
  hP.inv

/-- The inverse of a real positive-definite matrix is symmetric. -/
theorem isSymm_inv_of_posDef {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    P⁻¹.IsSymm :=
  hP.inv.isHermitian.isSymm

/-- Every real positive-definite matrix is invertible (`IsUnit P`). -/
theorem isUnit_of_posDef {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) : IsUnit P :=
  hP.isUnit

/-- Right inverse identity `P * P⁻¹ = 1` for a real positive-definite matrix `P`. -/
theorem mul_inv_of_posDef {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    P * P⁻¹ = 1 :=
  Matrix.mul_nonsing_inv P hP.det_pos.ne'.isUnit

/-- Left inverse identity `P⁻¹ * P = 1` for a real positive-definite matrix `P`. -/
theorem inv_mul_of_posDef {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    P⁻¹ * P = 1 :=
  Matrix.nonsing_inv_mul P hP.det_pos.ne'.isUnit

/-- Quadratic-in-`\hat{Z}` Lyapunov function `V(x) = \hat{Z}(x)ᵀ P⁻¹ \hat{Z}(x)`. -/
noncomputable def quadLyapunov {n p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  polyEvalVec ZHat x ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)

/-- Definitional formula for `quadLyapunov`. -/
theorem quadLyapunov_def {n p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov P ZHat x = polyEvalVec ZHat x ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x) := rfl

/-- Evaluation formula for `quadLyapunov`. -/
@[simp, grind =] theorem quadLyapunov_apply {n p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadLyapunov P ZHat x = polyEvalVec ZHat x ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x) := rfl

/-- Continuous linear functional representing the Fréchet derivative of `quadLyapunov P ZHat`
at `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadLyapunovFDeriv {n p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (2 : ℝ) •
    (∑ i : Fin p,
      ((P⁻¹ *ᵥ polyEvalVec ZHat x) i) •
        ((ContinuousLinearMap.proj i : (Fin p → ℝ) →L[ℝ] ℝ).comp (polyEvalVecFDeriv ZHat x)))

/-- Definitional formula for `quadLyapunovFDeriv`. -/
theorem quadLyapunovFDeriv_def {n p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadLyapunovFDeriv P ZHat x =
      (2 : ℝ) •
        (∑ i : Fin p,
          ((P⁻¹ *ᵥ polyEvalVec ZHat x) i) •
            ((ContinuousLinearMap.proj i : (Fin p → ℝ) →L[ℝ] ℝ).comp
              (polyEvalVecFDeriv ZHat x))) := rfl

/-- Directional derivative formula for `quadLyapunovFDeriv`. -/
@[simp, grind =] theorem quadLyapunovFDeriv_apply {n p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    quadLyapunovFDeriv P ZHat x v =
      2 * ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ (polyEvalMat (polyJacobian ZHat) x *ᵥ v.ofLp)) := by
  simp only [quadLyapunovFDeriv_def, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, polyEvalVecFDeriv_apply,
    smul_eq_mul, dotProduct, Finset.mul_sum]

/-- Continuity of `quadLyapunov P ZHat` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_quadLyapunov {n p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) :
    Continuous (quadLyapunov P ZHat) := by
  have heval : Continuous (polyEvalVec ZHat) := (contDiff_polyEvalVec ZHat).continuous
  have hmul : Continuous fun z : Fin p → ℝ ↦ P⁻¹ *ᵥ z :=
    P⁻¹.mulVecLin.continuous_of_finiteDimensional
  change Continuous fun x ↦ ∑ i : Fin p, polyEvalVec ZHat x i * (P⁻¹ *ᵥ polyEvalVec ZHat x) i
  exact continuous_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp heval).mul ((continuous_apply i).comp (hmul.comp heval))

/-- Exact Fréchet derivative of `quadLyapunov P ZHat` when `P.PosDef`. -/
theorem hasFDerivAt_quadLyapunov {n p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (quadLyapunov P ZHat) (quadLyapunovFDeriv P ZHat x) x := by
  let z := polyEvalVec ZHat x
  have hdz : HasFDerivAt (polyEvalVec ZHat) (polyEvalVecFDeriv ZHat x) x :=
    hasFDerivAt_polyEvalVec ZHat x
  let M : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) := P⁻¹.mulVecLin.toContinuousLinearMap
  have hMz : HasFDerivAt (fun y ↦ P⁻¹ *ᵥ polyEvalVec ZHat y)
      (M.comp (polyEvalVecFDeriv ZHat x)) x :=
    M.hasFDerivAt.comp x hdz
  have hdot :
      HasFDerivAt (fun y ↦ ∑ i : Fin p, polyEvalVec ZHat y i * (P⁻¹ *ᵥ polyEvalVec ZHat y) i)
      (∑ i : Fin p,
        (z i • ((ContinuousLinearMap.proj i).comp (M.comp (polyEvalVecFDeriv ZHat x))) +
          (M z i) • ((ContinuousLinearMap.proj i).comp (polyEvalVecFDeriv ZHat x)))) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((ContinuousLinearMap.proj i : (Fin p → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x hdz).mul
        ((ContinuousLinearMap.proj i : (Fin p → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x hMz)
  refine hdot.congr_fderiv ?_
  ext v
  have hsym : (P⁻¹).IsSymm := isSymm_inv_of_posDef hP
  have hcross : z ⬝ᵥ (P⁻¹ *ᵥ (polyEvalVecFDeriv ZHat x v)) =
      (P⁻¹ *ᵥ z) ⬝ᵥ (polyEvalVecFDeriv ZHat x v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq]
  have hsum :
      (∑ i : Fin p,
        (z i * (M (polyEvalVecFDeriv ZHat x v)) i + M z i * (polyEvalVecFDeriv ZHat x v) i)) =
      z ⬝ᵥ (P⁻¹ *ᵥ (polyEvalVecFDeriv ZHat x v)) + (P⁻¹ *ᵥ z) ⬝ᵥ (polyEvalVecFDeriv ZHat x v) := by
    rw [Finset.sum_add_distrib]
    rfl
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [hsum, hcross, ← two_mul]
  simp [quadLyapunovFDeriv_apply, z, polyEvalVecFDeriv_apply]

/-- Symmetric matrix identity for `quadLyapunovFDeriv` when the vector field satisfies
`v.ofLp = M *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)`. -/
theorem quadLyapunovFDeriv_eq_symm {n p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x v : EuclideanSpace ℝ (Fin n))
    (M : Matrix (Fin n) (Fin p) ℝ)
    (hv : v.ofLp = M *ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)) :
    quadLyapunovFDeriv P ZHat x v =
      (P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ
        ((polyEvalMat (polyJacobian ZHat) x * M +
          Mᵀ * (polyEvalMat (polyJacobian ZHat) x)ᵀ) *ᵥ
          (P⁻¹ *ᵥ polyEvalVec ZHat x)) := by
  let w : Fin p → ℝ := P⁻¹ *ᵥ polyEvalVec ZHat x
  let J : Matrix (Fin p) (Fin n) ℝ := polyEvalMat (polyJacobian ZHat) x
  have hterm : w ⬝ᵥ ((Mᵀ * Jᵀ) *ᵥ w) = w ⬝ᵥ ((J * M) *ᵥ w) := by
    calc w ⬝ᵥ ((Mᵀ * Jᵀ) *ᵥ w)
        = w ⬝ᵥ ((J * M)ᵀ *ᵥ w) := by rw [Matrix.transpose_mul]
      _ = (w ᵥ* (J * M)ᵀ) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
      _ = ((J * M) *ᵥ w) ⬝ᵥ w := by rw [Matrix.vecMul_transpose]
      _ = w ⬝ᵥ ((J * M) *ᵥ w) := dotProduct_comm _ _
  rw [quadLyapunovFDeriv_apply, hv, Matrix.add_mulVec, dotProduct_add, hterm, ← two_mul,
    Matrix.mulVec_mulVec]

/-- Under `hZHat_zero`, `quadLyapunov P ZHat` vanishes at the origin. -/
theorem quadLyapunov_zero {n p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0) :
    quadLyapunov P ZHat 0 = 0 := by
  simp [quadLyapunov_apply, (hZHat_zero 0).mpr rfl]

/-- For positive definite `P`, `quadLyapunov P ZHat` is everywhere nonnegative. -/
theorem quadLyapunov_nonneg {n p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (ZHat : Fin p → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadLyapunov P ZHat x := by
  simpa only [quadLyapunov_apply, star_trivial] using
    hP.inv.posSemidef.dotProduct_mulVec_nonneg (polyEvalVec ZHat x)

/-- For positive definite `P` and `hZHat_zero`, `quadLyapunov P ZHat x > 0` for all
`x ≠ 0`. -/
theorem quadLyapunov_pos {n p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < quadLyapunov P ZHat x := by
  have hz : polyEvalVec ZHat x ≠ 0 := mt (hZHat_zero x).mp hx
  simpa only [quadLyapunov_apply, star_trivial] using hP.inv.dotProduct_mulVec_pos hz

/-- Coercivity lower bound for the inverse quadratic form `z ⬝ᵥ (P⁻¹ *ᵥ z)` of a real
positive-definite matrix `P`. -/
theorem exists_pos_mul_norm_sq_le_dotProduct_inv {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosDef) :
    ∃ c > (0 : ℝ), ∀ z : Fin p → ℝ, c * ‖WithLp.toLp 2 z‖ ^ 2 ≤ z ⬝ᵥ (P⁻¹ *ᵥ z) := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
    have hz : z = 0 := Subsingleton.elim z 0
    simp [hz]
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    let S : Set (EuclideanSpace ℝ (Fin p)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hp_pos⟩ 1, by simp [S]⟩
    have hS_cpt : IsCompact S := isCompact_sphere 0 1
    let φ : EuclideanSpace ℝ (Fin p) → ℝ := fun w ↦ w.ofLp ⬝ᵥ (P⁻¹ *ᵥ w.ofLp)
    have hφ_cont : Continuous φ := by
      have hmul : Continuous fun z : Fin p → ℝ ↦ P⁻¹ *ᵥ z :=
        P⁻¹.mulVecLin.continuous_of_finiteDimensional
      have hof : Continuous (fun w : EuclideanSpace ℝ (Fin p) ↦ w.ofLp) :=
        (EuclideanSpace.equiv (Fin p) ℝ).continuous
      change Continuous fun w : EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin p, w.ofLp i * (P⁻¹ *ᵥ w.ofLp) i
      exact continuous_finsetSum Finset.univ fun i _ ↦
        ((continuous_apply i).comp hof).mul ((continuous_apply i).comp (hmul.comp hof))
    obtain ⟨w₀, hw₀S, hw₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hφ_cont.continuousOn
    have hw₀_ne : w₀.ofLp ≠ 0 := fun h ↦ by
      have h0 : w₀ = 0 := WithLp.ofLp_injective 2 h
      have hnorm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀S
      simp [h0] at hnorm
    have hc_pos : 0 < φ w₀ := by
      simpa only [φ, star_trivial] using hP.inv.dotProduct_mulVec_pos hw₀_ne
    refine ⟨φ w₀, hc_pos, fun z ↦ ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 z
      have hw_ne : w ≠ 0 := fun h ↦ hz (congrArg WithLp.ofLp h)
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let u : EuclideanSpace ℝ (Fin p) := (‖w‖⁻¹) • w
      have huS : u ∈ S := by
        simp [S, u, norm_smul, hw_norm_pos.ne']
      have hmin : φ w₀ ≤ φ u := hw₀_min huS
      have hquad : φ u = (‖w‖⁻¹) ^ 2 * (z ⬝ᵥ (P⁻¹ *ᵥ z)) := by
        simp only [φ, u, w, WithLp.ofLp_smul, Matrix.mulVec_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hquad] at hmin
      have hsq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_norm_pos
      calc φ w₀ * ‖w‖ ^ 2 ≤ ((‖w‖⁻¹) ^ 2 * (z ⬝ᵥ (P⁻¹ *ᵥ z))) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin hsq.le
        _ = z ⬝ᵥ (P⁻¹ *ᵥ z) := by
            rw [mul_assoc, mul_comm (z ⬝ᵥ (P⁻¹ *ᵥ z)) (‖w‖ ^ 2), ← mul_assoc, ← mul_pow,
              inv_mul_cancel₀ hw_norm_pos.ne', one_pow, one_mul]

/-- Every sublevel set `{x | quadLyapunov P ZHat x ≤ C}` is compact when `P.PosDef` and
`ZHat` is radially unbounded. -/
theorem isCompact_quadLyapunov_sublevel {n p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosDef) {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZHat_rad : Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖)
      (Filter.cocompact _) Filter.atTop)
    (C : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | quadLyapunov P ZHat x ≤ C} := by
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_mul_norm_sq_le_dotProduct_inv hP
  let R : ℝ := Real.sqrt (max (C / c) 0) + 1
  obtain ⟨K, hK_cpt, hK_sub⟩ := Filter.mem_cocompact.mp
    (Filter.tendsto_atTop.mp hZHat_rad R)
  refine hK_cpt.of_isClosed_subset
    (isClosed_le (continuous_quadLyapunov P ZHat) continuous_const) fun x hx ↦ ?_
  by_contra hxK
  have hxR : R ≤ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖ := hK_sub hxK
  have h1 : Real.sqrt (max (C / c) 0) < ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖ := by
    dsimp [R] at hxR; linarith
  have h2 : max (C / c) 0 < ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖ ^ 2 := by
    have hsq := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (le_max_right _ _)] at hsq
  have h3 : C / c < ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖ ^ 2 :=
    lt_of_le_of_lt (le_max_left _ _) h2
  have h4 : C < c * ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖ ^ 2 :=
    (div_lt_iff₀' hc_pos).mp h3
  have h5 : c * ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖ ^ 2 ≤ quadLyapunov P ZHat x :=
    hcoerc (polyEvalVec ZHat x)
  have h6 : quadLyapunov P ZHat x ≤ C := hx
  linarith

end QuadLyapunov

section GlobalStability

/-- Global stabilization of an autonomous vector field `v : E → E` at the origin: `v 0 = 0`,
Lyapunov stability on `Set.univ` at `0`, and global forward existence, trajectory boundedness, and
uniqueness from every initial state `x₀`. -/
def IsGloballyStabilized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) : Prop :=
  v 0 = 0 ∧ ODE.IsLyapunovStableOn v Set.univ 0 ∧
    (∀ x₀ : E, ∃ x : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ x ∧
      Bornology.IsBounded (x '' Set.Ici 0) ∧
      ∀ y : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ y → Set.EqOn y x (Set.Ici 0))

/-- Definitional formula for `IsGloballyStabilized`. -/
theorem isGloballyStabilized_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) :
    IsGloballyStabilized v =
      (v 0 = 0 ∧ ODE.IsLyapunovStableOn v Set.univ 0 ∧
        (∀ x₀ : E, ∃ x : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ x ∧
          Bornology.IsBounded (x '' Set.Ici 0) ∧
          ∀ y : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ y → Set.EqOn y x (Set.Ici 0))) :=
  rfl

/-- Characterization of `IsGloballyStabilized`. -/
@[simp, grind =] theorem isGloballyStabilized_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} :
    IsGloballyStabilized v ↔
      v 0 = 0 ∧ ODE.IsLyapunovStableOn v Set.univ 0 ∧
        (∀ x₀ : E, ∃ x : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ x ∧
          Bornology.IsBounded (x '' Set.Ici 0) ∧
          ∀ y : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ y → Set.EqOn y x (Set.Ici 0)) :=
  Iff.rfl

/-- Global asymptotic stability of an autonomous vector field `v : E → E` at the origin:
`IsGloballyStabilized v` together with global attractivity `x(t) → 0` as `t → +∞` for every
global forward solution starting at any `x₀ : E`. -/
def IsGloballyAsymptoticallyStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) : Prop :=
  IsGloballyStabilized v ∧
    ∀ x₀ : E, ∀ x : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ x →
      Filter.Tendsto x Filter.atTop (nhds 0)

/-- Definitional formula for `IsGloballyAsymptoticallyStable`. -/
theorem isGloballyAsymptoticallyStable_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E → E) :
    IsGloballyAsymptoticallyStable v =
      (IsGloballyStabilized v ∧
        ∀ x₀ : E, ∀ x : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ x →
          Filter.Tendsto x Filter.atTop (nhds 0)) :=
  rfl

/-- Characterization of `IsGloballyAsymptoticallyStable`. -/
@[simp, grind =] theorem isGloballyAsymptoticallyStable_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} :
    IsGloballyAsymptoticallyStable v ↔
      IsGloballyStabilized v ∧
        ∀ x₀ : E, ∀ x : ℝ → E, ODE.IsGlobalForwardODESol v Set.univ x₀ x →
          Filter.Tendsto x Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Global asymptotic stability implies local asymptotic stability on `Set.univ` at `0`. -/
theorem IsGloballyAsymptoticallyStable.isAsympStableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} (h : IsGloballyAsymptoticallyStable v) :
    ODE.IsAsympStableOn v Set.univ 0 :=
  ⟨h.1.2.1, 1, zero_lt_one, fun x₀ _ _ x hx ↦ h.2 x₀ x hx⟩

private lemma quadLyapunovFDeriv_nonpos_of_diss {n p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ} {ε₁ : MvPolynomial (Fin n) ℝ}
    (hε₁ : IsSumSq ε₁) {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hDiss : ∀ x : EuclideanSpace ℝ (Fin n),
      2 * ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ (polyEvalMat (polyJacobian ZHat) x *ᵥ (v x).ofLp)) ≤
        -(MvPolynomial.eval x.ofLp ε₁) *
          ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x)))
    (z : EuclideanSpace ℝ (Fin n)) :
    quadLyapunovFDeriv P ZHat z (v z) ≤ 0 := by
  rw [quadLyapunovFDeriv_apply]
  have hε_nonneg : 0 ≤ MvPolynomial.eval z.ofLp ε₁ := MvPolynomial.isSumSq_eval_nonneg hε₁ z.ofLp
  have hsq_nonneg : 0 ≤ (P⁻¹ *ᵥ polyEvalVec ZHat z) ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat z) := by
    simpa only [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  exact (hDiss z).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε_nonneg) hsq_nonneg)

/-- **Master Lyapunov Stabilization Theorem**: if `v` is locally Lipschitz on `Set.univ` with
`v 0 = 0`, `P.PosDef`, `ZHat` vanishes solely at `0` and is radially unbounded, and the derivative
of `quadLyapunov P ZHat` along `v` satisfies the SOS-weighted dissipation inequality `hDiss` with
`IsSumSq ε₁`, then `v` is globally stabilized at the origin. -/
theorem isGloballyStabilized_of_quadLyapunov_le {n p : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LocallyLipschitzOn Set.univ v) (hv0 : v 0 = 0)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0)
    (hZHat_rad : Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖)
      (Filter.cocompact _) Filter.atTop)
    {ε₁ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁)
    (hDiss : ∀ x : EuclideanSpace ℝ (Fin n),
      2 * ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ (polyEvalMat (polyJacobian ZHat) x *ᵥ (v x).ofLp)) ≤
        -(MvPolynomial.eval x.ofLp ε₁) *
          ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x))) :
    IsGloballyStabilized v := by
  let V := quadLyapunov P ZHat
  have hglobal : ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol v Set.univ x₀ x ∧
        (∀ t ∈ Ici 0, V (x t) ≤ V x₀) ∧ Bornology.IsBounded (x '' Set.Ici 0) ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol v Set.univ x₀ y →
          Set.EqOn y x (Set.Ici 0) := fun x₀ ↦ by
    let K : Set (EuclideanSpace ℝ (Fin n)) := {z | V z ≤ V x₀}
    have hK_cpt : IsCompact K := isCompact_quadLyapunov_sublevel hP hZHat_rad (V x₀)
    obtain ⟨x, hx, hxK, hVle, huniq⟩ :=
      ODE.exists_globalForwardODESol_of_lyapunov_hasFDerivAt isOpen_univ hv_lip hK_cpt
        (Set.subset_univ K) (Set.mem_univ x₀) (fun _ hz ↦ hz.2)
        (fun z _ ↦ hasFDerivAt_quadLyapunov hP ZHat z)
        (fun z _ ↦ quadLyapunovFDeriv_nonpos_of_diss hε₁ hDiss z)
    exact ⟨x, hx, hVle, hK_cpt.isBounded.subset (Set.image_subset_iff.mpr hxK), huniq⟩
  refine ⟨hv0, fun ε hε ↦ ?_, fun x₀ ↦ ?_⟩
  · by_cases hn : n = 0
    · subst hn
      refine ⟨1, zero_lt_one, fun x₀ _ _ x _ t _ ↦ ?_⟩
      simpa only [Subsingleton.elim (x t) 0, dist_self] using hε
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      let r : ℝ := ε / 2
      have hr : 0 < r := half_pos hε
      let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 r
      have hS_ne : S.Nonempty :=
        ⟨EuclideanSpace.single ⟨0, hnpos⟩ r, by simp [S, abs_of_pos hr]⟩
      have hS_cpt : IsCompact S := isCompact_sphere 0 r
      obtain ⟨xm, hxmS, hxm_min⟩ :=
        hS_cpt.exists_isMinOn hS_ne (continuous_quadLyapunov P ZHat).continuousOn
      have hxm_ne : xm ≠ 0 := fun h ↦ by
        have hnorm : ‖xm‖ = r := mem_sphere_zero_iff_norm.mp hxmS
        rw [h, norm_zero] at hnorm
        linarith
      have hm_pos : 0 < V xm := quadLyapunov_pos hP hZHat_zero hxm_ne
      have hV0_cont : ContinuousAt V 0 := (continuous_quadLyapunov P ZHat).continuousAt
      obtain ⟨δ₁, hδ₁, hV_lt⟩ := Metric.continuousAt_iff.mp hV0_cont (V xm) hm_pos
      refine ⟨min δ₁ r, lt_min hδ₁ hr, fun x₀ _ hx₀ x hx T hT ↦ ?_⟩
      obtain ⟨xc, _, hVle, _, huniq⟩ := hglobal x₀
      have hVx₀_lt : V x₀ < V xm := by
        have hdist := hV_lt (hx₀.trans_le (min_le_left _ _))
        dsimp only [V] at hdist
        rwa [quadLyapunov_zero P hZHat_zero, Real.dist_eq, sub_zero,
          abs_of_nonneg (quadLyapunov_nonneg hP ZHat x₀)] at hdist
      by_contra hnot
      rw [not_lt, dist_zero_right] at hnot
      have hnorm0 : ‖x 0‖ < r := by
        rw [hx.apply_zero, ← dist_zero_right]
        exact hx₀.trans_le (min_le_right _ _)
      have hnormT : r ≤ ‖x T‖ := (le_of_lt (by dsimp [r]; linarith)).trans hnot
      have hcont_norm : ContinuousOn (fun s ↦ ‖x s‖) (Icc 0 T) :=
        continuous_norm.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)
      obtain ⟨tstar, htstar, htstar_eq⟩ :=
        intermediate_value_Icc hT hcont_norm ⟨hnorm0.le, hnormT⟩
      have htstarS : x tstar ∈ S := mem_sphere_zero_iff_norm.mpr htstar_eq
      have hm_le : V xm ≤ V (x tstar) := hxm_min htstarS
      have hle_V0 : V (x tstar) ≤ V x₀ := by
        rw [huniq x hx htstar.1]
        exact hVle tstar htstar.1
      linarith
  · obtain ⟨x, hx, _, hbdd, huniq⟩ := hglobal x₀
    exact ⟨x, hx, hbdd, huniq⟩

/-- **Master Global Asymptotic Stability Theorem**: under the hypotheses of
`isGloballyStabilized_of_quadLyapunov_le`, if `0 < MvPolynomial.eval x.ofLp ε₁` for every
`x ≠ 0`, then the vector field `v` is globally asymptotically stable at the origin. -/
theorem isGloballyAsymptoticallyStable_of_quadLyapunov_le {n p : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_lip : LocallyLipschitzOn Set.univ v) (hv0 : v 0 = 0)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {ZHat : Fin p → MvPolynomial (Fin n) ℝ}
    (hZHat_zero : ∀ x : EuclideanSpace ℝ (Fin n), polyEvalVec ZHat x = 0 ↔ x = 0)
    (hZHat_rad : Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.toLp 2 (polyEvalVec ZHat x)‖)
      (Filter.cocompact _) Filter.atTop)
    {ε₁ : MvPolynomial (Fin n) ℝ} (hε₁ : IsSumSq ε₁)
    (hε₁_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < MvPolynomial.eval x.ofLp ε₁)
    (hDiss : ∀ x : EuclideanSpace ℝ (Fin n),
      2 * ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ (polyEvalMat (polyJacobian ZHat) x *ᵥ (v x).ofLp)) ≤
        -(MvPolynomial.eval x.ofLp ε₁) *
          ((P⁻¹ *ᵥ polyEvalVec ZHat x) ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat x))) :
    IsGloballyAsymptoticallyStable v := by
  have hstab : IsGloballyStabilized v :=
    isGloballyStabilized_of_quadLyapunov_le hv_lip hv0 hP hZHat_zero hZHat_rad hε₁ hDiss
  refine ⟨hstab, fun x₀ x hx ↦ ?_⟩
  let V := quadLyapunov P ZHat
  have hV_nonneg : ∀ t, 0 ≤ V (x t) := fun t ↦ quadLyapunov_nonneg hP ZHat (x t)
  have hV_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (V ∘ x) (quadLyapunovFDeriv P ZHat (x t) (v (x t))) (Ici t) t :=
    fun t ht ↦ (hasFDerivAt_quadLyapunov hP ZHat (x t)).comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht)
  have hV_anti : AntitoneOn (V ∘ x) (Ici 0) := fun a ha b hb hab ↦ by
    have hcont : ContinuousOn (V ∘ x) (Icc a b) :=
      (continuous_quadLyapunov P ZHat).comp_continuousOn
        (hx.continuousOn.mono (fun _ hs ↦ ha.trans hs.1))
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcont
      (fun s hs ↦ hV_deriv s (ha.trans hs.1))
      (fun s hs ↦ by
        simpa only [neg_zero, zero_mul] using
          quadLyapunovFDeriv_nonpos_of_diss hε₁ hDiss (x s))
      ⟨hab, le_rfl⟩
    simpa only [sub_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] using hle
  have hV_le0 : ∀ t ≥ (0 : ℝ), V (x t) ≤ V x₀ := fun t ht ↦ by
    simpa only [Function.comp_def, hx.apply_zero] using hV_anti le_rfl ht ht
  have hV_zero : Filter.Tendsto (V ∘ x) Filter.atTop (nhds 0) := by
    refine Metric.tendsto_atTop.mpr fun L hL ↦ ?_
    have hsmall : ∃ T ≥ (0 : ℝ), V (x T) < L := by
      by_contra hnot
      push Not at hnot
      let K_ann : Set (EuclideanSpace ℝ (Fin n)) := {z | L ≤ V z ∧ V z ≤ V x₀}
      have hK_ann_cpt : IsCompact K_ann :=
        (isCompact_quadLyapunov_sublevel hP hZHat_rad (V x₀)).of_isClosed_subset
          ((isClosed_le continuous_const (continuous_quadLyapunov P ZHat)).inter
            (isClosed_le (continuous_quadLyapunov P ZHat) continuous_const))
          (fun _ hz ↦ hz.2)
      have hK_ann_ne : K_ann.Nonempty := ⟨x₀, by simpa [hx.apply_zero] using hnot 0 le_rfl, le_rfl⟩
      let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
        MvPolynomial.eval z.ofLp ε₁ *
          ((P⁻¹ *ᵥ polyEvalVec ZHat z) ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat z))
      have hg_cont : Continuous g := by
        have h1 := (contDiff_eval_euclidean ε₁).continuous
        have h2 : Continuous fun z ↦ P⁻¹ *ᵥ polyEvalVec ZHat z :=
          P⁻¹.mulVecLin.continuous_of_finiteDimensional.comp (contDiff_polyEvalVec ZHat).continuous
        have h3 : Continuous fun z ↦ (P⁻¹ *ᵥ polyEvalVec ZHat z) ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat z) :=
          continuous_finsetSum Finset.univ fun i _ ↦
            ((continuous_apply i).comp h2).mul ((continuous_apply i).comp h2)
        exact h1.mul h3
      obtain ⟨zm, hzm, hzm_min⟩ := hK_ann_cpt.exists_isMinOn hK_ann_ne hg_cont.continuousOn
      have hzm_ne : zm ≠ 0 := fun h ↦ by
        have h0 : V zm = 0 := by rw [h]; exact quadLyapunov_zero P hZHat_zero
        linarith [hzm.1]
      have hw_ne : P⁻¹ *ᵥ polyEvalVec ZHat zm ≠ 0 := fun h ↦ by
        have hz : polyEvalVec ZHat zm = 0 := hP.inv.mulVec_injective (by simpa using h)
        exact hzm_ne ((hZHat_zero zm).mp hz)
      have hdot_pos : 0 < (P⁻¹ *ᵥ polyEvalVec ZHat zm) ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat zm) := by
        have hsum : (P⁻¹ *ᵥ polyEvalVec ZHat zm) ⬝ᵥ (P⁻¹ *ᵥ polyEvalVec ZHat zm) =
            ∑ i : Fin p, (P⁻¹ *ᵥ polyEvalVec ZHat zm) i ^ 2 := by
          simp [dotProduct, sq]
        rw [hsum]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
        exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      have hc_pos : 0 < g zm := mul_pos (hε₁_pos zm hzm_ne) hdot_pos
      let c : ℝ := g zm
      let T : ℝ := (V x₀ + 1) / c
      have hVx₀_nonneg : 0 ≤ V x₀ := hx.apply_zero ▸ hV_nonneg 0
      have hT_pos : 0 < T := div_pos (by linarith) hc_pos
      have hf_cont : ContinuousOn (fun s ↦ V (x s) + c * s) (Icc 0 T) :=
        ((continuous_quadLyapunov P ZHat).comp_continuousOn
          (hx.continuousOn.mono Icc_subset_Ici_self)).add
          (continuousOn_const.mul continuousOn_id)
      have hf_d : ∀ s ∈ Ico 0 T,
          HasDerivWithinAt (fun u ↦ V (x u) + c * u)
            (quadLyapunovFDeriv P ZHat (x s) (v (x s)) + c) (Ici s) s := fun s hs ↦
        (hV_deriv s hs.1).add
          (by simpa only [mul_one] using ((hasDerivAt_id' s).const_mul c).hasDerivWithinAt)
      have hf_le : ∀ s ∈ Ico 0 T, quadLyapunovFDeriv P ZHat (x s) (v (x s)) + c ≤ 0 := fun s hs ↦ by
        have hxs_mem : x s ∈ K_ann := ⟨hnot s hs.1, hV_le0 s hs.1⟩
        have hc_le : c ≤ g (x s) := hzm_min hxs_mem
        have hdiss_s : quadLyapunovFDeriv P ZHat (x s) (v (x s)) ≤ -g (x s) := by
          rw [quadLyapunovFDeriv_apply]
          dsimp only [g]
          simpa only [neg_mul] using hDiss (x s)
        linarith
      have hdecay := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hf_cont hf_d
        (fun s hs ↦ by simpa only [neg_zero, zero_mul] using hf_le s hs) ⟨hT_pos.le, le_rfl⟩
      simp only [hx.apply_zero, mul_zero, add_zero, zero_mul, neg_zero, Real.exp_zero,
        mul_one] at hdecay
      have hcT : c * T = V x₀ + 1 := mul_div_cancel₀ (V x₀ + 1) hc_pos.ne'
      linarith [hV_nonneg T]
    obtain ⟨T, hT0, hVT⟩ := hsmall
    refine ⟨T, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := hT0.trans ht
    rw [Function.comp_def, Real.dist_eq, sub_zero, abs_of_nonneg (hV_nonneg t)]
    exact (hV_anti hT0 ht0 ht).trans_lt hVT
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let K_out : Set (EuclideanSpace ℝ (Fin n)) := {z | V z ≤ V x₀ ∧ ε ≤ ‖z‖}
  by_cases hne : K_out.Nonempty
  · have hK_out_cpt : IsCompact K_out :=
      (isCompact_quadLyapunov_sublevel hP hZHat_rad (V x₀)).of_isClosed_subset
        ((isClosed_le (continuous_quadLyapunov P ZHat) continuous_const).inter
          (isClosed_le continuous_const continuous_norm))
        (fun _ hz ↦ hz.1)
    obtain ⟨zm, hzm, hzm_min⟩ :=
      hK_out_cpt.exists_isMinOn hne (continuous_quadLyapunov P ZHat).continuousOn
    have hzm_ne : zm ≠ 0 := fun h ↦ by
      have hnorm : ε ≤ ‖zm‖ := hzm.2
      rw [h, norm_zero] at hnorm
      linarith
    have hm_pos : 0 < V zm := quadLyapunov_pos hP hZHat_zero hzm_ne
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hV_zero (V zm) hm_pos
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hVt_lt : V (x t) < V zm := by
      have htT := hT t ((le_max_left T 0).trans ht)
      rwa [Function.comp_def, Real.dist_eq, sub_zero, abs_of_nonneg (hV_nonneg t)] at htT
    have hnot : x t ∉ K_out := fun hmem ↦ not_le_of_gt hVt_lt (hzm_min hmem)
    rw [dist_zero_right]
    by_contra hge
    exact hnot ⟨hV_le0 t ht0, not_lt.mp hge⟩
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [dist_zero_right]
    by_contra hge
    exact hne ⟨x t, hV_le0 t ht, not_lt.mp hge⟩

end GlobalStability

end Papers.arxiv_2011_07833
