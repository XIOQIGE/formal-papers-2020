module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy E. Kozdon, Brittany A. Erickson,
   Lucas C. Wilcox, "Hybridized Summation-by-Parts Finite Difference Methods", arXiv:2002.00116,
   https://arxiv.org/abs/2002.00116, DOI: https://doi.org/10.1007/s10915-021-01448-5. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-!
# One- and Two-Dimensional Summation-by-Parts Operators and Kronecker Splitting

This module formalizes one-dimensional first-derivative, variable-coefficient second-derivative,
and compatible summation-by-parts (SBP) finite difference operators on closed grids `Fin (N + 1)`,
their two-dimensional tensor-product Kronecker extensions on `Fin (N + 1) × Fin (N + 1)`, face
point extraction and weighted boundary derivative operators, the volume-surface Kronecker
splitting identity, rectangular grid extensions, boundary-stencil borrowing minimum matrices, and
1D-to-2D lifting theorems for positivity, nullspace, compatibility, linearity, and borrowing.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2002_00116

open scoped Matrix Kronecker

/-! ### One-Dimensional Summation-by-Parts Operators -/

/-- Left-endpoint standard basis vector $e_0 \in \mathbb{R}^{N+1}$ on `Fin (N + 1)`. -/
def eZero (N : ℕ) : Fin (N + 1) → ℝ := Pi.single 0 1
theorem eZero_def (N : ℕ) : eZero N = Pi.single 0 1 := by rfl
@[simp, grind =] theorem eZero_apply (N : ℕ) (i : Fin (N + 1)) :
    eZero N i = if i = 0 then 1 else 0 := by simp [eZero, Pi.single_apply]

/-- Right-endpoint standard basis vector $e_N \in \mathbb{R}^{N+1}$ on `Fin (N + 1)`. -/
def eLast (N : ℕ) : Fin (N + 1) → ℝ := Pi.single (Fin.last N) 1
theorem eLast_def (N : ℕ) : eLast N = Pi.single (Fin.last N) 1 := by rfl
@[simp, grind =] theorem eLast_apply (N : ℕ) (i : Fin (N + 1)) :
    eLast N i = if i = Fin.last N then 1 else 0 := by simp [eLast, Pi.single_apply]

@[simp, grind =] theorem dotProduct_eZero {N : ℕ} (u : Fin (N + 1) → ℝ) :
    u ⬝ᵥ eZero N = u 0 := by simp [eZero]
@[simp, grind =] theorem eZero_dotProduct {N : ℕ} (u : Fin (N + 1) → ℝ) :
    eZero N ⬝ᵥ u = u 0 := by simp [eZero]
@[simp, grind =] theorem dotProduct_eLast {N : ℕ} (u : Fin (N + 1) → ℝ) :
    u ⬝ᵥ eLast N = u (Fin.last N) := by simp [eLast]
@[simp, grind =] theorem eLast_dotProduct {N : ℕ} (u : Fin (N + 1) → ℝ) :
    eLast N ⬝ᵥ u = u (Fin.last N) := by simp [eLast]

/-- One-dimensional first-derivative summation-by-parts property for norm matrix $H$ and
difference operator $D$: $H$ is symmetric positive definite and $Q = H D$ satisfies
$u^T (Q + Q^T) v = u_N v_N - u_0 v_0$ for all grid vectors $u, v$. -/
def IsFirstDerivSBP {N : ℕ} (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  H.PosDef ∧ ∀ u v : Fin (N + 1) → ℝ,
    u ⬝ᵥ ((H * D + (H * D)ᵀ) *ᵥ v) = u (Fin.last N) * v (Fin.last N) - u 0 * v 0

theorem isFirstDerivSBP_def {N : ℕ} (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsFirstDerivSBP H D = (H.PosDef ∧ ∀ u v : Fin (N + 1) → ℝ,
      u ⬝ᵥ ((H * D + (H * D)ᵀ) *ᵥ v) = u (Fin.last N) * v (Fin.last N) - u 0 * v 0) := by rfl

@[simp, grind =]
theorem isFirstDerivSBP_iff {N : ℕ} (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsFirstDerivSBP H D ↔ H.PosDef ∧ ∀ u v : Fin (N + 1) → ℝ,
      u ⬝ᵥ ((H * D + (H * D)ᵀ) *ᵥ v) = u (Fin.last N) * v (Fin.last N) - u 0 * v 0 := by rfl

theorem IsFirstDerivSBP.posDef {N : ℕ} {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsFirstDerivSBP H D) : H.PosDef := h.1

theorem IsFirstDerivSBP.isSymm_norm {N : ℕ} {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsFirstDerivSBP H D) : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp h.1.isHermitian

private theorem eq_of_forall_dotProduct_mulVec_eq {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℝ} (h : ∀ u v, u ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ (B *ᵥ v)) : A = B := by
  classical ext i j; simpa using h (Pi.single i 1) (Pi.single j 1)

private theorem dotProduct_vecMulVec_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (u w : m → ℝ) (d v : n → ℝ) :
    u ⬝ᵥ (Matrix.vecMulVec w d *ᵥ v) = (u ⬝ᵥ w) * (d ⬝ᵥ v) := by
  simp [Matrix.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]

/-- Matrix-form SBP identity $H D + (H D)^T = e_N e_N^T - e_0 e_0^T$. -/
theorem IsFirstDerivSBP.add_transpose_eq {N : ℕ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsFirstDerivSBP H D) :
    H * D + (H * D)ᵀ =
      Matrix.vecMulVec (eLast N) (eLast N) - Matrix.vecMulVec (eZero N) (eZero N) := by
  apply eq_of_forall_dotProduct_mulVec_eq; intro u v
  rw [h.2 u v, Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec,
    dotProduct_vecMulVec_mulVec]; simp

/-- Equivalence between bilinear-form and matrix-form characterizations of `IsFirstDerivSBP`. -/
theorem isFirstDerivSBP_iff_matrix {N : ℕ} (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsFirstDerivSBP H D ↔ H.PosDef ∧ H * D + (H * D)ᵀ =
      Matrix.vecMulVec (eLast N) (eLast N) - Matrix.vecMulVec (eZero N) (eZero N) := by
  refine ⟨fun h ↦ ⟨h.1, h.add_transpose_eq⟩, fun ⟨hH, hEq⟩ ↦ ⟨hH, fun u v ↦ ?_⟩⟩
  rw [hEq, Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec,
    dotProduct_vecMulVec_mulVec]; simp

/-- Identification of $e_N e_N^T - e_0 e_0^T$ with `sbpBoundaryOp (N + 1)` for all $N$. -/
theorem vecMulVec_eLast_sub_eZero_eq_sbpBoundaryOp (N : ℕ) :
    Matrix.vecMulVec (eLast N) (eLast N) - Matrix.vecMulVec (eZero N) (eZero N) =
      NumericalAnalysis.SummationByParts.sbpBoundaryOp (N + 1) := by
  apply eq_of_forall_dotProduct_mulVec_eq; intro u v
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec,
    dotProduct_vecMulVec_mulVec,
    NumericalAnalysis.SummationByParts.sbpBoundaryOp_dotProduct_mulVec,
    NumericalAnalysis.SummationByParts.boundary_bilinear_eq (Nat.succ_pos N)]
  have hLast : (⟨N + 1 - 1, by omega⟩ : Fin (N + 1)) = Fin.last N := by ext; simp
  have hZero : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
  rw [hLast, hZero]; simp

/-- Every function-space diagonal-norm SBP operator `IsFSBPOperator` induces `IsFirstDerivSBP`. -/
theorem IsFSBPOperator.isFirstDerivSBP {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : NumericalAnalysis.SummationByParts.IsFSBPOperator F x p D) :
    IsFirstDerivSBP (Matrix.diagonal p) D := by
  rw [isFirstDerivSBP_iff_matrix]
  refine ⟨Matrix.PosDef.diagonal h.weight_pos, ?_⟩
  rw [← NumericalAnalysis.SummationByParts.stiffnessMatrix_def, h.sbp_eq,
    vecMulVec_eLast_sub_eZero_eq_sbpBoundaryOp]

/-- Discrete integration-by-parts identity $u^T H D v + u^T D^T H v = u_N v_N - u_0 v_0$. -/
theorem IsFirstDerivSBP.discrete_ibp {N : ℕ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : IsFirstDerivSBP H D)
    (u v : Fin (N + 1) → ℝ) :
    u ⬝ᵥ ((H * D) *ᵥ v) + u ⬝ᵥ ((Dᵀ * H) *ᵥ v) =
      u (Fin.last N) * v (Fin.last N) - u 0 * v 0 := by
  have hTr : (H * D)ᵀ = Dᵀ * H := by rw [Matrix.transpose_mul, h.isSymm_norm.eq]
  rw [← dotProduct_add, ← Matrix.add_mulVec, ← hTr]; exact h.2 u v

/-- Variable-coefficient second-derivative summation-by-parts decomposition
$H D_{rr}^{(c)} = -A^{(c)} + c_N e_N d_N^T - c_0 e_0 d_0^T$ with symmetric positive
semidefinite stiffness matrix $A^{(c)}$. -/
def IsSecondDerivSBP {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN c : Fin (N + 1) → ℝ) (Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  A.PosSemidef ∧ H * Drr =
    -A + c (Fin.last N) • Matrix.vecMulVec (eLast N) dN - c 0 • Matrix.vecMulVec (eZero N) d0

theorem isSecondDerivSBP_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN c : Fin (N + 1) → ℝ) (Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsSecondDerivSBP H d0 dN c Drr A = (A.PosSemidef ∧ H * Drr = -A +
      c (Fin.last N) • Matrix.vecMulVec (eLast N) dN -
      c 0 • Matrix.vecMulVec (eZero N) d0) := by rfl

@[simp, grind =]
theorem isSecondDerivSBP_iff {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN c : Fin (N + 1) → ℝ) (Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsSecondDerivSBP H d0 dN c Drr A ↔ A.PosSemidef ∧ H * Drr = -A +
      c (Fin.last N) • Matrix.vecMulVec (eLast N) dN -
      c 0 • Matrix.vecMulVec (eZero N) d0 := by rfl

theorem IsSecondDerivSBP.posSemidef {N : ℕ} {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {d0 dN c : Fin (N + 1) → ℝ} {Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsSecondDerivSBP H d0 dN c Drr A) : A.PosSemidef := h.1

theorem IsSecondDerivSBP.mul_eq {N : ℕ} {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {d0 dN c : Fin (N + 1) → ℝ} {Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsSecondDerivSBP H d0 dN c Drr A) :
    H * Drr = -A + c (Fin.last N) • Matrix.vecMulVec (eLast N) dN -
      c 0 • Matrix.vecMulVec (eZero N) d0 := h.2

theorem IsSecondDerivSBP.isSymm {N : ℕ} {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {d0 dN c : Fin (N + 1) → ℝ} {Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsSecondDerivSBP H d0 dN c Drr A) : A.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp h.1.isHermitian

/-- Discrete integration-by-parts identity
$u^T H D_{rr}^{(c)} v + u^T A^{(c)} v = c_N u_N (d_N^T v) - c_0 u_0 (d_0^T v)$. -/
theorem IsSecondDerivSBP.discrete_ibp {N : ℕ} {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {d0 dN c : Fin (N + 1) → ℝ} {Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsSecondDerivSBP H d0 dN c Drr A) (u v : Fin (N + 1) → ℝ) :
    u ⬝ᵥ ((H * Drr) *ᵥ v) + u ⬝ᵥ (A *ᵥ v) =
      c (Fin.last N) * u (Fin.last N) * (dN ⬝ᵥ v) - c 0 * u 0 * (d0 ⬝ᵥ v) := by
  rw [h.2, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_neg, dotProduct_smul,
    dotProduct_smul, dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec]
  simp only [dotProduct_eLast, dotProduct_eZero, smul_eq_mul]; ring

/-- Compatibility of one-dimensional first- and second-derivative SBP operators sharing norm $H$:
both SBP conditions hold and $R^{(c)} = A^{(c)} - D^T \mathrm{diag}(c) H D$ is positive
semidefinite. -/
def IsCompatibleSBP {N : ℕ} (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN c : Fin (N + 1) → ℝ) (Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  IsFirstDerivSBP H D ∧ IsSecondDerivSBP H d0 dN c Drr A ∧
    (A - Dᵀ * Matrix.diagonal c * H * D).PosSemidef

theorem isCompatibleSBP_def {N : ℕ} (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN c : Fin (N + 1) → ℝ) (Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsCompatibleSBP H D d0 dN c Drr A = (IsFirstDerivSBP H D ∧
      IsSecondDerivSBP H d0 dN c Drr A ∧
      (A - Dᵀ * Matrix.diagonal c * H * D).PosSemidef) := by rfl

@[simp, grind =]
theorem isCompatibleSBP_iff {N : ℕ} (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN c : Fin (N + 1) → ℝ) (Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsCompatibleSBP H D d0 dN c Drr A ↔ IsFirstDerivSBP H D ∧
      IsSecondDerivSBP H d0 dN c Drr A ∧
      (A - Dᵀ * Matrix.diagonal c * H * D).PosSemidef := by rfl

theorem IsCompatibleSBP.firstDeriv {N : ℕ} {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {d0 dN c : Fin (N + 1) → ℝ} {Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsCompatibleSBP H D d0 dN c Drr A) : IsFirstDerivSBP H D := h.1

theorem IsCompatibleSBP.secondDeriv {N : ℕ} {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {d0 dN c : Fin (N + 1) → ℝ} {Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsCompatibleSBP H D d0 dN c Drr A) : IsSecondDerivSBP H d0 dN c Drr A := h.2.1

theorem IsCompatibleSBP.remainder_posSemidef {N : ℕ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {d0 dN c : Fin (N + 1) → ℝ} {Drr A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : IsCompatibleSBP H D d0 dN c Drr A) :
    (A - Dᵀ * Matrix.diagonal c * H * D).PosSemidef := h.2.2

private theorem vecMulVec_single_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (k : n) (c : n → ℝ) :
    Matrix.vecMulVec u (Pi.single k (1 : ℝ)) * Matrix.diagonal c =
      c k • Matrix.vecMulVec u (Pi.single k (1 : ℝ)) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs with h <;> subst_vars <;> ring

private theorem conjTranspose_real {m n : Type*} (M : Matrix m n ℝ) : Mᴴ = Mᵀ := by ext i j; simp

/-- Wide-stencil repeated first-derivative operator $D_{rr}^{(c)} = D \mathrm{diag}(c) D$ on a
diagonal-norm SBP grid is compatible with zero remainder matrix $R^{(c)} = 0$. -/
theorem isCompatibleSBP_wideStencil {N : ℕ} {hW c : Fin (N + 1) → ℝ}
    {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFirst : IsFirstDerivSBP (Matrix.diagonal hW) D) (hc : ∀ i, 0 ≤ c i) :
    IsCompatibleSBP (Matrix.diagonal hW) D (Dᵀ *ᵥ eZero N) (Dᵀ *ᵥ eLast N) c
      (D * Matrix.diagonal c * D) (Dᵀ * Matrix.diagonal c * Matrix.diagonal hW * D) ∧
      (Dᵀ * Matrix.diagonal c * Matrix.diagonal hW * D) -
        Dᵀ * Matrix.diagonal c * Matrix.diagonal hW * D = 0 := by
  have hw_pos : ∀ i, 0 < hW i := Matrix.posDef_diagonal_iff.mp hFirst.posDef
  have hcw_psd : (Matrix.diagonal c * Matrix.diagonal hW).PosSemidef := by
    rw [Matrix.diagonal_mul_diagonal]
    exact Matrix.PosSemidef.diagonal fun i ↦ mul_nonneg (hc i) (hw_pos i).le
  have hA_psd : (Dᵀ * Matrix.diagonal c * Matrix.diagonal hW * D).PosSemidef := by
    rw [Matrix.mul_assoc Dᵀ, ← conjTranspose_real D]
    exact hcw_psd.conjTranspose_mul_mul_same D
  have hQ : Matrix.diagonal hW * D = -(Matrix.diagonal hW * D)ᵀ +
      Matrix.vecMulVec (eLast N) (eLast N) - Matrix.vecMulVec (eZero N) (eZero N) := by
    calc Matrix.diagonal hW * D
        = (Matrix.diagonal hW * D + (Matrix.diagonal hW * D)ᵀ) -
            (Matrix.diagonal hW * D)ᵀ := by abel
      _ = _ := by rw [hFirst.add_transpose_eq]; abel
  have hComm : Matrix.diagonal hW * Matrix.diagonal c =
      Matrix.diagonal c * Matrix.diagonal hW := by simp [Matrix.diagonal_mul_diagonal, mul_comm]
  have hDecomp : Matrix.diagonal hW * (D * Matrix.diagonal c * D) =
      -(Dᵀ * Matrix.diagonal c * Matrix.diagonal hW * D) +
        c (Fin.last N) • Matrix.vecMulVec (eLast N) (Dᵀ *ᵥ eLast N) -
        c 0 • Matrix.vecMulVec (eZero N) (Dᵀ *ᵥ eZero N) := by
    calc Matrix.diagonal hW * (D * Matrix.diagonal c * D)
        = (Matrix.diagonal hW * D) * Matrix.diagonal c * D := by simp [Matrix.mul_assoc]
      _ = (-(Matrix.diagonal hW * D)ᵀ + Matrix.vecMulVec (eLast N) (eLast N) -
            Matrix.vecMulVec (eZero N) (eZero N)) * Matrix.diagonal c * D :=
          congrArg (fun M ↦ M * Matrix.diagonal c * D) hQ
      _ = -(Dᵀ * (Matrix.diagonal hW * Matrix.diagonal c) * D) +
            (Matrix.vecMulVec (eLast N) (eLast N) * Matrix.diagonal c) * D -
            (Matrix.vecMulVec (eZero N) (eZero N) * Matrix.diagonal c) * D := by
          simp [Matrix.sub_mul, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [hComm, eLast_def, eZero_def, vecMulVec_single_mul_diagonal,
            vecMulVec_single_mul_diagonal]
          simp only [Matrix.smul_mul, Matrix.vecMulVec_mul, Matrix.mulVec_transpose,
            Matrix.mul_assoc]
  refine ⟨⟨hFirst, ⟨hA_psd, hDecomp⟩, ?_⟩, sub_self _⟩
  rw [sub_self]; exact Matrix.PosSemidef.zero

/-! ### Two-Dimensional Kronecker Summation-by-Parts Operators -/

/-- Constant all-ones vector $\mathbf{1} \in \mathbb{R}^{N+1}$ on a 1D grid. -/
def ones1D (N : ℕ) : Fin (N + 1) → ℝ := fun _ ↦ 1
theorem ones1D_def (N : ℕ) : ones1D N = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem ones1D_apply (N : ℕ) (i : Fin (N + 1)) : ones1D N i = 1 := by rfl

/-- Constant all-ones stacked vector $\mathbf{1} \in \mathbb{R}^{(N+1)^2}$ on a 2D grid. -/
def ones2D (N : ℕ) : Fin (N + 1) × Fin (N + 1) → ℝ := fun _ ↦ 1
theorem ones2D_def (N : ℕ) : ones2D N = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem ones2D_apply (N : ℕ) (p : Fin (N + 1) × Fin (N + 1)) :
    ones2D N p = 1 := by rfl

/-- Two-dimensional diagonal matrix $\mathbf{C} = \mathrm{diag}(c)$ for grid function
`c i j = c(r_i, s_j)`, with `p.1` the $s$-index and `p.2` the $r$-index. -/
def gridDiag2D {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  Matrix.diagonal (fun p ↦ c p.2 p.1)

theorem gridDiag2D_def {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    gridDiag2D c = Matrix.diagonal (fun p ↦ c p.2 p.1) := by rfl

@[simp, grind =] theorem gridDiag2D_apply {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (p q : Fin (N + 1) × Fin (N + 1)) :
    gridDiag2D c p q = if p = q then c p.2 p.1 else 0 := by
  simp [gridDiag2D, Matrix.diagonal_apply]

@[simp, grind =] theorem gridDiag2D_transpose {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    (gridDiag2D c)ᵀ = gridDiag2D c := by simp [gridDiag2D]

theorem gridDiag2D_add {N : ℕ} (c₁ c₂ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    gridDiag2D (c₁ + c₂) = gridDiag2D c₁ + gridDiag2D c₂ := by
  ext p q; simp only [gridDiag2D_apply, Matrix.add_apply]; split_ifs <;> simp

theorem gridDiag2D_sub {N : ℕ} (c₁ c₂ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    gridDiag2D (c₁ - c₂) = gridDiag2D c₁ - gridDiag2D c₂ := by
  ext p q; simp only [gridDiag2D_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem gridDiag2D_smul {N : ℕ} (α : ℝ) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    gridDiag2D (α • c) = α • gridDiag2D c := by
  ext p q; simp only [gridDiag2D_apply, Matrix.smul_apply]; split_ifs <;> simp

/-- Diagonal matrix $C^{:j} = \mathrm{diag}(c^{0j}, \dots, c^{Nj})$ along fixed $s$-index $j$. -/
def sliceR {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.diagonal (fun i ↦ c i j)
theorem sliceR_def {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    sliceR c j = Matrix.diagonal (fun i ↦ c i j) := by rfl
@[simp, grind =] theorem sliceR_apply {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (j i₁ i₂ : Fin (N + 1)) :
    sliceR c j i₁ i₂ = if i₁ = i₂ then c i₁ j else 0 := by simp [sliceR, Matrix.diagonal_apply]
@[simp, grind =] theorem sliceR_transpose {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) : (sliceR c j)ᵀ = sliceR c j := by simp [sliceR]

/-- Diagonal matrix $C^{i:} = \mathrm{diag}(c^{i0}, \dots, c^{iN})$ along fixed $r$-index $i$. -/
def sliceS {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.diagonal (fun j ↦ c i j)
theorem sliceS_def {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    sliceS c i = Matrix.diagonal (fun j ↦ c i j) := by rfl
@[simp, grind =] theorem sliceS_apply {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i j₁ j₂ : Fin (N + 1)) :
    sliceS c i j₁ j₂ = if j₁ = j₂ then c i j₁ else 0 := by simp [sliceS, Matrix.diagonal_apply]
@[simp, grind =] theorem sliceS_transpose {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : (sliceS c i)ᵀ = sliceS c i := by simp [sliceS]

private def swap2D {N : ℕ}
    (M : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  M.submatrix Prod.swap Prod.swap

private theorem swap2D_kronecker {N : ℕ} (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    swap2D (A ⊗ₖ B) = B ⊗ₖ A := by ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; simp [swap2D, mul_comm]
private theorem swap2D_add {N : ℕ}
    (A B : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) :
    swap2D (A + B) = swap2D A + swap2D B := rfl
private theorem swap2D_sub {N : ℕ}
    (A B : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) :
    swap2D (A - B) = swap2D A - swap2D B := rfl
private theorem swap2D_neg {N : ℕ}
    (A : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) :
    swap2D (-A) = -swap2D A := rfl
private theorem swap2D_smul {N : ℕ} (α : ℝ)
    (A : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) :
    swap2D (α • A) = α • swap2D A := rfl

private theorem swap2D_sum {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) :
    swap2D (∑ k ∈ s, f k) = ∑ k ∈ s, swap2D (f k) := by ext p q; simp [swap2D, Matrix.sum_apply]

private theorem swap2D_mul {N : ℕ}
    (A B : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) :
    swap2D (A * B) = swap2D A * swap2D B := by
  ext p q; simp only [swap2D, Matrix.submatrix_apply, Matrix.mul_apply]
  exact ((Equiv.prodComm _ _).sum_comp fun r ↦ A p.swap r * B r q.swap).symm

private theorem swap_swap {α β γ : Type*} (f : α → β → γ) :
    Function.swap (Function.swap f) = f := rfl
private theorem swap_add {N : ℕ} (c₁ c₂ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Function.swap (c₁ + c₂) = Function.swap c₁ + Function.swap c₂ := rfl
private theorem sliceR_swap {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    sliceR (Function.swap c) i = sliceS c i := rfl

private theorem swap2D_gridDiag2D {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    swap2D (gridDiag2D c) = gridDiag2D (Function.swap c) := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; simp [swap2D, gridDiag2D_apply, Function.swap, Prod.ext_iff, and_comm]

private theorem swap2D_posSemidef_iff {N : ℕ}
    {M : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ} :
    (swap2D M).PosSemidef ↔ M.PosSemidef :=
  Matrix.posSemidef_submatrix_equiv (Equiv.prodComm _ _)

private theorem sum_smul_vecMulVec_single {n : Type*} [Fintype n] [DecidableEq n] (f : n → ℝ) :
    ∑ k : n, f k • Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) =
      Matrix.diagonal f := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · simp [hik]

/-- Slice decomposition of `gridDiag2D` along $r$-lines. -/
theorem gridDiag2D_eq_sum_sliceR {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    gridDiag2D c = ∑ j : Fin (N + 1),
      Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) ⊗ₖ sliceR c j := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [gridDiag2D_apply, Matrix.sum_apply, Matrix.kronecker_apply,
    Matrix.vecMulVec_apply, Pi.single_apply, sliceR_apply, Prod.mk.injEq]
  by_cases hj : j₁ = j₂
  · subst hj; rw [Finset.sum_eq_single j₁] <;> simp +contextual [eq_comm]
  · simp only [hj, false_and, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hjk : j₁ = k
    · subst hjk; simp [Ne.symm hj]
    · simp [hjk]

/-- Slice decomposition of `gridDiag2D` along $s$-lines. -/
theorem gridDiag2D_eq_sum_sliceS {N : ℕ} (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    gridDiag2D c = ∑ i : Fin (N + 1),
      sliceS c i ⊗ₖ Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) := by
  have h := congrArg swap2D (gridDiag2D_eq_sum_sliceR (Function.swap c))
  simpa only [swap2D_gridDiag2D, swap_swap, swap2D_sum, swap2D_kronecker, sliceR_swap] using h

/-- Two-dimensional $rr$-stiffness matrix $\mathbf{A}_{rr}^{(c_{rr})}$. -/
def stiffRR {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  (H ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) *
    ∑ j : Fin (N + 1),
      Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) ⊗ₖ A1D (fun i ↦ cRR i j)

theorem stiffRR_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffRR H A1D cRR = (H ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) *
      ∑ j : Fin (N + 1),
        Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) ⊗ₖ
          A1D (fun i ↦ cRR i j) := by rfl

@[simp, grind =] theorem stiffRR_apply {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR : Fin (N + 1) → Fin (N + 1) → ℝ) (p q : Fin (N + 1) × Fin (N + 1)) :
    stiffRR H A1D cRR p q = H p.1 q.1 * A1D (fun i ↦ cRR i q.1) p.2 q.2 := by
  rcases p with ⟨j₁, i₁⟩; rcases q with ⟨j₂, i₂⟩
  rw [stiffRR_def, Finset.mul_sum, Matrix.sum_apply]
  have hterm (j : Fin (N + 1)) :
      ((H ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) *
        (Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) ⊗ₖ
          A1D (fun i ↦ cRR i j))) (j₁, i₁) (j₂, i₂) =
      if j = j₂ then H j₁ j₂ * A1D (fun i ↦ cRR i j₂) i₁ i₂ else 0 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.kronecker_apply,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_apply]
    by_cases h : j = j₂
    · subst h; simp [Matrix.col_apply]
    · simp [h, Ne.symm h]
  simp_rw [hterm]; simp

/-- Diagonal-norm expansion of `stiffRR` as a sum of rank-one-by-slice Kronecker products. -/
theorem stiffRR_diagonal {N : ℕ} (hW : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffRR (Matrix.diagonal hW) A1D cRR = ∑ j : Fin (N + 1),
      (hW j • Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ))) ⊗ₖ
        A1D (fun i ↦ cRR i j) := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [stiffRR_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.kronecker_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_apply, smul_eq_mul]
  by_cases hj : j₁ = j₂
  · subst hj; rw [Finset.sum_eq_single j₁] <;> simp +contextual [eq_comm]
  · simp only [hj, ↓reduceIte, zero_mul]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hjk : j₁ = k
    · subst hjk; simp [Ne.symm hj]
    · simp [hjk]

/-- Two-dimensional $ss$-stiffness matrix $\mathbf{A}_{ss}^{(c_{ss})}$. -/
def stiffSS {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ H) *
    ∑ i : Fin (N + 1),
      A1D (fun j ↦ cSS i j) ⊗ₖ Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ))

theorem stiffSS_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffSS H A1D cSS = ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ H) *
      ∑ i : Fin (N + 1),
        A1D (fun j ↦ cSS i j) ⊗ₖ
          Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) := by rfl

private theorem swap2D_stiffRR {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    swap2D (stiffRR H A1D (Function.swap c)) = stiffSS H A1D c := by
  simp only [stiffRR_def, stiffSS_def, swap2D_mul, swap2D_kronecker, swap2D_sum, Function.swap]

@[simp, grind =] theorem stiffSS_apply {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSS : Fin (N + 1) → Fin (N + 1) → ℝ) (p q : Fin (N + 1) × Fin (N + 1)) :
    stiffSS H A1D cSS p q = A1D (fun j ↦ cSS q.2 j) p.1 q.1 * H p.2 q.2 := by
  rw [← swap2D_stiffRR]; simp [swap2D, Function.swap, mul_comm]

/-- Diagonal-norm expansion of `stiffSS` as a sum of slice-by-rank-one Kronecker products. -/
theorem stiffSS_diagonal {N : ℕ} (hW : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffSS (Matrix.diagonal hW) A1D cSS = ∑ i : Fin (N + 1),
      A1D (fun j ↦ cSS i j) ⊗ₖ
        (hW i • Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ))) := by
  rw [← swap2D_stiffRR, stiffRR_diagonal, swap2D_sum]
  simp only [swap2D_kronecker, Function.swap]

private theorem one_kron_mul_gridDiag2D_mul_kron_one {N : ℕ}
    (A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (c : Fin (N + 1) → Fin (N + 1) → ℝ) (p q : Fin (N + 1) × Fin (N + 1)) :
    (((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ A) * gridDiag2D c *
      (B ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))) p q =
      A p.2 q.2 * c q.2 p.1 * B p.1 q.1 := by
  rcases p with ⟨j₁, i₁⟩; rcases q with ⟨j₂, i₂⟩
  rw [gridDiag2D_eq_sum_sliceR]; simp only [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
  have hterm (j : Fin (N + 1)) :
      (((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ A) *
        (Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) ⊗ₖ sliceR c j) *
        (B ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))) (j₁, i₁) (j₂, i₂) =
      if j = j₁ then A i₁ i₂ * c i₂ j₁ * B j₁ j₂ else 0 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.kronecker_apply, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply,
      sliceR_def, Matrix.mul_diagonal]
    by_cases h : j = j₁
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  simp_rw [hterm]; simp

/-- Two-dimensional mixed $rs$-stiffness matrix
$\mathbf{A}_{rs}^{(c_{rs})} = (I \otimes Q^T) \mathbf{C}_{rs} (Q \otimes I)$. -/
def stiffRS {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Qᵀ) * gridDiag2D cRS *
    (Q ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))

theorem stiffRS_def {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffRS Q cRS = ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Qᵀ) * gridDiag2D cRS *
      (Q ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) := by rfl

@[simp, grind =] theorem stiffRS_apply {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (p q : Fin (N + 1) × Fin (N + 1)) :
    stiffRS Q cRS p q = Q q.2 p.2 * cRS q.2 p.1 * Q p.1 q.1 := by
  simpa [stiffRS_def] using one_kron_mul_gridDiag2D_mul_kron_one Qᵀ Q cRS p q

/-- Two-dimensional mixed $sr$-stiffness matrix
$\mathbf{A}_{sr}^{(c_{sr})} = (Q^T \otimes I) \mathbf{C}_{sr} (I \otimes Q)$. -/
def stiffSR {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  (Qᵀ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) * gridDiag2D cSR *
    ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Q)

theorem stiffSR_def {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffSR Q cSR = (Qᵀ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) * gridDiag2D cSR *
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Q) := by rfl

private theorem swap2D_stiffRS {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    swap2D (stiffRS Q (Function.swap c)) = stiffSR Q c := by
  simp only [stiffRS_def, stiffSR_def, swap2D_mul, swap2D_kronecker, swap2D_gridDiag2D, swap_swap]

@[simp, grind =] theorem stiffSR_apply {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (p q : Fin (N + 1) × Fin (N + 1)) :
    stiffSR Q cSR p q = Q q.1 p.1 * cSR p.2 q.1 * Q p.2 q.2 := by
  rw [← swap2D_stiffRS]; simp [swap2D, Function.swap]

@[simp, grind =] theorem stiffRS_transpose {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (c : Fin (N + 1) → Fin (N + 1) → ℝ) : (stiffRS Q c)ᵀ = stiffSR Q c := by
  ext p q; simp only [Matrix.transpose_apply, stiffRS_apply, stiffSR_apply]; ring

@[simp, grind =] theorem stiffSR_transpose {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (c : Fin (N + 1) → Fin (N + 1) → ℝ) : (stiffSR Q c)ᵀ = stiffRS Q c := by
  rw [← stiffRS_transpose, Matrix.transpose_transpose]

theorem isSymm_stiffRS_add_stiffSR {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (c : Fin (N + 1) → Fin (N + 1) → ℝ) : (stiffRS Q c + stiffSR Q c).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, Matrix.add_apply, stiffRS_apply, stiffSR_apply]
  ring

theorem stiffRS_add {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (c₁ c₂ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffRS Q (c₁ + c₂) = stiffRS Q c₁ + stiffRS Q c₂ := by
  rw [stiffRS_def, stiffRS_def, stiffRS_def, gridDiag2D_add, Matrix.mul_add, Matrix.add_mul]

theorem stiffSR_add {N : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (c₁ c₂ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffSR Q (c₁ + c₂) = stiffSR Q c₁ + stiffSR Q c₂ := by
  rw [stiffSR_def, stiffSR_def, stiffSR_def, gridDiag2D_add, Matrix.mul_add, Matrix.add_mul]

/-- Two-dimensional slicewise second-derivative operator $\mathbf{D}_{rr}^{(c_{rr})}$. -/
def derivRR {N : ℕ} (D1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  ∑ j : Fin (N + 1),
    Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) ⊗ₖ D1D (fun i ↦ cRR i j)

theorem derivRR_def {N : ℕ} (D1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    derivRR D1D cRR = ∑ j : Fin (N + 1),
      Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) ⊗ₖ
        D1D (fun i ↦ cRR i j) := by rfl

@[simp, grind =] theorem derivRR_apply {N : ℕ}
    (D1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR : Fin (N + 1) → Fin (N + 1) → ℝ) (p q : Fin (N + 1) × Fin (N + 1)) :
    derivRR D1D cRR p q = if p.1 = q.1 then D1D (fun i ↦ cRR i q.1) p.2 q.2 else 0 := by
  have h1 : ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) = 1 := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp only [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have h := stiffRR_apply 1 D1D cRR p q
  rw [stiffRR_def, h1, Matrix.one_mul, ← derivRR_def] at h
  simpa [Matrix.one_apply] using h

/-- Two-dimensional slicewise second-derivative operator $\mathbf{D}_{ss}^{(c_{ss})}$. -/
def derivSS {N : ℕ} (D1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  ∑ i : Fin (N + 1),
    D1D (fun j ↦ cSS i j) ⊗ₖ Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ))

theorem derivSS_def {N : ℕ} (D1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    derivSS D1D cSS = ∑ i : Fin (N + 1),
      D1D (fun j ↦ cSS i j) ⊗ₖ
        Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) := by rfl

private theorem swap2D_derivRR {N : ℕ}
    (D1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    swap2D (derivRR D1D (Function.swap c)) = derivSS D1D c := by
  simp only [derivRR_def, derivSS_def, swap2D_sum, swap2D_kronecker, Function.swap]

@[simp, grind =] theorem derivSS_apply {N : ℕ}
    (D1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSS : Fin (N + 1) → Fin (N + 1) → ℝ) (p q : Fin (N + 1) × Fin (N + 1)) :
    derivSS D1D cSS p q = if p.2 = q.2 then D1D (fun j ↦ cSS q.2 j) p.1 q.1 else 0 := by
  rw [← swap2D_derivRR]; simp [swap2D, Function.swap]

/-- Two-dimensional mixed derivative operator
$\mathbf{D}_{rs}^{(c_{rs})} = (I \otimes D) \mathbf{C}_{rs} (D \otimes I)$. -/
def derivRS {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ D) * gridDiag2D cRS *
    (D ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))

theorem derivRS_def {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    derivRS D cRS = ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ D) * gridDiag2D cRS *
      (D ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) := by rfl

@[simp, grind =] theorem derivRS_apply {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (p q : Fin (N + 1) × Fin (N + 1)) :
    derivRS D cRS p q = D p.2 q.2 * cRS q.2 p.1 * D p.1 q.1 := by
  rw [derivRS_def]; exact one_kron_mul_gridDiag2D_mul_kron_one D D cRS p q

/-- Two-dimensional mixed derivative operator
$\mathbf{D}_{sr}^{(c_{sr})} = (D \otimes I) \mathbf{C}_{sr} (I \otimes D)$. -/
def derivSR {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  (D ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) * gridDiag2D cSR *
    ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ D)

theorem derivSR_def {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    derivSR D cSR = (D ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) * gridDiag2D cSR *
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ D) := by rfl

private theorem swap2D_derivRS {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    swap2D (derivRS D (Function.swap c)) = derivSR D c := by
  simp only [derivRS_def, derivSR_def, swap2D_mul, swap2D_kronecker, swap2D_gridDiag2D, swap_swap]

@[simp, grind =] theorem derivSR_apply {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (p q : Fin (N + 1) × Fin (N + 1)) :
    derivSR D cSR p q = D p.1 q.1 * cSR p.2 q.1 * D p.2 q.2 := by
  rw [← swap2D_derivRS]; simp [swap2D, Function.swap]

private theorem kronecker_sub {l m n p : Type*}
    (A : Matrix l m ℝ) (B₁ B₂ : Matrix n p ℝ) : A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_sub]

private theorem kronecker_neg {l m n p : Type*}
    (A : Matrix l m ℝ) (B : Matrix n p ℝ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext ⟨_, _⟩ ⟨_, _⟩; simp

private theorem sum_kronecker {ι l m n p : Type*}
    (s : Finset ι) (f : ι → Matrix l m ℝ) (B : Matrix n p ℝ) :
    (∑ k ∈ s, f k) ⊗ₖ B = ∑ k ∈ s, f k ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.sum_apply, Finset.sum_mul]

/-- Kronecker SBP decomposition for `(H ⊗ₖ H) * derivRR D1D cRR`. -/
theorem kronecker_mul_derivRR {N : ℕ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {D1D A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (cRR : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hRR : ∀ j, IsSecondDerivSBP H d0 dN (fun i ↦ cRR i j)
      (D1D (fun i ↦ cRR i j)) (A1D (fun i ↦ cRR i j))) :
    (H ⊗ₖ H) * derivRR D1D cRR = -stiffRR H A1D cRR +
      ((H * sliceS cRR (Fin.last N)) ⊗ₖ Matrix.vecMulVec (eLast N) dN) -
      ((H * sliceS cRR 0) ⊗ₖ Matrix.vecMulVec (eZero N) d0) := by
  have hHH : (H ⊗ₖ H) = (H ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) *
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ H) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hHH, derivRR_def, Matrix.mul_assoc, Finset.mul_sum]
  have hstep (j : Fin (N + 1)) :
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ H) *
        (Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) ⊗ₖ
          D1D (fun i ↦ cRR i j)) =
      -(Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) ⊗ₖ
          A1D (fun i ↦ cRR i j)) +
        ((cRR (Fin.last N) j • Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ))) ⊗ₖ
          Matrix.vecMulVec (eLast N) dN) -
        ((cRR 0 j • Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ))) ⊗ₖ
          Matrix.vecMulVec (eZero N) d0) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, (hRR j).mul_eq, kronecker_sub,
      Matrix.kronecker_add, kronecker_neg, Matrix.kronecker_smul, Matrix.kronecker_smul,
      Matrix.smul_kronecker, Matrix.smul_kronecker]
  simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← sum_kronecker, sum_smul_vecMulVec_single, ← sliceS_def]
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_neg, ← stiffRR_def,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

/-- Kronecker SBP decomposition for `(H ⊗ₖ H) * derivSS D1D cSS`. -/
theorem kronecker_mul_derivSS {N : ℕ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {D1D A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (cSS : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hSS : ∀ i, IsSecondDerivSBP H d0 dN (fun j ↦ cSS i j)
      (D1D (fun j ↦ cSS i j)) (A1D (fun j ↦ cSS i j))) :
    (H ⊗ₖ H) * derivSS D1D cSS = -stiffSS H A1D cSS +
      (Matrix.vecMulVec (eLast N) dN ⊗ₖ (H * sliceR cSS (Fin.last N))) -
      (Matrix.vecMulVec (eZero N) d0 ⊗ₖ (H * sliceR cSS 0)) := by
  have h := congrArg swap2D (kronecker_mul_derivRR (Function.swap cSS) hSS)
  simpa only [swap2D_mul, swap2D_kronecker, swap2D_derivRR, swap2D_sub, swap2D_add,
    swap2D_neg, swap2D_stiffRR, sliceS_def, sliceR_def, Function.swap] using h

private theorem one_kronecker_vecMulVec_single_mul_gridDiag2D {N : ℕ}
    (u : Fin (N + 1) → ℝ) (k : Fin (N + 1)) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Matrix.vecMulVec u (Pi.single k (1 : ℝ))) *
      gridDiag2D c = sliceS c k ⊗ₖ Matrix.vecMulVec u (Pi.single k (1 : ℝ)) := by
  rw [gridDiag2D_eq_sum_sliceS, Finset.mul_sum]
  have hterm (i : Fin (N + 1)) :
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Matrix.vecMulVec u (Pi.single k (1 : ℝ))) *
        (sliceS c i ⊗ₖ Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ))) =
      if i = k then sliceS c k ⊗ₖ Matrix.vecMulVec u (Pi.single k (1 : ℝ)) else 0 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.vecMulVec_mul_vecMulVec]
    simp only [dotProduct_single_one, Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · ext ⟨a, b⟩ ⟨d, e⟩; simp
  simp_rw [hterm]; simp

/-- Factored form `(H ⊗ₖ H) * derivRS D cRS = (1 ⊗ₖ Q) * gridDiag2D cRS * (Q ⊗ₖ 1)`. -/
theorem kronecker_mul_derivRS_eq_mid {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (cRS : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hQ : Q = H * D) :
    (H ⊗ₖ H) * derivRS D cRS =
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Q) * gridDiag2D cRS *
        (Q ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) := by
  subst hH; subst hQ
  let I1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := 1
  have h1 : (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW) * (I1 ⊗ₖ D) =
      (I1 ⊗ₖ (Matrix.diagonal hW * D)) * (Matrix.diagonal hW ⊗ₖ I1) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have hComm : (Matrix.diagonal hW ⊗ₖ I1) * gridDiag2D cRS =
      gridDiag2D cRS * (Matrix.diagonal hW ⊗ₖ I1) := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [gridDiag2D_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.kronecker_apply,
      Matrix.diagonal_apply, I1, Matrix.one_apply]
    split_ifs <;> subst_vars <;> ring
  calc (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW) * derivRS D cRS
      = ((Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW) * (I1 ⊗ₖ D)) * gridDiag2D cRS *
          (D ⊗ₖ I1) := by simp [derivRS_def, I1, Matrix.mul_assoc]
    _ = (I1 ⊗ₖ (Matrix.diagonal hW * D)) * ((Matrix.diagonal hW ⊗ₖ I1) * gridDiag2D cRS) *
          (D ⊗ₖ I1) := by rw [h1, Matrix.mul_assoc (I1 ⊗ₖ _)]
    _ = (I1 ⊗ₖ (Matrix.diagonal hW * D)) * gridDiag2D cRS *
          ((Matrix.diagonal hW ⊗ₖ I1) * (D ⊗ₖ I1)) := by rw [hComm]; simp [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Kronecker SBP decomposition for `(H ⊗ₖ H) * derivRS D cRS`. -/
theorem kronecker_mul_derivRS {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (cRS : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hQ : Q = H * D) (hFirst : IsFirstDerivSBP H D) :
    (H ⊗ₖ H) * derivRS D cRS = -stiffRS Q cRS +
      ((sliceS cRS (Fin.last N) * Q) ⊗ₖ Matrix.vecMulVec (eLast N) (eLast N)) -
      ((sliceS cRS 0 * Q) ⊗ₖ Matrix.vecMulVec (eZero N) (eZero N)) := by
  rw [kronecker_mul_derivRS_eq_mid cRS hH hQ]
  have hQeq : Q = -Qᵀ + Matrix.vecMulVec (eLast N) (eLast N) -
      Matrix.vecMulVec (eZero N) (eZero N) := by
    have hadd := hFirst.add_transpose_eq; rw [← hQ] at hadd
    calc Q = (Q + Qᵀ) - Qᵀ := by abel
      _ = _ := by rw [hadd]; abel
  have hL : ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Q) =
      -((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Qᵀ) +
        ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Matrix.vecMulVec (eLast N) (eLast N)) -
        ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Matrix.vecMulVec (eZero N) (eZero N)) := by
    conv_lhs => rhs; rw [hQeq]
    rw [kronecker_sub, Matrix.kronecker_add, kronecker_neg]
  rw [hL, Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.sub_mul, Matrix.add_mul,
    Matrix.neg_mul, ← stiffRS_def]
  congr 1
  · congr 1
    rw [eLast_def, one_kronecker_vecMulVec_single_mul_gridDiag2D,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  · rw [eZero_def, one_kronecker_vecMulVec_single_mul_gridDiag2D,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Factored form `(H ⊗ₖ H) * derivSR D cSR = (Q ⊗ₖ 1) * gridDiag2D cSR * (1 ⊗ₖ Q)`. -/
theorem kronecker_mul_derivSR_eq_mid {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (cSR : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hQ : Q = H * D) :
    (H ⊗ₖ H) * derivSR D cSR =
      (Q ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) * gridDiag2D cSR *
        ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Q) := by
  have h := congrArg swap2D (kronecker_mul_derivRS_eq_mid (Function.swap cSR) hH hQ)
  simpa only [swap2D_mul, swap2D_kronecker, swap2D_derivRS, swap2D_gridDiag2D, swap_swap] using h

/-- Kronecker SBP decomposition for `(H ⊗ₖ H) * derivSR D cSR`. -/
theorem kronecker_mul_derivSR {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (cSR : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hQ : Q = H * D) (hFirst : IsFirstDerivSBP H D) :
    (H ⊗ₖ H) * derivSR D cSR = -stiffSR Q cSR +
      (Matrix.vecMulVec (eLast N) (eLast N) ⊗ₖ (sliceR cSR (Fin.last N) * Q)) -
      (Matrix.vecMulVec (eZero N) (eZero N) ⊗ₖ (sliceR cSR 0 * Q)) := by
  have h := congrArg swap2D (kronecker_mul_derivRS (Function.swap cSR) hH hQ hFirst)
  simpa only [swap2D_mul, swap2D_kronecker, swap2D_derivRS, swap2D_sub, swap2D_add,
    swap2D_neg, swap2D_stiffRS, sliceS_def, sliceR_def, Function.swap] using h

/-! ### Face Extraction, Boundary Derivatives, Volume-Surface Identity, and Rectangular Grids -/

/-- Kronecker product $M \otimes w^T$ of a matrix $M$ with a row vector $w^T$. -/
def kronRightRow {m n p : Type*} (M : Matrix m n ℝ) (w : p → ℝ) : Matrix m (n × p) ℝ :=
  Matrix.of fun a bc ↦ M a bc.1 * w bc.2

theorem kronRightRow_def {m n p : Type*} (M : Matrix m n ℝ) (w : p → ℝ) :
    kronRightRow M w = Matrix.of fun a bc ↦ M a bc.1 * w bc.2 := by rfl

@[simp, grind =]
theorem kronRightRow_apply {m n p : Type*} (M : Matrix m n ℝ) (w : p → ℝ) (a : m) (bc : n × p) :
    kronRightRow M w a bc = M a bc.1 * w bc.2 := by rfl

/-- Characterization of `kronRightRow M w` as a submatrix of `M ⊗ₖ Matrix.replicateRow Unit w`. -/
theorem kronRightRow_eq_submatrix_kronecker {m n p : Type*} (M : Matrix m n ℝ) (w : p → ℝ) :
    kronRightRow M w = (M ⊗ₖ Matrix.replicateRow Unit w).submatrix (fun a ↦ (a, ())) id := by
  ext a ⟨b, c⟩; rfl

theorem kronRightRow_mulVec {m n p : Type*} [Fintype n] [Fintype p]
    (M : Matrix m n ℝ) (w : p → ℝ) (u : n × p → ℝ) :
    kronRightRow M w *ᵥ u = M *ᵥ fun b ↦ w ⬝ᵥ fun c ↦ u (b, c) := by
  ext a; simp only [Matrix.mulVec, dotProduct, kronRightRow_apply, ← Finset.univ_product_univ,
    Finset.sum_product, Finset.mul_sum, mul_assoc]

theorem mul_kronRightRow {l m n p : Type*} [Fintype m]
    (A : Matrix l m ℝ) (M : Matrix m n ℝ) (w : p → ℝ) :
    A * kronRightRow M w = kronRightRow (A * M) w := by
  ext a ⟨b, c⟩; simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]

/-- Outer-Kronecker identity $(M_1 \otimes w_1^T)^T (M_2 \otimes w_2^T) =
(M_1^T M_2) \otimes (w_1 w_2^T)$. -/
theorem kronRightRow_transpose_mul {m n₁ n₂ p₁ p₂ : Type*} [Fintype m]
    (M₁ : Matrix m n₁ ℝ) (w₁ : p₁ → ℝ) (M₂ : Matrix m n₂ ℝ) (w₂ : p₂ → ℝ) :
    (kronRightRow M₁ w₁)ᵀ * kronRightRow M₂ w₂ = (M₁ᵀ * M₂) ⊗ₖ Matrix.vecMulVec w₁ w₂ := by
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kronRightRow_apply,
    Matrix.kronecker_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring

theorem kronRightRow_one_transpose_mul_mul {m p : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (w : p → ℝ) :
    (kronRightRow (1 : Matrix m m ℝ) w)ᵀ * M * kronRightRow (1 : Matrix m m ℝ) w =
      M ⊗ₖ Matrix.vecMulVec w w := by
  rw [Matrix.mul_assoc, mul_kronRightRow, Matrix.mul_one, kronRightRow_transpose_mul,
    Matrix.transpose_one, Matrix.one_mul]

/-- Kronecker product $w^T \otimes M$ of a row vector $w^T$ with a matrix $M$. -/
def kronLeftRow {m n p : Type*} (w : m → ℝ) (M : Matrix n p ℝ) : Matrix n (m × p) ℝ :=
  Matrix.of fun b ac ↦ w ac.1 * M b ac.2

theorem kronLeftRow_def {m n p : Type*} (w : m → ℝ) (M : Matrix n p ℝ) :
    kronLeftRow w M = Matrix.of fun b ac ↦ w ac.1 * M b ac.2 := by rfl

@[simp, grind =]
theorem kronLeftRow_apply {m n p : Type*} (w : m → ℝ) (M : Matrix n p ℝ) (b : n) (ac : m × p) :
    kronLeftRow w M b ac = w ac.1 * M b ac.2 := by rfl

/-- Characterization of `kronLeftRow w M` as a submatrix of `Matrix.replicateRow Unit w ⊗ₖ M`. -/
theorem kronLeftRow_eq_submatrix_kronecker {m n p : Type*} (w : m → ℝ) (M : Matrix n p ℝ) :
    kronLeftRow w M = (Matrix.replicateRow Unit w ⊗ₖ M).submatrix (fun b ↦ ((), b)) id := by
  ext b ⟨a, c⟩; rfl

theorem kronLeftRow_mulVec {m n p : Type*} [Fintype m] [Fintype p]
    (w : m → ℝ) (M : Matrix n p ℝ) (u : m × p → ℝ) :
    kronLeftRow w M *ᵥ u = fun b ↦ ∑ a : m, w a * (M *ᵥ fun c ↦ u (a, c)) b := by
  ext b; simp only [Matrix.mulVec, dotProduct, kronLeftRow_apply, ← Finset.univ_product_univ,
    Finset.sum_product, Finset.mul_sum, mul_assoc]

theorem mul_kronLeftRow {l m n p : Type*} [Fintype n]
    (A : Matrix l n ℝ) (w : m → ℝ) (M : Matrix n p ℝ) :
    A * kronLeftRow w M = kronLeftRow w (A * M) := by
  ext b ⟨a, c⟩; simp only [Matrix.mul_apply, kronLeftRow_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Outer-Kronecker identity $(w_1^T \otimes M_1)^T (w_2^T \otimes M_2) =
(w_1 w_2^T) \otimes (M_1^T M_2)$. -/
theorem kronLeftRow_transpose_mul {m₁ m₂ n p₁ p₂ : Type*} [Fintype n]
    (w₁ : m₁ → ℝ) (M₁ : Matrix n p₁ ℝ) (w₂ : m₂ → ℝ) (M₂ : Matrix n p₂ ℝ) :
    (kronLeftRow w₁ M₁)ᵀ * kronLeftRow w₂ M₂ = Matrix.vecMulVec w₁ w₂ ⊗ₖ (M₁ᵀ * M₂) := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kronLeftRow_apply,
    Matrix.kronecker_apply, Matrix.vecMulVec_apply]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring

theorem kronLeftRow_one_transpose_mul_mul {m n : Type*} [Fintype n] [DecidableEq n]
    (w : m → ℝ) (M : Matrix n n ℝ) :
    (kronLeftRow w (1 : Matrix n n ℝ))ᵀ * M * kronLeftRow w (1 : Matrix n n ℝ) =
      Matrix.vecMulVec w w ⊗ₖ M := by
  rw [Matrix.mul_assoc, mul_kronLeftRow, Matrix.mul_one, kronLeftRow_transpose_mul,
    Matrix.transpose_one, Matrix.one_mul]

/-- Paper-form Kronecker sandwich representation of `stiffRR` using $e_j^T \otimes I$. -/
theorem stiffRR_eq_kronLeftRow_sum {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffRR H A1D cRR = (H ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) *
      ∑ j : Fin (N + 1),
        (kronLeftRow (Pi.single j (1 : ℝ)) (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))ᵀ *
          A1D (fun i ↦ cRR i j) *
          kronLeftRow (Pi.single j (1 : ℝ)) (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
  simp_rw [kronLeftRow_one_transpose_mul_mul, stiffRR_def]

/-- Paper-form Kronecker sandwich representation of `stiffSS` using $I \otimes e_i^T$. -/
theorem stiffSS_eq_kronRightRow_sum {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cSS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffSS H A1D cSS = ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ H) *
      ∑ i : Fin (N + 1),
        (kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (Pi.single i (1 : ℝ)))ᵀ *
          A1D (fun j ↦ cSS i j) *
          kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (Pi.single i (1 : ℝ)) := by
  simp_rw [kronRightRow_one_transpose_mul_mul, stiffSS_def]

/-- Face point extraction operator $L_k$ (`k : Fin 4` indexing faces $r = 0$, $r = 1$, $s = 0$,
and $s = 1$ of the reference square). -/
def faceExtract (N : ℕ) (k : Fin 4) : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  match k with
  | ⟨0, _⟩ => kronRightRow 1 (eZero N)
  | ⟨1, _⟩ => kronRightRow 1 (eLast N)
  | ⟨2, _⟩ => kronLeftRow (eZero N) 1
  | ⟨3, _⟩ => kronLeftRow (eLast N) 1

theorem faceExtract_def (N : ℕ) (k : Fin 4) :
    faceExtract N k = match k with
      | ⟨0, _⟩ => kronRightRow 1 (eZero N)
      | ⟨1, _⟩ => kronRightRow 1 (eLast N)
      | ⟨2, _⟩ => kronLeftRow (eZero N) 1
      | ⟨3, _⟩ => kronLeftRow (eLast N) 1 := by rfl

@[simp, grind =] theorem faceExtract_zero (N : ℕ) :
    faceExtract N 0 = kronRightRow 1 (eZero N) := by rfl
@[simp, grind =] theorem faceExtract_one (N : ℕ) :
    faceExtract N 1 = kronRightRow 1 (eLast N) := by rfl
@[simp, grind =] theorem faceExtract_two (N : ℕ) :
    faceExtract N 2 = kronLeftRow (eZero N) 1 := by rfl
@[simp, grind =] theorem faceExtract_three (N : ℕ) :
    faceExtract N 3 = kronLeftRow (eLast N) 1 := by rfl

theorem faceExtract_zero_mulVec {N : ℕ} (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    faceExtract N 0 *ᵥ u = fun j ↦ u (j, 0) := by
  ext j; rw [faceExtract_zero, kronRightRow_mulVec, Matrix.one_mulVec, eZero_dotProduct]

theorem faceExtract_one_mulVec {N : ℕ} (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    faceExtract N 1 *ᵥ u = fun j ↦ u (j, Fin.last N) := by
  ext j; rw [faceExtract_one, kronRightRow_mulVec, Matrix.one_mulVec, eLast_dotProduct]

theorem faceExtract_two_mulVec {N : ℕ} (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    faceExtract N 2 *ᵥ u = fun i ↦ u (0, i) := by
  ext i; rw [faceExtract_two, kronLeftRow_mulVec]; simp

theorem faceExtract_three_mulVec {N : ℕ} (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    faceExtract N 3 *ᵥ u = fun i ↦ u (Fin.last N, i) := by
  ext i; rw [faceExtract_three, kronLeftRow_mulVec]; simp

@[simp, grind =]
theorem faceExtract_mulVec_ones2D (N : ℕ) (k : Fin 4) :
    faceExtract N k *ᵥ ones2D N = ones1D N := by
  fin_cases k <;> dsimp
  · rw [faceExtract_zero_mulVec]; ext j; simp
  · rw [faceExtract_one_mulVec]; ext j; simp
  · rw [faceExtract_two_mulVec]; ext i; simp
  · rw [faceExtract_three_mulVec]; ext i; simp

/-- Weighted boundary derivative operator $G_k$ on face `k : Fin 4`. -/
def bndDerivOp {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (k : Fin 4) :
    Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  match k with
  | ⟨0, _⟩ => -kronRightRow (H * sliceS cRR 0) d0 - kronRightRow (sliceS cRS 0 * Q) (eZero N)
  | ⟨1, _⟩ =>
    kronRightRow (H * sliceS cRR (Fin.last N)) dN +
      kronRightRow (sliceS cRS (Fin.last N) * Q) (eLast N)
  | ⟨2, _⟩ => -kronLeftRow d0 (H * sliceR cSS 0) - kronLeftRow (eZero N) (sliceR cSR 0 * Q)
  | ⟨3, _⟩ =>
    kronLeftRow dN (H * sliceR cSS (Fin.last N)) +
      kronLeftRow (eLast N) (sliceR cSR (Fin.last N) * Q)

theorem bndDerivOp_def {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (k : Fin 4) :
    bndDerivOp H Q d0 dN cRR cSS cRS cSR k = match k with
      | ⟨0, _⟩ => -kronRightRow (H * sliceS cRR 0) d0 - kronRightRow (sliceS cRS 0 * Q) (eZero N)
      | ⟨1, _⟩ =>
        kronRightRow (H * sliceS cRR (Fin.last N)) dN +
          kronRightRow (sliceS cRS (Fin.last N) * Q) (eLast N)
      | ⟨2, _⟩ => -kronLeftRow d0 (H * sliceR cSS 0) - kronLeftRow (eZero N) (sliceR cSR 0 * Q)
      | ⟨3, _⟩ =>
        kronLeftRow dN (H * sliceR cSS (Fin.last N)) +
          kronLeftRow (eLast N) (sliceR cSR (Fin.last N) * Q) := by rfl

@[simp, grind =]
theorem bndDerivOp_zero {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    bndDerivOp H Q d0 dN cRR cSS cRS cSR 0 =
      -kronRightRow (H * sliceS cRR 0) d0 - kronRightRow (sliceS cRS 0 * Q) (eZero N) := by rfl

@[simp, grind =]
theorem bndDerivOp_one {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    bndDerivOp H Q d0 dN cRR cSS cRS cSR 1 =
      kronRightRow (H * sliceS cRR (Fin.last N)) dN +
        kronRightRow (sliceS cRS (Fin.last N) * Q) (eLast N) := by rfl

@[simp, grind =]
theorem bndDerivOp_two {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    bndDerivOp H Q d0 dN cRR cSS cRS cSR 2 =
      -kronLeftRow d0 (H * sliceR cSS 0) - kronLeftRow (eZero N) (sliceR cSR 0 * Q) := by rfl

@[simp, grind =]
theorem bndDerivOp_three {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    bndDerivOp H Q d0 dN cRR cSS cRS cSR 3 =
      kronLeftRow dN (H * sliceR cSS (Fin.last N)) +
        kronLeftRow (eLast N) (sliceR cSR (Fin.last N) * Q) := by rfl

/-- Volume-surface Kronecker splitting of the full two-dimensional variable-coefficient
second-derivative operator into volume stiffness matrices and face boundary fluxes. -/
theorem volume_surface_splitting {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {D1D A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hQ : Q = H * D) (hFirst : IsFirstDerivSBP H D)
    (hRR : ∀ j, IsSecondDerivSBP H d0 dN (fun i ↦ cRR i j)
      (D1D (fun i ↦ cRR i j)) (A1D (fun i ↦ cRR i j)))
    (hSS : ∀ i, IsSecondDerivSBP H d0 dN (fun j ↦ cSS i j)
      (D1D (fun j ↦ cSS i j)) (A1D (fun j ↦ cSS i j))) :
    (H ⊗ₖ H) * (-derivRR D1D cRR - derivRS D cRS - derivSR D cSR - derivSS D1D cSS) =
      stiffRR H A1D cRR + stiffRS Q cRS + stiffSR Q cSR + stiffSS H A1D cSS -
        ∑ k : Fin 4, (faceExtract N k)ᵀ * bndDerivOp H Q d0 dN cRR cSS cRS cSR k := by
  have hSum : ∑ k : Fin 4, (faceExtract N k)ᵀ * bndDerivOp H Q d0 dN cRR cSS cRS cSR k =
      -(((H * sliceS cRR 0) ⊗ₖ Matrix.vecMulVec (eZero N) d0) +
        ((sliceS cRS 0 * Q) ⊗ₖ Matrix.vecMulVec (eZero N) (eZero N))) +
      (((H * sliceS cRR (Fin.last N)) ⊗ₖ Matrix.vecMulVec (eLast N) dN) +
        ((sliceS cRS (Fin.last N) * Q) ⊗ₖ Matrix.vecMulVec (eLast N) (eLast N))) +
      (-(Matrix.vecMulVec (eZero N) d0 ⊗ₖ (H * sliceR cSS 0)) -
        (Matrix.vecMulVec (eZero N) (eZero N) ⊗ₖ (sliceR cSR 0 * Q))) +
      ((Matrix.vecMulVec (eLast N) dN ⊗ₖ (H * sliceR cSS (Fin.last N))) +
        (Matrix.vecMulVec (eLast N) (eLast N) ⊗ₖ (sliceR cSR (Fin.last N) * Q))) := by
    rw [Fin.sum_univ_four]
    simp only [faceExtract_zero, faceExtract_one, faceExtract_two, faceExtract_three,
      bndDerivOp_zero, bndDerivOp_one, bndDerivOp_two, bndDerivOp_three,
      Matrix.mul_sub, Matrix.mul_add, Matrix.mul_neg,
      kronRightRow_transpose_mul, kronLeftRow_transpose_mul, Matrix.transpose_one, Matrix.one_mul]
    abel
  simp only [Matrix.mul_sub, Matrix.mul_neg]
  rw [kronecker_mul_derivRR cRR hRR, kronecker_mul_derivSS cSS hSS,
    kronecker_mul_derivRS cRS hH hQ hFirst, kronecker_mul_derivSR cSR hH hQ hFirst, hSum]
  abel

/-- Rectangular two-dimensional diagonal norm matrix $H_s \otimes H_r$ is positive definite
when both 1D diagonal norm weight vectors are strictly positive. -/
theorem posDef_kronecker_diagonal {Ns Nr : ℕ} {hWs : Fin (Ns + 1) → ℝ} {hWr : Fin (Nr + 1) → ℝ}
    (hs : ∀ j, 0 < hWs j) (hr : ∀ i, 0 < hWr i) :
    (Matrix.diagonal hWs ⊗ₖ Matrix.diagonal hWr).PosDef := by
  rw [Matrix.diagonal_kronecker_diagonal]
  exact Matrix.PosDef.diagonal fun p ↦ mul_pos (hs p.1) (hr p.2)

/-- Rectangular Kronecker SBP identity in the $r$-direction on `Fin (Ns + 1) × Fin (Nr + 1)`. -/
theorem rect_kronecker_sbp_r {Ns Nr : ℕ}
    {Hs : Matrix (Fin (Ns + 1)) (Fin (Ns + 1)) ℝ}
    {Hr Dr : Matrix (Fin (Nr + 1)) (Fin (Nr + 1)) ℝ} (hHs : Hs.IsSymm) :
    (Hs ⊗ₖ Hr) * ((1 : Matrix (Fin (Ns + 1)) (Fin (Ns + 1)) ℝ) ⊗ₖ Dr) +
      ((Hs ⊗ₖ Hr) * ((1 : Matrix (Fin (Ns + 1)) (Fin (Ns + 1)) ℝ) ⊗ₖ Dr))ᵀ =
      Hs ⊗ₖ (Hr * Dr + (Hr * Dr)ᵀ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.kroneckerMap_transpose,
    hHs.eq, ← Matrix.kronecker_add]

/-- Rectangular Kronecker SBP identity in the $s$-direction on `Fin (Ns + 1) × Fin (Nr + 1)`. -/
theorem rect_kronecker_sbp_s {Ns Nr : ℕ}
    {Hs Ds : Matrix (Fin (Ns + 1)) (Fin (Ns + 1)) ℝ}
    {Hr : Matrix (Fin (Nr + 1)) (Fin (Nr + 1)) ℝ} (hHr : Hr.IsSymm) :
    (Hs ⊗ₖ Hr) * (Ds ⊗ₖ (1 : Matrix (Fin (Nr + 1)) (Fin (Nr + 1)) ℝ)) +
      ((Hs ⊗ₖ Hr) * (Ds ⊗ₖ (1 : Matrix (Fin (Nr + 1)) (Fin (Nr + 1)) ℝ)))ᵀ =
      (Hs * Ds + (Hs * Ds)ᵀ) ⊗ₖ Hr := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.kroneckerMap_transpose,
    hHr.eq, ← Matrix.add_kronecker]

/-! ### Borrowing Minimum Matrices and 1D-to-2D Lifting -/

/-- Boundary-stencil minimum diagonal matrix $\mathcal{C}_{rr}^{0:}$ near $r = 0$. -/
noncomputable def borrowMinR0 {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun j ↦
    (Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 ≤ l)).inf' ⟨0, by simp⟩ (fun k ↦ c k j)
theorem borrowMinR0_def {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    borrowMinR0 l c = Matrix.diagonal fun j ↦
      (Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 ≤ l)).inf' ⟨0, by simp⟩ (fun k ↦ c k j) := by
  rfl
@[simp, grind =] theorem borrowMinR0_apply {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (j₁ j₂ : Fin (N + 1)) :
    borrowMinR0 l c j₁ j₂ = if j₁ = j₂ then
      (Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 ≤ l)).inf' ⟨0, by simp⟩ (fun k ↦ c k j₁)
    else 0 := by simp [borrowMinR0, Matrix.diagonal_apply]

/-- Boundary-stencil minimum diagonal matrix $\mathcal{C}_{rr}^{N:}$ near $r = 1$. -/
noncomputable def borrowMinRN {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun j ↦
    (Finset.univ.filter (fun k : Fin (N + 1) ↦ N - l ≤ k.1)).inf'
      ⟨Fin.last N, by simp⟩ (fun k ↦ c k j)
theorem borrowMinRN_def {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    borrowMinRN l c = Matrix.diagonal fun j ↦
      (Finset.univ.filter (fun k : Fin (N + 1) ↦ N - l ≤ k.1)).inf'
        ⟨Fin.last N, by simp⟩ (fun k ↦ c k j) := by rfl
@[simp, grind =] theorem borrowMinRN_apply {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (j₁ j₂ : Fin (N + 1)) :
    borrowMinRN l c j₁ j₂ = if j₁ = j₂ then
      (Finset.univ.filter (fun k : Fin (N + 1) ↦ N - l ≤ k.1)).inf'
        ⟨Fin.last N, by simp⟩ (fun k ↦ c k j₁)
    else 0 := by simp [borrowMinRN, Matrix.diagonal_apply]

/-- Boundary-stencil minimum diagonal matrix $\mathcal{C}_{ss}^{:0}$ near $s = 0$. -/
noncomputable def borrowMinS0 {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun i ↦
    (Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 ≤ l)).inf' ⟨0, by simp⟩ (fun k ↦ c i k)
theorem borrowMinS0_def {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    borrowMinS0 l c = Matrix.diagonal fun i ↦
      (Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 ≤ l)).inf' ⟨0, by simp⟩ (fun k ↦ c i k) := by
  rfl
@[simp, grind =] theorem borrowMinS0_apply {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i₁ i₂ : Fin (N + 1)) :
    borrowMinS0 l c i₁ i₂ = if i₁ = i₂ then
      (Finset.univ.filter (fun k : Fin (N + 1) ↦ k.1 ≤ l)).inf' ⟨0, by simp⟩ (fun k ↦ c i₁ k)
    else 0 := by simp [borrowMinS0, Matrix.diagonal_apply]

/-- Boundary-stencil minimum diagonal matrix $\mathcal{C}_{ss}^{:N}$ near $s = 1$. -/
noncomputable def borrowMinSN {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun i ↦
    (Finset.univ.filter (fun k : Fin (N + 1) ↦ N - l ≤ k.1)).inf'
      ⟨Fin.last N, by simp⟩ (fun k ↦ c i k)
theorem borrowMinSN_def {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    borrowMinSN l c = Matrix.diagonal fun i ↦
      (Finset.univ.filter (fun k : Fin (N + 1) ↦ N - l ≤ k.1)).inf'
        ⟨Fin.last N, by simp⟩ (fun k ↦ c i k) := by rfl
@[simp, grind =] theorem borrowMinSN_apply {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i₁ i₂ : Fin (N + 1)) :
    borrowMinSN l c i₁ i₂ = if i₁ = i₂ then
      (Finset.univ.filter (fun k : Fin (N + 1) ↦ N - l ≤ k.1)).inf'
        ⟨Fin.last N, by simp⟩ (fun k ↦ c i₁ k)
    else 0 := by simp [borrowMinSN, Matrix.diagonal_apply]

private theorem borrowMinS0_eq_R0_swap {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    borrowMinS0 l c = borrowMinR0 l (Function.swap c) := rfl
private theorem borrowMinSN_eq_RN_swap {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    borrowMinSN l c = borrowMinRN l (Function.swap c) := rfl

theorem borrowMinR0_diag_pos {N : ℕ} (l : ℕ) {c : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hc : ∀ i j, 0 < c i j) (j : Fin (N + 1)) : 0 < borrowMinR0 l c j j := by
  dsimp only [borrowMinR0]; rw [Matrix.diagonal_apply_eq]
  exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ hc k j

theorem borrowMinRN_diag_pos {N : ℕ} (l : ℕ) {c : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hc : ∀ i j, 0 < c i j) (j : Fin (N + 1)) : 0 < borrowMinRN l c j j := by
  dsimp only [borrowMinRN]; rw [Matrix.diagonal_apply_eq]
  exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ hc k j

theorem borrowMinS0_diag_pos {N : ℕ} (l : ℕ) {c : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hc : ∀ i j, 0 < c i j) (i : Fin (N + 1)) : 0 < borrowMinS0 l c i i :=
  borrowMinR0_diag_pos l (fun a b ↦ hc b a) i

theorem borrowMinSN_diag_pos {N : ℕ} (l : ℕ) {c : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hc : ∀ i j, 0 < c i j) (i : Fin (N + 1)) : 0 < borrowMinSN l c i i :=
  borrowMinRN_diag_pos l (fun a b ↦ hc b a) i

theorem borrowMinR0_posDef {N : ℕ} (l : ℕ) {c : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hc : ∀ i j, 0 < c i j) : (borrowMinR0 l c).PosDef :=
  Matrix.PosDef.diagonal fun j ↦ by simpa [borrowMinR0] using borrowMinR0_diag_pos l hc j

theorem borrowMinRN_posDef {N : ℕ} (l : ℕ) {c : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hc : ∀ i j, 0 < c i j) : (borrowMinRN l c).PosDef :=
  Matrix.PosDef.diagonal fun j ↦ by simpa [borrowMinRN] using borrowMinRN_diag_pos l hc j

theorem borrowMinS0_posDef {N : ℕ} (l : ℕ) {c : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hc : ∀ i j, 0 < c i j) : (borrowMinS0 l c).PosDef :=
  borrowMinR0_posDef l (fun a b ↦ hc b a)

theorem borrowMinSN_posDef {N : ℕ} (l : ℕ) {c : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hc : ∀ i j, 0 < c i j) : (borrowMinSN l c).PosDef :=
  borrowMinRN_posDef l (fun a b ↦ hc b a)

theorem borrowMinR0_diag_le_zero {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) : borrowMinR0 l c j j ≤ c 0 j := by
  dsimp only [borrowMinR0]; rw [Matrix.diagonal_apply_eq]
  exact Finset.inf'_le (fun k ↦ c k j) (by simp)

theorem borrowMinRN_diag_le_last {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) : borrowMinRN l c j j ≤ c (Fin.last N) j := by
  dsimp only [borrowMinRN]; rw [Matrix.diagonal_apply_eq]
  exact Finset.inf'_le (fun k ↦ c k j) (by simp)

theorem borrowMinS0_diag_le_zero {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : borrowMinS0 l c i i ≤ c i 0 :=
  borrowMinR0_diag_le_zero l (Function.swap c) i

theorem borrowMinSN_diag_le_last {N : ℕ} (l : ℕ) (c : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : borrowMinSN l c i i ≤ c i (Fin.last N) :=
  borrowMinRN_diag_le_last l (Function.swap c) i

private theorem posSemidef_vecMulVec_kronecker {m n : Type*} [Finite m] [Finite n]
    (w : m → ℝ) {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (Matrix.vecMulVec w w ⊗ₖ M).PosSemidef := by
  cases nonempty_fintype m; cases nonempty_fintype n
  let _ : DecidableEq n := Classical.decEq n
  rw [← kronLeftRow_one_transpose_mul_mul, ← conjTranspose_real]
  exact hM.conjTranspose_mul_mul_same _

/-- Lifting 1D positive semidefiniteness of $A^{(c)}$ to 2D `stiffRR` and `stiffSS`. -/
theorem stiffRR_posSemidef {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hw : ∀ j, 0 ≤ hW j) (hA : ∀ j, (A1D (fun i ↦ cRR i j)).PosSemidef) :
    (stiffRR (Matrix.diagonal hW) A1D cRR).PosSemidef := by
  rw [stiffRR_diagonal]; refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  rw [Matrix.smul_kronecker]; exact (posSemidef_vecMulVec_kronecker _ (hA j)).smul (hw j)

theorem stiffSS_posSemidef {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cSS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hw : ∀ i, 0 ≤ hW i) (hA : ∀ i, (A1D (fun j ↦ cSS i j)).PosSemidef) :
    (stiffSS (Matrix.diagonal hW) A1D cSS).PosSemidef := by
  rw [← swap2D_stiffRR, swap2D_posSemidef_iff]; exact stiffRR_posSemidef hw hA

/-- Lifting 1D constant-mode nullspace to 2D `stiffRR`, `stiffSS`, `stiffRS`, `stiffSR`, and
`bndDerivOp`. -/
theorem stiffRR_mulVec_ones2D {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hNull : ∀ j, A1D (fun i ↦ cRR i j) *ᵥ ones1D N = 0) :
    stiffRR H A1D cRR *ᵥ ones2D N = 0 := by
  rw [stiffRR_eq_kronLeftRow_sum, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec]
  have hzero (j : Fin (N + 1)) :
      ((kronLeftRow (Pi.single j (1 : ℝ)) (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))ᵀ *
        A1D (fun i ↦ cRR i j) *
        kronLeftRow (Pi.single j (1 : ℝ)) (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) *ᵥ
        ones2D N = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : kronLeftRow (Pi.single j (1 : ℝ)) (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) *ᵥ
        ones2D N = ones1D N := by ext i; rw [kronLeftRow_mulVec]; simp
    rw [h1, hNull j, Matrix.mulVec_zero]
  simp_rw [hzero]; simp

theorem stiffSS_mulVec_ones2D {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cSS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hNull : ∀ i, A1D (fun j ↦ cSS i j) *ᵥ ones1D N = 0) :
    stiffSS H A1D cSS *ᵥ ones2D N = 0 := by
  ext ⟨j, i⟩
  have hij := congrFun (stiffRR_mulVec_ones2D H (cRR := Function.swap cSS) hNull) (i, j)
  simp only [Matrix.mulVec, dotProduct, ones2D_apply, mul_one, Pi.zero_apply] at hij ⊢
  rw [← swap2D_stiffRR]
  dsimp only [swap2D, Matrix.submatrix_apply, Prod.swap_prod_mk]
  exact ((Equiv.prodComm _ _).sum_comp fun q ↦
    stiffRR H A1D (Function.swap cSS) (i, j) q).trans hij

theorem stiffRS_mulVec_ones2D {N : ℕ} {Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (hQ : Q *ᵥ ones1D N = 0) :
    stiffRS Q cRS *ᵥ ones2D N = 0 := by
  have h1 : (Q ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) *ᵥ ones2D N = 0 := by
    ext ⟨j, i⟩; simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
      ones2D_apply, mul_one, ← Finset.univ_product_univ, Finset.sum_product, Pi.zero_apply]
    have hj := congrFun hQ j; simpa [Matrix.mulVec, dotProduct, ones1D] using hj
  rw [stiffRS_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]; simp

theorem stiffSR_mulVec_ones2D {N : ℕ} {Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (hQ : Q *ᵥ ones1D N = 0) :
    stiffSR Q cSR *ᵥ ones2D N = 0 := by
  have h1 : ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Q) *ᵥ ones2D N = 0 := by
    ext ⟨j, i⟩; simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
      ones2D_apply, mul_one, ← Finset.univ_product_univ, Finset.sum_product, Pi.zero_apply]
    have hi := congrFun hQ i; simpa [Matrix.mulVec, dotProduct, ones1D] using hi
  rw [stiffSR_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]; simp

theorem bndDerivOp_mulVec_ones2D {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hd0 : d0 ⬝ᵥ ones1D N = 0) (hdN : dN ⬝ᵥ ones1D N = 0) (hQ : Q *ᵥ ones1D N = 0)
    (k : Fin 4) : bndDerivOp H Q d0 dN cRR cSS cRS cSR k *ᵥ ones2D N = 0 := by
  have hKR (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (w : Fin (N + 1) → ℝ) :
      kronRightRow M w *ᵥ ones2D N = (w ⬝ᵥ ones1D N) • (M *ᵥ ones1D N) := by
    rw [kronRightRow_mulVec]
    have hfun : (fun _ : Fin (N + 1) ↦ w ⬝ᵥ ones1D N) = (w ⬝ᵥ ones1D N) • ones1D N := by
      ext; simp [ones1D]
    change M *ᵥ (fun _ ↦ w ⬝ᵥ ones1D N) = _; rw [hfun, Matrix.mulVec_smul]
  have hKL (w : Fin (N + 1) → ℝ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
      kronLeftRow w M *ᵥ ones2D N = (w ⬝ᵥ ones1D N) • (M *ᵥ ones1D N) := by
    ext i; rw [kronLeftRow_mulVec]; simp [← ones1D_def, dotProduct, Finset.sum_mul]
  fin_cases k <;> dsimp
  · simp [bndDerivOp_zero, Matrix.sub_mulVec, Matrix.neg_mulVec, hKR, hd0, ← Matrix.mulVec_mulVec,
      hQ]
  · simp [bndDerivOp_one, Matrix.add_mulVec, hKR, hdN, ← Matrix.mulVec_mulVec, hQ]
  · simp [bndDerivOp_two, Matrix.sub_mulVec, Matrix.neg_mulVec, hKL, hd0, ← Matrix.mulVec_mulVec,
      hQ]
  · simp [bndDerivOp_three, Matrix.add_mulVec, hKL, hdN, ← Matrix.mulVec_mulVec, hQ]

/-- Lifting 1D compatibility to the 2D remainder matrices $\mathbf{R}_{rr}^{(c_{rr})}$ and
$\mathbf{R}_{ss}^{(c_{ss})}$. -/
theorem stiffRR_remainder_posSemidef {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ j, 0 ≤ hW j)
    (hRem : ∀ j,
      (A1D (fun i ↦ cRR i j) - Dᵀ * Matrix.diagonal (fun i ↦ cRR i j) * H * D).PosSemidef) :
    (stiffRR H A1D cRR -
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Dᵀ) * gridDiag2D cRR * (H ⊗ₖ H) *
        ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ D)).PosSemidef := by
  subst hH
  have hSecond : ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Dᵀ) * gridDiag2D cRR *
      (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW) *
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ D) = ∑ j : Fin (N + 1),
        (hW j • Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ))) ⊗ₖ
          (Dᵀ * Matrix.diagonal (fun i ↦ cRR i j) * Matrix.diagonal hW * D) := by
    rw [gridDiag2D_eq_sum_sliceR, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, sliceR_def, vecMulVec_single_mul_diagonal]
  rw [stiffRR_diagonal, hSecond, ← Finset.sum_sub_distrib]
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  rw [← kronecker_sub, Matrix.smul_kronecker]
  exact (posSemidef_vecMulVec_kronecker _ (hRem j)).smul (hw j)

theorem stiffSS_remainder_posSemidef {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cSS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 ≤ hW i)
    (hRem : ∀ i,
      (A1D (fun j ↦ cSS i j) - Dᵀ * Matrix.diagonal (fun j ↦ cSS i j) * H * D).PosSemidef) :
    (stiffSS H A1D cSS -
      (Dᵀ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) * gridDiag2D cSS * (H ⊗ₖ H) *
        (D ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))).PosSemidef := by
  have h := swap2D_posSemidef_iff.mpr
    (stiffRR_remainder_posSemidef (cRR := Function.swap cSS) hH hw hRem)
  simpa only [swap2D_sub, swap2D_stiffRR, swap2D_mul, swap2D_kronecker, swap2D_gridDiag2D,
    swap_swap] using h

/-- Lifting 1D coefficient additivity of $A^{(c)}$ to 2D `stiffRR` and `stiffSS`. -/
theorem stiffRR_add {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hAdd : ∀ c₁ c₂, A1D (c₁ + c₂) = A1D c₁ + A1D c₂)
    (c₁ c₂ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffRR H A1D (c₁ + c₂) = stiffRR H A1D c₁ + stiffRR H A1D c₂ := by
  ext p q
  have hSlice : (fun i ↦ (c₁ + c₂) i q.1) = (fun i ↦ c₁ i q.1) + (fun i ↦ c₂ i q.1) := rfl
  rw [stiffRR_apply, hSlice, hAdd]; simp [stiffRR_apply, mul_add]

theorem stiffRR_sub_add_cancel {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hAdd : ∀ c₁ c₂, A1D (c₁ + c₂) = A1D c₁ + A1D c₂)
    (c δ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffRR H A1D c = stiffRR H A1D (c - δ) + stiffRR H A1D δ := by
  rw [← stiffRR_add H hAdd, sub_add_cancel]

theorem stiffSS_add {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hAdd : ∀ c₁ c₂, A1D (c₁ + c₂) = A1D c₁ + A1D c₂)
    (c₁ c₂ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffSS H A1D (c₁ + c₂) = stiffSS H A1D c₁ + stiffSS H A1D c₂ := by
  rw [← swap2D_stiffRR, swap_add, stiffRR_add H hAdd, swap2D_add, swap2D_stiffRR, swap2D_stiffRR]

theorem stiffSS_sub_add_cancel {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hAdd : ∀ c₁ c₂, A1D (c₁ + c₂) = A1D c₁ + A1D c₂)
    (c δ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    stiffSS H A1D c = stiffSS H A1D (c - δ) + stiffSS H A1D δ := by
  rw [← stiffSS_add H hAdd, sub_add_cancel]

private theorem borrow_kronRight_sum {N : ℕ} (α : ℝ) (hW w : Fin (N + 1) → ℝ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (hM : M = Matrix.diagonal fun j ↦ M j j) :
    α • ((kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) w)ᵀ *
      (Matrix.diagonal hW * M) *
      kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) w) =
    ∑ j : Fin (N + 1),
      (hW j • Matrix.vecMulVec (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ))) ⊗ₖ
        ((α * M j j) • Matrix.vecMulVec w w) := by
  conv_lhs => rhs; lhs; rhs; rhs; rw [hM]
  rw [kronRightRow_one_transpose_mul_mul, Matrix.diagonal_mul_diagonal,
    ← sum_smul_vecMulVec_single, sum_kronecker, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul]
  ring_nf

/-- Lifting 1D boundary-derivative borrowing to 2D `stiffRR` and `stiffSS`. -/
theorem stiffRR_borrowing_posSemidef {N : ℕ} {l : ℕ} {h β : ℝ}
    {hW d0 dN : Fin (N + 1) → ℝ} {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ j, 0 ≤ hW j)
    (hBorrow : ∀ j,
      (A1D (fun i ↦ cRR i j) -
        (h * β * borrowMinR0 l cRR j j) • Matrix.vecMulVec d0 d0 -
        (h * β * borrowMinRN l cRR j j) • Matrix.vecMulVec dN dN).PosSemidef) :
    (stiffRR H A1D cRR -
      (h * β) • ((kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d0)ᵀ *
        (H * borrowMinR0 l cRR) *
        kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d0) -
      (h * β) • ((kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) dN)ᵀ *
        (H * borrowMinRN l cRR) *
        kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) dN)).PosSemidef := by
  subst hH
  have hD0 : borrowMinR0 l cRR = Matrix.diagonal fun j ↦ borrowMinR0 l cRR j j := by
    ext j₁ j₂; simp [borrowMinR0_apply, Matrix.diagonal_apply]
  have hDN : borrowMinRN l cRR = Matrix.diagonal fun j ↦ borrowMinRN l cRR j j := by
    ext j₁ j₂; simp [borrowMinRN_apply, Matrix.diagonal_apply]
  rw [stiffRR_diagonal, borrow_kronRight_sum _ _ _ _ hD0, borrow_kronRight_sum _ _ _ _ hDN,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  rw [← kronecker_sub, ← kronecker_sub, Matrix.smul_kronecker]
  exact (posSemidef_vecMulVec_kronecker _ (hBorrow j)).smul (hw j)

theorem stiffSS_borrowing_posSemidef {N : ℕ} {l : ℕ} {h β : ℝ}
    {hW d0 dN : Fin (N + 1) → ℝ} {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cSS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 ≤ hW i)
    (hBorrow : ∀ i,
      (A1D (fun j ↦ cSS i j) -
        (h * β * borrowMinS0 l cSS i i) • Matrix.vecMulVec d0 d0 -
        (h * β * borrowMinSN l cSS i i) • Matrix.vecMulVec dN dN).PosSemidef) :
    (stiffSS H A1D cSS -
      (h * β) • ((kronLeftRow d0 (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))ᵀ *
        (H * borrowMinS0 l cSS) *
        kronLeftRow d0 (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) -
      (h * β) • ((kronLeftRow dN (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))ᵀ *
        (H * borrowMinSN l cSS) *
        kronLeftRow dN (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))).PosSemidef := by
  have h := swap2D_posSemidef_iff.mpr
    (stiffRR_borrowing_posSemidef (cRR := Function.swap cSS) hH hw hBorrow)
  simpa only [swap2D_sub, swap2D_smul, swap2D_stiffRR, kronRightRow_one_transpose_mul_mul,
    kronLeftRow_one_transpose_mul_mul, swap2D_kronecker, borrowMinS0_eq_R0_swap,
    borrowMinSN_eq_RN_swap] using h

end Papers.arxiv_2002_00116
