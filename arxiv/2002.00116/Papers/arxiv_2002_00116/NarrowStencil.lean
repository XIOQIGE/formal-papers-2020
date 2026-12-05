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

public import Papers.arxiv_2002_00116.CurvilinearModel
public import Papers.arxiv_2002_00116.Operators

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Second-Order Strand–Mattsson Narrow-Stencil Summation-by-Parts Operator

This module constructs and verifies the concrete second-order diagonal-norm first-derivative
summation-by-parts (SBP) operator of Strand (1994) and the compatible narrow-stencil
variable-coefficient second-derivative SBP operator of Mattsson (2012) on the three-point closed
grid `Fin 3` (`N = 2`, grid spacing $h = 1 / 2$), together with Virta–Mattsson (2014) boundary
borrowing at $l = 2$, $\beta = 4 / 11$, nullspace and positive-semidefiniteness properties of
compatible stiffness and remainder matrices, and a smooth non-Cartesian curvilinear coordinate
transformation with spatially varying anisotropic diffusivity on `Fin 3 × Fin 3`.

## Main Definitions and Results

* **Second-order Strand first-derivative operator** (`strandStep2`, `strandWeights2`,
  `strandNorm2`, `strandDiff2`, `strandBndD0`, `strandBndDN`): positivity of quadrature weights,
  first-derivative SBP property (`isFirstDerivSBP_strand2`), exact one-dimensional constant
  nullspace (`strandDiff2_mulVec_eq_zero_iff`), and boundary stencil orthogonality to constants.
* **Second-order Mattsson narrow-stencil variable-coefficient operator** (`mattssonStiff2`,
  `mattssonDeriv2`): coefficient linearity (`mattssonStiff2_add`, `mattssonStiff2_zero`), constant
  nullspace (`mattssonStiff2_mulVec_ones1D`), explicit rank-one remainder formula
  (`mattssonRemainder2_eq`), second-derivative SBP and compatibility
  (`isSecondDerivSBP_mattsson2`, `isCompatibleSBP_mattsson2`), strict non-vanishing of the
  narrow-stencil remainder (`mattssonRemainder2_ne_zero`), and 1D/2D boundary-derivative
  borrowing with parameters `table1Order2L = 2` and `table1Order2Beta = 4 / 11`.
* **Semidefiniteness vs. strict definiteness on constant modes**: on `Fin 3` with unit diffusivity
  $c \equiv 1$, both the narrow-stencil Mattsson operator and the wide-stencil repeated
  first-derivative operator satisfy `IsCompatibleSBP`, whereas neither their stiffness matrices
  nor their remainder matrices are strictly positive definite because constant grid vectors lie in
  their nullspaces.
* **Curvilinear shear coordinate map and anisotropic diffusivity grid** (`shearMap`,
  `shearMapInv`, `shearJacPhi`, `shearJacPsi`, `physDiffGrid`, `curvCRR`, `curvCSS`, `curvCRS`):
  exact diffeomorphic invertibility, Fréchet derivatives, metric invertibility, grid ellipticity
  (`isEllipticGridCoeff_curv`), and non-constant non-diagonal transformed coefficients
  (`curvCRS_nonconst_nonzero`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2002_00116

open scoped Matrix Kronecker

/-! ## 1. Second-Order Strand First-Derivative Operator on `Fin 3` (`N = 2`, `h = 1 / 2`) -/

/-- Grid spacing $h = 1 / 2$ for the three-point closed grid `Fin 3` (`N = 2`) on $[0, 1]$. -/
noncomputable def strandStep2 : ℝ := 1 / 2
theorem strandStep2_def : strandStep2 = 1 / 2 := by rfl
@[simp, grind =] theorem strandStep2_eq : strandStep2 = (2 : ℝ)⁻¹ := by norm_num [strandStep2_def]
theorem strandStep2_pos : 0 < strandStep2 := by rw [strandStep2_def]; norm_num

/-- Trapezoidal quadrature weights $h \cdot [1/2, 1, 1/2]^T = [1/4, 1/2, 1/4]^T$ for the
second-order Strand SBP norm on `Fin 3`. -/
noncomputable def strandWeights2 : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
theorem strandWeights2_def : strandWeights2 = ![1 / 4, 1 / 2, 1 / 4] := by rfl
@[simp, grind =] theorem strandWeights2_zero : strandWeights2 0 = (4 : ℝ)⁻¹ := by
  norm_num [strandWeights2_def]
@[simp, grind =] theorem strandWeights2_one : strandWeights2 1 = (2 : ℝ)⁻¹ := by
  norm_num [strandWeights2_def]
@[simp, grind =] theorem strandWeights2_two : strandWeights2 2 = (4 : ℝ)⁻¹ := by
  norm_num [strandWeights2_def]

theorem strandWeights2_pos : ∀ i : Fin 3, 0 < strandWeights2 i := by
  intro i; fin_cases i <;> norm_num [strandWeights2_def]

theorem strandWeights2_nonneg : ∀ i : Fin 3, 0 ≤ strandWeights2 i :=
  fun i ↦ (strandWeights2_pos i).le

theorem strandWeights2_ne_zero : ∀ i : Fin 3, strandWeights2 i ≠ 0 :=
  fun i ↦ (strandWeights2_pos i).ne'

/-- Diagonal quadrature norm matrix $H = \mathrm{diag}(1/4, 1/2, 1/4)$ on `Fin 3`. -/
noncomputable def strandNorm2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal strandWeights2
theorem strandNorm2_def : strandNorm2 = Matrix.diagonal strandWeights2 := by rfl
@[simp, grind =] theorem strandNorm2_apply (i j : Fin 3) :
    strandNorm2 i j = if i = j then strandWeights2 i else 0 := by
  rw [strandNorm2_def, Matrix.diagonal_apply]
@[simp, grind =] theorem strandNorm2_transpose : strandNorm2ᵀ = strandNorm2 := by
  rw [strandNorm2_def, Matrix.diagonal_transpose]

theorem strandNorm2_isSymm : strandNorm2.IsSymm := strandNorm2_transpose
theorem strandNorm2_posDef : strandNorm2.PosDef := by
  rw [strandNorm2_def]; exact Matrix.PosDef.diagonal strandWeights2_pos

/-- Second-order Strand first-derivative matrix $D_r$ on `Fin 3` ($h = 1 / 2$), combining the
interior central difference $[-1, 0, 1]$ with one-sided boundary differences $[-2, 2, 0]$ and
$[0, -2, 2]$. -/
def strandDiff2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-2, 2, 0], ![-1, 0, 1], ![0, -2, 2]]
theorem strandDiff2_def :
    strandDiff2 = Matrix.of ![![-2, 2, 0], ![-1, 0, 1], ![0, -2, 2]] := by rfl
@[simp, grind =] theorem strandDiff2_apply (i j : Fin 3) :
    strandDiff2 i j = (![![-2, 2, 0], ![-1, 0, 1], ![0, -2, 2]] : Fin 3 → Fin 3 → ℝ) i j := by
  rfl

/-- Left-boundary first-derivative stencil $d_0 = [-2, 2, 0]^T$ on `Fin 3` ($h = 1 / 2$). -/
def strandBndD0 : Fin 3 → ℝ := ![-2, 2, 0]
theorem strandBndD0_def : strandBndD0 = ![-2, 2, 0] := by rfl
@[simp, grind =] theorem strandBndD0_zero : strandBndD0 0 = -2 := by rfl
@[simp, grind =] theorem strandBndD0_one : strandBndD0 1 = 2 := by rfl
@[simp, grind =] theorem strandBndD0_two : strandBndD0 2 = 0 := by rfl

/-- Right-boundary first-derivative stencil $d_N = [0, -2, 2]^T$ on `Fin 3` ($h = 1 / 2$). -/
def strandBndDN : Fin 3 → ℝ := ![0, -2, 2]
theorem strandBndDN_def : strandBndDN = ![0, -2, 2] := by rfl
@[simp, grind =] theorem strandBndDN_zero : strandBndDN 0 = 0 := by rfl
@[simp, grind =] theorem strandBndDN_one : strandBndDN 1 = -2 := by rfl
@[simp, grind =] theorem strandBndDN_two : strandBndDN 2 = 2 := by rfl

theorem strandDiff2_transpose_mulVec_eZero : strandDiff2ᵀ *ᵥ eZero 2 = strandBndD0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, strandDiff2_def, strandBndD0_def]

theorem strandDiff2_transpose_mulVec_eLast : strandDiff2ᵀ *ᵥ eLast 2 = strandBndDN := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, strandDiff2_def, strandBndDN_def, Fin.last]

/-- The second-order Strand pair `(strandNorm2, strandDiff2)` satisfies the one-dimensional
first-derivative summation-by-parts property on `Fin 3`. -/
theorem isFirstDerivSBP_strand2 : IsFirstDerivSBP strandNorm2 strandDiff2 := by
  rw [isFirstDerivSBP_iff_matrix]
  refine ⟨strandNorm2_posDef, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.last] <;> norm_num

/-- Exact constant-function nullspace characterization for `strandDiff2`:
$D_r v = 0$ if and only if $v$ is a scalar multiple of the constant vector `ones1D 2`. -/
theorem strandDiff2_mulVec_eq_zero_iff (v : Fin 3 → ℝ) :
    strandDiff2 *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • ones1D 2 := by
  constructor
  · intro hv
    have h0 : -2 * v 0 + 2 * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hv 0
    have h2 : -2 * v 1 + 2 * v 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hv 2
    exact ⟨v 0, by ext i; fin_cases i <;> simp [ones1D_apply] <;> linarith⟩
  · rintro ⟨c, rfl⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ones1D_apply]

@[simp] theorem strandDiff2_mulVec_ones1D : strandDiff2 *ᵥ ones1D 2 = 0 :=
  (strandDiff2_mulVec_eq_zero_iff (ones1D 2)).mpr ⟨1, (one_smul ℝ _).symm⟩

@[simp] theorem strandStiff2_mulVec_ones1D : (strandNorm2 * strandDiff2) *ᵥ ones1D 2 = 0 := by
  rw [← Matrix.mulVec_mulVec, strandDiff2_mulVec_ones1D, Matrix.mulVec_zero]

@[simp] theorem strandBndD0_dot_ones1D : strandBndD0 ⬝ᵥ ones1D 2 = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

@[simp] theorem strandBndDN_dot_ones1D : strandBndDN ⬝ᵥ ones1D 2 = 0 := by
  simp [dotProduct, Fin.sum_univ_three]

/-! ## 2. Second-Order Mattsson Narrow-Stencil Variable-Coefficient Operator on `Fin 3` -/

private theorem posSemidef_vecMulVec_self {n : Type*} [Finite n] (w : n → ℝ) :
    (Matrix.vecMulVec w w).PosSemidef := by
  cases nonempty_fintype n
  have hHerm : (Matrix.vecMulVec w w).IsHermitian := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  rw [star_trivial]
  simp only [Matrix.vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, dotProduct_comm w x]
  exact mul_self_nonneg (x ⬝ᵥ w)

/-- Second-order Mattsson (2012) narrow-stencil variable-coefficient stiffness matrix $A^{(c)}$ on
`Fin 3` ($h = 1 / 2$), formed from half-point averages $(c_0 + c_1) / 2$ and $(c_1 + c_2) / 2$. -/
noncomputable def mattssonStiff2 (c : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((c 0 + c 1) / 4) • Matrix.vecMulVec strandBndD0 strandBndD0 +
    ((c 1 + c 2) / 4) • Matrix.vecMulVec strandBndDN strandBndDN

theorem mattssonStiff2_def :
    mattssonStiff2 = fun c : Fin 3 → ℝ ↦
      ((c 0 + c 1) / 4) • Matrix.vecMulVec strandBndD0 strandBndD0 +
        ((c 1 + c 2) / 4) • Matrix.vecMulVec strandBndDN strandBndDN := by rfl

theorem mattssonStiff2_eq (c : Fin 3 → ℝ) :
    mattssonStiff2 c =
      ((c 0 + c 1) / 4) • Matrix.vecMulVec strandBndD0 strandBndD0 +
        ((c 1 + c 2) / 4) • Matrix.vecMulVec strandBndDN strandBndDN := by rfl

@[simp, grind =] theorem mattssonStiff2_apply (c : Fin 3 → ℝ) (i j : Fin 3) :
    mattssonStiff2 c i j =
      (c 0 + c 1) / 4 * (strandBndD0 i * strandBndD0 j) +
        (c 1 + c 2) / 4 * (strandBndDN i * strandBndDN j) := by
  simp [mattssonStiff2_eq, Matrix.vecMulVec_apply]

/-- Second-order Mattsson (2012) narrow-stencil variable-coefficient second-derivative operator
$D_{rr}^{(c)} = H^{-1} (-A^{(c)} + c_2 e_2 d_N^T - c_0 e_0 d_0^T)$ on `Fin 3`. -/
noncomputable def mattssonDeriv2 (c : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i ↦ (strandWeights2 i)⁻¹) *
    (-mattssonStiff2 c + c 2 • Matrix.vecMulVec (eLast 2) strandBndDN -
      c 0 • Matrix.vecMulVec (eZero 2) strandBndD0)

theorem mattssonDeriv2_def :
    mattssonDeriv2 = fun c : Fin 3 → ℝ ↦
      Matrix.diagonal (fun i ↦ (strandWeights2 i)⁻¹) *
        (-mattssonStiff2 c + c 2 • Matrix.vecMulVec (eLast 2) strandBndDN -
          c 0 • Matrix.vecMulVec (eZero 2) strandBndD0) := by rfl

theorem mattssonDeriv2_eq (c : Fin 3 → ℝ) :
    mattssonDeriv2 c =
      Matrix.diagonal (fun i ↦ (strandWeights2 i)⁻¹) *
        (-mattssonStiff2 c + c 2 • Matrix.vecMulVec (eLast 2) strandBndDN -
          c 0 • Matrix.vecMulVec (eZero 2) strandBndD0) := by rfl

@[simp, grind =] theorem mattssonDeriv2_apply (c : Fin 3 → ℝ) (i j : Fin 3) :
    mattssonDeriv2 c i j =
      (strandWeights2 i)⁻¹ *
        (-((c 0 + c 1) / 4 * (strandBndD0 i * strandBndD0 j) +
            (c 1 + c 2) / 4 * (strandBndDN i * strandBndDN j)) +
          c 2 * (if i = Fin.last 2 then strandBndDN j else 0) -
          c 0 * (if i = 0 then strandBndD0 j else 0)) := by
  rw [mattssonDeriv2_eq, Matrix.diagonal_mul]; simp [Matrix.vecMulVec_apply]

theorem mattssonStiff2_isSymm (c : Fin 3 → ℝ) : (mattssonStiff2 c).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, mattssonStiff2_apply]; ring

theorem mattssonStiff2_add (c₁ c₂ : Fin 3 → ℝ) :
    mattssonStiff2 (c₁ + c₂) = mattssonStiff2 c₁ + mattssonStiff2 c₂ := by
  ext i j; simp only [mattssonStiff2_apply, Pi.add_apply, Matrix.add_apply]; ring

@[simp] theorem mattssonStiff2_zero : mattssonStiff2 0 = 0 := by
  ext i j; simp [mattssonStiff2_apply]

theorem mattssonStiff2_smul (α : ℝ) (c : Fin 3 → ℝ) :
    mattssonStiff2 (α • c) = α • mattssonStiff2 c := by
  ext i j; simp only [mattssonStiff2_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem mattssonStiff2_sub (c₁ c₂ : Fin 3 → ℝ) :
    mattssonStiff2 (c₁ - c₂) = mattssonStiff2 c₁ - mattssonStiff2 c₂ := by
  ext i j; simp only [mattssonStiff2_apply, Pi.sub_apply, Matrix.sub_apply]; ring

@[simp] theorem mattssonStiff2_mulVec_ones1D (c : Fin 3 → ℝ) :
    mattssonStiff2 c *ᵥ ones1D 2 = 0 := by
  rw [mattssonStiff2_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, strandBndD0_dot_ones1D,
    strandBndDN_dot_ones1D]
  simp

theorem mattssonStiff2_posSemidef {c : Fin 3 → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (mattssonStiff2 c).PosSemidef := by
  rw [mattssonStiff2_eq]
  exact ((posSemidef_vecMulVec_self strandBndD0).smul (by linarith [hc 0, hc 1])).add
    ((posSemidef_vecMulVec_self strandBndDN).smul (by linarith [hc 1, hc 2]))

theorem strandNorm2_mul_mattssonDeriv2 (c : Fin 3 → ℝ) :
    strandNorm2 * mattssonDeriv2 c =
      -mattssonStiff2 c + c (Fin.last 2) • Matrix.vecMulVec (eLast 2) strandBndDN -
        c 0 • Matrix.vecMulVec (eZero 2) strandBndD0 := by
  rw [strandNorm2_def, mattssonDeriv2_eq, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have hInv : (Matrix.diagonal fun i : Fin 3 ↦ strandWeights2 i * (strandWeights2 i)⁻¹) = 1 := by
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact mul_inv_cancel₀ (strandWeights2_ne_zero i)
    · rfl
  rw [hInv, Matrix.one_mul]; rfl

/-- Explicit rank-one remainder formula for the second-order Mattsson narrow-stencil operator:
$A^{(c)} - D_r^T \mathrm{diag}(c) H D_r = \frac{c_1}{8} [-2, 4, -2]^T [-2, 4, -2]$. -/
theorem mattssonRemainder2_eq (c : Fin 3 → ℝ) :
    mattssonStiff2 c - strandDiff2ᵀ * Matrix.diagonal c * strandNorm2 * strandDiff2 =
      (c 1 / 8) • Matrix.vecMulVec ![-2, 4, -2] ![-2, 4, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem mattssonRemainder2_posSemidef {c : Fin 3 → ℝ} (hc1 : 0 ≤ c 1) :
    (mattssonStiff2 c -
      strandDiff2ᵀ * Matrix.diagonal c * strandNorm2 * strandDiff2).PosSemidef := by
  rw [mattssonRemainder2_eq]
  exact (posSemidef_vecMulVec_self ![-2, 4, -2]).smul (by linarith)

/-- For any nonnegative coefficient vector $c$, `(mattssonDeriv2 c, mattssonStiff2 c)` is a
one-dimensional variable-coefficient second-derivative SBP operator with norm `strandNorm2`. -/
theorem isSecondDerivSBP_mattsson2 {c : Fin 3 → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsSecondDerivSBP strandNorm2 strandBndD0 strandBndDN c (mattssonDeriv2 c)
      (mattssonStiff2 c) := by
  rw [isSecondDerivSBP_iff]
  exact ⟨mattssonStiff2_posSemidef hc, strandNorm2_mul_mattssonDeriv2 c⟩

/-- For any nonnegative coefficient vector $c$, `(mattssonDeriv2 c, mattssonStiff2 c)` is
compatible with `(strandNorm2, strandDiff2)`. -/
theorem isCompatibleSBP_mattsson2 {c : Fin 3 → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsCompatibleSBP strandNorm2 strandDiff2 strandBndD0 strandBndDN c (mattssonDeriv2 c)
      (mattssonStiff2 c) := by
  rw [isCompatibleSBP_iff]
  exact ⟨isFirstDerivSBP_strand2, isSecondDerivSBP_mattsson2 hc,
    mattssonRemainder2_posSemidef (hc 1)⟩

/-- Whenever $c_1 > 0$, the narrow-stencil remainder matrix
$R^{(c)} = A^{(c)} - D_r^T \mathrm{diag}(c) H D_r$ is strictly nonzero, distinguishing
`mattssonDeriv2` from the wide-stencil repeated first-derivative operator. -/
theorem mattssonRemainder2_ne_zero {c : Fin 3 → ℝ} (hc1 : 0 < c 1) :
    mattssonStiff2 c - strandDiff2ᵀ * Matrix.diagonal c * strandNorm2 * strandDiff2 ≠ 0 := by
  intro hZero
  have h11 := congr_fun (congr_fun hZero 1) 1
  rw [mattssonRemainder2_eq] at h11
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, smul_eq_mul,
    Matrix.cons_val_one, Matrix.cons_val_zero] at h11
  linarith

theorem stiffRR_mattsson2_mulVec_ones2D (cRR : Fin 3 → Fin 3 → ℝ) :
    stiffRR strandNorm2 mattssonStiff2 cRR *ᵥ ones2D 2 = 0 :=
  stiffRR_mulVec_ones2D strandNorm2 (fun j ↦ mattssonStiff2_mulVec_ones1D (fun i ↦ cRR i j))

theorem stiffSS_mattsson2_mulVec_ones2D (cSS : Fin 3 → Fin 3 → ℝ) :
    stiffSS strandNorm2 mattssonStiff2 cSS *ᵥ ones2D 2 = 0 :=
  stiffSS_mulVec_ones2D strandNorm2 (fun i ↦ mattssonStiff2_mulVec_ones1D (fun j ↦ cSS i j))

theorem stiffRR_mattsson2_remainder_posSemidef {cRR : Fin 3 → Fin 3 → ℝ}
    (hc : ∀ i j, 0 ≤ cRR i j) :
    (stiffRR strandNorm2 mattssonStiff2 cRR -
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ strandDiff2ᵀ) * gridDiag2D cRR *
        (strandNorm2 ⊗ₖ strandNorm2) *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ strandDiff2)).PosSemidef :=
  stiffRR_remainder_posSemidef strandNorm2_def strandWeights2_nonneg
    (fun j ↦ mattssonRemainder2_posSemidef (hc 1 j))

theorem stiffSS_mattsson2_remainder_posSemidef {cSS : Fin 3 → Fin 3 → ℝ}
    (hc : ∀ i j, 0 ≤ cSS i j) :
    (stiffSS strandNorm2 mattssonStiff2 cSS -
      (strandDiff2ᵀ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) * gridDiag2D cSS *
        (strandNorm2 ⊗ₖ strandNorm2) *
        (strandDiff2 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosSemidef :=
  stiffSS_remainder_posSemidef strandNorm2_def strandWeights2_nonneg
    (fun i ↦ mattssonRemainder2_posSemidef (hc i 1))

/-- Borrowing stencil width parameter $l = 2$ for the second-order narrow-stencil SBP scheme. -/
def table1Order2L : ℕ := 2
theorem table1Order2L_def : table1Order2L = 2 := by rfl
@[simp, grind =] theorem table1Order2L_eq : table1Order2L = 2 := by rfl

/-- Exact Virta–Mattsson (2014) borrowing constant $\beta = 4 / 11$ ($0.\overline{36}$) for the
second-order narrow-stencil SBP operator. -/
noncomputable def table1Order2Beta : ℝ := 4 / 11
theorem table1Order2Beta_def : table1Order2Beta = 4 / 11 := by rfl
@[simp, grind =] theorem table1Order2Beta_eq : table1Order2Beta = 4 / 11 := by rfl
theorem table1Order2Beta_pos : 0 < table1Order2Beta := by rw [table1Order2Beta_def]; norm_num

private theorem mattssonStiff2_borrow_posSemidef_aux {c : Fin 3 → ℝ} {m0 mN : ℝ}
    (hc1 : 0 ≤ c 1) (hm0_nonneg : 0 ≤ m0) (hm0_0 : m0 ≤ c 0)
    (hmN_nonneg : 0 ≤ mN) (hmN_2 : mN ≤ c 2) :
    (mattssonStiff2 c -
      (strandStep2 * table1Order2Beta * m0) • Matrix.vecMulVec strandBndD0 strandBndD0 -
      (strandStep2 * table1Order2Beta * mN) •
        Matrix.vecMulVec strandBndDN strandBndDN).PosSemidef := by
  have hRewrite :
      mattssonStiff2 c -
        (strandStep2 * table1Order2Beta * m0) • Matrix.vecMulVec strandBndD0 strandBndD0 -
        (strandStep2 * table1Order2Beta * mN) • Matrix.vecMulVec strandBndDN strandBndDN =
      ((c 0 + c 1) / 4 - strandStep2 * table1Order2Beta * m0) •
        Matrix.vecMulVec strandBndD0 strandBndD0 +
      ((c 1 + c 2) / 4 - strandStep2 * table1Order2Beta * mN) •
        Matrix.vecMulVec strandBndDN strandBndDN := by
    rw [mattssonStiff2_eq]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hRewrite]
  have hCoeff0 : 0 ≤ (c 0 + c 1) / 4 - strandStep2 * table1Order2Beta * m0 := by
    rw [strandStep2_def, table1Order2Beta_def]; linarith [hc1, hm0_nonneg, hm0_0]
  have hCoeffN : 0 ≤ (c 1 + c 2) / 4 - strandStep2 * table1Order2Beta * mN := by
    rw [strandStep2_def, table1Order2Beta_def]; linarith [hc1, hmN_nonneg, hmN_2]
  exact ((posSemidef_vecMulVec_self strandBndD0).smul hCoeff0).add
    ((posSemidef_vecMulVec_self strandBndDN).smul hCoeffN)

/-- One-dimensional $r$-slice boundary-derivative borrowing inequality on `Fin 3` with
`l = table1Order2L` ($2$), `h = strandStep2` ($1/2$), and `β = table1Order2Beta` ($4/11$). -/
theorem mattssonStiff2_borrowR_posSemidef {cRR : Fin 3 → Fin 3 → ℝ}
    (hc : ∀ i j, 0 ≤ cRR i j) (j : Fin 3) :
    (mattssonStiff2 (fun i ↦ cRR i j) -
      (strandStep2 * table1Order2Beta * borrowMinR0 table1Order2L cRR j j) •
        Matrix.vecMulVec strandBndD0 strandBndD0 -
      (strandStep2 * table1Order2Beta * borrowMinRN table1Order2L cRR j j) •
        Matrix.vecMulVec strandBndDN strandBndDN).PosSemidef := by
  apply mattssonStiff2_borrow_posSemidef_aux (hc 1 j)
  · simp only [borrowMinR0_apply, ↓reduceIte]; exact Finset.le_inf' _ _ fun k _ ↦ hc k j
  · exact borrowMinR0_diag_le_zero table1Order2L cRR j
  · simp only [borrowMinRN_apply, ↓reduceIte]; exact Finset.le_inf' _ _ fun k _ ↦ hc k j
  · exact borrowMinRN_diag_le_last table1Order2L cRR j

/-- One-dimensional $s$-slice boundary-derivative borrowing inequality on `Fin 3` with
`l = table1Order2L` ($2$), `h = strandStep2` ($1/2$), and `β = table1Order2Beta` ($4/11$). -/
theorem mattssonStiff2_borrowS_posSemidef {cSS : Fin 3 → Fin 3 → ℝ}
    (hc : ∀ i j, 0 ≤ cSS i j) (i : Fin 3) :
    (mattssonStiff2 (fun j ↦ cSS i j) -
      (strandStep2 * table1Order2Beta * borrowMinS0 table1Order2L cSS i i) •
        Matrix.vecMulVec strandBndD0 strandBndD0 -
      (strandStep2 * table1Order2Beta * borrowMinSN table1Order2L cSS i i) •
        Matrix.vecMulVec strandBndDN strandBndDN).PosSemidef := by
  apply mattssonStiff2_borrow_posSemidef_aux (hc i 1)
  · simp only [borrowMinS0_apply, ↓reduceIte]; exact Finset.le_inf' _ _ fun k _ ↦ hc i k
  · exact borrowMinS0_diag_le_zero table1Order2L cSS i
  · simp only [borrowMinSN_apply, ↓reduceIte]; exact Finset.le_inf' _ _ fun k _ ↦ hc i k
  · exact borrowMinSN_diag_le_last table1Order2L cSS i

/-- Two-dimensional $rr$-stiffness borrowing positive semidefiniteness for `mattssonStiff2` on
`Fin 3 × Fin 3` with $l = 2$, $h = 1 / 2$, and $\beta = 4 / 11$. -/
theorem stiffRR_mattsson2_borrowing_posSemidef {cRR : Fin 3 → Fin 3 → ℝ}
    (hc : ∀ i j, 0 ≤ cRR i j) :
    (stiffRR strandNorm2 mattssonStiff2 cRR -
      (strandStep2 * table1Order2Beta) •
        ((kronRightRow (1 : Matrix (Fin 3) (Fin 3) ℝ) strandBndD0)ᵀ *
          (strandNorm2 * borrowMinR0 table1Order2L cRR) *
          kronRightRow (1 : Matrix (Fin 3) (Fin 3) ℝ) strandBndD0) -
      (strandStep2 * table1Order2Beta) •
        ((kronRightRow (1 : Matrix (Fin 3) (Fin 3) ℝ) strandBndDN)ᵀ *
          (strandNorm2 * borrowMinRN table1Order2L cRR) *
          kronRightRow (1 : Matrix (Fin 3) (Fin 3) ℝ) strandBndDN)).PosSemidef :=
  stiffRR_borrowing_posSemidef strandNorm2_def strandWeights2_nonneg
    (mattssonStiff2_borrowR_posSemidef hc)

/-- Two-dimensional $ss$-stiffness borrowing positive semidefiniteness for `mattssonStiff2` on
`Fin 3 × Fin 3` with $l = 2$, $h = 1 / 2$, and $\beta = 4 / 11$. -/
theorem stiffSS_mattsson2_borrowing_posSemidef {cSS : Fin 3 → Fin 3 → ℝ}
    (hc : ∀ i j, 0 ≤ cSS i j) :
    (stiffSS strandNorm2 mattssonStiff2 cSS -
      (strandStep2 * table1Order2Beta) •
        ((kronLeftRow strandBndD0 (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ *
          (strandNorm2 * borrowMinS0 table1Order2L cSS) *
          kronLeftRow strandBndD0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) -
      (strandStep2 * table1Order2Beta) •
        ((kronLeftRow strandBndDN (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ *
          (strandNorm2 * borrowMinSN table1Order2L cSS) *
          kronLeftRow strandBndDN (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosSemidef :=
  stiffSS_borrowing_posSemidef strandNorm2_def strandWeights2_nonneg
    (mattssonStiff2_borrowS_posSemidef hc)

/-! ## 3. Positive Semidefiniteness vs. Strict Positive Definiteness of Stiffness and Remainder -/

private theorem ones1D_two_ne_zero : ones1D 2 ≠ 0 := by
  intro h; have h0 := congr_fun h 0; simp [ones1D_apply] at h0

private theorem not_posDef_of_mulVec_ones1D_eq_zero {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hNull : M *ᵥ ones1D 2 = 0) : ¬ M.PosDef := by
  intro hPD
  have hPos := hPD.dotProduct_mulVec_pos ones1D_two_ne_zero
  rw [hNull, dotProduct_zero] at hPos
  exact lt_irrefl 0 hPos

theorem not_posDef_mattssonStiff2 (c : Fin 3 → ℝ) : ¬ (mattssonStiff2 c).PosDef :=
  not_posDef_of_mulVec_ones1D_eq_zero (mattssonStiff2_mulVec_ones1D c)

theorem not_posDef_mattssonRemainder2 (c : Fin 3 → ℝ) :
    ¬ (mattssonStiff2 c -
        strandDiff2ᵀ * Matrix.diagonal c * strandNorm2 * strandDiff2).PosDef := by
  apply not_posDef_of_mulVec_ones1D_eq_zero
  rw [mattssonRemainder2_eq, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  have hDot : (![-2, 4, -2] : Fin 3 → ℝ) ⬝ᵥ ones1D 2 = 0 := by
    norm_num [dotProduct, Fin.sum_univ_three]
  simp [hDot]

/-- On `Fin 3` with strictly positive constant coefficient $c \equiv 1$, the narrow-stencil
Mattsson operator is compatible with `strandDiff2`, yet neither its stiffness matrix
`mattssonStiff2 (fun _ ↦ 1)` nor its remainder matrix is strictly positive definite. -/
theorem mattsson2_unitCoeff_compatible_not_posDef :
    (∀ i : Fin 3, 0 < (fun _ : Fin 3 ↦ (1 : ℝ)) i) ∧
      IsCompatibleSBP strandNorm2 strandDiff2 strandBndD0 strandBndDN
        (fun _ ↦ 1) (mattssonDeriv2 (fun _ ↦ 1)) (mattssonStiff2 (fun _ ↦ 1)) ∧
      ¬ (mattssonStiff2 (fun _ ↦ 1)).PosDef ∧
      ¬ (mattssonStiff2 (fun _ ↦ 1) -
          strandDiff2ᵀ * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) *
            strandNorm2 * strandDiff2).PosDef :=
  ⟨fun _ ↦ one_pos, isCompatibleSBP_mattsson2 (fun _ ↦ zero_le_one),
    not_posDef_mattssonStiff2 _, not_posDef_mattssonRemainder2 _⟩

/-- On `Fin 3` with strictly positive constant coefficient $c \equiv 1$, the wide-stencil
repeated first-derivative operator $D_r \mathrm{diag}(c) D_r$ is compatible with `strandDiff2`
and has zero remainder matrix, yet neither the zero remainder matrix nor its stiffness matrix
$D_r^T \mathrm{diag}(c) H D_r$ is strictly positive definite. -/
theorem wideStencil_strand2_unitCoeff_compatible_not_posDef :
    (∀ i : Fin 3, 0 < (fun _ : Fin 3 ↦ (1 : ℝ)) i) ∧
      IsCompatibleSBP strandNorm2 strandDiff2 strandBndD0 strandBndDN
        (fun _ ↦ 1)
        (strandDiff2 * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) * strandDiff2)
        (strandDiff2ᵀ * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) *
          strandNorm2 * strandDiff2) ∧
      ¬ (0 : Matrix (Fin 3) (Fin 3) ℝ).PosDef ∧
      ¬ (strandDiff2ᵀ * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) *
          strandNorm2 * strandDiff2).PosDef := by
  have hFirst : IsFirstDerivSBP (Matrix.diagonal strandWeights2) strandDiff2 := by
    rw [← strandNorm2_def]; exact isFirstDerivSBP_strand2
  have hWide := (isCompatibleSBP_wideStencil hFirst (c := fun _ : Fin 3 ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one)).1
  rw [← strandNorm2_def, strandDiff2_transpose_mulVec_eZero,
    strandDiff2_transpose_mulVec_eLast] at hWide
  refine ⟨fun _ ↦ one_pos, hWide, ?_, ?_⟩
  · exact not_posDef_of_mulVec_ones1D_eq_zero (Matrix.zero_mulVec _)
  · apply not_posDef_of_mulVec_ones1D_eq_zero
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, strandDiff2_mulVec_ones1D,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-! ## 4. Non-Cartesian Curvilinear Map and Variable Anisotropic Diffusivity Grid on `Fin 3` -/

/-- Smooth non-Cartesian shear diffeomorphism $\varphi(r, s) = (r + s / 4, s)$ from reference
coordinates to physical coordinates in $\mathbb{R}^2$. -/
noncomputable def shearMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 0 + (1 / 4 : ℝ) * p 1, p 1]
theorem shearMap_def :
    shearMap = fun p : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![p 0 + (1 / 4 : ℝ) * p 1, p 1] := by rfl
@[simp, grind =] theorem shearMap_zero (p : EuclideanSpace ℝ (Fin 2)) :
    shearMap p 0 = p 0 + (4 : ℝ)⁻¹ * p 1 := by simp [shearMap_def]
@[simp, grind =] theorem shearMap_one (p : EuclideanSpace ℝ (Fin 2)) :
    shearMap p 1 = p 1 := by simp [shearMap_def]

/-- Inverse shear diffeomorphism $\psi(x, y) = (x - y / 4, y)$ from physical coordinates to
reference coordinates in $\mathbb{R}^2$. -/
noncomputable def shearMapInv (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![q 0 - (1 / 4 : ℝ) * q 1, q 1]
theorem shearMapInv_def :
    shearMapInv = fun q : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![q 0 - (1 / 4 : ℝ) * q 1, q 1] := by rfl
@[simp, grind =] theorem shearMapInv_zero (q : EuclideanSpace ℝ (Fin 2)) :
    shearMapInv q 0 = q 0 - (4 : ℝ)⁻¹ * q 1 := by simp [shearMapInv_def]
@[simp, grind =] theorem shearMapInv_one (q : EuclideanSpace ℝ (Fin 2)) :
    shearMapInv q 1 = q 1 := by simp [shearMapInv_def]

@[simp] theorem shearMapInv_shearMap (p : EuclideanSpace ℝ (Fin 2)) :
    shearMapInv (shearMap p) = p := by ext i; fin_cases i <;> simp

@[simp] theorem shearMap_shearMapInv (q : EuclideanSpace ℝ (Fin 2)) :
    shearMap (shearMapInv q) = q := by ext i; fin_cases i <;> simp

/-- Forward Jacobian matrix $J_\varphi = \begin{bmatrix} 1 & 1/4 \\ 0 & 1 \end{bmatrix}$ of
`shearMap`. -/
noncomputable def shearJacPhi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 4], ![0, 1]]
theorem shearJacPhi_def : shearJacPhi = Matrix.of ![![1, 1 / 4], ![0, 1]] := by rfl
@[simp, grind =] theorem shearJacPhi_zero_zero : shearJacPhi 0 0 = 1 := by rfl
@[simp, grind =] theorem shearJacPhi_zero_one : shearJacPhi 0 1 = (4 : ℝ)⁻¹ := by
  norm_num [shearJacPhi_def]
@[simp, grind =] theorem shearJacPhi_one_zero : shearJacPhi 1 0 = 0 := by rfl
@[simp, grind =] theorem shearJacPhi_one_one : shearJacPhi 1 1 = 1 := by rfl

/-- Inverse Jacobian matrix $J_\psi = \begin{bmatrix} 1 & -1/4 \\ 0 & 1 \end{bmatrix}$ of
`shearMapInv`. -/
noncomputable def shearJacPsi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -(1 / 4)], ![0, 1]]
theorem shearJacPsi_def : shearJacPsi = Matrix.of ![![1, -(1 / 4)], ![0, 1]] := by rfl
@[simp, grind =] theorem shearJacPsi_zero_zero : shearJacPsi 0 0 = 1 := by rfl
@[simp, grind =] theorem shearJacPsi_zero_one : shearJacPsi 0 1 = -(4 : ℝ)⁻¹ := by
  norm_num [shearJacPsi_def]
@[simp, grind =] theorem shearJacPsi_one_zero : shearJacPsi 1 0 = 0 := by rfl
@[simp, grind =] theorem shearJacPsi_one_one : shearJacPsi 1 1 = 1 := by rfl

/-- Continuous linear map realizing `shearMap` and serving as its Fréchet derivative at every
point of $\mathbb{R}^2$. -/
noncomputable def shearCLMPhi : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    ((1 / 4 : ℝ) • EuclideanSpace.proj (1 : Fin 2)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)
theorem shearCLMPhi_def :
    shearCLMPhi =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        ((1 / 4 : ℝ) • EuclideanSpace.proj (1 : Fin 2)).smulRight
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by rfl
@[simp, grind =] theorem shearCLMPhi_apply (p : EuclideanSpace ℝ (Fin 2)) :
    shearCLMPhi p = shearMap p := by
  ext i; fin_cases i <;> simp [shearCLMPhi_def, EuclideanSpace.basisFun_apply]

/-- Continuous linear map realizing `shearMapInv` and serving as its Fréchet derivative at every
point of $\mathbb{R}^2$. -/
noncomputable def shearCLMPsi : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
    ((1 / 4 : ℝ) • EuclideanSpace.proj (1 : Fin 2)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)
theorem shearCLMPsi_def :
    shearCLMPsi =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        ((1 / 4 : ℝ) • EuclideanSpace.proj (1 : Fin 2)).smulRight
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by rfl
@[simp, grind =] theorem shearCLMPsi_apply (q : EuclideanSpace ℝ (Fin 2)) :
    shearCLMPsi q = shearMapInv q := by
  ext i; fin_cases i <;> simp [shearCLMPsi_def, EuclideanSpace.basisFun_apply]

theorem hasFDerivAt_shearMap (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt shearMap shearCLMPhi p := by
  have hEq : shearMap = ⇑shearCLMPhi := funext fun x ↦ (shearCLMPhi_apply x).symm
  rw [hEq]; exact shearCLMPhi.hasFDerivAt

theorem hasFDerivAt_shearMapInv (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt shearMapInv shearCLMPsi q := by
  have hEq : shearMapInv = ⇑shearCLMPsi := funext fun x ↦ (shearCLMPsi_apply x).symm
  rw [hEq]; exact shearCLMPsi.hasFDerivAt

@[simp] theorem euclidJacobianMatrix_shearCLMPhi :
    euclidJacobianMatrix shearCLMPhi = shearJacPhi := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [euclidJacobianMatrix_apply, EuclideanSpace.basisFun_apply]

@[simp] theorem euclidJacobianMatrix_shearCLMPsi :
    euclidJacobianMatrix shearCLMPsi = shearJacPsi := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [euclidJacobianMatrix_apply, EuclideanSpace.basisFun_apply]

@[simp] theorem shearJacPhi_det : shearJacPhi.det = 1 := by rw [Matrix.det_fin_two]; norm_num
theorem shearJacPhi_det_pos : 0 < shearJacPhi.det := by rw [shearJacPhi_det]; exact one_pos

@[simp] theorem shearJacPsi_mul_shearJacPhi : shearJacPsi * shearJacPhi = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem shearJacPhi_mul_shearJacPsi : shearJacPhi * shearJacPsi = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem isUnit_shearJacPsi : IsUnit shearJacPsi :=
  ⟨⟨shearJacPsi, shearJacPhi, shearJacPsi_mul_shearJacPhi, shearJacPhi_mul_shearJacPsi⟩, rfl⟩

/-- Spatially varying anisotropic physical diffusivity tensor
$\mathbf{b}(r_i, s_j) = \begin{bmatrix} 2 + i/2 & 1/4 \\ 1/4 & 3 + j/2 \end{bmatrix}$ on the
two-dimensional grid `Fin 3 × Fin 3`. -/
noncomputable def physDiffGrid (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  symMatrix2x2 (2 + (i.1 : ℝ) / 2) (3 + (j.1 : ℝ) / 2) (1 / 4)
theorem physDiffGrid_def :
    physDiffGrid = fun i j : Fin 3 ↦
      symMatrix2x2 (2 + (i.1 : ℝ) / 2) (3 + (j.1 : ℝ) / 2) (1 / 4) := by rfl
@[simp, grind =] theorem physDiffGrid_apply (i j : Fin 3) :
    physDiffGrid i j = symMatrix2x2 (2 + (i.1 : ℝ) / 2) (3 + (j.1 : ℝ) / 2) (4 : ℝ)⁻¹ := by
  norm_num [physDiffGrid_def]

theorem physDiffGrid_isSymm (i j : Fin 3) : (physDiffGrid i j).IsSymm := by
  rw [physDiffGrid_apply]; exact symMatrix2x2_isSymm _ _ _

theorem physDiffGrid_posDef (i j : Fin 3) : (physDiffGrid i j).PosDef := by
  rw [physDiffGrid_apply, symMatrix2x2_posDef_iff, isEllipticPointCoeff_iff]
  have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
  have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-- Transformed reference-space $rr$-diffusivity grid function $c_{rr}^{ij}$ on `Fin 3 × Fin 3`
induced by `shearMap` and `physDiffGrid`. -/
noncomputable def curvCRR (i j : Fin 3) : ℝ :=
  transformedDiffusivity shearJacPhi.det shearJacPsi (physDiffGrid i j) 0 0
theorem curvCRR_def :
    curvCRR = fun i j : Fin 3 ↦
      transformedDiffusivity shearJacPhi.det shearJacPsi (physDiffGrid i j) 0 0 := by rfl
theorem curvCRR_eq (i j : Fin 3) :
    curvCRR i j =
      transformedDiffusivity shearJacPhi.det shearJacPsi (physDiffGrid i j) 0 0 := by rfl
@[simp, grind =] theorem curvCRR_apply (i j : Fin 3) :
    curvCRR i j = 33 / 16 + (i.1 : ℝ) / 2 + (j.1 : ℝ) / 32 := by
  rw [curvCRR_eq, transformedDiffusivity_zero_zero _ _ (physDiffGrid_isSymm i j)]
  simp only [shearJacPhi_det, shearJacPsi_zero_zero, shearJacPsi_zero_one, physDiffGrid_apply,
    symMatrix2x2_zero_zero, symMatrix2x2_zero_one, symMatrix2x2_one_one]
  ring

/-- Transformed reference-space $ss$-diffusivity grid function $c_{ss}^{ij}$ on `Fin 3 × Fin 3`
induced by `shearMap` and `physDiffGrid`. -/
noncomputable def curvCSS (i j : Fin 3) : ℝ :=
  transformedDiffusivity shearJacPhi.det shearJacPsi (physDiffGrid i j) 1 1
theorem curvCSS_def :
    curvCSS = fun i j : Fin 3 ↦
      transformedDiffusivity shearJacPhi.det shearJacPsi (physDiffGrid i j) 1 1 := by rfl
theorem curvCSS_eq (i j : Fin 3) :
    curvCSS i j =
      transformedDiffusivity shearJacPhi.det shearJacPsi (physDiffGrid i j) 1 1 := by rfl
@[simp, grind =] theorem curvCSS_apply (i j : Fin 3) :
    curvCSS i j = 3 + (j.1 : ℝ) / 2 := by
  rw [curvCSS_eq, transformedDiffusivity_one_one _ _ (physDiffGrid_isSymm i j)]
  simp only [shearJacPhi_det, shearJacPsi_one_zero, shearJacPsi_one_one, physDiffGrid_apply,
    symMatrix2x2_zero_zero, symMatrix2x2_zero_one, symMatrix2x2_one_one]
  ring

/-- Transformed reference-space mixed $rs$-diffusivity grid function $c_{rs}^{ij}$ on
`Fin 3 × Fin 3` induced by `shearMap` and `physDiffGrid`. -/
noncomputable def curvCRS (i j : Fin 3) : ℝ :=
  transformedDiffusivity shearJacPhi.det shearJacPsi (physDiffGrid i j) 0 1
theorem curvCRS_def :
    curvCRS = fun i j : Fin 3 ↦
      transformedDiffusivity shearJacPhi.det shearJacPsi (physDiffGrid i j) 0 1 := by rfl
theorem curvCRS_eq (i j : Fin 3) :
    curvCRS i j =
      transformedDiffusivity shearJacPhi.det shearJacPsi (physDiffGrid i j) 0 1 := by rfl
@[simp, grind =] theorem curvCRS_apply (i j : Fin 3) :
    curvCRS i j = -(2 : ℝ)⁻¹ - (j.1 : ℝ) / 8 := by
  rw [curvCRS_eq, transformedDiffusivity_zero_one _ _ (physDiffGrid_isSymm i j)]
  simp only [shearJacPhi_det, shearJacPsi_zero_zero, shearJacPsi_zero_one, shearJacPsi_one_zero,
    shearJacPsi_one_one, physDiffGrid_apply, symMatrix2x2_zero_zero, symMatrix2x2_zero_one,
    symMatrix2x2_one_one]
  ring

theorem curvCSR_eq_curvCRS (i j : Fin 3) :
    transformedDiffusivity shearJacPhi.det shearJacPsi (physDiffGrid i j) 1 0 =
      curvCRS i j := by
  rw [curvCRS_eq, transformedDiffusivity_one_zero _ _ (physDiffGrid_isSymm i j),
    transformedDiffusivity_zero_one _ _ (physDiffGrid_isSymm i j)]

/-- The curvilinear transformed diffusivity grid `(curvCRR, curvCSS, curvCRS)` satisfies
pointwise ellipticity at every node of `Fin 3 × Fin 3`. -/
theorem isEllipticGridCoeff_curv : IsEllipticGridCoeff curvCRR curvCSS curvCRS := by
  rw [isEllipticGridCoeff_iff]; intro i j
  rw [curvCRR_eq, curvCSS_eq, curvCRS_eq]
  exact isEllipticPointCoeff_transformedDiffusivity shearJacPhi_det_pos
    (physDiffGrid_posDef i j) isUnit_shearJacPsi

theorem curvCRR_pos (i j : Fin 3) : 0 < curvCRR i j :=
  ((isEllipticPointCoeff_iff _ _ _).mp ((isEllipticGridCoeff_iff _ _ _).mp
    isEllipticGridCoeff_curv i j)).1

theorem curvCSS_pos (i j : Fin 3) : 0 < curvCSS i j :=
  ((isEllipticPointCoeff_iff _ _ _).mp ((isEllipticGridCoeff_iff _ _ _).mp
    isEllipticGridCoeff_curv i j)).2.1

theorem curvCRR_nonneg (i j : Fin 3) : 0 ≤ curvCRR i j := (curvCRR_pos i j).le
theorem curvCSS_nonneg (i j : Fin 3) : 0 ≤ curvCSS i j := (curvCSS_pos i j).le

/-- The curvilinear transformed diffusivity grid has strictly nonzero mixed derivative
coefficients and genuinely spatially varying diagonal coefficients on `Fin 3 × Fin 3`. -/
theorem curvCRS_nonconst_nonzero : curvCRS 0 0 ≠ 0 ∧ curvCRR 0 0 ≠ curvCRR 2 0 := by
  simp only [curvCRS_apply, curvCRR_apply]; norm_num

end Papers.arxiv_2002_00116
