module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemima M. Tabeart, Sarah L. Dance, Amos S.
   Lawless, Nancy K. Nichols, Joanne A. Waller, "New bounds on the condition number of the
   Hessian of the preconditioned variational data assimilation problem", arXiv:2010.08416,
   https://arxiv.org/abs/2010.08416. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.NumericalAnalysis.FiniteElement.DualPrimal
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky

/-!
# Definitions for Preconditioned Variational Data Assimilation

This module formalizes Section 2.1 and Definition 1 of Tabeart et al., "New bounds on the
condition number of the Hessian of the preconditioned variational data assimilation problem"
(`arXiv:2010.08416`):

- Covariance–correlation factorization `B = Σ_B B̃ Σ_B` and canonical positive-definite correlation
  matrices (`IsCorrelationMatrix`, `covFromCorr`, `corrStdDev`, `corrPart`).
- Nonlinear 4D-Var model propagation (`forecastOrbit`) and full 4D-Var objective function
  (`costFn4DVar`).
- Linearised forward model (`forwardModel`), generalised observation operator (`genObsOp`),
  block-diagonal observation error covariance (`genObsCov`), stacked innovation vectors
  (`stackedVec`), and window observation count (`card_stacked_eq_sum`).
- Linearised incremental objective (`incCostFn`), unpreconditioned Hessian (`unprecondHessian`),
  control variable transform (CVT) preconditioned objective (`precondCostFn`), preconditioned
  Hessian (`precondHessian`), exact CVT equivalence (`precondCostFn_eq_incCostFn`), strict
  positive definiteness (`unprecondHessian_posDef`, `precondHessian_posDef`), and 3D-Var
  reduction (`precondHessian_threeDVar`).
- Spectral 2-norm condition number (`condNumber`) and its eigenvalue ratio characterization
  `κ(A) = λ_max(A) / λ_min(A)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Tabeart20PreconditioningResubCleanCopy.tex` (`arXiv:2010.08416`):
  - Section 2.1 (, eqs. `\eqref{eq:modelconstraint}`, `\eqref{eq:6:CostFn}`,
    `\eqref{eq:6:IncCostFn}`, `\eqref{eq:6:GenH}`, `\eqref{eq:Hessianunprecond}`,
    `\eqref{eq:6:PrecondCostFn}`, `\eqref{eq:6:Sh}`): covariance decomposition, 4D-Var /
    incremental / CVT preconditioned formulations, and Hessians.
  - Section 2.2 (, `\eqref{eq:condno}`): `condNumber`, `condNumber_def`,
    `condNumber_eq_maxEigenvalue_div_minEigenvalue`.

## Formalization Notes

None (the display dimension typo in `\eqref{eq:6:GenH}` and `\bfB^{-1/2}` typo in the
introduction `\eqref{eq:Hessian}` do not affect any formal statement here, where dimensions are
the canonical `(Σ i, Fin (pObs i)) × Fin N` and `CFC.sqrt B` matches `\eqref{eq:6:Sh}`).
-/

public section

namespace Papers.arxiv_2010_08416

open Matrix
open scoped MatrixOrder

/-! ### 1. Correlation–Covariance Decomposition -/

section CorrelationDecomposition

/-- A real square matrix `C` is a (strictly positive definite) correlation matrix if it is
positive definite and has unit entries along its diagonal. -/
def IsCorrelationMatrix {m : Type*} (C : Matrix m m ℝ) : Prop :=
  C.PosDef ∧ ∀ i : m, C i i = 1

@[simp]
theorem isCorrelationMatrix_iff {m : Type*} (C : Matrix m m ℝ) :
    IsCorrelationMatrix C ↔ C.PosDef ∧ ∀ i : m, C i i = 1 := by
  rfl

/-- Assemble a covariance matrix `Σ C Σ` from diagonal standard deviations `σ` and a
correlation matrix `C`. -/
def covFromCorr {m : Type*} [Fintype m] [DecidableEq m] (σ : m → ℝ) (C : Matrix m m ℝ) :
    Matrix m m ℝ :=
  Matrix.diagonal σ * C * Matrix.diagonal σ

theorem covFromCorr_def {m : Type*} [Fintype m] [DecidableEq m] (σ : m → ℝ)
    (C : Matrix m m ℝ) :
    covFromCorr σ C = Matrix.diagonal σ * C * Matrix.diagonal σ := by
  rfl

@[simp]
theorem covFromCorr_apply {m : Type*} [Fintype m] [DecidableEq m] (σ : m → ℝ)
    (C : Matrix m m ℝ) (i j : m) :
    covFromCorr σ C i j = σ i * C i j * σ j := by
  simp [covFromCorr]

/-- If `C` is positive definite and every standard deviation `σ i` is nonzero, then
`covFromCorr σ C` is positive definite. -/
theorem covFromCorr_posDef {m : Type*} [Fintype m] [DecidableEq m] {σ : m → ℝ}
    {C : Matrix m m ℝ} (hC : C.PosDef) (hσ : ∀ i : m, σ i ≠ 0) :
    (covFromCorr σ C).PosDef := by
  have hinj : Function.Injective (Matrix.diagonal σ).mulVec := fun x y hxy ↦ by
    ext i
    have hi := congr_fun hxy i
    simp only [mulVec_diagonal] at hi
    exact mul_left_cancel₀ (hσ i) hi
  have hsym : (Matrix.diagonal σ)ᴴ = Matrix.diagonal σ := by
    ext i j
    simp only [conjTranspose_apply, diagonal_apply, star_trivial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [covFromCorr_def]
  have h1 := hC.conjTranspose_mul_mul_same hinj
  rwa [hsym] at h1

/-- Diagonal standard deviations `σ i = √(B i i)` extracted from a covariance matrix `B`. -/
noncomputable def corrStdDev {m : Type*} (B : Matrix m m ℝ) (i : m) : ℝ :=
  Real.sqrt (B i i)

theorem corrStdDev_def {m : Type*} (B : Matrix m m ℝ) :
    corrStdDev B = fun i ↦ Real.sqrt (B i i) := by
  rfl

@[simp]
theorem corrStdDev_apply {m : Type*} (B : Matrix m m ℝ) (i : m) :
    corrStdDev B i = Real.sqrt (B i i) := by
  rfl

/-- Correlation factor `B̃ = Σ⁻¹ B Σ⁻¹` associated with a positive definite covariance matrix
`B`. -/
noncomputable def corrPart {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m ℝ) :
    Matrix m m ℝ :=
  Matrix.diagonal (fun i ↦ (corrStdDev B i)⁻¹) * B *
    Matrix.diagonal (fun i ↦ (corrStdDev B i)⁻¹)

theorem corrPart_def {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m ℝ) :
    corrPart B = Matrix.diagonal (fun i ↦ (corrStdDev B i)⁻¹) * B *
      Matrix.diagonal (fun i ↦ (corrStdDev B i)⁻¹) := by
  rfl

private lemma posDef_diag_pos {m : Type*} [Finite m] {B : Matrix m m ℝ} (hB : B.PosDef)
    (i : m) : 0 < B i i := by
  classical
  have _ := Fintype.ofFinite m
  let e : m → ℝ := Pi.single i 1
  have he : e ≠ 0 := fun h ↦ by simpa [e] using congr_fun h i
  have hpos := hB.dotProduct_mulVec_pos he
  simp only [e, dotProduct, mulVec, star_trivial, Pi.single_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpos
  exact hpos

/-- Every standard deviation `corrStdDev B i` of a positive definite matrix is positive. -/
theorem corrStdDev_pos {m : Type*} [Finite m] {B : Matrix m m ℝ} (hB : B.PosDef) (i : m) :
    0 < corrStdDev B i :=
  Real.sqrt_pos.mpr (posDef_diag_pos hB i)

/-- The correlation factor `corrPart B` of any positive definite covariance matrix is a
correlation matrix. -/
theorem isCorrelationMatrix_corrPart {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.PosDef) :
    IsCorrelationMatrix (corrPart B) := by
  have hinv_ne : ∀ i : m, (corrStdDev B i)⁻¹ ≠ 0 :=
    fun i ↦ inv_ne_zero (corrStdDev_pos hB i).ne'
  have hinj : Function.Injective (Matrix.diagonal fun i ↦ (corrStdDev B i)⁻¹).mulVec := by
    intro x y hxy
    ext i
    have hi := congr_fun hxy i
    simp only [mulVec_diagonal] at hi
    exact mul_left_cancel₀ (hinv_ne i) hi
  have hsym : (Matrix.diagonal fun i ↦ (corrStdDev B i)⁻¹)ᴴ =
      Matrix.diagonal (fun i ↦ (corrStdDev B i)⁻¹) := by
    ext i j
    simp only [conjTranspose_apply, diagonal_apply, star_trivial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [corrPart_def]
    have h1 := hB.conjTranspose_mul_mul_same hinj
    rwa [hsym] at h1
  · have hpos := posDef_diag_pos hB i
    simp only [corrPart_def, Matrix.mul_diagonal, Matrix.diagonal_mul, corrStdDev_apply]
    have hsq : Real.sqrt (B i i) * Real.sqrt (B i i) = B i i := Real.mul_self_sqrt hpos.le
    have hne : Real.sqrt (B i i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    calc (Real.sqrt (B i i))⁻¹ * B i i * (Real.sqrt (B i i))⁻¹
        = (Real.sqrt (B i i))⁻¹ * (Real.sqrt (B i i) * Real.sqrt (B i i)) *
            (Real.sqrt (B i i))⁻¹ := by rw [hsq]
      _ = 1 := by field_simp [hne]

/-- Exact reconstruction `covFromCorr (corrStdDev B) (corrPart B) = B` for positive definite
`B`. -/
theorem covFromCorr_corrPart {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.PosDef) :
    covFromCorr (corrStdDev B) (corrPart B) = B := by
  ext i j
  have hi : corrStdDev B i ≠ 0 := (corrStdDev_pos hB i).ne'
  have hj : corrStdDev B j ≠ 0 := (corrStdDev_pos hB j).ne'
  simp only [covFromCorr_apply, corrPart_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  field_simp [hi, hj]

end CorrelationDecomposition

/-! ### 2. 4D-Var Propagation, Objective Functions, and Hessians -/

section FourDVarFormulation

private def orbitNat {N n : ℕ} (M : Fin n → (Fin N → ℝ) → (Fin N → ℝ))
    (x₀ : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => x₀
  | k + 1 =>
    if hk : k < n then M ⟨k, hk⟩ (orbitNat M x₀ k) else orbitNat M x₀ k

/-- Nonlinear 4D-Var model state trajectory `x_i = M_{i-1}(x_{i-1})` over window `0..n`. -/
def forecastOrbit {N n : ℕ} (M : Fin n → (Fin N → ℝ) → (Fin N → ℝ))
    (x₀ : Fin N → ℝ) : Fin (n + 1) → (Fin N → ℝ) :=
  fun i ↦ orbitNat M x₀ i.1

@[simp]
theorem forecastOrbit_zero {N n : ℕ} (M : Fin n → (Fin N → ℝ) → (Fin N → ℝ))
    (x₀ : Fin N → ℝ) :
    forecastOrbit M x₀ 0 = x₀ := by
  rfl

@[simp]
theorem forecastOrbit_succ {N n : ℕ} (M : Fin n → (Fin N → ℝ) → (Fin N → ℝ))
    (x₀ : Fin N → ℝ) (i : Fin n) :
    forecastOrbit M x₀ i.succ = M i (forecastOrbit M x₀ i.castSucc) := by
  change orbitNat M x₀ (i.1 + 1) = M i (orbitNat M x₀ i.1)
  simp [orbitNat, i.isLt]

/-- Nonlinear 4D-Var variational objective function `J(x₀)`. -/
noncomputable def costFn4DVar {N n : ℕ} {pObs : Fin (n + 1) → ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ)
    (R : ∀ i : Fin (n + 1), Matrix (Fin (pObs i)) (Fin (pObs i)) ℝ)
    (M : Fin n → (Fin N → ℝ) → (Fin N → ℝ))
    (h : ∀ i : Fin (n + 1), (Fin N → ℝ) → (Fin (pObs i) → ℝ))
    (xB : Fin N → ℝ) (y : ∀ i : Fin (n + 1), Fin (pObs i) → ℝ) (x₀ : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (x₀ - xB) (B⁻¹ *ᵥ (x₀ - xB)) +
    (1 / 2 : ℝ) * ∑ i : Fin (n + 1),
      dotProduct (y i - h i (forecastOrbit M x₀ i))
        ((R i)⁻¹ *ᵥ (y i - h i (forecastOrbit M x₀ i)))

theorem costFn4DVar_def {N n : ℕ} {pObs : Fin (n + 1) → ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ)
    (R : ∀ i : Fin (n + 1), Matrix (Fin (pObs i)) (Fin (pObs i)) ℝ)
    (M : Fin n → (Fin N → ℝ) → (Fin N → ℝ))
    (h : ∀ i : Fin (n + 1), (Fin N → ℝ) → (Fin (pObs i) → ℝ))
    (xB : Fin N → ℝ) (y : ∀ i : Fin (n + 1), Fin (pObs i) → ℝ) (x₀ : Fin N → ℝ) :
    costFn4DVar B R M h xB y x₀ =
      (1 / 2 : ℝ) * dotProduct (x₀ - xB) (B⁻¹ *ᵥ (x₀ - xB)) +
        (1 / 2 : ℝ) * ∑ i : Fin (n + 1),
          dotProduct (y i - h i (forecastOrbit M x₀ i))
            ((R i)⁻¹ *ᵥ (y i - h i (forecastOrbit M x₀ i))) := by
  rfl

private def forwardModelNat {N n : ℕ} (M : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 1
  | k + 1 =>
    if hk : k < n then M ⟨k, hk⟩ * forwardModelNat M k else forwardModelNat M k

/-- Cumulative linearised tangent-linear model propagator `M̂_i = M_{i-1} * ... * M_0`. -/
def forwardModel {N n : ℕ} (M : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    Fin (n + 1) → Matrix (Fin N) (Fin N) ℝ :=
  fun i ↦ forwardModelNat M i.1

@[simp]
theorem forwardModel_zero {N n : ℕ} (M : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    forwardModel M 0 = 1 := by
  rfl

@[simp]
theorem forwardModel_succ {N n : ℕ} (M : Fin n → Matrix (Fin N) (Fin N) ℝ) (i : Fin n) :
    forwardModel M i.succ = M i * forwardModel M i.castSucc := by
  change forwardModelNat M (i.1 + 1) = M i * forwardModelNat M i.1
  simp [forwardModelNat, i.isLt]

/-- Generalised 4D-Var observation operator `Ĥ` stacking `H_i M̂_i` across the window. -/
def genObsOp {N n : ℕ} {pObs : Fin (n + 1) → ℕ}
    (H : ∀ i : Fin (n + 1), Matrix (Fin (pObs i)) (Fin N) ℝ)
    (M : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Σ i : Fin (n + 1), Fin (pObs i)) (Fin N) ℝ :=
  Matrix.of fun ⟨i, j⟩ k ↦ (H i * forwardModel M i) j k

@[simp]
theorem genObsOp_apply {N n : ℕ} {pObs : Fin (n + 1) → ℕ}
    (H : ∀ i : Fin (n + 1), Matrix (Fin (pObs i)) (Fin N) ℝ)
    (M : Fin n → Matrix (Fin N) (Fin N) ℝ) (i : Fin (n + 1)) (j : Fin (pObs i)) (k : Fin N) :
    genObsOp H M ⟨i, j⟩ k = (H i * forwardModel M i) j k := by
  rfl

/-- Block-diagonal 4D-Var observation error covariance matrix `R̂ = diag(R₀, ..., R_n)`. -/
def genObsCov {n : ℕ} {pObs : Fin (n + 1) → ℕ}
    (R : ∀ i : Fin (n + 1), Matrix (Fin (pObs i)) (Fin (pObs i)) ℝ) :
    Matrix (Σ i : Fin (n + 1), Fin (pObs i)) (Σ i : Fin (n + 1), Fin (pObs i)) ℝ :=
  Matrix.blockDiagonal' R

theorem genObsCov_def {n : ℕ} {pObs : Fin (n + 1) → ℕ}
    (R : ∀ i : Fin (n + 1), Matrix (Fin (pObs i)) (Fin (pObs i)) ℝ) :
    genObsCov R = Matrix.blockDiagonal' R := by
  rfl

/-- Stack time-indexed observation vectors `v_i` into a single vector `v̂` over `Σ i, Fin (pObs i)`.
-/
def stackedVec {n : ℕ} {pObs : Fin (n + 1) → ℕ}
    (v : ∀ i : Fin (n + 1), Fin (pObs i) → ℝ) :
    (Σ i : Fin (n + 1), Fin (pObs i)) → ℝ :=
  fun ⟨i, j⟩ ↦ v i j

@[simp]
theorem stackedVec_apply {n : ℕ} {pObs : Fin (n + 1) → ℕ}
    (v : ∀ i : Fin (n + 1), Fin (pObs i) → ℝ) (i : Fin (n + 1)) (j : Fin (pObs i)) :
    stackedVec v ⟨i, j⟩ = v i j := by
  rfl

/-- Positive definiteness of `genObsCov R` whenever every block `R i` is positive definite. -/
theorem genObsCov_posDef {n : ℕ} {pObs : Fin (n + 1) → ℕ}
    {R : ∀ i : Fin (n + 1), Matrix (Fin (pObs i)) (Fin (pObs i)) ℝ}
    (hR : ∀ i : Fin (n + 1), (R i).PosDef) :
    (genObsCov R).PosDef :=
  Matrix.posDef_blockDiagonal'_iff.mpr hR

/-- Blockwise inverse formula `(genObsCov R)⁻¹ = blockDiagonal' (fun i ↦ (R i)⁻¹)`. -/
theorem genObsCov_inv {n : ℕ} {pObs : Fin (n + 1) → ℕ}
    {R : ∀ i : Fin (n + 1), Matrix (Fin (pObs i)) (Fin (pObs i)) ℝ}
    (hR : ∀ i : Fin (n + 1), (R i).PosDef) :
    (genObsCov R)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (R i)⁻¹) :=
  Matrix.blockDiagonal'_inv_of_posDef hR

/-- Total observation count across the assimilation window equals the cardinality of the stacked
observation index type. -/
theorem card_stacked_eq_sum {n : ℕ} (pObs : Fin (n + 1) → ℕ) :
    Fintype.card (Σ i : Fin (n + 1), Fin (pObs i)) = ∑ i : Fin (n + 1), pObs i := by
  simp [Fintype.card_sigma]

end FourDVarFormulation

/-! ### 3. Incremental and CVT Preconditioned Formulations -/

section IncrementalAndCVT

variable {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN] [Fintype ιp] [DecidableEq ιp]

/-- Linearised incremental variational objective function `J̃(δx₀)`. -/
noncomputable def incCostFn (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ)
    (Hhat : Matrix ιp ιN ℝ) (dxb : ιN → ℝ) (dhat : ιp → ℝ) (dx0 : ιN → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (dx0 - dxb) (B⁻¹ *ᵥ (dx0 - dxb)) +
    (1 / 2 : ℝ) * dotProduct (dhat - Hhat *ᵥ dx0) (Rhat⁻¹ *ᵥ (dhat - Hhat *ᵥ dx0))

theorem incCostFn_def (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ) (Hhat : Matrix ιp ιN ℝ)
    (dxb : ιN → ℝ) (dhat : ιp → ℝ) (dx0 : ιN → ℝ) :
    incCostFn B Rhat Hhat dxb dhat dx0 =
      (1 / 2 : ℝ) * dotProduct (dx0 - dxb) (B⁻¹ *ᵥ (dx0 - dxb)) +
        (1 / 2 : ℝ) * dotProduct (dhat - Hhat *ᵥ dx0) (Rhat⁻¹ *ᵥ (dhat - Hhat *ᵥ dx0)) := by
  rfl

/-- Window-sum form of the incremental 4D-Var objective agrees with `incCostFn` on `genObsOp`
and `genObsCov`. -/
theorem incCostFn4DVar_eq_incCostFn {N n : ℕ} {pObs : Fin (n + 1) → ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ)
    (R : ∀ i : Fin (n + 1), Matrix (Fin (pObs i)) (Fin (pObs i)) ℝ)
    (hR : ∀ i : Fin (n + 1), (R i).PosDef)
    (H : ∀ i : Fin (n + 1), Matrix (Fin (pObs i)) (Fin N) ℝ)
    (M : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (dxb : Fin N → ℝ) (d : ∀ i : Fin (n + 1), Fin (pObs i) → ℝ) (dx0 : Fin N → ℝ) :
    (1 / 2 : ℝ) * dotProduct (dx0 - dxb) (B⁻¹ *ᵥ (dx0 - dxb)) +
        (1 / 2 : ℝ) * ∑ i : Fin (n + 1),
          dotProduct (d i - H i *ᵥ (forwardModel M i *ᵥ dx0))
            ((R i)⁻¹ *ᵥ (d i - H i *ᵥ (forwardModel M i *ᵥ dx0))) =
      incCostFn B (genObsCov R) (genObsOp H M) dxb (stackedVec d) dx0 := by
  rw [incCostFn_def, genObsCov_inv hR, Matrix.dotProduct_blockDiagonal'_mulVec]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvec : (fun j ↦ (stackedVec d - genObsOp H M *ᵥ dx0) ⟨i, j⟩) =
      d i - H i *ᵥ (forwardModel M i *ᵥ dx0) := by
    ext j
    simp only [Pi.sub_apply, stackedVec_apply]
    congr 1
    simp only [mulVec, dotProduct, genObsOp_apply, Matrix.mul_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hvec]

/-- Hessian of the unpreconditioned linearised incremental objective: `S = B⁻¹ + Ĥᵀ R̂⁻¹ Ĥ`. -/
noncomputable def unprecondHessian (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ)
    (Hhat : Matrix ιp ιN ℝ) : Matrix ιN ιN ℝ :=
  B⁻¹ + Hhatᵀ * Rhat⁻¹ * Hhat

theorem unprecondHessian_def (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ)
    (Hhat : Matrix ιp ιN ℝ) :
    unprecondHessian B Rhat Hhat = B⁻¹ + Hhatᵀ * Rhat⁻¹ * Hhat := by
  rfl

/-- Control variable transform (CVT) preconditioned objective function `Ĵ(δz₀)`. -/
noncomputable def precondCostFn (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ)
    (Hhat : Matrix ιp ιN ℝ) (dzb : ιN → ℝ) (dhat : ιp → ℝ) (dz0 : ιN → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (dz0 - dzb) (dz0 - dzb) +
    (1 / 2 : ℝ) *
      dotProduct (dhat - (Hhat * CFC.sqrt B) *ᵥ dz0)
        (Rhat⁻¹ *ᵥ (dhat - (Hhat * CFC.sqrt B) *ᵥ dz0))

theorem precondCostFn_def (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ) (Hhat : Matrix ιp ιN ℝ)
    (dzb : ιN → ℝ) (dhat : ιp → ℝ) (dz0 : ιN → ℝ) :
    precondCostFn B Rhat Hhat dzb dhat dz0 =
      (1 / 2 : ℝ) * dotProduct (dz0 - dzb) (dz0 - dzb) +
        (1 / 2 : ℝ) *
          dotProduct (dhat - (Hhat * CFC.sqrt B) *ᵥ dz0)
            (Rhat⁻¹ *ᵥ (dhat - (Hhat * CFC.sqrt B) *ᵥ dz0)) := by
  rfl

/-- Hessian of the CVT preconditioned linearised objective: `Ŝ = I + B¹/² Ĥᵀ R̂⁻¹ Ĥ B¹/²`. -/
noncomputable def precondHessian (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ)
    (Hhat : Matrix ιp ιN ℝ) : Matrix ιN ιN ℝ :=
  1 + CFC.sqrt B * Hhatᵀ * Rhat⁻¹ * Hhat * CFC.sqrt B

theorem precondHessian_def (B : Matrix ιN ιN ℝ) (Rhat : Matrix ιp ιp ℝ) (Hhat : Matrix ιp ιN ℝ) :
    precondHessian B Rhat Hhat = 1 + CFC.sqrt B * Hhatᵀ * Rhat⁻¹ * Hhat * CFC.sqrt B := by
  rfl

/-- Equivalence of the CVT objective and the unpreconditioned incremental objective under
`δz₀ = B⁻¹/² δx₀` and `δz_b = B⁻¹/² δx_b`. -/
theorem precondCostFn_eq_incCostFn {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    (Rhat : Matrix ιp ιp ℝ) (Hhat : Matrix ιp ιN ℝ) (dxb dx0 : ιN → ℝ) (dhat : ιp → ℝ) :
    precondCostFn B Rhat Hhat ((CFC.sqrt B)⁻¹ *ᵥ dxb) dhat ((CFC.sqrt B)⁻¹ *ᵥ dx0) =
      incCostFn B Rhat Hhat dxb dhat dx0 := by
  have hsq : CFC.sqrt B * (CFC.sqrt B)⁻¹ = 1 := hB.cfc_sqrt_mul_inv_cfc_sqrt
  have hsqrt_T : (CFC.sqrt B)⁻¹ᵀ = (CFC.sqrt B)⁻¹ := hB.inv_cfc_sqrt_transpose
  have hinv : (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ᵀ = B⁻¹ := hB.inv_cfc_sqrt_mul_transpose
  have hsub : (CFC.sqrt B)⁻¹ *ᵥ dx0 - (CFC.sqrt B)⁻¹ *ᵥ dxb = (CFC.sqrt B)⁻¹ *ᵥ (dx0 - dxb) := by
    rw [mulVec_sub]
  have hdot : dotProduct ((CFC.sqrt B)⁻¹ *ᵥ (dx0 - dxb)) ((CFC.sqrt B)⁻¹ *ᵥ (dx0 - dxb)) =
      dotProduct (dx0 - dxb) (B⁻¹ *ᵥ (dx0 - dxb)) := by
    calc dotProduct ((CFC.sqrt B)⁻¹ *ᵥ (dx0 - dxb)) ((CFC.sqrt B)⁻¹ *ᵥ (dx0 - dxb))
        = dotProduct ((dx0 - dxb) ᵥ* (CFC.sqrt B)⁻¹ᵀ) ((CFC.sqrt B)⁻¹ *ᵥ (dx0 - dxb)) := by
            rw [← transpose_transpose (CFC.sqrt B)⁻¹, mulVec_transpose, transpose_transpose]
      _ = dotProduct (dx0 - dxb) ((CFC.sqrt B)⁻¹ᵀ *ᵥ ((CFC.sqrt B)⁻¹ *ᵥ (dx0 - dxb))) := by
            rw [← dotProduct_mulVec]
      _ = dotProduct (dx0 - dxb) (((CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ᵀ) *ᵥ (dx0 - dxb)) := by
            rw [mulVec_mulVec, hsqrt_T]
      _ = dotProduct (dx0 - dxb) (B⁻¹ *ᵥ (dx0 - dxb)) := by rw [hinv]
  have hobs : (Hhat * CFC.sqrt B) *ᵥ ((CFC.sqrt B)⁻¹ *ᵥ dx0) = Hhat *ᵥ dx0 := by
    rw [mulVec_mulVec, Matrix.mul_assoc, hsq, Matrix.mul_one]
  rw [precondCostFn_def, incCostFn_def, hsub, hdot, hobs]

/-- Preconditioning identity: `Ŝ = B¹/² S B¹/²`. -/
theorem precondHessian_eq_sqrt_mul_unprecondHessian_mul_sqrt {B : Matrix ιN ιN ℝ}
    (hB : B.PosDef) (Rhat : Matrix ιp ιp ℝ) (Hhat : Matrix ιp ιN ℝ) :
    precondHessian B Rhat Hhat = CFC.sqrt B * unprecondHessian B Rhat Hhat * CFC.sqrt B := by
  have hmul : CFC.sqrt B * B⁻¹ * CFC.sqrt B = 1 := by
    rw [Matrix.mul_assoc, hB.inv_mul_cfc_sqrt, hB.cfc_sqrt_mul_inv_cfc_sqrt]
  rw [precondHessian_def, unprecondHessian_def, Matrix.mul_add, Matrix.add_mul, hmul]
  simp only [Matrix.mul_assoc]

/-- The unpreconditioned Hessian `S` is symmetric positive definite when `B` and `R̂` are positive
definite. -/
theorem unprecondHessian_posDef {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (unprecondHessian B Rhat Hhat).PosDef := by
  have hgram : (Hhatᵀ * Rhat⁻¹ * Hhat).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hR.inv.posSemidef.conjTranspose_mul_mul_same Hhat
  exact hB.inv.add_posSemidef hgram

/-- The preconditioned Hessian `Ŝ` is symmetric positive definite when `B` and `R̂` are positive
definite. -/
theorem precondHessian_posDef {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    (precondHessian B Rhat Hhat).PosDef := by
  have hsqrt_pd : (CFC.sqrt B).PosDef := hB.posDef_cfc_sqrt
  have hsym : (CFC.sqrt B).IsHermitian := hsqrt_pd.isHermitian
  have hinj : Function.Injective (CFC.sqrt B).mulVec :=
    hsqrt_pd.posSemidef.posDef_iff_mulVec_injective.mp hsqrt_pd
  have hcong : ((CFC.sqrt B)ᴴ * unprecondHessian B Rhat Hhat * CFC.sqrt B).PosDef :=
    (unprecondHessian_posDef hB hR Hhat).conjTranspose_mul_mul_same hinj
  simpa only [conjTranspose_eq_transpose_of_trivial, hsym.isSymm.eq,
    precondHessian_eq_sqrt_mul_unprecondHessian_mul_sqrt hB Rhat Hhat] using hcong

/-- In the 3D-Var case (`n = 0`), the 4D-Var preconditioned Hessian coincides with the 3D-Var
preconditioned Hessian `1 + B¹/² H₀ᵀ R₀⁻¹ H₀ B¹/²`. -/
theorem precondHessian_threeDVar {N p₀ : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    {R₀ : Matrix (Fin p₀) (Fin p₀) ℝ} (hR₀ : R₀.PosDef) (H₀ : Matrix (Fin p₀) (Fin N) ℝ)
    (M : Fin 0 → Matrix (Fin N) (Fin N) ℝ) :
    precondHessian B (genObsCov (fun _ : Fin 1 ↦ R₀)) (genObsOp (fun _ : Fin 1 ↦ H₀) M) =
      precondHessian B R₀ H₀ := by
  let e : (Σ _ : Fin 1, Fin p₀) ≃ Fin p₀ :=
    { toFun := fun x ↦ x.2
      invFun := fun j ↦ ⟨0, j⟩
      left_inv := fun ⟨i, j⟩ ↦ by cases Fin.eq_zero i; rfl
      right_inv := fun _ ↦ rfl }
  have hH : genObsOp (fun _ : Fin 1 ↦ H₀) M = H₀.submatrix e id := by
    ext ⟨i, j⟩ k
    cases Fin.eq_zero i
    simp [genObsOp_apply, forwardModel_zero, e]
  have hR : (genObsCov (fun _ : Fin 1 ↦ R₀))⁻¹ = R₀⁻¹.submatrix e e := by
    rw [genObsCov_inv (fun _ ↦ hR₀)]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    cases Fin.eq_zero i₁
    cases Fin.eq_zero i₂
    simp [Matrix.blockDiagonal'_apply, e]
  have hHT : (genObsOp (fun _ : Fin 1 ↦ H₀) M)ᵀ = H₀ᵀ.submatrix id e := by
    rw [hH, Matrix.transpose_submatrix]
  have hquad : (genObsOp (fun _ : Fin 1 ↦ H₀) M)ᵀ *
      ((genObsCov (fun _ : Fin 1 ↦ R₀))⁻¹ * genObsOp (fun _ : Fin 1 ↦ H₀) M) =
      H₀ᵀ * (R₀⁻¹ * H₀) := by
    rw [hHT, hR, hH, Matrix.submatrix_mul_equiv R₀⁻¹ H₀ e e id,
      Matrix.submatrix_mul_equiv H₀ᵀ (R₀⁻¹ * H₀) id e id, Matrix.submatrix_id_id]
  rw [precondHessian_def, precondHessian_def]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [hquad]

end IncrementalAndCVT

/-! ### 4. Spectral Condition Number (Definition 1) -/

section ConditionNumber

open scoped Matrix.Norms.L2Operator

/-- Spectral 2-norm condition number `κ(A) = ‖A‖₂ ‖A⁻¹‖₂` (`Matrix.l2CondNumber` under
`Matrix.Norms.L2Operator`). -/
noncomputable def condNumber {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : ℝ :=
  A.l2CondNumber

theorem condNumber_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    condNumber A = ‖A‖ * ‖A⁻¹‖ :=
  Matrix.l2CondNumber_def A

/-- Spectral characterization of the 2-norm condition number for symmetric positive definite
matrices: `κ(A) = λ_max(A) / λ_min(A)`. -/
theorem condNumber_eq_maxEigenvalue_div_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    condNumber A = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  rw [condNumber_def]
  exact hA.l2_opNorm_mul_l2_opNorm_inv

/-- Every invertible matrix on a nonempty finite index type satisfies `1 ≤ condNumber A`. -/
theorem one_le_condNumber {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : 1 ≤ condNumber A :=
  Matrix.one_le_l2CondNumber hA

/-- Characterization `κ(Ŝ) = λ_max(Ŝ) / λ_min(Ŝ)` for the preconditioned Hessian. -/
theorem condNumber_precondHessian_eq_ratio {ιN ιp : Type*} [Fintype ιN] [DecidableEq ιN]
    [Nonempty ιN] [Fintype ιp] [DecidableEq ιp] {B : Matrix ιN ιN ℝ} (hB : B.PosDef)
    {Rhat : Matrix ιp ιp ℝ} (hR : Rhat.PosDef) (Hhat : Matrix ιp ιN ℝ) :
    condNumber (precondHessian B Rhat Hhat) =
      (precondHessian_posDef hB hR Hhat).isHermitian.maxEigenvalue /
        (precondHessian_posDef hB hR Hhat).isHermitian.minEigenvalue :=
  condNumber_eq_maxEigenvalue_div_minEigenvalue (precondHessian_posDef hB hR Hhat)

end ConditionNumber

end Papers.arxiv_2010_08416
