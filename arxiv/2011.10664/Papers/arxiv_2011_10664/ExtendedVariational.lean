module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "An Accurate Numerical Method and Algorithm for Constructing Solutions
of Chaotic Systems", arXiv:2011.10664 (v1), https://arxiv.org/abs/2011.10664 (DOI:
10.5890/JAND.2020.06.004; Journal of Applied Nonlinear Dynamics 9(2) (2020) 207-221). Original
paper copyright (c) 2020 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2011_10664.FGBFIErrorBounds
public import Papers.arxiv_2011_10664.TumorGrowthModel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-!
# 6D Extended Variational System and Extended Power-Series Recurrence

Formalizes the first half of Section 5 (lines 621--746 and lines 942--954) of
Pchelintsev (`arXiv:2011.10664v1`): the exact Jacobian matrix and Fréchet derivative of `tumorRHS`,
the 6D extended quadratic ODE `extTumorODE`, exact induced $\ell^1$ matrix norms and $\mu = 6(H+2)$
with the Erratum 1 counterexample and repair on $Q_5$, the extended power-series recurrence
$r_{6,i}\dots r_{12,i}$, Step 11 base-component independence, and global linear variational
existence and uniqueness. The 15-step Modified Benettin Algorithm and Erratum 2 reside in
`Papers.«arxiv-2011.10664».ModifiedBenettin`.

## Main declarations

- `Papers.«arxiv-2011.10664».tumorJacobian`, `Papers.«arxiv-2011.10664».tumorLinearizedRHS`,
  `Papers.«arxiv-2011.10664».hasFDerivAt_tumorRHS`,
  `Papers.«arxiv-2011.10664».fderiv_tumorRHS_apply`: Jacobian
  matrix and Fréchet derivative bridge for `tumorRHS`.
- `Papers.«arxiv-2011.10664».stack6`, `Papers.«arxiv-2011.10664».projBase`,
  `Papers.«arxiv-2011.10664».projVar`,
  `Papers.«arxiv-2011.10664».extTumorODE`, `Papers.«arxiv-2011.10664».extTumorODE_rhs_eq_stack6`: 6D
  stacking and
  extended quadratic ODE decomposition.
- `Papers.«arxiv-2011.10664».l1MatrixNorm_extTumorQuad4`--`extTumorQuad6`,
  `Papers.«arxiv-2011.10664».extTumorODE_mu_eq`,
  `Papers.«arxiv-2011.10664».extTumorQuad5_paper_formula_counterexample`: exact $\ell^1$ norms,
  $\mu$
  invariance, and Erratum 1 counterexample on `‖Q₅‖₁`.
- `Papers.«arxiv-2011.10664».extTumorR6`--`extTumorR12`,
  `Papers.«arxiv-2011.10664».projBase_extTumorODE_seriesSum_eq`,
  `Papers.«arxiv-2011.10664».projBase_extTumorODE_solution_eq_of_same_base`,
  `Papers.«arxiv-2011.10664».fgbfi_extTumorODE_projBase_eq`,
  `Papers.«arxiv-2011.10664».existsUnique_variational_solution`: extended recurrence, Step 11
  decoupling, and
  global variational well-posedness.

## Source correspondence

- `Pchelintsev_article_2020.tex` (`arXiv:2011.10664v1`, Section 5):
  linearization (lines 630--651), 6D matrices (lines 653--704), $\ell^1$ norms and $\mu$
  (lines 706--713), extended recurrence (lines 715--746), and Step 11 base-projection decoupling
  (lines 942--954).

## Formalization notes

- **Line 708, `‖Q₅‖₁`**: The paper states `max {0.5 H + 0.002, 1}` (corresponding to
  column `5`), whereas column `4` of `Q₅` has $\ell^1$ sum `0.5 H + 0.28`; the exact norm is
  `max (0.5 * H + 0.28) 1` (`1.78 ≠ 1.502` at `H = 3`), while `μ = 6 * (H + 2)` remains valid.
  See `README.md ## Formalization Notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_10664

open Matrix
open scoped NNReal

section TumorJacobianAndFDeriv
/-- The $3 \times 3$ Jacobian matrix $DF(y)$ of `tumorRHS N H I` at $y \in \mathbb{R}^3$. -/
def tumorJacobian (N H I : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 * N - 2 * y 0 - H * y 2 | 0, 2 => -H * y 0
    | 1, 0 => y 0 | 1, 1 => 4 - I - 0.28 * y 1 - 0.5 * H * y 2
    | 1, 2 => -0.5 * H * y 1 + 0.002 * y 2
    | 2, 1 => 0.14 * y 1 + 0.5 * H * y 2 | 2, 2 => -I + 0.5 * H * y 1 - 0.004 * y 2
    | _, _ => 0
theorem tumorJacobian_def (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorJacobian N H I y = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 * N - 2 * y 0 - H * y 2 | 0, 2 => -H * y 0
      | 1, 0 => y 0 | 1, 1 => 4 - I - 0.28 * y 1 - 0.5 * H * y 2
      | 1, 2 => -0.5 * H * y 1 + 0.002 * y 2
      | 2, 1 => 0.14 * y 1 + 0.5 * H * y 2 | 2, 2 => -I + 0.5 * H * y 1 - 0.004 * y 2
      | _, _ => 0 := rfl
@[simp, grind =] theorem tumorJacobian_zero_zero (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorJacobian N H I y 0 0 = 2 * N - 2 * y 0 - H * y 2 := rfl
@[simp, grind =] theorem tumorJacobian_zero_one (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorJacobian N H I y 0 1 = 0 := rfl
@[simp, grind =] theorem tumorJacobian_zero_two (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorJacobian N H I y 0 2 = -H * y 0 := rfl
@[simp, grind =] theorem tumorJacobian_one_zero (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorJacobian N H I y 1 0 = y 0 := rfl
@[simp, grind =] theorem tumorJacobian_one_one (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorJacobian N H I y 1 1 = 4 - I - 0.28 * y 1 - 0.5 * H * y 2 := rfl
@[simp, grind =] theorem tumorJacobian_one_two (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorJacobian N H I y 1 2 = -0.5 * H * y 1 + 0.002 * y 2 := rfl
@[simp, grind =] theorem tumorJacobian_two_zero (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorJacobian N H I y 2 0 = 0 := rfl
@[simp, grind =] theorem tumorJacobian_two_one (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorJacobian N H I y 2 1 = 0.14 * y 1 + 0.5 * H * y 2 := rfl
@[simp, grind =] theorem tumorJacobian_two_two (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorJacobian N H I y 2 2 = -I + 0.5 * H * y 1 - 0.004 * y 2 := rfl
@[simp] theorem trace_tumorJacobian (N H I : ℝ) (y : Fin 3 → ℝ) :
    (tumorJacobian N H I y).trace =
      (2 * N + 4 - 2 * I) - 2 * y 0 + (0.5 * H - 0.28) * y 1 - (1.5 * H + 0.004) * y 2 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, tumorJacobian_zero_zero,
    tumorJacobian_one_one, tumorJacobian_two_two]; ring
@[simp] theorem tumorJacobian_zero (N H I : ℝ) : tumorJacobian N H I 0 = tumorLinMatrix N I := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tumorLinMatrix_apply_ne]
theorem continuous_tumorJacobian_apply (N H I : ℝ) (i j : Fin 3) :
    Continuous fun y : Fin 3 → ℝ ↦ tumorJacobian N H I y i j := by
  match i, j with
  | 0, 0 => exact show Continuous fun y : Fin 3 → ℝ ↦ 2 * N - 2 * y 0 - H * y 2 by fun_prop
  | 0, 1 => exact show Continuous fun _ : Fin 3 → ℝ ↦ (0 : ℝ) by fun_prop
  | 0, 2 => exact show Continuous fun y : Fin 3 → ℝ ↦ -H * y 0 by fun_prop
  | 1, 0 => exact show Continuous fun y : Fin 3 → ℝ ↦ y 0 by fun_prop
  | 1, 1 =>
    exact show Continuous fun y : Fin 3 → ℝ ↦ 4 - I - 0.28 * y 1 - 0.5 * H * y 2 by fun_prop
  | 1, 2 => exact show Continuous fun y : Fin 3 → ℝ ↦ -0.5 * H * y 1 + 0.002 * y 2 by fun_prop
  | 2, 0 => exact show Continuous fun _ : Fin 3 → ℝ ↦ (0 : ℝ) by fun_prop
  | 2, 1 => exact show Continuous fun y : Fin 3 → ℝ ↦ 0.14 * y 1 + 0.5 * H * y 2 by fun_prop
  | 2, 2 => exact show Continuous fun y : Fin 3 → ℝ ↦ -I + 0.5 * H * y 1 - 0.004 * y 2 by fun_prop
theorem continuous_tumorJacobian_trace (N H I : ℝ) :
    Continuous fun y : Fin 3 → ℝ ↦ (tumorJacobian N H I y).trace := by
  simp_rw [trace_tumorJacobian]; fun_prop
/-- Linearized variational action $DF(y) z$ for perturbation $z \in \mathbb{R}^3$. -/
def tumorLinearizedRHS (N H I : ℝ) (y z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (tumorJacobian N H I y).mulVec z
theorem tumorLinearizedRHS_def (N H I : ℝ) (y z : Fin 3 → ℝ) :
    tumorLinearizedRHS N H I y z = (tumorJacobian N H I y).mulVec z := rfl
@[simp, grind =] theorem tumorLinearizedRHS_apply_zero (N H I : ℝ) (y z : Fin 3 → ℝ) :
    tumorLinearizedRHS N H I y z 0 =
      2 * N * z 0 - 2 * y 0 * z 0 - H * y 2 * z 0 - H * y 0 * z 2 := by
  simp only [tumorLinearizedRHS_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    tumorJacobian_zero_zero, tumorJacobian_zero_one, tumorJacobian_zero_two]; ring
@[simp, grind =] theorem tumorLinearizedRHS_apply_one (N H I : ℝ) (y z : Fin 3 → ℝ) :
    tumorLinearizedRHS N H I y z 1 = y 0 * z 0 + (4 - I) * z 1 - 0.28 * y 1 * z 1 -
      0.5 * H * y 2 * z 1 - 0.5 * H * y 1 * z 2 + 0.002 * y 2 * z 2 := by
  simp only [tumorLinearizedRHS_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    tumorJacobian_one_zero, tumorJacobian_one_one, tumorJacobian_one_two]; ring
@[simp, grind =] theorem tumorLinearizedRHS_apply_two (N H I : ℝ) (y z : Fin 3 → ℝ) :
    tumorLinearizedRHS N H I y z 2 = 0.14 * y 1 * z 1 + 0.5 * H * y 2 * z 1 - I * z 2 +
      0.5 * H * y 1 * z 2 - 0.004 * y 2 * z 2 := by
  simp only [tumorLinearizedRHS_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    tumorJacobian_two_zero, tumorJacobian_two_one, tumorJacobian_two_two]; ring
@[simp] theorem tumorLinearizedRHS_zero_left (N H I : ℝ) (z : Fin 3 → ℝ) :
    tumorLinearizedRHS N H I 0 z = (tumorLinMatrix N I).mulVec z := by
  rw [tumorLinearizedRHS_def, tumorJacobian_zero]
@[simp] theorem tumorLinearizedRHS_zero_right (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorLinearizedRHS N H I y 0 = 0 := by rw [tumorLinearizedRHS_def, Matrix.mulVec_zero]
theorem tumorLinearizedRHS_add_right (N H I : ℝ) (y z₁ z₂ : Fin 3 → ℝ) :
    tumorLinearizedRHS N H I y (z₁ + z₂) =
      tumorLinearizedRHS N H I y z₁ + tumorLinearizedRHS N H I y z₂ := by
  rw [tumorLinearizedRHS_def, Matrix.mulVec_add, ← tumorLinearizedRHS_def, ← tumorLinearizedRHS_def]
theorem tumorLinearizedRHS_smul_right (N H I c : ℝ) (y z : Fin 3 → ℝ) :
    tumorLinearizedRHS N H I y (c • z) = c • tumorLinearizedRHS N H I y z := by
  rw [tumorLinearizedRHS_def, Matrix.mulVec_smul, ← tumorLinearizedRHS_def]
/-- Continuous linear map realizing the Fréchet derivative of `tumorRHS N H I` at `y`. -/
def tumorLinearizedCLM (N H I : ℝ) (y : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ match i with
    | 0 => (2 * N - 2 * y 0 - H * y 2) • ContinuousLinearMap.proj (R := ℝ) 0 +
        (-H * y 0) • ContinuousLinearMap.proj (R := ℝ) 2
    | 1 => (y 0) • ContinuousLinearMap.proj (R := ℝ) 0 +
        (4 - I - 0.28 * y 1 - 0.5 * H * y 2) • ContinuousLinearMap.proj (R := ℝ) 1 +
        (-0.5 * H * y 1 + 0.002 * y 2) • ContinuousLinearMap.proj (R := ℝ) 2
    | 2 => (0.14 * y 1 + 0.5 * H * y 2) • ContinuousLinearMap.proj (R := ℝ) 1 +
        (-I + 0.5 * H * y 1 - 0.004 * y 2) • ContinuousLinearMap.proj (R := ℝ) 2
theorem tumorLinearizedCLM_def (N H I : ℝ) (y : Fin 3 → ℝ) :
    tumorLinearizedCLM N H I y = ContinuousLinearMap.pi fun i ↦ match i with
      | 0 => (2 * N - 2 * y 0 - H * y 2) • ContinuousLinearMap.proj (R := ℝ) 0 +
          (-H * y 0) • ContinuousLinearMap.proj (R := ℝ) 2
      | 1 => (y 0) • ContinuousLinearMap.proj (R := ℝ) 0 +
          (4 - I - 0.28 * y 1 - 0.5 * H * y 2) • ContinuousLinearMap.proj (R := ℝ) 1 +
          (-0.5 * H * y 1 + 0.002 * y 2) • ContinuousLinearMap.proj (R := ℝ) 2
      | 2 => (0.14 * y 1 + 0.5 * H * y 2) • ContinuousLinearMap.proj (R := ℝ) 1 +
          (-I + 0.5 * H * y 1 - 0.004 * y 2) • ContinuousLinearMap.proj (R := ℝ) 2 := rfl
@[simp, grind =] theorem tumorLinearizedCLM_apply (N H I : ℝ) (y z : Fin 3 → ℝ) :
    tumorLinearizedCLM N H I y z = tumorLinearizedRHS N H I y z := by
  ext i; fin_cases i <;> simp [tumorLinearizedCLM_def] <;> ring
theorem hasFDerivAt_tumorRHS (N H I : ℝ) (y : Fin 3 → ℝ) :
    HasFDerivAt (tumorRHS N H I) (tumorLinearizedCLM N H I y) y := by
  rw [hasFDerivAt_pi']; intro i
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 2
  have h0 := p0.hasFDerivAt (x := y); have h1 := p1.hasFDerivAt (x := y)
  have h2 := p2.hasFDerivAt (x := y)
  match i with
  | 0 =>
    rw [show (fun x ↦ tumorRHS N H I x 0) = fun x ↦ 2 * N * x 0 - x 0 * x 0 - H * x 0 * x 2 by
      ext x; rw [tumorRHS_apply_zero, sq]]
    exact (((h0.const_mul (2 * N)).sub (h0.mul h0)).sub
      ((h0.const_mul H).mul h2)).congr_fderiv (by ext z; simp [p0, p2]; ring)
  | 1 =>
    rw [show (fun x ↦ tumorRHS N H I x 1) = fun x ↦ (4 - I) * x 1 + 0.5 * (x 0 * x 0) -
        0.14 * (x 1 * x 1) - 0.5 * H * x 1 * x 2 + 0.001 * (x 2 * x 2) by
      ext x; rw [tumorRHS_apply_one]; ring]
    exact (((((h1.const_mul (4 - I)).add ((h0.mul h0).const_mul 0.5)).sub
      ((h1.mul h1).const_mul 0.14)).sub ((h1.const_mul (0.5 * H)).mul h2)).add
      ((h2.mul h2).const_mul 0.001)).congr_fderiv (by ext z; simp [p0, p1, p2]; ring)
  | 2 =>
    rw [show (fun x ↦ tumorRHS N H I x 2) = fun x ↦ -I * x 2 + 0.07 * (x 1 * x 1) +
        0.5 * H * x 1 * x 2 - 0.002 * (x 2 * x 2) by ext x; rw [tumorRHS_apply_two]; ring]
    exact ((((h2.const_mul (-I)).add ((h1.mul h1).const_mul 0.07)).add
      ((h1.const_mul (0.5 * H)).mul h2)).sub ((h2.mul h2).const_mul 0.002)).congr_fderiv
      (by ext z; simp [p1, p2]; ring)
theorem differentiableAt_tumorRHS (N H I : ℝ) (y : Fin 3 → ℝ) :
    DifferentiableAt ℝ (tumorRHS N H I) y := (hasFDerivAt_tumorRHS N H I y).differentiableAt
theorem differentiable_tumorRHS (N H I : ℝ) : Differentiable ℝ (tumorRHS N H I) :=
  fun y ↦ differentiableAt_tumorRHS N H I y
theorem fderiv_tumorRHS_apply (N H I : ℝ) (y z : Fin 3 → ℝ) :
    fderiv ℝ (tumorRHS N H I) y z = tumorLinearizedRHS N H I y z := by
  rw [(hasFDerivAt_tumorRHS N H I y).fderiv, tumorLinearizedCLM_apply]
end TumorJacobianAndFDeriv

section Extended6DSystem

/-- Concatenate base state `y : Fin 3 → ℝ` and perturbation `z : Fin 3 → ℝ` into `Fin 6 → ℝ`. -/
def stack6 (y z : Fin 3 → ℝ) : Fin 6 → ℝ :=
  fun p ↦ if h : p.1 < 3 then y ⟨p.1, h⟩ else z ⟨p.1 - 3, by omega⟩
theorem stack6_def (y z : Fin 3 → ℝ) :
    stack6 y z = fun p ↦ if h : p.1 < 3 then y ⟨p.1, h⟩ else z ⟨p.1 - 3, by omega⟩ := rfl
/-- Project the first three base coordinates from `x : Fin 6 → ℝ`. -/
def projBase (x : Fin 6 → ℝ) : Fin 3 → ℝ := fun i ↦ x ⟨i.1, by omega⟩
theorem projBase_def (x : Fin 6 → ℝ) : projBase x = fun i ↦ x ⟨i.1, by omega⟩ := rfl
/-- Project the last three variational coordinates from `x : Fin 6 → ℝ`. -/
def projVar (x : Fin 6 → ℝ) : Fin 3 → ℝ := fun i ↦ x ⟨i.1 + 3, by omega⟩
theorem projVar_def (x : Fin 6 → ℝ) : projVar x = fun i ↦ x ⟨i.1 + 3, by omega⟩ := rfl
@[simp, grind =] theorem projBase_apply (x : Fin 6 → ℝ) (i : Fin 3) :
    projBase x i = x ⟨i.1, by omega⟩ := rfl
@[simp, grind =] theorem projVar_apply (x : Fin 6 → ℝ) (i : Fin 3) :
    projVar x i = x ⟨i.1 + 3, by omega⟩ := rfl
@[simp, grind =] theorem projBase_stack6 (y z : Fin 3 → ℝ) : projBase (stack6 y z) = y := by
  ext i; simp [stack6_def, i.isLt]
@[simp, grind =] theorem projVar_stack6 (y z : Fin 3 → ℝ) : projVar (stack6 y z) = z := by
  ext i; have hlt : ¬ i.1 + 3 < 3 := by omega
  simp [stack6_def, hlt]
@[simp, grind =] theorem stack6_projBase_projVar (x : Fin 6 → ℝ) :
    stack6 (projBase x) (projVar x) = x := by
  ext p; by_cases h : p.1 < 3
  · simp [stack6_def, h]
  · simp [stack6_def, projVar_def, h, show p.1 - 3 + 3 = p.1 by omega]
@[simp, grind =] theorem stack6_apply_zero (y z : Fin 3 → ℝ) : stack6 y z 0 = y 0 := rfl
@[simp, grind =] theorem stack6_apply_one (y z : Fin 3 → ℝ) : stack6 y z 1 = y 1 := rfl
@[simp, grind =] theorem stack6_apply_two (y z : Fin 3 → ℝ) : stack6 y z 2 = y 2 := rfl
@[simp, grind =] theorem stack6_apply_three (y z : Fin 3 → ℝ) : stack6 y z 3 = z 0 := rfl
@[simp, grind =] theorem stack6_apply_four (y z : Fin 3 → ℝ) : stack6 y z 4 = z 1 := rfl
@[simp, grind =] theorem stack6_apply_five (y z : Fin 3 → ℝ) : stack6 y z 5 = z 2 := rfl
private lemma sum_univ_six (f : Fin 6 → ℝ) :
    ∑ p : Fin 6, f p = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) = _; ring
@[simp, grind =] theorem l1VecNorm_stack6 (y z : Fin 3 → ℝ) :
    l1VecNorm (stack6 y z) = l1VecNorm y + l1VecNorm z := by
  simp only [l1VecNorm_def, sum_univ_six, Fin.sum_univ_three, stack6_apply_zero, stack6_apply_one,
    stack6_apply_two, stack6_apply_three, stack6_apply_four, stack6_apply_five]; ring
@[simp, grind =] theorem norm_sq_euclidean_stack6 (y z : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (stack6 y z)‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 + ‖WithLp.toLp 2 z‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, sum_univ_six, Fin.sum_univ_three, stack6_apply_zero,
    stack6_apply_one, stack6_apply_two, stack6_apply_three, stack6_apply_four, stack6_apply_five]
  ring
theorem euclidean_norm_stack6_le (y z : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (stack6 y z)‖ ≤ ‖WithLp.toLp 2 y‖ + ‖WithLp.toLp 2 z‖ := by
  have hsq : ‖WithLp.toLp 2 (stack6 y z)‖ ^ 2 ≤ (‖WithLp.toLp 2 y‖ + ‖WithLp.toLp 2 z‖) ^ 2 := by
    rw [norm_sq_euclidean_stack6]
    nlinarith [norm_nonneg (WithLp.toLp 2 y), norm_nonneg (WithLp.toLp 2 z)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem hasDerivWithinAt_projBase {X : ℝ → (Fin 6 → ℝ)} {X' : Fin 6 → ℝ} {s : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X X' s t) :
    HasDerivWithinAt (fun u ↦ projBase (X u)) (projBase X') s t := by
  rw [hasDerivWithinAt_pi] at hX ⊢; exact fun i ↦ hX ⟨i.1, by omega⟩
theorem hasDerivWithinAt_projVar {X : ℝ → (Fin 6 → ℝ)} {X' : Fin 6 → ℝ} {s : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X X' s t) :
    HasDerivWithinAt (fun u ↦ projVar (X u)) (projVar X') s t := by
  rw [hasDerivWithinAt_pi] at hX ⊢; exact fun i ↦ hX ⟨i.1 + 3, by omega⟩
theorem hasDerivWithinAt_stack6 {y z : ℝ → (Fin 3 → ℝ)} {y' z' : Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (hy : HasDerivWithinAt y y' s t) (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun u ↦ stack6 (y u) (z u)) (stack6 y' z') s t := by
  rw [hasDerivWithinAt_pi] at hy hz ⊢
  intro p; fin_cases p <;> [exact hy 0; exact hy 1; exact hy 2; exact hz 0; exact hz 1; exact hz 2]

/-- The $6 \times 6$ diagonal linear matrix $A$ of the extended system (Section 5). -/
def extTumorLinMatrix (N I : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![2 * N, 4 - I, -I, 2 * N, 4 - I, -I]
theorem extTumorLinMatrix_def (N I : ℝ) :
    extTumorLinMatrix N I = Matrix.diagonal ![2 * N, 4 - I, -I, 2 * N, 4 - I, -I] := rfl
/-- Embed a $3 \times 3$ matrix into the top-left $3 \times 3$ block of a $6 \times 6$ matrix. -/
def padTopLeft3to6 (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 3 then if hj : j.1 < 3 then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
@[simp, grind =] theorem padTopLeft3to6_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 6) :
    padTopLeft3to6 M i j =
      if hi : i.1 < 3 then if hj : j.1 < 3 then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 := rfl
theorem dotProduct_padTopLeft3to6_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 6 → ℝ) :
    dotProduct ((padTopLeft3to6 M).mulVec u) v =
      dotProduct (M.mulVec (projBase u)) (projBase v) := by
  simp only [dotProduct, Matrix.mulVec, sum_univ_six, Fin.sum_univ_three, padTopLeft3to6_apply,
    projBase_apply]; simp
/-- First $6 \times 6$ extended quadratic matrix $Q_1$ (top-left padded). -/
def extTumorQuad1 (H : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := padTopLeft3to6 (tumorQuad1 H)
/-- Second $6 \times 6$ extended quadratic matrix $Q_2$ (top-left padded). -/
def extTumorQuad2 (H : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := padTopLeft3to6 (tumorQuad2 H)
/-- Third $6 \times 6$ extended quadratic matrix $Q_3$ (top-left padded). -/
def extTumorQuad3 (H : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := padTopLeft3to6 (tumorQuad3 H)
/-- Fourth $6 \times 6$ extended quadratic matrix $Q_4$ for the linearized equation of $x_4$. -/
def extTumorQuad4 (H : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 3 => -2 | 0, 5 => -H | 2, 3 => -H | _, _ => 0
theorem extTumorQuad4_def (H : ℝ) : extTumorQuad4 H =
    Matrix.of fun i j ↦ match i, j with | 0, 3 => -2 | 0, 5 => -H | 2, 3 => -H | _, _ => 0 := rfl
/-- Fifth $6 \times 6$ extended quadratic matrix $Q_5$ for the linearized equation of $x_5$. -/
def extTumorQuad5 (H : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 3 => 1 | 1, 4 => -0.28 | 1, 5 => -0.5 * H | 2, 4 => -0.5 * H | 2, 5 => 0.002 | _, _ => 0
theorem extTumorQuad5_def (H : ℝ) : extTumorQuad5 H = Matrix.of fun i j ↦ match i, j with
    | 0, 3 => 1 | 1, 4 => -0.28 | 1, 5 => -0.5 * H | 2, 4 => -0.5 * H | 2, 5 => 0.002
    | _, _ => 0 := rfl
/-- Sixth $6 \times 6$ extended quadratic matrix $Q_6$ for the linearized equation of $x_6$. -/
def extTumorQuad6 (H : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 1, 4 => 0.14 | 1, 5 => 0.5 * H | 2, 4 => 0.5 * H | 2, 5 => -0.004 | _, _ => 0
theorem extTumorQuad6_def (H : ℝ) : extTumorQuad6 H = Matrix.of fun i j ↦ match i, j with
    | 1, 4 => 0.14 | 1, 5 => 0.5 * H | 2, 4 => 0.5 * H | 2, 5 => -0.004 | _, _ => 0 := rfl
theorem dotProduct_extTumorQuad4_mulVec (H : ℝ) (u v : Fin 6 → ℝ) :
    dotProduct ((extTumorQuad4 H).mulVec u) v =
      -2 * (u 3 * v 0) - H * (u 5 * v 0) - H * (u 3 * v 2) := by
  simp only [dotProduct, Matrix.mulVec, sum_univ_six, extTumorQuad4_def, Matrix.of_apply]; ring
theorem dotProduct_extTumorQuad5_mulVec (H : ℝ) (u v : Fin 6 → ℝ) :
    dotProduct ((extTumorQuad5 H).mulVec u) v = u 3 * v 0 - 0.28 * (u 4 * v 1) -
      0.5 * H * (u 5 * v 1) - 0.5 * H * (u 4 * v 2) + 0.002 * (u 5 * v 2) := by
  simp only [dotProduct, Matrix.mulVec, sum_univ_six, extTumorQuad5_def, Matrix.of_apply]; ring
theorem dotProduct_extTumorQuad6_mulVec (H : ℝ) (u v : Fin 6 → ℝ) :
    dotProduct ((extTumorQuad6 H).mulVec u) v = 0.14 * (u 4 * v 1) +
      0.5 * H * (u 5 * v 1) + 0.5 * H * (u 4 * v 2) - 0.004 * (u 5 * v 2) := by
  simp only [dotProduct, Matrix.mulVec, sum_univ_six, extTumorQuad6_def, Matrix.of_apply]; ring

/-- Canonical `QuadraticODE 6` representation of the 6D extended variational tumor system. -/
def extTumorODE (N H I : ℝ) : QuadraticODE 6 where
  lin := extTumorLinMatrix N I
  quad := ![extTumorQuad1 H, extTumorQuad2 H, extTumorQuad3 H,
    extTumorQuad4 H, extTumorQuad5 H, extTumorQuad6 H]
@[simp, grind =] theorem extTumorODE_lin (N H I : ℝ) :
    (extTumorODE N H I).lin = extTumorLinMatrix N I := rfl
@[simp, grind =] theorem extTumorODE_quad_zero (N H I : ℝ) :
    (extTumorODE N H I).quad 0 = extTumorQuad1 H := rfl
@[simp, grind =] theorem extTumorODE_quad_one (N H I : ℝ) :
    (extTumorODE N H I).quad 1 = extTumorQuad2 H := rfl
@[simp, grind =] theorem extTumorODE_quad_two (N H I : ℝ) :
    (extTumorODE N H I).quad 2 = extTumorQuad3 H := rfl
@[simp, grind =] theorem extTumorODE_quad_three (N H I : ℝ) :
    (extTumorODE N H I).quad 3 = extTumorQuad4 H := rfl
@[simp, grind =] theorem extTumorODE_quad_four (N H I : ℝ) :
    (extTumorODE N H I).quad 4 = extTumorQuad5 H := rfl
@[simp, grind =] theorem extTumorODE_quad_five (N H I : ℝ) :
    (extTumorODE N H I).quad 5 = extTumorQuad6 H := rfl

private lemma extTumorLinMatrix_mulVec_apply (N I : ℝ) (x : Fin 6 → ℝ) :
    ((extTumorLinMatrix N I).mulVec x) 0 = 2 * N * x 0 ∧
    ((extTumorLinMatrix N I).mulVec x) 1 = (4 - I) * x 1 ∧
    ((extTumorLinMatrix N I).mulVec x) 2 = -I * x 2 ∧
    ((extTumorLinMatrix N I).mulVec x) 3 = 2 * N * x 3 ∧
    ((extTumorLinMatrix N I).mulVec x) 4 = (4 - I) * x 4 ∧
    ((extTumorLinMatrix N I).mulVec x) 5 = -I * x 5 := by
  simp_rw [extTumorLinMatrix_def, Matrix.mulVec_diagonal]
  exact ⟨rfl, rfl, by simp [neg_mul], rfl, rfl, by simp [neg_mul]⟩

theorem projBase_extTumorODE_rhs (N H I : ℝ) (x : Fin 6 → ℝ) :
    projBase ((extTumorODE N H I).rhs x) = tumorRHS N H I (projBase x) := by
  obtain ⟨hm0, hm1, hm2, _⟩ := extTumorLinMatrix_mulVec_apply N I x; ext i; match i with
  | 0 => change ((extTumorODE N H I).rhs x) 0 = _
         rw [QuadraticODE.rhs_apply, QuadraticODE.quadMap_apply, extTumorODE_lin,
           extTumorODE_quad_zero, hm0, extTumorQuad1, dotProduct_padTopLeft3to6_mulVec,
           dotProduct_tumorQuad1_mulVec, tumorRHS_apply_zero]; simp; ring
  | 1 => change ((extTumorODE N H I).rhs x) 1 = _
         rw [QuadraticODE.rhs_apply, QuadraticODE.quadMap_apply, extTumorODE_lin,
           extTumorODE_quad_one, hm1, extTumorQuad2, dotProduct_padTopLeft3to6_mulVec,
           dotProduct_tumorQuad2_mulVec, tumorRHS_apply_one]; simp; ring
  | 2 => change ((extTumorODE N H I).rhs x) 2 = _
         rw [QuadraticODE.rhs_apply, QuadraticODE.quadMap_apply, extTumorODE_lin,
           extTumorODE_quad_two, hm2, extTumorQuad3, dotProduct_padTopLeft3to6_mulVec,
           dotProduct_tumorQuad3_mulVec, tumorRHS_apply_two]; simp; ring

theorem projVar_extTumorODE_rhs (N H I : ℝ) (x : Fin 6 → ℝ) :
    projVar ((extTumorODE N H I).rhs x) =
      tumorLinearizedRHS N H I (projBase x) (projVar x) := by
  obtain ⟨_, _, _, h3, h4, h5⟩ := extTumorLinMatrix_mulVec_apply N I x; ext i; match i with
  | 0 => change ((extTumorODE N H I).rhs x) 3 = _
         rw [QuadraticODE.rhs_apply, QuadraticODE.quadMap_apply, extTumorODE_lin,
           extTumorODE_quad_three, h3, dotProduct_extTumorQuad4_mulVec,
           tumorLinearizedRHS_apply_zero]; simp; ring
  | 1 => change ((extTumorODE N H I).rhs x) 4 = _
         rw [QuadraticODE.rhs_apply, QuadraticODE.quadMap_apply, extTumorODE_lin,
           extTumorODE_quad_four, h4, dotProduct_extTumorQuad5_mulVec,
           tumorLinearizedRHS_apply_one]; simp; ring
  | 2 => change ((extTumorODE N H I).rhs x) 5 = _
         rw [QuadraticODE.rhs_apply, QuadraticODE.quadMap_apply, extTumorODE_lin,
           extTumorODE_quad_five, h5, dotProduct_extTumorQuad6_mulVec,
           tumorLinearizedRHS_apply_two]; simp; ring

theorem extTumorODE_rhs_eq_stack6 (N H I : ℝ) (x : Fin 6 → ℝ) :
    (extTumorODE N H I).rhs x =
      stack6 (tumorRHS N H I (projBase x)) (tumorLinearizedRHS N H I (projBase x) (projVar x)) := by
  rw [← stack6_projBase_projVar ((extTumorODE N H I).rhs x), projBase_extTumorODE_rhs,
    projVar_extTumorODE_rhs]

theorem extTumorODE_rhs_eq_stack6_fderiv (N H I : ℝ) (x : Fin 6 → ℝ) :
    (extTumorODE N H I).rhs x = stack6 (tumorRHS N H I (projBase x))
      (fderiv ℝ (tumorRHS N H I) (projBase x) (projVar x)) := by
  rw [extTumorODE_rhs_eq_stack6, fderiv_tumorRHS_apply]

theorem extTumorODE_rhs_stack6 (N H I : ℝ) (y z : Fin 3 → ℝ) :
    (extTumorODE N H I).rhs (stack6 y z) =
      stack6 (tumorRHS N H I y) (tumorLinearizedRHS N H I y z) := by
  rw [extTumorODE_rhs_eq_stack6, projBase_stack6, projVar_stack6]

end Extended6DSystem

section ExtendedNormsAndErratum1

theorem l1MatrixNorm_extTumorLinMatrix (N I : ℝ) :
    l1MatrixNorm (extTumorLinMatrix N I) = l1MatrixNorm (tumorLinMatrix N I) := by
  have h00 : |2 * N| ≤ l1MatrixNorm (tumorLinMatrix N I) := by
    simpa only [tumorLinMatrix_zero_zero] using abs_apply_le_l1MatrixNorm (tumorLinMatrix N I) 0 0
  have h11 : |4 - I| ≤ l1MatrixNorm (tumorLinMatrix N I) := by
    simpa only [tumorLinMatrix_one_one] using abs_apply_le_l1MatrixNorm (tumorLinMatrix N I) 1 1
  have h22 : |-I| ≤ l1MatrixNorm (tumorLinMatrix N I) := by
    simpa only [tumorLinMatrix_two_two] using abs_apply_le_l1MatrixNorm (tumorLinMatrix N I) 2 2
  apply le_antisymm
  · rw [extTumorLinMatrix_def, l1MatrixNorm_diagonal_le_iff (l1MatrixNorm_nonneg _)]
    intro j; fin_cases j <;> assumption
  · rw [tumorLinMatrix_def, l1MatrixNorm_diagonal_le_iff (l1MatrixNorm_nonneg _)]
    intro j; rw [extTumorLinMatrix_def]; fin_cases j <;> first
      | simpa using abs_le_l1MatrixNorm_diagonal ![2 * N, 4 - I, -I, 2 * N, 4 - I, -I] 0
      | simpa using abs_le_l1MatrixNorm_diagonal ![2 * N, 4 - I, -I, 2 * N, 4 - I, -I] 1
      | simpa using abs_le_l1MatrixNorm_diagonal ![2 * N, 4 - I, -I, 2 * N, 4 - I, -I] 2
theorem l1MatrixNorm_padTopLeft3to6 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    l1MatrixNorm (padTopLeft3to6 M) = l1MatrixNorm M := by
  apply le_antisymm
  · rw [l1MatrixNorm_le_iff (l1MatrixNorm_nonneg M)]; intro j; by_cases hj : j.1 < 3
    · have hcol : (∑ i : Fin 6, |padTopLeft3to6 M i j|) = ∑ i : Fin 3, |M i ⟨j.1, hj⟩| := by
        simp only [sum_univ_six, Fin.sum_univ_three, padTopLeft3to6_apply]
        fin_cases j <;> simp at hj <;> simp
      rw [hcol]; exact col_sum_le_l1MatrixNorm M ⟨j.1, hj⟩
    · rw [Finset.sum_eq_zero fun i _ ↦ by simp [padTopLeft3to6_apply, hj]]
      exact l1MatrixNorm_nonneg M
  · rw [l1MatrixNorm_le_iff (l1MatrixNorm_nonneg (padTopLeft3to6 M))]; intro j
    have hcol : (∑ i : Fin 3, |M i j|) = ∑ i : Fin 6, |padTopLeft3to6 M i ⟨j.1, by omega⟩| := by
      simp only [sum_univ_six, Fin.sum_univ_three, padTopLeft3to6_apply]; fin_cases j <;> simp
    rw [hcol]; exact col_sum_le_l1MatrixNorm (padTopLeft3to6 M) ⟨j.1, by omega⟩
theorem l1MatrixNorm_extTumorQuad1 {H : ℝ} (hH : 1 ≤ H) : l1MatrixNorm (extTumorQuad1 H) = H := by
  rw [extTumorQuad1, l1MatrixNorm_padTopLeft3to6, l1MatrixNorm_tumorQuad1 hH]
theorem l1MatrixNorm_extTumorQuad2 {H : ℝ} (hH : 0.998 ≤ H) :
    l1MatrixNorm (extTumorQuad2 H) = 0.5 * H + 0.001 := by
  rw [extTumorQuad2, l1MatrixNorm_padTopLeft3to6, l1MatrixNorm_tumorQuad2 hH]
theorem l1MatrixNorm_extTumorQuad3 {H : ℝ} (hH : 0.136 ≤ H) :
    l1MatrixNorm (extTumorQuad3 H) = 0.5 * H + 0.002 := by
  rw [extTumorQuad3, l1MatrixNorm_padTopLeft3to6, l1MatrixNorm_tumorQuad3 hH]
theorem l1MatrixNorm_extTumorQuad4 {H : ℝ} (hH : 0 ≤ H) :
    l1MatrixNorm (extTumorQuad4 H) = H + 2 := by
  refine l1MatrixNorm_eq_of_col_bounds (by linarith) (fun j ↦ ?_) ⟨3, ?_⟩
  · fin_cases j <;> simp [sum_univ_six, extTumorQuad4_def, abs_of_nonneg hH] <;> linarith
  · simp [sum_univ_six, extTumorQuad4_def, abs_of_nonneg hH]; linarith
/-- **Repaired Erratum 1 (line 708)**: `‖Q₅‖₁ = max (0.5 * H + 0.28) 1` for `H ≥ 0`. -/
theorem l1MatrixNorm_extTumorQuad5 {H : ℝ} (hH : 0 ≤ H) :
    l1MatrixNorm (extTumorQuad5 H) = max (0.5 * H + 0.28) 1 := by
  have h4 : ∑ i : Fin 6, |extTumorQuad5 H i 4| = 0.5 * H + 0.28 := by
    simp only [sum_univ_six, extTumorQuad5_def, Matrix.of_apply, Fin.isValue, abs_zero, zero_add,
      add_zero, abs_neg]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.28), abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5), abs_of_nonneg hH]; ring
  have h5 : ∑ i : Fin 6, |extTumorQuad5 H i 5| = 0.5 * H + 0.002 := by
    simp only [sum_univ_six, extTumorQuad5_def, Matrix.of_apply, Fin.isValue, abs_zero, zero_add,
      add_zero]
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5), abs_of_nonneg hH,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.002)]
  refine l1MatrixNorm_eq_of_col_bounds (le_trans zero_le_one (le_max_right _ _)) (fun j ↦ ?_) ?_
  · fin_cases j
    · simp [extTumorQuad5_def]
    · simp [extTumorQuad5_def]
    · simp [extTumorQuad5_def]
    · simp [sum_univ_six, extTumorQuad5_def]
    · exact h4.trans_le (le_max_left _ _)
    · exact h5.trans_le (by linarith [le_max_left (0.5 * H + 0.28) 1])
  · rcases le_total (0.5 * H + 0.28) 1 with h | h
    · exact ⟨3, by simp [sum_univ_six, extTumorQuad5_def, max_eq_right h]⟩
    · exact ⟨4, by rw [h4, max_eq_left h]⟩
theorem l1MatrixNorm_extTumorQuad5_of_ge {H : ℝ} (hH : 1.44 ≤ H) :
    l1MatrixNorm (extTumorQuad5 H) = 0.5 * H + 0.28 := by
  rw [l1MatrixNorm_extTumorQuad5 (by linarith), max_eq_left (by linarith)]
/-- **Erratum 1 Counterexample (line 708)**: for `H > 1.44`, `max (0.5 * H + 0.002) 1` strictly
underestimates `l1MatrixNorm (extTumorQuad5 H)`; at `(5, 3, 0.7)`, `1.78 ≠ 1.502`. -/
theorem extTumorQuad5_paper_formula_counterexample :
    (0 : ℝ) ≤ 0.7 ∧ (1 : ℝ) < 3 ∧ (0 : ℝ) < 5 ∧
      l1MatrixNorm (extTumorQuad5 3) = 1.78 ∧ max (0.5 * 3 + 0.002) 1 = (1.502 : ℝ) ∧
      l1MatrixNorm (extTumorQuad5 3) ≠ max (0.5 * 3 + 0.002) 1 ∧
      (∀ H : ℝ, 1.44 < H → max (0.5 * H + 0.002) 1 < l1MatrixNorm (extTumorQuad5 H)) ∧
      ¬ (∀ H : ℝ, 1 < H → l1MatrixNorm (extTumorQuad5 H) = max (0.5 * H + 0.002) 1) := by
  have hlt : ∀ H : ℝ, 1.44 < H → max (0.5 * H + 0.002) 1 < l1MatrixNorm (extTumorQuad5 H) :=
    fun H hH ↦ by
      rw [l1MatrixNorm_extTumorQuad5_of_ge hH.le]; exact max_lt (by linarith) (by linarith)
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, (hlt 3 (by norm_num)).ne', hlt,
    fun hall ↦ (hlt 3 (by norm_num)).ne' (hall 3 (by norm_num))⟩
  rw [l1MatrixNorm_extTumorQuad5_of_ge (by norm_num)]; norm_num
theorem l1MatrixNorm_extTumorQuad6 {H : ℝ} (hH : 0 ≤ H) :
    l1MatrixNorm (extTumorQuad6 H) = 0.5 * H + 0.14 := by
  refine l1MatrixNorm_eq_of_col_bounds (by linarith) (fun j ↦ ?_) ⟨4, ?_⟩
  · fin_cases j <;>
      simp [sum_univ_six, extTumorQuad6_def, abs_of_nonneg hH] <;> norm_num <;> linarith
  · simp only [sum_univ_six, extTumorQuad6_def, Matrix.of_apply, Fin.isValue, abs_zero, zero_add,
      add_zero]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.14),
      abs_of_nonneg (by linarith : 0 ≤ 0.5 * H)]; ring
private lemma tumorODE_quad_l1MatrixNorm_le (N I : ℝ) {H : ℝ} (hH : 0 ≤ H) (p : Fin 3) :
    l1MatrixNorm ((tumorODE N H I).quad p) ≤ H + 2 := by
  rw [l1MatrixNorm_le_iff (by linarith)]; intro j; fin_cases p
  · change ∑ i, |tumorQuad1 H i j| ≤ H + 2
    fin_cases j <;> simp [Fin.sum_univ_three, tumorQuad1_apply, abs_of_nonneg hH] <;> linarith
  · change ∑ i, |tumorQuad2 H i j| ≤ H + 2
    fin_cases j <;> simp [Fin.sum_univ_three, tumorQuad2_apply, abs_mul, abs_of_nonneg hH] <;>
      norm_num <;> linarith
  · change ∑ i, |tumorQuad3 H i j| ≤ H + 2
    fin_cases j <;> simp [Fin.sum_univ_three, tumorQuad3_apply, abs_mul, abs_of_nonneg hH] <;>
      norm_num <;> linarith
/-- **Invariance of `μ = 6 * (H + 2)` (line 711)**. -/
theorem extTumorODE_mu_eq (N : ℝ) {H : ℝ} (I : ℝ) (hH : 0 ≤ H) :
    (extTumorODE N H I).mu = 6 * (H + 2) := by
  have hle : ∀ p : Fin 6, l1MatrixNorm ((extTumorODE N H I).quad p) ≤ H + 2 := fun p ↦ by
    fin_cases p
    · simpa [extTumorQuad1, l1MatrixNorm_padTopLeft3to6, tumorODE_quad_zero] using
        tumorODE_quad_l1MatrixNorm_le N I hH 0
    · simpa [extTumorQuad2, l1MatrixNorm_padTopLeft3to6, tumorODE_quad_one] using
        tumorODE_quad_l1MatrixNorm_le N I hH 1
    · simpa [extTumorQuad3, l1MatrixNorm_padTopLeft3to6, tumorODE_quad_two] using
        tumorODE_quad_l1MatrixNorm_le N I hH 2
    · exact (l1MatrixNorm_extTumorQuad4 hH).le
    · change l1MatrixNorm (extTumorQuad5 H) ≤ H + 2
      rw [l1MatrixNorm_extTumorQuad5 hH]; exact max_le (by linarith) (by linarith)
    · change l1MatrixNorm (extTumorQuad6 H) ≤ H + 2
      rw [l1MatrixNorm_extTumorQuad6 hH]; linarith
  simpa only [Nat.cast_ofNat] using (extTumorODE N H I).mu_eq_of_quad_bounds (by linarith) hle
    ⟨3, by rw [extTumorODE_quad_three, l1MatrixNorm_extTumorQuad4 hH]⟩
theorem tumorODE_h2_le_extTumorODE_h2 {N H I : ℝ} (hH : 0 ≤ H) (y₀ z₀ : Fin 3 → ℝ) :
    (tumorODE N H I).h2 y₀ ≤ (extTumorODE N H I).h2 (stack6 y₀ z₀) := by
  have hmu_le : (tumorODE N H I).mu ≤ (extTumorODE N H I).mu := by
    have hsup : ((Finset.univ : Finset (Fin 3)).sup
        fun p ↦ Real.toNNReal (l1MatrixNorm ((tumorODE N H I).quad p)) : NNReal) ≤ H + 2 := by
      rw [← Real.coe_toNNReal (H + 2) (by linarith), NNReal.coe_le_coe, Finset.sup_le_iff]
      exact fun p _ ↦ Real.toNNReal_le_toNNReal (tumorODE_quad_l1MatrixNorm_le N I hH p)
    rw [extTumorODE_mu_eq N I hH]
    have h3mu : (tumorODE N H I).mu ≤ 3 * (H + 2) := by
      rw [QuadraticODE.mu_def]
      simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hsup (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  have hlin_eq : l1MatrixNorm (extTumorODE N H I).lin = l1MatrixNorm (tumorODE N H I).lin := by
    rw [extTumorODE_lin, tumorODE_lin, l1MatrixNorm_extTumorLinMatrix]
  have hy_le : l1VecNorm y₀ ≤ l1VecNorm (stack6 y₀ z₀) := by
    rw [l1VecNorm_stack6]; linarith [l1VecNorm_nonneg z₀]
  by_cases hy : 1 < l1VecNorm y₀
  · rw [(tumorODE N H I).h2_of_gt_one hy,
      (extTumorODE N H I).h2_of_gt_one (lt_of_lt_of_le hy hy_le), hlin_eq]
    have hsq := pow_le_pow_left₀ (l1VecNorm_nonneg y₀) hy_le 2
    nlinarith [l1MatrixNorm_nonneg (tumorODE N H I).lin, l1VecNorm_nonneg y₀,
      l1VecNorm_nonneg (stack6 y₀ z₀), (tumorODE N H I).mu_nonneg, (extTumorODE N H I).mu_nonneg]
  · rw [(tumorODE N H I).h2_of_le_one (not_lt.mp hy)]
    have hstep := (extTumorODE N H I).l1MatrixNorm_lin_add_mu_le_h2 (stack6 y₀ z₀)
    rw [hlin_eq] at hstep; linarith
theorem extTumorODE_stepLength_le_tumorODE_stepLength {N H I δ : ℝ} (hH : 0 ≤ H) (hδ : 0 < δ)
    (y₀ z₀ : Fin 3 → ℝ) :
    (extTumorODE N H I).stepLength δ (stack6 y₀ z₀) ≤ (tumorODE N H I).stepLength δ y₀ := by
  rw [(extTumorODE N H I).stepLength_def, (tumorODE N H I).stepLength_def, inv_le_inv₀]
  · exact add_le_add_left (tumorODE_h2_le_extTumorODE_h2 hH y₀ z₀) δ
  · exact add_pos_of_nonneg_of_pos ((extTumorODE N H I).h2_nonneg _) hδ
  · exact add_pos_of_nonneg_of_pos ((tumorODE N H I).h2_nonneg _) hδ
end ExtendedNormsAndErratum1

section ExtendedRecurrenceAndStep11
/-- Cauchy-product auxiliary sum $r_{6,i} = \sum_{j=0}^i \alpha_{1,j} \alpha_{4,i-j}$. -/
def extTumorR6 (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 0 * α (i - j) 3
/-- Cauchy-product auxiliary sum $r_{7,i} = \sum_{j=0}^i \alpha_{3,j} \alpha_{4,i-j}$. -/
def extTumorR7 (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 2 * α (i - j) 3
/-- Cauchy-product auxiliary sum $r_{8,i} = \sum_{j=0}^i \alpha_{1,j} \alpha_{6,i-j}$. -/
def extTumorR8 (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 0 * α (i - j) 5
/-- Cauchy-product auxiliary sum $r_{9,i} = \sum_{j=0}^i \alpha_{2,j} \alpha_{5,i-j}$. -/
def extTumorR9 (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 1 * α (i - j) 4
/-- Cauchy-product auxiliary sum $r_{10,i} = \sum_{j=0}^i \alpha_{3,j} \alpha_{5,i-j}$. -/
def extTumorR10 (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 2 * α (i - j) 4
/-- Cauchy-product auxiliary sum $r_{11,i} = \sum_{j=0}^i \alpha_{2,j} \alpha_{6,i-j}$. -/
def extTumorR11 (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 1 * α (i - j) 5
/-- Cauchy-product auxiliary sum $r_{12,i} = \sum_{j=0}^i \alpha_{3,j} \alpha_{6,i-j}$. -/
def extTumorR12 (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), α j 2 * α (i - j) 5
theorem extTumorR6_def (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) :
    extTumorR6 α i = ∑ j ∈ Finset.range (i + 1), α j 0 * α (i - j) 3 := rfl
theorem extTumorR7_def (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) :
    extTumorR7 α i = ∑ j ∈ Finset.range (i + 1), α j 2 * α (i - j) 3 := rfl
theorem extTumorR8_def (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) :
    extTumorR8 α i = ∑ j ∈ Finset.range (i + 1), α j 0 * α (i - j) 5 := rfl
theorem extTumorR9_def (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) :
    extTumorR9 α i = ∑ j ∈ Finset.range (i + 1), α j 1 * α (i - j) 4 := rfl
theorem extTumorR10_def (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) :
    extTumorR10 α i = ∑ j ∈ Finset.range (i + 1), α j 2 * α (i - j) 4 := rfl
theorem extTumorR11_def (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) :
    extTumorR11 α i = ∑ j ∈ Finset.range (i + 1), α j 1 * α (i - j) 5 := rfl
theorem extTumorR12_def (α : ℕ → (Fin 6 → ℝ)) (i : ℕ) :
    extTumorR12 α i = ∑ j ∈ Finset.range (i + 1), α j 2 * α (i - j) 5 := rfl
private lemma sum_range_swap6 (α : ℕ → (Fin 6 → ℝ)) (a b : Fin 6) (i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), α j a * α (i - j) b) =
      ∑ j ∈ Finset.range (i + 1), α j b * α (i - j) a := by
  rw [← Finset.sum_range_reflect (fun j ↦ α j b * α (i - j) a) (i + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show i + 1 - 1 - j = i - j by omega, Nat.sub_sub_self hji, mul_comm]
theorem extTumorODE_powerCoeff_succ_three (N H I : ℝ) (x₀ : Fin 6 → ℝ) (i : ℕ) :
    (extTumorODE N H I).powerCoeff x₀ (i + 1) 3 =
      (2 * N * (extTumorODE N H I).powerCoeff x₀ i 3 -
        2 * extTumorR6 ((extTumorODE N H I).powerCoeff x₀) i -
        H * extTumorR7 ((extTumorODE N H I).powerCoeff x₀) i -
        H * extTumorR8 ((extTumorODE N H I).powerCoeff x₀) i) / ((i : ℝ) + 1) := by
  let α := (extTumorODE N H I).powerCoeff x₀
  obtain ⟨_, _, _, h3, _, _⟩ := extTumorLinMatrix_mulVec_apply N I (α i)
  have hq : (∑ j ∈ Finset.range (i + 1), dotProduct ((extTumorQuad4 H).mulVec (α j)) (α (i - j))) =
      -2 * extTumorR6 α i - H * extTumorR7 α i - H * extTumorR8 α i := by
    simp only [dotProduct_extTumorQuad4_mulVec, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_range_swap6 α 3 0 i, sum_range_swap6 α 3 2 i, sum_range_swap6 α 5 0 i,
      extTumorR6_def, extTumorR7_def, extTumorR8_def]; ring
  rw [(extTumorODE N H I).powerCoeff_succ_apply x₀ i 3, extTumorODE_lin, extTumorODE_quad_three,
    h3, hq, inv_mul_eq_div]; ring
theorem extTumorODE_powerCoeff_succ_four (N H I : ℝ) (x₀ : Fin 6 → ℝ) (i : ℕ) :
    (extTumorODE N H I).powerCoeff x₀ (i + 1) 4 =
      ((4 - I) * (extTumorODE N H I).powerCoeff x₀ i 4 +
        extTumorR6 ((extTumorODE N H I).powerCoeff x₀) i -
        0.28 * extTumorR9 ((extTumorODE N H I).powerCoeff x₀) i -
        0.5 * H * extTumorR10 ((extTumorODE N H I).powerCoeff x₀) i -
        0.5 * H * extTumorR11 ((extTumorODE N H I).powerCoeff x₀) i +
        0.002 * extTumorR12 ((extTumorODE N H I).powerCoeff x₀) i) / ((i : ℝ) + 1) := by
  let α := (extTumorODE N H I).powerCoeff x₀
  obtain ⟨_, _, _, _, h4, _⟩ := extTumorLinMatrix_mulVec_apply N I (α i)
  have hq : (∑ j ∈ Finset.range (i + 1), dotProduct ((extTumorQuad5 H).mulVec (α j)) (α (i - j))) =
      extTumorR6 α i - 0.28 * extTumorR9 α i - 0.5 * H * extTumorR10 α i -
        0.5 * H * extTumorR11 α i + 0.002 * extTumorR12 α i := by
    simp only [dotProduct_extTumorQuad5_mulVec, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_range_swap6 α 3 0 i, sum_range_swap6 α 4 1 i,
      sum_range_swap6 α 5 1 i, sum_range_swap6 α 4 2 i, sum_range_swap6 α 5 2 i,
      extTumorR6_def, extTumorR9_def, extTumorR10_def, extTumorR11_def, extTumorR12_def]; ring
  rw [(extTumorODE N H I).powerCoeff_succ_apply x₀ i 4, extTumorODE_lin, extTumorODE_quad_four,
    h4, hq, inv_mul_eq_div]; ring
theorem extTumorODE_powerCoeff_succ_five (N H I : ℝ) (x₀ : Fin 6 → ℝ) (i : ℕ) :
    (extTumorODE N H I).powerCoeff x₀ (i + 1) 5 =
      (-I * (extTumorODE N H I).powerCoeff x₀ i 5 +
        0.14 * extTumorR9 ((extTumorODE N H I).powerCoeff x₀) i +
        0.5 * H * extTumorR10 ((extTumorODE N H I).powerCoeff x₀) i +
        0.5 * H * extTumorR11 ((extTumorODE N H I).powerCoeff x₀) i -
        0.004 * extTumorR12 ((extTumorODE N H I).powerCoeff x₀) i) / ((i : ℝ) + 1) := by
  let α := (extTumorODE N H I).powerCoeff x₀
  obtain ⟨_, _, _, _, _, h5⟩ := extTumorLinMatrix_mulVec_apply N I (α i)
  have hq : (∑ j ∈ Finset.range (i + 1), dotProduct ((extTumorQuad6 H).mulVec (α j)) (α (i - j))) =
      0.14 * extTumorR9 α i + 0.5 * H * extTumorR10 α i +
        0.5 * H * extTumorR11 α i - 0.004 * extTumorR12 α i := by
    simp only [dotProduct_extTumorQuad6_mulVec, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_range_swap6 α 4 1 i, sum_range_swap6 α 5 1 i,
      sum_range_swap6 α 4 2 i, sum_range_swap6 α 5 2 i,
      extTumorR9_def, extTumorR10_def, extTumorR11_def, extTumorR12_def]; ring
  rw [(extTumorODE N H I).powerCoeff_succ_apply x₀ i 5, extTumorODE_lin, extTumorODE_quad_five,
    h5, hq, inv_mul_eq_div]; ring
theorem projBase_extTumorODE_powerCoeff (N H I : ℝ) (x₀ : Fin 6 → ℝ) (i : ℕ) :
    projBase ((extTumorODE N H I).powerCoeff x₀ i) =
      (tumorODE N H I).powerCoeff (projBase x₀) i := by
  induction i using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [QuadraticODE.powerCoeff_zero, QuadraticODE.powerCoeff_zero]
    | succ k =>
      have hk := ih k (Nat.lt_succ_self k); ext p
      rw [projBase_apply, (extTumorODE N H I).powerCoeff_succ_apply x₀ k ⟨p.1, by omega⟩,
        (tumorODE N H I).powerCoeff_succ_apply (projBase x₀) k p]; congr 2
      · rw [extTumorODE_lin, tumorODE_lin, extTumorLinMatrix_def, tumorLinMatrix_def,
          Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
        have hp := congrFun hk p; rw [projBase_apply] at hp; fin_cases p <;> simp_all
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hq : (extTumorODE N H I).quad ⟨p.1, by omega⟩ =
            padTopLeft3to6 ((tumorODE N H I).quad p) := by fin_cases p <;> rfl
        rw [hq, dotProduct_padTopLeft3to6_mulVec, ih j (Finset.mem_range.mp hj),
          ih (k - j) (Nat.lt_succ_of_le (Nat.sub_le k j))]
theorem projBase_extTumorODE_powerCoeff_stack6 (N H I : ℝ) (y₀ z₀ : Fin 3 → ℝ) (i : ℕ) :
    projBase ((extTumorODE N H I).powerCoeff (stack6 y₀ z₀) i) =
      (tumorODE N H I).powerCoeff y₀ i := by rw [projBase_extTumorODE_powerCoeff, projBase_stack6]
theorem projBase_extTumorODE_seriesSum_eq (N H I : ℝ) (y₀ z₀ : Fin 3 → ℝ) (t : ℝ) :
    projBase ((extTumorODE N H I).seriesSum (stack6 y₀ z₀) t) =
      (tumorODE N H I).seriesSum y₀ t := by
  ext p; rw [projBase_apply, QuadraticODE.seriesSum_apply, QuadraticODE.seriesSum_apply]
  refine tsum_congr fun i ↦ ?_
  have hc := congrFun (projBase_extTumorODE_powerCoeff_stack6 N H I y₀ z₀ i) p
  rw [projBase_apply] at hc; rw [hc]
theorem extTumorODE_seriesSum_projBase_eq_of_same_base (N H I : ℝ) (y₀ z₁ z₂ : Fin 3 → ℝ) (t : ℝ) :
    projBase ((extTumorODE N H I).seriesSum (stack6 y₀ z₁) t) =
      projBase ((extTumorODE N H I).seriesSum (stack6 y₀ z₂) t) := by
  rw [projBase_extTumorODE_seriesSum_eq, projBase_extTumorODE_seriesSum_eq]
theorem eqOn_Icc_of_hasDerivWithinAt_rhs {d : ℕ} (ode : QuadraticODE d) {a b : ℝ}
    {f g : ℝ → (Fin d → ℝ)} (hfa : f a = g a)
    (hf : ∀ s ∈ Set.Icc a b, HasDerivWithinAt f (ode.rhs (f s)) (Set.Icc a b) s)
    (hg : ∀ s ∈ Set.Icc a b, HasDerivWithinAt g (ode.rhs (g s)) (Set.Icc a b) s) :
    ∀ s ∈ Set.Icc a b, f s = g s := by
  by_cases hab : a ≤ b
  · have hfc : ContinuousOn f (Set.Icc a b) := fun s hs ↦ (hf s hs).continuousWithinAt
    have hgc : ContinuousOn g (Set.Icc a b) := fun s hs ↦ (hg s hs).continuousWithinAt
    obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
    exact fun s hs ↦ ODE_solution_unique_of_mem_Icc_right
      (fun _ _ ↦ ode.lipschitzOnWith_rhs_closedBall (max R₁ R₂)) hfc
      (fun u hu ↦ (hf u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (fun u hu ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact
        (hR₁ u (Set.Ico_subset_Icc_self hu)).trans (le_max_left R₁ R₂)) hgc
      (fun u hu ↦ (hg u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (fun u hu ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact
        (hR₂ u (Set.Ico_subset_Icc_self hu)).trans (le_max_right R₁ R₂)) hfa hs
  · exact fun s hs ↦ False.elim (hab (hs.1.trans hs.2))
private lemma hasDerivWithinAt_projBase_tumorODE {N H I τ : ℝ} {X : ℝ → (Fin 6 → ℝ)}
    (hX : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt X ((extTumorODE N H I).rhs (X s)) (Set.Icc 0 τ) s) :
    ∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt (fun u ↦ projBase (X u)) ((tumorODE N H I).rhs (projBase (X s)))
        (Set.Icc 0 τ) s := fun s hs ↦ by
  have hd := hasDerivWithinAt_projBase (hX s hs)
  rwa [projBase_extTumorODE_rhs, ← tumorODE_rhs_eq_tumorRHS] at hd
theorem projBase_extTumorODE_solution_eq_of_same_base (N H I τ : ℝ)
    {X₁ X₂ : ℝ → (Fin 6 → ℝ)} (h0 : projBase (X₁ 0) = projBase (X₂ 0))
    (hX₁ : ∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt X₁ ((extTumorODE N H I).rhs (X₁ s)) (Set.Icc 0 τ) s)
    (hX₂ : ∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt X₂ ((extTumorODE N H I).rhs (X₂ s)) (Set.Icc 0 τ) s) :
    ∀ t ∈ Set.Icc 0 τ, projBase (X₁ t) = projBase (X₂ t) :=
  eqOn_Icc_of_hasDerivWithinAt_rhs (tumorODE N H I) h0
    (hasDerivWithinAt_projBase_tumorODE hX₁) (hasDerivWithinAt_projBase_tumorODE hX₂)
theorem fgbfi_extTumorODE_projBase_eq (N H I R δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (Y₀ : Fin 3 → ℝ) (Z : Fin 3 → Fin 3 → ℝ) {y : ℝ → (Fin 3 → ℝ)} (hy0 : y 0 = Y₀)
    (hy : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt y (tumorRHS N H I (y s)) (Set.Icc 0 τ) s)
    {X : Fin 3 → ℝ → (Fin 6 → ℝ)} (hX0 : ∀ m, X m 0 = stack6 Y₀ (Z m))
    (hX_deriv : ∀ m, ∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt (X m) ((extTumorODE N H I).rhs (X m s)) (Set.Icc 0 τ) s)
    (hX_ball : ∀ m, ∀ s ∈ Set.Icc 0 τ, X m s ∈ attractorBall 6 R) (m : Fin 3) :
    projBase (fgbfiFinalState (extTumorODE N H I) R δ 1 τ
      (extTumorODE N H I).seriesSum hδ (stack6 Y₀ (Z m))) = y τ := by
  have hfg := fgbfi_exact_matches_ode_solution (extTumorODE N H I) hδ hτ (Or.inl rfl) (hX0 m)
    (by simpa [Set.uIcc_of_le hτ] using hX_deriv m) (by simpa [Set.uIcc_of_le hτ] using hX_ball m)
  rw [hfg.2.2.2.2, one_mul]
  exact eqOn_Icc_of_hasDerivWithinAt_rhs (tumorODE N H I) (f := fun s ↦ projBase (X m s)) (g := y)
    (by rw [hX0 m, projBase_stack6, hy0]) (hasDerivWithinAt_projBase_tumorODE (hX_deriv m))
    (fun s hs ↦ by rw [tumorODE_rhs_eq_tumorRHS_fun]; exact hy s hs) τ ⟨hτ, le_rfl⟩
theorem stack6_hasDerivWithinAt_extTumorODE_iff (N H I τ : ℝ) {y z : ℝ → (Fin 3 → ℝ)}
    (hy : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt y (tumorRHS N H I (y s)) (Set.Icc 0 τ) s) :
    (∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt (fun u ↦ stack6 (y u) (z u))
      ((extTumorODE N H I).rhs (stack6 (y s) (z s))) (Set.Icc 0 τ) s) ↔
    (∀ s ∈ Set.Icc 0 τ,
      HasDerivWithinAt z (fderiv ℝ (tumorRHS N H I) (y s) (z s)) (Set.Icc 0 τ) s) :=
  ⟨fun hX s hs ↦ by simpa only [projVar_stack6, projVar_extTumorODE_rhs, projBase_stack6,
      ← fderiv_tumorRHS_apply] using hasDerivWithinAt_projVar (hX s hs),
   fun hz s hs ↦ by rw [extTumorODE_rhs_stack6, ← fderiv_tumorRHS_apply]
                    exact hasDerivWithinAt_stack6 (hy s hs) (hz s hs)⟩
private lemma matrix_mulVec_norm_le_of_bounds {M : Matrix (Fin 3) (Fin 3) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i j : Fin 3, |M i j| ≤ C) (z : Fin 3 → ℝ) :
    ‖M.mulVec z‖ ≤ (3 * C) * ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  calc ‖(M.mulVec z) i‖ = |∑ j : Fin 3, M i j * z j| := by
        simp [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    _ ≤ ∑ j : Fin 3, |M i j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, C * ‖z‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hM i j)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z j) (abs_nonneg _) hC
    _ = 3 * C * ‖z‖ := by simp; ring
private lemma abs_sub3_le {a b c : ℝ} : |a - b - c| ≤ |a| + |b| + |c| :=
  (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
private lemma tumorJacobian_entry_bound {N H I B : ℝ} (hB : 0 ≤ B) {y : Fin 3 → ℝ}
    (hy : ‖y‖ ≤ B) (i j : Fin 3) :
    |tumorJacobian N H I y i j| ≤ 2 * |N| + 4 + |I| + (2 + 2 * |H|) * B := by
  have hyc : ∀ k : Fin 3, |y k| ≤ B := fun k ↦
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y k) hy
  have h0 := hyc 0; have h1 := hyc 1; have h2 := hyc 2
  have hN := abs_nonneg N; have hH := abs_nonneg H; have hI := abs_nonneg I
  have ha5 : |(0.5 : ℝ)| = 0.5 := abs_of_nonneg (by norm_num)
  fin_cases i <;> fin_cases j
  · change |2 * N - 2 * y 0 - H * y 2| ≤ _
    have ht := abs_sub3_le (a := 2 * N) (b := 2 * y 0) (c := H * y 2)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht; nlinarith
  · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  · change |-H * y 0| ≤ _; rw [abs_mul, abs_neg]; nlinarith
  · change |y 0| ≤ _; nlinarith
  · change |4 - I - 0.28 * y 1 - 0.5 * H * y 2| ≤ _
    have ht : |4 - I - 0.28 * y 1 - 0.5 * H * y 2| ≤ |4 - I| + |0.28 * y 1| + |0.5 * H * y 2| :=
      abs_sub3_le
    have h4 : |4 - I| ≤ 4 + |I| := by
      simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] using abs_sub 4 I
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.28), ha5] at ht
    nlinarith
  · change |-0.5 * H * y 1 + 0.002 * y 2| ≤ _
    have ht := abs_add_le (-0.5 * H * y 1) (0.002 * y 2)
    rw [abs_mul, abs_mul, abs_neg, abs_mul, ha5,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.002)] at ht; nlinarith
  · change |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
  · change |0.14 * y 1 + 0.5 * H * y 2| ≤ _
    have ht := abs_add_le (0.14 * y 1) (0.5 * H * y 2)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.14), ha5] at ht
    nlinarith
  · change |-I + 0.5 * H * y 1 - 0.004 * y 2| ≤ _
    have ht := (abs_sub (-I + 0.5 * H * y 1) (0.004 * y 2)).trans
      (add_le_add (abs_add_le (-I) (0.5 * H * y 1)) le_rfl)
    rw [abs_neg, abs_mul, abs_mul, abs_mul, ha5,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.004)] at ht; nlinarith
/-- Uniform Lipschitz bound on `tumorLinearizedRHS N H I y` when `‖y‖ ≤ B`. -/
theorem lipschitzWith_tumorLinearizedRHS (N H I : ℝ) {B : ℝ} (hB : 0 ≤ B) {y : Fin 3 → ℝ}
    (hy : ‖y‖ ≤ B) :
    LipschitzWith ⟨3 * (2 * |N| + 4 + |I| + (2 + 2 * |H|) * B), by positivity⟩
      (fun z ↦ tumorLinearizedRHS N H I y z) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, show tumorLinearizedRHS N H I y z₁ -
      tumorLinearizedRHS N H I y z₂ = tumorLinearizedRHS N H I y (z₁ - z₂) by
      simp only [tumorLinearizedRHS_def, Matrix.mulVec_sub]]
    exact matrix_mulVec_norm_le_of_bounds (by positivity)
      (fun i j ↦ tumorJacobian_entry_bound hB hy i j) _

private lemma hasDerivWithinAt_glue_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {z₁ z₂ : ℝ → E} (hz_eq : z₁ b = z₂ b)
    (hz₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt z₁ (f t (z₁ t)) (Set.Icc a b) t)
    (hz₂ : ∀ t ∈ Set.Icc b c, HasDerivWithinAt z₂ (f t (z₂ t)) (Set.Icc b c) t) :
    let z : ℝ → E := fun t ↦ if t ≤ b then z₁ t else z₂ t
    (∀ t ∈ Set.Icc a b, z t = z₁ t) ∧ (∀ t ∈ Set.Icc b c, z t = z₂ t) ∧
    (∀ t ∈ Set.Icc a c, HasDerivWithinAt z (f t (z t)) (Set.Icc a c) t) := by
  intro z
  have hzL : ∀ t ∈ Set.Icc a b, z t = z₁ t := fun t ht ↦ by simp [z, ht.2]
  have hzR : ∀ t ∈ Set.Icc b c, z t = z₂ t := fun t ht ↦ by
    by_cases htb : t ≤ b
    · simp [z, le_antisymm htb ht.1, hz_eq]
    · simp [z, htb]
  refine ⟨hzL, hzR, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · have h2 : HasDerivWithinAt z (f t (z t)) (Set.Icc a b) t := by
      rw [hzL t ⟨ht.1, hlt.le⟩]; exact (hz₁ t ⟨ht.1, hlt.le⟩).congr hzL (hzL t ⟨ht.1, hlt.le⟩)
    exact h2.mono_of_mem_nhdsWithin (eventually_nhdsWithin_iff.mpr
      (by filter_upwards [Iio_mem_nhds hlt] with u hu huc; exact ⟨huc.1, hu.le⟩))
  · have h1 : HasDerivWithinAt z (f t (z t)) (Set.Icc a t) t := by
      rw [hzL t ⟨hab, le_rfl⟩]; exact (hz₁ t ⟨hab, le_rfl⟩).congr hzL (hzL t ⟨hab, le_rfl⟩)
    have h2 : HasDerivWithinAt z (f t (z t)) (Set.Icc t c) t := by
      rw [hzR t ⟨le_rfl, hbc⟩]; exact (hz₂ t ⟨le_rfl, hbc⟩).congr hzR (hzR t ⟨le_rfl, hbc⟩)
    simpa only [Set.Icc_union_Icc_eq_Icc hab hbc] using h1.union h2
  · have h2 : HasDerivWithinAt z (f t (z t)) (Set.Icc b c) t := by
      rw [hzR t ⟨hgt.le, ht.2⟩]; exact (hz₂ t ⟨hgt.le, ht.2⟩).congr hzR (hzR t ⟨hgt.le, ht.2⟩)
    exact h2.mono_of_mem_nhdsWithin (eventually_nhdsWithin_iff.mpr
      (by filter_upwards [Ioi_mem_nhds hgt] with u hu huc; exact ⟨hu.le, huc.2⟩))

/-- Global existence and uniqueness of the linear variational ODE solution on `[a, b]`. -/
theorem existsUnique_variational_solution (N H I : ℝ) {Y : ℝ → (Fin 3 → ℝ)}
    {a b : ℝ} (hab : a ≤ b) (hY : ContinuousOn Y (Set.Icc a b)) (z₀ : Fin 3 → ℝ) :
    ∃ z : ℝ → (Fin 3 → ℝ), z a = z₀ ∧
      (∀ t ∈ Set.Icc a b,
        HasDerivWithinAt z (tumorLinearizedRHS N H I (Y t) (z t)) (Set.Icc a b) t) ∧
      (∀ z' : ℝ → (Fin 3 → ℝ), z' a = z₀ →
        (∀ t ∈ Set.Icc a b,
          HasDerivWithinAt z' (tumorLinearizedRHS N H I (Y t) (z' t)) (Set.Icc a b) t) →
        ∀ t ∈ Set.Icc a b, z' t = z t) := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hY
  let B := max 0 B₀; let BJ := 3 * (2 * |N| + 4 + |I| + (2 + 2 * |H|) * B)
  have hB : 0 ≤ B := le_max_left 0 B₀; have hBJ : 0 ≤ BJ := by positivity
  let f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t z ↦ tumorLinearizedRHS N H I (Y t) z
  have hf_lip : ∀ t ∈ Set.Icc a b, LipschitzWith ⟨BJ, hBJ⟩ (f t) := fun t ht ↦
    lipschitzWith_tumorLinearizedRHS N H I hB ((hB₀ t ht).trans (le_max_right 0 B₀))
  have hf_bound : ∀ t ∈ Set.Icc a b, ∀ z : Fin 3 → ℝ, ‖f t z‖ ≤ BJ * ‖z‖ := fun t ht z ↦ by
    have h := (hf_lip t ht).dist_le_mul z 0
    dsimp only [f] at h; rwa [dist_zero_right, tumorLinearizedRHS_zero_right, dist_zero_right] at h
  have hf_cont : ∀ x : Fin 3 → ℝ, ContinuousOn (f · x) (Set.Icc a b) := fun x ↦ by
    rw [continuousOn_pi]; intro i
    rw [show (fun t ↦ f t x i) = fun t ↦ tumorJacobian N H I (Y t) i 0 * x 0 +
        tumorJacobian N H I (Y t) i 1 * x 1 + tumorJacobian N H I (Y t) i 2 * x 2 by
      ext t; simp [f, tumorLinearizedRHS_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    exact (((continuous_tumorJacobian_apply N H I i 0).comp_continuousOn hY).mul_const _).add
      (((continuous_tumorJacobian_apply N H I i 1).comp_continuousOn hY).mul_const _) |>.add
      (((continuous_tumorJacobian_apply N H I i 2).comp_continuousOn hY).mul_const _)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * BJ * (b - a)); let m : ℕ := max 1 n
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n))
  have hstep_le : 2 * BJ * ((b - a) / m) ≤ 1 :=
    (show 2 * BJ * ((b - a) / m) = (2 * BJ * (b - a)) / m by ring).trans_le
      ((div_le_one hm_real).mpr (lt_of_lt_of_le hn (Nat.cast_le.mpr (le_max_right 1 n))).le)
  let h : ℝ := (b - a) / m; have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hm_real.le
  let pt : ℕ → ℝ := fun k ↦ a + k * h
  have hpt_mono : ∀ k, pt k ≤ pt (k + 1) := fun k ↦ by
    simp only [pt, Nat.cast_add, Nat.cast_one]; nlinarith
  have hpt_sub : ∀ k, a ≤ pt k := fun k ↦ by simp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hpt_le_b : ∀ k ≤ m, pt k ≤ b := fun k hk ↦ by
    simp only [pt, h]; calc a + k * ((b - a) / m) ≤ a + m * ((b - a) / m) := by gcongr
      _ = b := by field_simp; ring
  have hex : ∀ k ≤ m, ∃ z : ℝ → (Fin 3 → ℝ), z a = z₀ ∧
      ∀ t ∈ Set.Icc a (pt k), HasDerivWithinAt z (f t (z t)) (Set.Icc a (pt k)) t := by
    intro k; induction k with
    | zero =>
      refine fun _ ↦ ⟨fun _ ↦ z₀, rfl, fun t _ ↦ ?_⟩
      have hsub : (Set.Icc a (pt 0)).Subsingleton := fun x hx y hy ↦ by
        simp only [pt, Nat.cast_zero, zero_mul, add_zero, Set.mem_Icc] at hx hy; linarith
      exact ((HasFDerivWithinAt.of_subsingleton (f' := ContinuousLinearMap.smulRight
        (ContinuousLinearMap.id ℝ ℝ) (f t z₀)) hsub).hasDerivWithinAt).congr_deriv (by simp)
    | succ k ih =>
      intro hk; obtain ⟨z₁, hz₁0, hz₁⟩ := ih (Nat.le_of_succ_le hk)
      let zk := z₁ (pt k); let aRad : ℝ≥0 := ⟨‖zk‖ + 1, by positivity⟩
      let L : ℝ≥0 := ⟨2 * BJ * aRad.1, by positivity⟩
      have hpl : IsPicardLindelof f ⟨pt k, ⟨le_rfl, hpt_mono k⟩⟩ zk aRad 0 L ⟨BJ, hBJ⟩ :=
        { lipschitzOnWith := fun t ht ↦
            (hf_lip t ⟨(hpt_sub k).trans ht.1, ht.2.trans (hpt_le_b (k + 1) hk)⟩).lipschitzOnWith
          continuousOn := fun x _ ↦
            (hf_cont x).mono fun t ht ↦ ⟨(hpt_sub k).trans ht.1, ht.2.trans (hpt_le_b (k + 1) hk)⟩
          norm_le := fun t ht x hx ↦ by
            rw [Metric.mem_closedBall, dist_eq_norm] at hx
            have hle : ‖x‖ ≤ ‖x - zk‖ + ‖zk‖ := by
              simpa only [sub_add_cancel] using norm_add_le (x - zk) zk
            have hx_norm : ‖x‖ ≤ 2 * aRad.1 := by
              have : (aRad : ℝ) = ‖zk‖ + 1 := rfl; linarith [(hx : ‖x - zk‖ ≤ ‖zk‖ + 1)]
            exact (hf_bound t ⟨(hpt_sub k).trans ht.1, ht.2.trans (hpt_le_b (k + 1) hk)⟩ x).trans
              (by calc BJ * ‖x‖ ≤ BJ * (2 * aRad.1) := mul_le_mul_of_nonneg_left hx_norm hBJ
                    _ = L.1 := by dsimp [L]; ring)
          mul_max_le := by
            change L.1 * max (pt (k + 1) - pt k) (pt k - pt k) ≤ aRad.1 - 0
            rw [show pt (k + 1) - pt k = h by simp only [pt, Nat.cast_add, Nat.cast_one]; ring,
              sub_self, max_eq_left hh0, sub_zero]
            exact (show L.1 * h = (2 * BJ * h) * aRad.1 by dsimp [L]; ring).trans_le
              (by simpa using mul_le_mul_of_nonneg_right hstep_le aRad.2) }
      obtain ⟨z₂, hz₂0, hz₂⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      have hgl := hasDerivWithinAt_glue_Icc (hpt_sub k) (hpt_mono k) hz₂0.symm hz₁ hz₂
      exact ⟨fun t ↦ if t ≤ pt k then z₁ t else z₂ t,
        by rw [hgl.1 a ⟨le_rfl, hpt_sub k⟩, hz₁0], hgl.2.2⟩
  obtain ⟨z, hz0, hz⟩ := hex m le_rfl
  rw [show pt m = b by simp only [pt, h]; field_simp; ring] at hz
  exact ⟨z, hz0, hz, fun z' hz'0 hz' t ht ↦ ODE_solution_unique_of_mem_Icc_right
    (fun s hs ↦ (hf_lip s (Set.Ico_subset_Icc_self hs)).lipschitzOnWith)
    (fun s hs ↦ (hz' s hs).continuousWithinAt) (fun s hs ↦ (hz' s (Set.Ico_subset_Icc_self
      hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) (fun _ _ ↦ Set.mem_univ _)
    (fun s hs ↦ (hz s hs).continuousWithinAt) (fun s hs ↦ (hz s (Set.Ico_subset_Icc_self
      hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) (fun _ _ ↦ Set.mem_univ _)
    (hz'0.trans hz0.symm) ht⟩
end ExtendedRecurrenceAndStep11

end Papers.arxiv_2011_10664
