module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2010_16381.CrossField

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perforation Degree Constraint, Centered Differences, and Saddle-Point Hessian

This module formalizes the discrete topological perforation constraint and Newton–Raphson Lagrange
multiplier formulation from Macq, Reberol, Henrotte, Beaufort, Chemin, Remacle, and
Van Schaftingen, *Ginzburg-Landau energy and placement of singularities in generated cross fields*
(`arXiv:2010.16381`, Section 3.1.3, "Definition of the constraint for holed singularities",
lines 1591–1820). All results are proved under standard Lean axioms.

## Main declarations

- Angle differentials (lines 1602–1619, 1679): `hasDerivAt_arctan_div_first`,
  `hasDerivAt_arctan_div_first_unit`, `hasDerivAt_arctan_div_second`,
  `unitCircle_angleForm_eq_neg_deriv`, `unitCircle_standardAngleForm_eq_deriv`,
  `hasDerivAt_arctan_cos_div_sin`.
- Centered differences, symmetric matrix $M$, and 5-node table (lines 1685–1785):
  `centeredAngleStep`, `discreteHoleAngleSum`, `perforationMatrix`, `perforationMatrix_isSymm`,
  `dotProduct_perforationMatrix_mulVec_eq_two_mul`, `discreteHoleAngleSum_eq_sum_cross`,
  `perforationMatrix_five_table_entries`, `quadForm_perforationMatrix_five`,
  `quadForm_perforationMatrix_five_expanded`.
- Uniform winding evaluation and continuum limits ($m \to \infty$): `uniformWindingVec`,
  `discreteHoleAngleSum_uniformWinding`, `quadForm_perforationMatrix_uniformWinding`,
  `tendsto_discreteHoleAngleSum_uniformWinding`,
  `tendsto_quadForm_perforationMatrix_uniformWinding`.
- Lagrange multiplier constraint, Fréchet derivatives, and Hessian (lines 1786–1819):
  `lagrangeConstraint`, `gradXLagrangeConstraint`, `hasDerivAt_lagrangeConstraint_lam`,
  `hasFDerivAt_lagrangeConstraint_x`, `hasDerivAt_gradX_lagrangeConstraint_lam`,
  `hasFDerivAt_gradX_lagrangeConstraint_x`, `hasDerivAt_derivLam_lagrangeConstraint_lam`,
  `perforationLagrangian`, `perforationHessian`, `perforationHessianReg`.

## Formalization Notes (`arXiv:2010.16381`, Section 3.1.3)

- Lines 1602–1619, 1755–1788: $\phi = \arctan(v_1 / v_2)$ differentiates to $-d\varphi$ relative
  to the counterclockwise polar angle $\varphi$, and the $\pm 1$ entries of $M$ omit the factor
  $1/2$ from $(\Delta\phi)^{i,i+1}$, so $x^T M x \to -4\pi d$ rather than $+2\pi d$ (at $d = 1$,
  $m = 8$, $x^T M x = -8\sqrt{2} < 0$); see `erratum_section313_quadratic_factor_two_and_sign`.
- Lines 1804, 1813: $\partial^2 C_{\gamma_i}/\partial x^2 = 2\lambda_i M$ and top-left Hessian
  block $K + 2\lambda_i M$ omit $\lambda_i$ in the printed $2M$ and $K + 2M$; see
  `erratum_section313_hessian_missing_lambda`.
- Line 1596 (`\eqref{eq:generalConstraint}`) vs line 1181 (`\eqref{eq:fourSing}`): on a planar
  domain with $N_{\mathrm{int}} = 2$ internal holes, $\chi = -1$ and $\deg(g, \partial G) = -4$,
  so $\chi \deg(g, \partial G) = 4 \ne -4$; see `erratum_section313_constraint_chi_factor`.
-/

public section

noncomputable section

open Filter Finset Matrix Real Topology

namespace Papers.arxiv_2010_16381

/-! ### Section 1: Exact Angle Differentials -/

/-- Exact derivative of the swapped arctangent angle `t ↦ arctan (v₁ t / v₂ t)` away from
`v₂ t = 0`, matching `dφ = (v₂ dv₁ - v₁ dv₂) / (v₁² + v₂²)`. -/
theorem hasDerivAt_arctan_div_first {v₁ v₂ : ℝ → ℝ} {v₁' v₂' t : ℝ}
    (hv₁ : HasDerivAt v₁ v₁' t) (hv₂ : HasDerivAt v₂ v₂' t) (h₂ : v₂ t ≠ 0) :
    HasDerivAt (fun s ↦ Real.arctan (v₁ s / v₂ s))
      ((v₂ t * v₁' - v₁ t * v₂') / (v₁ t ^ 2 + v₂ t ^ 2)) t := by
  have hq : HasDerivAt (fun s ↦ v₁ s / v₂ s)
      ((v₁' * v₂ t - v₁ t * v₂') / v₂ t ^ 2) t := hv₁.div hv₂ h₂
  have hcomp := (Real.hasDerivAt_arctan (v₁ t / v₂ t)).comp t hq
  have hden : v₁ t ^ 2 + v₂ t ^ 2 ≠ 0 := by
    have hv₂sq : 0 < v₂ t ^ 2 := sq_pos_of_ne_zero h₂
    have hv₁sq : 0 ≤ v₁ t ^ 2 := sq_nonneg (v₁ t)
    linarith
  have hden1 : 1 + (v₁ t / v₂ t) ^ 2 ≠ 0 := by positivity
  change HasDerivAt (Real.arctan ∘ fun s ↦ v₁ s / v₂ s) _ t
  refine hcomp.congr_deriv ?_
  field_simp [h₂, hden, hden1]
  ring

/-- Unit-norm specialization of `hasDerivAt_arctan_div_first`: when `v₁ t ^ 2 + v₂ t ^ 2 = 1`,
the derivative reduces to `v₂ t * v₁' - v₁ t * v₂'`. -/
theorem hasDerivAt_arctan_div_first_unit {v₁ v₂ : ℝ → ℝ} {v₁' v₂' t : ℝ}
    (hv₁ : HasDerivAt v₁ v₁' t) (hv₂ : HasDerivAt v₂ v₂' t)
    (h₂ : v₂ t ≠ 0) (hunit : v₁ t ^ 2 + v₂ t ^ 2 = 1) :
    HasDerivAt (fun s ↦ Real.arctan (v₁ s / v₂ s)) (v₂ t * v₁' - v₁ t * v₂') t := by
  simpa [hunit] using hasDerivAt_arctan_div_first hv₁ hv₂ h₂

/-- Exact derivative of the standard polar angle `t ↦ arctan (v₂ t / v₁ t)` away from `v₁ t = 0`,
giving `dφ = (v₁ dv₂ - v₂ dv₁) / (v₁² + v₂²)`. -/
theorem hasDerivAt_arctan_div_second {v₁ v₂ : ℝ → ℝ} {v₁' v₂' t : ℝ}
    (hv₁ : HasDerivAt v₁ v₁' t) (hv₂ : HasDerivAt v₂ v₂' t) (h₁ : v₁ t ≠ 0) :
    HasDerivAt (fun s ↦ Real.arctan (v₂ s / v₁ s))
      ((v₁ t * v₂' - v₂ t * v₁') / (v₁ t ^ 2 + v₂ t ^ 2)) t := by
  simpa [add_comm] using hasDerivAt_arctan_div_first hv₂ hv₁ h₁

/-- Along a unit-circle parameterization `(cos (φ θ), sin (φ θ))` with `HasDerivAt φ φ' θ`,
the swapped angle 1-form `v₂ v₁' - v₁ v₂'` evaluates to `-φ'`. -/
theorem unitCircle_angleForm_eq_neg_deriv {φ : ℝ → ℝ} {φ' θ : ℝ} (hφ : HasDerivAt φ φ' θ) :
    Real.sin (φ θ) * deriv (fun s ↦ Real.cos (φ s)) θ -
      Real.cos (φ θ) * deriv (fun s ↦ Real.sin (φ s)) θ = -φ' := by
  have hv₁ : HasDerivAt (fun s ↦ Real.cos (φ s)) (-Real.sin (φ θ) * φ') θ :=
    (Real.hasDerivAt_cos (φ θ)).comp θ hφ
  have hv₂ : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ θ) * φ') θ :=
    (Real.hasDerivAt_sin (φ θ)).comp θ hφ
  rw [hv₁.deriv, hv₂.deriv]
  calc
    Real.sin (φ θ) * (-Real.sin (φ θ) * φ') - Real.cos (φ θ) * (Real.cos (φ θ) * φ')
        = -(Real.sin (φ θ) ^ 2 + Real.cos (φ θ) ^ 2) * φ' := by ring
    _ = -φ' := by rw [Real.sin_sq_add_cos_sq]; ring

/-- Along a unit-circle parameterization `(cos (φ θ), sin (φ θ))` with `HasDerivAt φ φ' θ`,
the standard polar angle 1-form `v₁ v₂' - v₂ v₁'` evaluates to `+φ'`. -/
theorem unitCircle_standardAngleForm_eq_deriv {φ : ℝ → ℝ} {φ' θ : ℝ} (hφ : HasDerivAt φ φ' θ) :
    Real.cos (φ θ) * deriv (fun s ↦ Real.sin (φ s)) θ -
      Real.sin (φ θ) * deriv (fun s ↦ Real.cos (φ s)) θ = φ' := by
  linarith [unitCircle_angleForm_eq_neg_deriv hφ]

/-- Away from `sin (φ θ) = 0`, the swapped arctangent `arctan (cos (φ s) / sin (φ s))` has exact
derivative `-φ'` at `θ`. -/
theorem hasDerivAt_arctan_cos_div_sin {φ : ℝ → ℝ} {φ' θ : ℝ}
    (hφ : HasDerivAt φ φ' θ) (hsin : Real.sin (φ θ) ≠ 0) :
    HasDerivAt (fun s ↦ Real.arctan (Real.cos (φ s) / Real.sin (φ s))) (-φ') θ := by
  have hv₁ : HasDerivAt (fun s ↦ Real.cos (φ s)) (-Real.sin (φ θ) * φ') θ :=
    (Real.hasDerivAt_cos (φ θ)).comp θ hφ
  have hv₂ : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ θ) * φ') θ :=
    (Real.hasDerivAt_sin (φ θ)).comp θ hφ
  have hunit : Real.cos (φ θ) ^ 2 + Real.sin (φ θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ θ)
  refine (hasDerivAt_arctan_div_first_unit hv₁ hv₂ hsin hunit).congr_deriv ?_
  calc
    Real.sin (φ θ) * (-Real.sin (φ θ) * φ') - Real.cos (φ θ) * (Real.cos (φ θ) * φ')
        = -(Real.sin (φ θ) ^ 2 + Real.cos (φ θ) ^ 2) * φ' := by ring
    _ = -φ' := by rw [Real.sin_sq_add_cos_sq]; ring

/-! ### Section 2: Centered Finite Differences and Symmetric Perforation Matrix -/

/-- Centered finite-difference angle increment at node `i` along an `m`-node cyclic hole polygon,
where `(i, 0)` stores `v₁ⁱ` and `(i, 1)` stores `v₂ⁱ`. -/
def centeredAngleStep {m : ℕ} (x : Fin m × Fin 2 → ℝ) (i : Fin m) : ℝ :=
  (1 / 2 : ℝ) * (x (i, 1) * (x (finRotate m i, 0) - x ((finRotate m).symm i, 0)) -
    x (i, 0) * (x (finRotate m i, 1) - x ((finRotate m).symm i, 1)))

/-- Evaluation of `centeredAngleStep` at a nodal vector `x` and index `i`. -/
theorem centeredAngleStep_def {m : ℕ} (x : Fin m × Fin 2 → ℝ) (i : Fin m) :
    centeredAngleStep x i =
      (1 / 2 : ℝ) * (x (i, 1) * (x (finRotate m i, 0) - x ((finRotate m).symm i, 0)) -
        x (i, 0) * (x (finRotate m i, 1) - x ((finRotate m).symm i, 1))) := by rfl

/-- Discrete total angle variation summed cyclically over all `m` nodes of a hole polygon. -/
def discreteHoleAngleSum {m : ℕ} (x : Fin m × Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin m, centeredAngleStep x i

/-- Evaluation of `discreteHoleAngleSum` at a nodal vector `x`. -/
theorem discreteHoleAngleSum_def {m : ℕ} (x : Fin m × Fin 2 → ℝ) :
    discreteHoleAngleSum x = ∑ i : Fin m, centeredAngleStep x i := by rfl

/-- By cyclic index shifting via `finRotate m`, the centered-difference sum telescopes into the
sum of adjacent 2D cross terms `v₂ⁱ v₁^{i+1} - v₁ⁱ v₂^{i+1}`. -/
theorem discreteHoleAngleSum_eq_sum_cross (m : ℕ) (x : Fin m × Fin 2 → ℝ) :
    discreteHoleAngleSum x =
      ∑ i : Fin m, (x (i, 1) * x (finRotate m i, 0) - x (i, 0) * x (finRotate m i, 1)) := by
  have hshift₁ : ∑ i : Fin m, x (i, 1) * x ((finRotate m).symm i, 0) =
      ∑ i : Fin m, x (i, 0) * x (finRotate m i, 1) :=
    Fintype.sum_equiv (finRotate m).symm _ _ fun i ↦ by rw [Equiv.apply_symm_apply, mul_comm]
  have hshift₂ : ∑ i : Fin m, x (i, 0) * x ((finRotate m).symm i, 1) =
      ∑ i : Fin m, x (i, 1) * x (finRotate m i, 0) :=
    Fintype.sum_equiv (finRotate m).symm _ _ fun i ↦ by rw [Equiv.apply_symm_apply, mul_comm]
  have hsplit : discreteHoleAngleSum x =
      (1 / 2 : ℝ) * ((∑ i : Fin m, x (i, 1) * x (finRotate m i, 0)) -
        (∑ i : Fin m, x (i, 0) * x (finRotate m i, 1)) +
        (∑ i : Fin m, x (i, 0) * x ((finRotate m).symm i, 1)) -
        (∑ i : Fin m, x (i, 1) * x ((finRotate m).symm i, 0))) := by
    rw [discreteHoleAngleSum_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [centeredAngleStep_def]
    ring
  rw [hsplit, hshift₁, hshift₂, Finset.sum_sub_distrib]
  ring

/-- Symmetric `2m × 2m` perforation constraint matrix indexed by `Fin m × Fin 2` coupling each
node `i` to its cyclic neighbors `i + 1` and `i - 1`. -/
def perforationMatrix (m : ℕ) : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ := fun p q ↦
  if p.2 = 0 ∧ q.2 = 1 then
    (if q.1 = finRotate m p.1 then (-1 : ℝ) else 0) +
      (if q.1 = (finRotate m).symm p.1 then (1 : ℝ) else 0)
  else if p.2 = 1 ∧ q.2 = 0 then
    (if q.1 = finRotate m p.1 then (1 : ℝ) else 0) +
      (if q.1 = (finRotate m).symm p.1 then (-1 : ℝ) else 0)
  else 0

/-- Definitional unfolding of `perforationMatrix`. -/
theorem perforationMatrix_def (m : ℕ) :
    perforationMatrix m = fun p q ↦
      if p.2 = 0 ∧ q.2 = 1 then
        (if q.1 = finRotate m p.1 then (-1 : ℝ) else 0) +
          (if q.1 = (finRotate m).symm p.1 then (1 : ℝ) else 0)
      else if p.2 = 1 ∧ q.2 = 0 then
        (if q.1 = finRotate m p.1 then (1 : ℝ) else 0) +
          (if q.1 = (finRotate m).symm p.1 then (-1 : ℝ) else 0)
      else 0 := by rfl

/-- Entrywise evaluation of `perforationMatrix`. -/
theorem perforationMatrix_apply (m : ℕ) (p q : Fin m × Fin 2) :
    perforationMatrix m p q =
      if p.2 = 0 ∧ q.2 = 1 then
        (if q.1 = finRotate m p.1 then (-1 : ℝ) else 0) +
          (if q.1 = (finRotate m).symm p.1 then (1 : ℝ) else 0)
      else if p.2 = 1 ∧ q.2 = 0 then
        (if q.1 = finRotate m p.1 then (1 : ℝ) else 0) +
          (if q.1 = (finRotate m).symm p.1 then (-1 : ℝ) else 0)
      else 0 := by rfl

/-- Diagonal `v₁`–`v₁` block entries of `perforationMatrix m` vanish identically. -/
@[simp]
theorem perforationMatrix_apply_zero_zero (m : ℕ) (i j : Fin m) :
    perforationMatrix m (i, 0) (j, 0) = 0 := by simp [perforationMatrix_apply]

/-- Diagonal `v₂`–`v₂` block entries of `perforationMatrix m` vanish identically. -/
@[simp]
theorem perforationMatrix_apply_one_one (m : ℕ) (i j : Fin m) :
    perforationMatrix m (i, 1) (j, 1) = 0 := by simp [perforationMatrix_apply]

/-- Off-diagonal `v₁`–`v₂` block entry of `perforationMatrix m`. -/
theorem perforationMatrix_apply_zero_one (m : ℕ) (i j : Fin m) :
    perforationMatrix m (i, 0) (j, 1) =
      (if j = finRotate m i then (-1 : ℝ) else 0) +
        (if j = (finRotate m).symm i then (1 : ℝ) else 0) := by simp [perforationMatrix_apply]

/-- Off-diagonal `v₂`–`v₁` block entry of `perforationMatrix m`. -/
theorem perforationMatrix_apply_one_zero (m : ℕ) (i j : Fin m) :
    perforationMatrix m (i, 1) (j, 0) =
      (if j = finRotate m i then (1 : ℝ) else 0) +
        (if j = (finRotate m).symm i then (-1 : ℝ) else 0) := by simp [perforationMatrix_apply]

/-- The perforation constraint matrix `perforationMatrix m` is symmetric for every `m`. -/
theorem perforationMatrix_isSymm (m : ℕ) : (perforationMatrix m).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have h₁ : (i = finRotate m j) ↔ (j = (finRotate m).symm i) := by
    rw [Equiv.eq_symm_apply, eq_comm]
  have h₂ : (i = (finRotate m).symm j) ↔ (j = finRotate m i) := by
    rw [Equiv.eq_symm_apply, eq_comm]
  fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · simp [perforationMatrix_apply_zero_zero]
  · simp only [transpose_apply, perforationMatrix_apply_one_zero,
      perforationMatrix_apply_zero_one, h₁, h₂, add_comm]
  · simp only [transpose_apply, perforationMatrix_apply_zero_one,
      perforationMatrix_apply_one_zero, h₁, h₂, add_comm]
  · simp [perforationMatrix_apply_one_one]

/-- First-component action of `perforationMatrix m` on a nodal vector `x`. -/
theorem perforationMatrix_mulVec_zero (m : ℕ) (x : Fin m × Fin 2 → ℝ) (i : Fin m) :
    (perforationMatrix m).mulVec x (i, 0) =
      x ((finRotate m).symm i, 1) - x (finRotate m i, 1) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    perforationMatrix_apply_zero_zero, zero_mul, zero_add, perforationMatrix_apply_zero_one,
    add_mul, Finset.sum_add_distrib, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- Second-component action of `perforationMatrix m` on a nodal vector `x`. -/
theorem perforationMatrix_mulVec_one (m : ℕ) (x : Fin m × Fin 2 → ℝ) (i : Fin m) :
    (perforationMatrix m).mulVec x (i, 1) =
      x (finRotate m i, 0) - x ((finRotate m).symm i, 0) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    perforationMatrix_apply_one_one, zero_mul, add_zero, perforationMatrix_apply_one_zero,
    add_mul, Finset.sum_add_distrib, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- The quadratic form `xᵀ (perforationMatrix m) x` equals `2 * discreteHoleAngleSum x` for every
`m` and every nodal vector `x`. -/
theorem dotProduct_perforationMatrix_mulVec_eq_two_mul (m : ℕ) (x : Fin m × Fin 2 → ℝ) :
    dotProduct x ((perforationMatrix m).mulVec x) = 2 * discreteHoleAngleSum x := by
  rw [dotProduct, Fintype.sum_prod_type, discreteHoleAngleSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two, perforationMatrix_mulVec_zero, perforationMatrix_mulVec_one,
    centeredAngleStep_def]
  ring

/-- Combined quadratic form identity in terms of adjacent cross products. -/
theorem dotProduct_perforationMatrix_mulVec_eq_two_mul_sum_cross
    (m : ℕ) (x : Fin m × Fin 2 → ℝ) :
    dotProduct x ((perforationMatrix m).mulVec x) =
      2 * ∑ i : Fin m, (x (i, 1) * x (finRotate m i, 0) - x (i, 0) * x (finRotate m i, 1)) := by
  rw [dotProduct_perforationMatrix_mulVec_eq_two_mul, discreteHoleAngleSum_eq_sum_cross]

private theorem finRotate_five_val :
    finRotate 5 0 = 1 ∧ finRotate 5 1 = 2 ∧ finRotate 5 2 = 3 ∧
    finRotate 5 3 = 4 ∧ finRotate 5 4 = 0 ∧
    (finRotate 5).symm 0 = 4 ∧ (finRotate 5).symm 1 = 0 ∧ (finRotate 5).symm 2 = 1 ∧
    (finRotate 5).symm 3 = 2 ∧ (finRotate 5).symm 4 = 3 := by decide

/-- Exact verification of all twenty nonzero entries of the 5-node perforation matrix
`perforationMatrix 5`. -/
theorem perforationMatrix_five_table_entries :
    let M := perforationMatrix 5
    M (0, 0) (1, 1) = -1 ∧ M (0, 0) (4, 1) = 1 ∧ M (0, 1) (1, 0) = 1 ∧ M (0, 1) (4, 0) = -1 ∧
    M (1, 0) (0, 1) = 1 ∧ M (1, 0) (2, 1) = -1 ∧ M (1, 1) (0, 0) = -1 ∧ M (1, 1) (2, 0) = 1 ∧
    M (2, 0) (1, 1) = 1 ∧ M (2, 0) (3, 1) = -1 ∧ M (2, 1) (1, 0) = -1 ∧ M (2, 1) (3, 0) = 1 ∧
    M (3, 0) (2, 1) = 1 ∧ M (3, 0) (4, 1) = -1 ∧ M (3, 1) (2, 0) = -1 ∧ M (3, 1) (4, 0) = 1 ∧
    M (4, 0) (0, 1) = -1 ∧ M (4, 0) (3, 1) = 1 ∧ M (4, 1) (0, 0) = 1 ∧ M (4, 1) (3, 0) = -1 := by
  dsimp only
  simp only [perforationMatrix_apply_zero_one, perforationMatrix_apply_one_zero,
    finRotate_five_val]
  norm_num

/-- All entries of `perforationMatrix 5` outside cyclically adjacent opposite-component pairs
vanish. -/
theorem perforationMatrix_five_eq_zero_of_not_adj (p q : Fin 5 × Fin 2)
    (h : p.2 = q.2 ∨ (q.1 ≠ finRotate 5 p.1 ∧ q.1 ≠ (finRotate 5).symm p.1)) :
    perforationMatrix 5 p q = 0 := by
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  rcases h with hab | ⟨h₁, h₂⟩
  · dsimp only at hab; subst hab
    fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> simp
  · dsimp only at h₁ h₂
    fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · exact perforationMatrix_apply_zero_zero 5 i j
    · rw [perforationMatrix_apply_zero_one, ite_eq_right_iff.mpr (fun c ↦ absurd c h₁),
        ite_eq_right_iff.mpr (fun c ↦ absurd c h₂), add_zero]
    · rw [perforationMatrix_apply_one_zero, ite_eq_right_iff.mpr (fun c ↦ absurd c h₁),
        ite_eq_right_iff.mpr (fun c ↦ absurd c h₂), add_zero]
    · exact perforationMatrix_apply_one_one 5 i j

/-- Exact compact expansion of `xᵀ (perforationMatrix 5) x` into five cyclic edge cross
products. -/
theorem quadForm_perforationMatrix_five (x : Fin 5 × Fin 2 → ℝ) :
    dotProduct x ((perforationMatrix 5).mulVec x) =
      2 * ((x (0, 1) * x (1, 0) - x (0, 0) * x (1, 1)) +
        (x (1, 1) * x (2, 0) - x (1, 0) * x (2, 1)) +
        (x (2, 1) * x (3, 0) - x (2, 0) * x (3, 1)) +
        (x (3, 1) * x (4, 0) - x (3, 0) * x (4, 1)) +
        (x (4, 1) * x (0, 0) - x (4, 0) * x (0, 1))) := by
  rw [dotProduct_perforationMatrix_mulVec_eq_two_mul_sum_cross, Fin.sum_univ_five]
  simp only [finRotate_apply]
  norm_num

/-- Exact ungrouped twenty-term nodal expansion of `xᵀ (perforationMatrix 5) x`. -/
theorem quadForm_perforationMatrix_five_expanded (x : Fin 5 × Fin 2 → ℝ) :
    dotProduct x ((perforationMatrix 5).mulVec x) =
      (x (0, 1) * x (1, 0) - x (0, 1) * x (4, 0) - x (0, 0) * x (1, 1) + x (0, 0) * x (4, 1)) +
      (x (1, 1) * x (2, 0) - x (1, 1) * x (0, 0) - x (1, 0) * x (2, 1) + x (1, 0) * x (0, 1)) +
      (x (2, 1) * x (3, 0) - x (2, 1) * x (1, 0) - x (2, 0) * x (3, 1) + x (2, 0) * x (1, 1)) +
      (x (3, 1) * x (4, 0) - x (3, 1) * x (2, 0) - x (3, 0) * x (4, 1) + x (3, 0) * x (2, 1)) +
      (x (4, 1) * x (0, 0) - x (4, 1) * x (3, 0) - x (4, 0) * x (0, 1) +
        x (4, 0) * x (3, 1)) := by
  rw [quadForm_perforationMatrix_five]
  ring

/-! ### Section 3: Uniform Winding Evaluation and Continuum Limit -/

/-- Uniform degree-`d` unit-circle vector field sampled at `m` equally spaced nodes around a hole:
component `0` is `cos (2π d i / m)` and component `1` is `sin (2π d i / m)`. -/
def uniformWindingVec (m : ℕ) (d : ℤ) : Fin m × Fin 2 → ℝ := fun p ↦
  if p.2 = 0 then Real.cos (2 * Real.pi * (d : ℝ) * (p.1 : ℕ) / (m : ℝ))
  else Real.sin (2 * Real.pi * (d : ℝ) * (p.1 : ℕ) / (m : ℝ))

/-- Definitional unfolding of `uniformWindingVec`. -/
theorem uniformWindingVec_def (m : ℕ) (d : ℤ) :
    uniformWindingVec m d = fun p ↦
      if p.2 = 0 then Real.cos (2 * Real.pi * (d : ℝ) * (p.1 : ℕ) / (m : ℝ))
      else Real.sin (2 * Real.pi * (d : ℝ) * (p.1 : ℕ) / (m : ℝ)) := by rfl

/-- First coordinate of `uniformWindingVec m d` at node `i`. -/
@[simp]
theorem uniformWindingVec_apply_zero (m : ℕ) (d : ℤ) (i : Fin m) :
    uniformWindingVec m d (i, 0) =
      Real.cos (2 * Real.pi * (d : ℝ) * (i : ℕ) / (m : ℝ)) := by simp [uniformWindingVec]

/-- Second coordinate of `uniformWindingVec m d` at node `i`. -/
@[simp]
theorem uniformWindingVec_apply_one (m : ℕ) (d : ℤ) (i : Fin m) :
    uniformWindingVec m d (i, 1) =
      Real.sin (2 * Real.pi * (d : ℝ) * (i : ℕ) / (m : ℝ)) := by simp [uniformWindingVec]

/-- Every node of `uniformWindingVec m d` has unit Euclidean norm. -/
theorem uniformWindingVec_unit (m : ℕ) (d : ℤ) (i : Fin m) :
    uniformWindingVec m d (i, 0) ^ 2 + uniformWindingVec m d (i, 1) ^ 2 = 1 := by
  simp [Real.cos_sq_add_sin_sq]

private theorem uniformWindingVec_finRotate {m : ℕ} (hm : 1 ≤ m) (d : ℤ) (i : Fin m) :
    uniformWindingVec m d (finRotate m i, 0) =
        Real.cos (2 * Real.pi * (d : ℝ) * (i : ℕ) / (m : ℝ) +
          2 * Real.pi * (d : ℝ) / (m : ℝ)) ∧
      uniformWindingVec m d (finRotate m i, 1) =
        Real.sin (2 * Real.pi * (d : ℝ) * (i : ℕ) / (m : ℝ) +
          2 * Real.pi * (d : ℝ) / (m : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [uniformWindingVec_apply_zero, uniformWindingVec_apply_one, coe_finRotate]
  split_ifs with hi
  · subst hi
    have hm0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have harg : 2 * Real.pi * (d : ℝ) * ((Fin.last n : Fin (n + 1)) : ℕ) / ((n + 1 : ℕ) : ℝ) +
        2 * Real.pi * (d : ℝ) / ((n + 1 : ℕ) : ℝ) = (0 : ℝ) + (d : ℝ) * (2 * Real.pi) := by
      simp only [Fin.val_last]; push_cast; field_simp [hm0]; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    simp
  · have harg : 2 * Real.pi * (d : ℝ) * ((i : ℕ) + 1 : ℕ) / ((n + 1 : ℕ) : ℝ) =
        2 * Real.pi * (d : ℝ) * (i : ℕ) / ((n + 1 : ℕ) : ℝ) +
          2 * Real.pi * (d : ℝ) / ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    exact ⟨congrArg Real.cos harg, congrArg Real.sin harg⟩

/-- Exact closed-form evaluation of `discreteHoleAngleSum` on the uniform degree-`d` winding field
for every `m ≥ 1`. -/
theorem discreteHoleAngleSum_uniformWinding {m : ℕ} (hm : 1 ≤ m) (d : ℤ) :
    discreteHoleAngleSum (uniformWindingVec m d) =
      -(m : ℝ) * Real.sin (2 * Real.pi * (d : ℝ) / (m : ℝ)) := by
  rw [discreteHoleAngleSum_eq_sum_cross]
  have hterm : ∀ i : Fin m,
      uniformWindingVec m d (i, 1) * uniformWindingVec m d (finRotate m i, 0) -
        uniformWindingVec m d (i, 0) * uniformWindingVec m d (finRotate m i, 1) =
        -Real.sin (2 * Real.pi * (d : ℝ) / (m : ℝ)) := by
    intro i
    rw [(uniformWindingVec_finRotate hm d i).1, (uniformWindingVec_finRotate hm d i).2,
      uniformWindingVec_apply_one, uniformWindingVec_apply_zero]
    set θ : ℝ := 2 * Real.pi * (d : ℝ) * (i : ℕ) / (m : ℝ)
    set α : ℝ := 2 * Real.pi * (d : ℝ) / (m : ℝ)
    have hsub := Real.sin_sub θ (θ + α)
    have harg : θ - (θ + α) = -α := by ring
    rw [harg, Real.sin_neg] at hsub
    linarith
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp

/-- Exact closed-form evaluation of `xᵀ (perforationMatrix m) x` on the uniform degree-`d`
winding field for every `m ≥ 1`. -/
theorem quadForm_perforationMatrix_uniformWinding {m : ℕ} (hm : 1 ≤ m) (d : ℤ) :
    dotProduct (uniformWindingVec m d) ((perforationMatrix m).mulVec (uniformWindingVec m d)) =
      -2 * (m : ℝ) * Real.sin (2 * Real.pi * (d : ℝ) / (m : ℝ)) := by
  rw [dotProduct_perforationMatrix_mulVec_eq_two_mul, discreteHoleAngleSum_uniformWinding hm]
  ring

/-- Continuum limit: as `m → ∞`, `discreteHoleAngleSum` on the uniform degree-`d` winding field
converges to `-2π d`. -/
theorem tendsto_discreteHoleAngleSum_uniformWinding (d : ℤ) :
    Tendsto (fun m : ℕ ↦ discreteHoleAngleSum (uniformWindingVec m d))
      atTop (nhds (-(2 * Real.pi * (d : ℝ)))) := by
  by_cases hd : d = 0
  · subst hd
    have hev : ∀ᶠ m : ℕ in atTop, discreteHoleAngleSum (uniformWindingVec m 0) = 0 := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [discreteHoleAngleSum_uniformWinding hm]
      simp
    simpa using tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · set c : ℝ := 2 * Real.pi * (d : ℝ)
    have hc : c ≠ 0 := by have : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd; positivity
    have hsin : Tendsto (fun h : ℝ ↦ Real.sin h / h) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa [Real.sin_zero, div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have harg : Tendsto (fun m : ℕ ↦ c / (m : ℝ)) atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact div_ne_zero hc (by positivity)
    have hprod : Tendsto (fun m : ℕ ↦ (-c) * (Real.sin (c / (m : ℝ)) / (c / (m : ℝ))))
        atTop (nhds (-c)) := by simpa using (hsin.comp harg).const_mul (-c)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [discreteHoleAngleSum_uniformWinding hm]
    have hmR : (m : ℝ) ≠ 0 := by positivity
    change (-c) * (Real.sin (c / (m : ℝ)) / (c / (m : ℝ))) = -(m : ℝ) * Real.sin (c / (m : ℝ))
    field_simp [hc, hmR]

/-- Continuum limit: as `m → ∞`, the quadratic form `xᵀ (perforationMatrix m) x` on the uniform
degree-`d` winding field converges to `-4π d`. -/
theorem tendsto_quadForm_perforationMatrix_uniformWinding (d : ℤ) :
    Tendsto
      (fun m : ℕ ↦
        dotProduct (uniformWindingVec m d)
          ((perforationMatrix m).mulVec (uniformWindingVec m d)))
      atTop (nhds (-(4 * Real.pi * (d : ℝ)))) := by
  have h := (tendsto_discreteHoleAngleSum_uniformWinding d).const_mul 2
  convert h using 1
  · ext m
    exact dotProduct_perforationMatrix_mulVec_eq_two_mul m (uniformWindingVec m d)
  · congr 1; ring

/-! ### Section 4: Lagrange Multiplier Constraint, Fréchet Derivatives, and Hessian -/

section LagrangeCalculus

variable {ι : Type*} [Fintype ι]

/-- Continuous linear functional `h ↦ dotProduct v h` on the finite-dimensional space `ι → ℝ`. -/
def dotProductCLM (v : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  (LinearMap.mk
    (toAddHom :=
      { toFun := fun h ↦ dotProduct v h
        map_add' := fun h₁ h₂ ↦ dotProduct_add v h₁ h₂ })
    (map_smul' := fun r h ↦ by simp [dotProduct_smul])).toContinuousLinearMap

/-- Definitional unfolding of `dotProductCLM`. -/
theorem dotProductCLM_def (v : ι → ℝ) :
    (dotProductCLM v : (ι → ℝ) → ℝ) = fun h ↦ dotProduct v h := by rfl

/-- Evaluation of `dotProductCLM v` on a tangent vector `h`. -/
@[simp]
theorem dotProductCLM_apply (v h : ι → ℝ) : dotProductCLM v h = dotProduct v h := by rfl

/-- Exact Fréchet derivative of a symmetric quadratic form `y ↦ yᵀ M y` on `ι → ℝ`. -/
theorem hasFDerivAt_quadForm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ dotProduct y (M.mulVec y))
      (dotProductCLM ((2 : ℝ) • M.mulVec x)) x := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := M.mulVecLin.toContinuousLinearMap
  have hterm : ∀ i : ι,
      HasFDerivAt (fun y : ι → ℝ ↦ y i * (M.mulVec y) i)
        (x i • ((ContinuousLinearMap.proj (R := ℝ) i).comp L) +
          (M.mulVec x) i • ContinuousLinearMap.proj (R := ℝ) i) x := fun i ↦ by
    have h₁ : HasFDerivAt (fun y : ι → ℝ ↦ y i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
      ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h₂ : HasFDerivAt (fun y : ι → ℝ ↦ (M.mulVec y) i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp L) x :=
      (((ContinuousLinearMap.proj (R := ℝ) i).comp L).hasFDerivAt (x := x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact h₁.mul h₂
  refine (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hterm i)).congr_fderiv ?_
  ext h
  simp only [dotProductCLM_apply, _root_.sum_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, smul_eq_mul, L]
  have hsym : dotProduct x (M.mulVec h) = dotProduct (M.mulVec x) h := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq]
  calc
    ∑ i : ι, (x i * (M.mulVec h) i + (M.mulVec x) i * h i)
        = dotProduct x (M.mulVec h) + dotProduct (M.mulVec x) h := by
          rw [Finset.sum_add_distrib, dotProduct, dotProduct]
    _ = 2 * dotProduct (M.mulVec x) h := by rw [hsym]; ring
    _ = dotProduct ((2 : ℝ) • M.mulVec x) h := by rw [smul_dotProduct, smul_eq_mul]

/-- Quadratic Lagrange multiplier constraint term `C(x, λ) = λ (xᵀ M x - c)`. -/
def lagrangeConstraint (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) (lam : ℝ) : ℝ :=
  lam * (dotProduct x (M.mulVec x) - c)

/-- Evaluation of `lagrangeConstraint` at `(x, lam)`. -/
theorem lagrangeConstraint_def (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) (lam : ℝ) :
    lagrangeConstraint M c x lam = lam * (dotProduct x (M.mulVec x) - c) := by rfl

/-- Spatial gradient `∂C / ∂x = 2 λ M x` of `lagrangeConstraint`. -/
def gradXLagrangeConstraint (M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ) : ι → ℝ :=
  (2 * lam) • M.mulVec x

/-- Evaluation of `gradXLagrangeConstraint` at `(x, lam)`. -/
theorem gradXLagrangeConstraint_def (M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ) :
    gradXLagrangeConstraint M x lam = (2 * lam) • M.mulVec x := by rfl

/-- Exact partial derivative `∂C / ∂λ = xᵀ M x - c`. -/
theorem hasDerivAt_lagrangeConstraint_lam (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) (lam : ℝ) :
    HasDerivAt (fun l : ℝ ↦ lagrangeConstraint M c x l)
      (dotProduct x (M.mulVec x) - c) lam := by
  simpa [lagrangeConstraint_def] using
    (hasDerivAt_id lam).mul_const (dotProduct x (M.mulVec x) - c)

/-- Exact Fréchet derivative `D_x C(x, λ)` for symmetric `M`, given by the gradient `2 λ M x`. -/
theorem hasFDerivAt_lagrangeConstraint_x {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (c : ℝ) (x : ι → ℝ) (lam : ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ lagrangeConstraint M c y lam)
      (dotProductCLM (gradXLagrangeConstraint M x lam)) x := by
  have h := ((hasFDerivAt_quadForm hM x).sub_const c).const_mul lam
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext hvec
  simp only [dotProductCLM_apply, gradXLagrangeConstraint_def, FunLike.coe_smul,
    Pi.smul_apply, smul_dotProduct, smul_eq_mul]
  ring

/-- Directional evaluation `D_x C(x, λ)(h) = 2 λ (M x) · h` for symmetric `M`. -/
theorem fderiv_lagrangeConstraint_x_apply {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (c : ℝ) (x h : ι → ℝ) (lam : ℝ) :
    fderiv ℝ (fun y : ι → ℝ ↦ lagrangeConstraint M c y lam) x h =
      2 * lam * dotProduct (M.mulVec x) h := by
  rw [(hasFDerivAt_lagrangeConstraint_x hM c x lam).fderiv, dotProductCLM_apply,
    gradXLagrangeConstraint_def, smul_dotProduct, smul_eq_mul]

/-- Exact mixed second derivative `∂/∂λ (2 λ M x) = 2 M x`. -/
theorem hasDerivAt_gradX_lagrangeConstraint_lam (M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ) :
    HasDerivAt (fun l : ℝ ↦ gradXLagrangeConstraint M x l) ((2 : ℝ) • M.mulVec x) lam := by
  have h := (hasDerivAt_id lam).smul_const ((2 : ℝ) • M.mulVec x)
  convert h using 1
  · ext l i
    simp only [gradXLagrangeConstraint_def, id_eq, Pi.smul_apply, smul_eq_mul]
    ring
  · simp

/-- Exact spatial second Fréchet derivative (Hessian) `D_x (2 λ M x) = 2 λ M`. -/
theorem hasFDerivAt_gradX_lagrangeConstraint_x (M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ gradXLagrangeConstraint M y lam)
      ((2 * lam) • M.mulVecLin.toContinuousLinearMap) x :=
  (((2 * lam) • M.mulVecLin.toContinuousLinearMap).hasFDerivAt (x := x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Exact multiplier second derivative `∂²C / ∂λ² = 0`. -/
theorem hasDerivAt_derivLam_lagrangeConstraint_lam
    (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) (lam : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ dotProduct x (M.mulVec x) - c) 0 lam :=
  hasDerivAt_const lam (dotProduct x (M.mulVec x) - c)

/-- Full quadratic Lagrangian `L(x, λ) = (1/2) xᵀ K x - bᵀ x + λ (xᵀ M x - c)`. -/
def perforationLagrangian (K M : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) (lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct x (K.mulVec x) - dotProduct b x + lagrangeConstraint M c x lam

/-- Evaluation of `perforationLagrangian` at `(x, lam)`. -/
theorem perforationLagrangian_def (K M : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ)
    (x : ι → ℝ) (lam : ℝ) :
    perforationLagrangian K M b c x lam =
      (1 / 2 : ℝ) * dotProduct x (K.mulVec x) - dotProduct b x +
        lagrangeConstraint M c x lam := by rfl

/-- Spatial gradient `∇_x L(x, λ) = K x - b + 2 λ M x` of `perforationLagrangian`. -/
def gradXPerforationLagrangian (K M : Matrix ι ι ℝ) (b : ι → ℝ) (x : ι → ℝ) (lam : ℝ) :
    ι → ℝ :=
  K.mulVec x - b + (2 * lam) • M.mulVec x

/-- Evaluation of `gradXPerforationLagrangian` at `(x, lam)`. -/
theorem gradXPerforationLagrangian_def (K M : Matrix ι ι ℝ) (b : ι → ℝ)
    (x : ι → ℝ) (lam : ℝ) :
    gradXPerforationLagrangian K M b x lam = K.mulVec x - b + (2 * lam) • M.mulVec x := by rfl

/-- Exact spatial Fréchet derivative `D_x L(x, λ)` for symmetric `K` and `M`. -/
theorem hasFDerivAt_perforationLagrangian_x {K M : Matrix ι ι ℝ} (hK : K.IsSymm) (hM : M.IsSymm)
    (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) (lam : ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ perforationLagrangian K M b c y lam)
      (dotProductCLM (gradXPerforationLagrangian K M b x lam)) x := by
  have h₁ := (hasFDerivAt_quadForm hK x).const_mul (1 / 2 : ℝ)
  have h₂ : HasFDerivAt (fun y : ι → ℝ ↦ dotProduct b y) (dotProductCLM b) x :=
    ((dotProductCLM b).hasFDerivAt (x := x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h₃ := hasFDerivAt_lagrangeConstraint_x hM c x lam
  have hsum := (h₁.fun_sub h₂).fun_add h₃
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext hvec
  simp only [dotProductCLM_apply, gradXPerforationLagrangian_def, gradXLagrangeConstraint_def,
    _root_.add_apply, _root_.sub_apply, _root_.smul_apply, add_dotProduct, sub_dotProduct,
    smul_dotProduct, smul_eq_mul]
  ring

/-- Exact multiplier derivative `∂L / ∂λ = xᵀ M x - c` of `perforationLagrangian`. -/
theorem hasDerivAt_perforationLagrangian_lam (K M : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ)
    (x : ι → ℝ) (lam : ℝ) :
    HasDerivAt (fun l : ℝ ↦ perforationLagrangian K M b c x l)
      (dotProduct x (M.mulVec x) - c) lam := by
  have h := (hasDerivAt_const lam
    ((1 / 2 : ℝ) * dotProduct x (K.mulVec x) - dotProduct b x)).fun_add
      (hasDerivAt_lagrangeConstraint_lam M c x lam)
  simpa [perforationLagrangian_def] using h

/-- Exact spatial Hessian `D_x (∇_x L(x, λ)) = K + 2 λ M`. -/
theorem hasFDerivAt_gradX_perforationLagrangian_x (K M : Matrix ι ι ℝ) (b : ι → ℝ)
    (x : ι → ℝ) (lam : ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ gradXPerforationLagrangian K M b y lam)
      ((K + (2 * lam) • M).mulVecLin.toContinuousLinearMap) x := by
  have hlin := ((K + (2 * lam) • M).mulVecLin.toContinuousLinearMap).hasFDerivAt (x := x)
  have h := hlin.sub_const b
  convert h using 1
  ext y i
  simp [gradXPerforationLagrangian_def]
  ring

/-- Exact mixed derivative `∂/∂λ (∇_x L(x, λ)) = 2 M x`. -/
theorem hasDerivAt_gradX_perforationLagrangian_lam (K M : Matrix ι ι ℝ) (b : ι → ℝ)
    (x : ι → ℝ) (lam : ℝ) :
    HasDerivAt (fun l : ℝ ↦ gradXPerforationLagrangian K M b x l) ((2 : ℝ) • M.mulVec x) lam := by
  have h := (hasDerivAt_const lam (K.mulVec x - b)).fun_add
    (hasDerivAt_gradX_lagrangeConstraint_lam M x lam)
  simpa [gradXPerforationLagrangian_def, gradXLagrangeConstraint_def] using h

/-- Exact saddle-point Hessian block matrix `[[K + 2λM, 2Mx], [(2Mx)ᵀ, 0]]` on `ι ⊕ Unit`. -/
def perforationHessian (K M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (K + (2 * lam) • M) (Matrix.of fun i _ ↦ ((2 : ℝ) • M.mulVec x) i)
    (Matrix.of fun _ j ↦ ((2 : ℝ) • M.mulVec x) j) 0

/-- Definitional unfolding of `perforationHessian`. -/
theorem perforationHessian_def (K M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ) :
    perforationHessian K M x lam =
      Matrix.fromBlocks (K + (2 * lam) • M) (Matrix.of fun i _ ↦ ((2 : ℝ) • M.mulVec x) i)
        (Matrix.of fun _ j ↦ ((2 : ℝ) • M.mulVec x) j) 0 := by rfl

/-- Regularized saddle-point Hessian `[[K + 2λM, 2Mx], [(2Mx)ᵀ, 1]]` obtained by setting the
`(2, 2)` multiplier block to `1` when the unregularized Hessian is singular. -/
def perforationHessianReg (K M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (K + (2 * lam) • M) (Matrix.of fun i _ ↦ ((2 : ℝ) • M.mulVec x) i)
    (Matrix.of fun _ j ↦ ((2 : ℝ) • M.mulVec x) j) (Matrix.of fun _ _ ↦ (1 : ℝ))

/-- Definitional unfolding of `perforationHessianReg`. -/
theorem perforationHessianReg_def (K M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ) :
    perforationHessianReg K M x lam =
      Matrix.fromBlocks (K + (2 * lam) • M) (Matrix.of fun i _ ↦ ((2 : ℝ) • M.mulVec x) i)
        (Matrix.of fun _ j ↦ ((2 : ℝ) • M.mulVec x) j) (Matrix.of fun _ _ ↦ (1 : ℝ)) := by rfl

/-- The saddle-point Hessian `perforationHessian K M x lam` is symmetric when `K` and `M` are. -/
theorem perforationHessian_isSymm {K M : Matrix ι ι ℝ} (hK : K.IsSymm) (hM : M.IsSymm)
    (x : ι → ℝ) (lam : ℝ) : (perforationHessian K M x lam).IsSymm := by
  ext p q
  cases p <;> cases q <;> simp [perforationHessian_def, hK.apply, hM.apply]

/-- The regularized saddle-point Hessian is symmetric for symmetric `K`, `M`. -/
theorem perforationHessianReg_isSymm {K M : Matrix ι ι ℝ} (hK : K.IsSymm) (hM : M.IsSymm)
    (x : ι → ℝ) (lam : ℝ) : (perforationHessianReg K M x lam).IsSymm := by
  ext p q
  cases p <;> cases q <;> simp [perforationHessianReg_def, hK.apply, hM.apply]

/-- Action of `perforationHessian` on the spatial block of a Newton step `(dx, dlam)`. -/
theorem perforationHessian_mulVec_inl (K M : Matrix ι ι ℝ) (x dx : ι → ℝ) (lam dlam : ℝ) (i : ι) :
    (perforationHessian K M x lam).mulVec (Sum.elim dx (fun _ ↦ dlam)) (Sum.inl i) =
      ((K + (2 * lam) • M).mulVec dx + dlam • ((2 : ℝ) • M.mulVec x)) i := by
  simp [perforationHessian_def, mulVec, dotProduct, mul_comm]

/-- Action of `perforationHessian` on the multiplier block of a Newton step `(dx, dlam)`. -/
theorem perforationHessian_mulVec_inr (K M : Matrix ι ι ℝ) (x dx : ι → ℝ) (lam dlam : ℝ) :
    (perforationHessian K M x lam).mulVec (Sum.elim dx (fun _ ↦ dlam)) (Sum.inr ()) =
      dotProduct ((2 : ℝ) • M.mulVec x) dx := by
  simp [perforationHessian_def, mulVec, dotProduct]

/-- The `(2, 2)` multiplier block entry of `perforationHessian` equals `0`. -/
@[simp]
theorem perforationHessian_inr_inr (K M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ) :
    perforationHessian K M x lam (Sum.inr ()) (Sum.inr ()) = 0 := by rfl

/-- The `(2, 2)` multiplier block entry of `perforationHessianReg` equals `1`. -/
@[simp]
theorem perforationHessianReg_inr_inr (K M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ) :
    perforationHessianReg K M x lam (Sum.inr ()) (Sum.inr ()) = 1 := by rfl

end LagrangeCalculus

/-! ### Section 5: Compiled-Source Discrepancy Counterexamples -/

/-- Counterexample to the quadratic constraint normalization `xᵀ M x = 2π d` with the sign of
`φ = arctan (v₁ / v₂)` and unhalved `±1` matrix entries: for a counterclockwise unit winding field
of degree `d = 1`, `xᵀ M x` converges to `-4π` (not `+2π`), and on an octagon (`m = 8`) it equals
`-8√2 < 0`. -/
theorem erratum_section313_quadratic_factor_two_and_sign :
    dotProduct (uniformWindingVec 8 1)
        ((perforationMatrix 8).mulVec (uniformWindingVec 8 1)) = -8 * Real.sqrt 2 ∧
      dotProduct (uniformWindingVec 8 1)
        ((perforationMatrix 8).mulVec (uniformWindingVec 8 1)) < 0 ∧
      Tendsto (fun m : ℕ ↦ dotProduct (uniformWindingVec m 1)
        ((perforationMatrix m).mulVec (uniformWindingVec m 1))) atTop (nhds (-(4 * Real.pi))) ∧
      -(4 * Real.pi) ≠ 2 * Real.pi := by
  have h8 : dotProduct (uniformWindingVec 8 1)
      ((perforationMatrix 8).mulVec (uniformWindingVec 8 1)) = -8 * Real.sqrt 2 := by
    rw [quadForm_perforationMatrix_uniformWinding (by decide : 1 ≤ 8) 1]
    have harg : 2 * Real.pi * ((1 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi / 4 := by push_cast; ring
    rw [harg, Real.sin_pi_div_four]
    push_cast
    ring
  have hneg : -8 * Real.sqrt 2 < 0 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hlim : Tendsto (fun m : ℕ ↦ dotProduct (uniformWindingVec m 1)
      ((perforationMatrix m).mulVec (uniformWindingVec m 1))) atTop (nhds (-(4 * Real.pi))) := by
    simpa using tendsto_quadForm_perforationMatrix_uniformWinding 1
  exact ⟨h8, h8 ▸ hneg, hlim, by linarith [Real.pi_pos]⟩

/-- Counterexample showing that the spatial Hessian `∂²C / ∂x² = 2λ M` differs from `2M` for every
`λ ≠ 1` on the 5-node perforation matrix `perforationMatrix 5`. -/
theorem erratum_section313_hessian_missing_lambda {lam : ℝ} (hlam : lam ≠ 1)
    (x : Fin 5 × Fin 2 → ℝ) :
    (2 * lam) • perforationMatrix 5 ≠ (2 : ℝ) • perforationMatrix 5 ∧
      fderiv ℝ (fun y ↦ gradXLagrangeConstraint (perforationMatrix 5) y lam) x ≠
        (2 : ℝ) • (perforationMatrix 5).mulVecLin.toContinuousLinearMap := by
  have hM01 : perforationMatrix 5 (0, 0) (1, 1) = -1 := perforationMatrix_five_table_entries.1
  have hmat : (2 * lam) • perforationMatrix 5 ≠ (2 : ℝ) • perforationMatrix 5 := by
    intro heq
    have hent := congr_fun (congr_fun heq (0, 0)) (1, 1)
    simp only [Matrix.smul_apply, smul_eq_mul, hM01] at hent
    exact hlam (by linarith)
  have hfderiv : fderiv ℝ (fun y ↦ gradXLagrangeConstraint (perforationMatrix 5) y lam) x ≠
      (2 : ℝ) • (perforationMatrix 5).mulVecLin.toContinuousLinearMap := by
    rw [(hasFDerivAt_gradX_lagrangeConstraint_x (perforationMatrix 5) x lam).fderiv]
    intro heq
    let e : Fin 5 × Fin 2 → ℝ := fun p ↦ if p = (1, 1) then 1 else 0
    have happ := congr_fun (DFunLike.congr_fun heq e) (0, 0)
    simp only [FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap',
      mulVecLin_apply, smul_eq_mul] at happ
    have h1 : (finRotate 5 0, (1 : Fin 2)) = (1, 1) := by decide
    have h2 : ((finRotate 5).symm 0, (1 : Fin 2)) ≠ (1, 1) := by decide
    have hmul : (perforationMatrix 5).mulVec e (0, 0) = -1 := by
      rw [perforationMatrix_mulVec_zero]
      dsimp only [e]
      rw [h1, ite_eq_right_iff.mpr (fun c ↦ absurd c h2),
        ite_eq_left_iff.mpr (fun c ↦ absurd rfl c)]
      norm_num
    rw [hmul] at happ
    exact hlam (by linarith)
  exact ⟨hmat, hfderiv⟩

/-- Fourth-power normalization identity for `unitCircleOfNeZero`. -/
private theorem coe_pow_four_unitCircleOfNeZero {z : ℂ} (hz : z ≠ 0) :
    ((unitCircleOfNeZero z hz ^ 4 : Circle) : ℂ) = (‖z ^ 4‖⁻¹ : ℝ) • z ^ 4 := by
  rw [Circle.coe_pow, coe_unitCircleOfNeZero, smul_pow, norm_pow, inv_pow]

/-- Circle degree `1` for the normalized boundary trace of `z ↦ (z - 1/2)(z + 1/2) conj z` along
either hole circle `∂B(s/2, 1/4)` (`s = ±1`). -/
private theorem circleDegree_twoHole_branch (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let h : ℂ → ℂ := fun z ↦ (z - (1 / 2 : ℂ)) * (z + (1 / 2 : ℂ)) * starRingEnd ℂ z
    let f : Circle → ℂ := fun w ↦ h (((s / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * (w : ℂ))
    ∃ (hf_ne : ∀ w : Circle, f w ≠ 0),
      (⟨fun w ↦ unitCircleOfNeZero (f w) (hf_ne w),
          continuous_unitCircleOfNeZero (by dsimp only [f, h]; fun_prop) hf_ne⟩ :
        C(Circle, Circle)).circleDegree = 1 := by
  dsimp only
  let h : ℂ → ℂ := fun z ↦ (z - (1 / 2 : ℂ)) * (z + (1 / 2 : ℂ)) * starRingEnd ℂ z
  let f : Circle → ℂ := fun w ↦ h (((s / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * (w : ℂ))
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_norm : ‖(s : ℂ)‖ = 1 := by
    rw [Complex.norm_real]; rcases hs with rfl | rfl <;> norm_num
  have hwc : ∀ w : Circle, (w : ℂ) * starRingEnd ℂ (w : ℂ) = 1 := fun w ↦ by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hf_exp : ∀ w : Circle,
      f w - ((9 / 64 : ℝ) : ℂ) * (w : ℂ) =
        (s : ℂ) * (((1 / 32 : ℝ) : ℂ) * (w : ℂ) ^ 2 + ((1 / 16 : ℝ) : ℂ)) := fun w ↦ by
    dsimp only [f, h]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    have h1 := hwc w
    rcases hs with rfl | rfl <;> push_cast
    · linear_combination ((1 / 64 : ℂ) * (w : ℂ) + (1 / 16 : ℂ)) * h1
    · linear_combination ((1 / 64 : ℂ) * (w : ℂ) - (1 / 16 : ℂ)) * h1
  have hlt : ∀ w : Circle,
      ‖f w - ((9 / 64 : ℝ) : ℂ) * (w : ℂ)‖ < ‖((9 / 64 : ℝ) : ℂ) * (w : ℂ)‖ := fun w ↦ by
    have hrhs : ‖((9 / 64 : ℝ) : ℂ) * (w : ℂ)‖ = 9 / 64 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Circle.norm_coe, mul_one]
    rw [hf_exp w, norm_mul, hs_norm, one_mul, hrhs]
    have htri := norm_add_le (((1 / 32 : ℝ) : ℂ) * (w : ℂ) ^ 2) ((1 / 16 : ℝ) : ℂ)
    have hterm1 : ‖((1 / 32 : ℝ) : ℂ) * (w : ℂ) ^ 2‖ = 1 / 32 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        Circle.norm_coe, one_pow, mul_one]
    have hterm2 : ‖((1 / 16 : ℝ) : ℂ)‖ = 1 / 16 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hf_ne : ∀ w : Circle, f w ≠ 0 := fun w h0 ↦ by
    have := hlt w
    rw [h0, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  refine ⟨hf_ne, ?_⟩
  rw [ContinuousMap.circleDegree_def, ← Circle.degree_expLoop]
  refine Circle.degree_eq_of_norm_sub_lt _ Circle.expLoop
    (z := fun t ↦ f (Circle.expLoop t))
    (w := fun t ↦ ((9 / 64 : ℝ) : ℂ) * (Circle.expLoop t : ℂ)) ?_ ?_ (fun t ↦ hlt _)
  · intro t
    change (unitCircleOfNeZero (f (Circle.expLoop t)) (hf_ne (Circle.expLoop t)) : ℂ) = _
    rw [coe_unitCircleOfNeZero, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  · intro t
    have hnorm : ‖((9 / 64 : ℝ) : ℂ) * (Circle.expLoop t : ℂ)‖ = 9 / 64 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Circle.norm_coe, mul_one]
    rw [hnorm]; push_cast; field_simp

/-- Counterexample to inserting an extra Euler characteristic factor `χ` in front of the
fourth-power boundary degree: on the 2-hole perforated unit disk
`B(0, 1) \ (B(1/2, 1/4) ∪ B(-1/2, 1/4))` (`χ = surfaceEulerChar 0 (1 + 2) = -1`), the continuous
fourth-power cross-field representation `g(z) = ((z - 1/2)(z + 1/2) conj z)^4` has boundary
fourth-power degrees `4` on `∂B(0, 1)` and `4` on each hole `∂B(±1/2, 1/4)` (total oriented
boundary degree `-4`), matching its interior index sum `∑ z ∈ {0}, index(g, z) = -4`, whereas
multiplying by `χ = -1` gives `χ * (-4) = 4 ≠ -4`. -/
theorem erratum_section313_constraint_chi_factor :
    let g : ℂ → ℂ := fun z ↦ ((z - (1 / 2 : ℂ)) * (z + (1 / 2 : ℂ)) * starRingEnd ℂ z) ^ 4
    let c : Fin 2 → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
    let r : Fin 2 → ℝ := fun _ ↦ 1 / 4
    ∃ (hg : Continuous g) (g_ext : C(Circle, Circle)) (g_hole : Fin 2 → C(Circle, Circle)),
      surfaceEulerChar 0 (1 + 2) = -1 ∧
      g_ext.circleDegree = 1 ∧
      (∀ k, (g_hole k).circleDegree = 1) ∧
      (∀ w : Circle, ((g_ext ^ 4) w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w) ∧
      (∀ (k : Fin 2) (w : Circle),
        ((g_hole k ^ 4) w : ℂ) =
          (‖g (c k + (r k : ℂ) * (w : ℂ))‖⁻¹ : ℝ) • g (c k + (r k : ℂ) * (w : ℂ))) ∧
      (∑ z ∈ ({(0 : ℂ)} : Finset ℂ), planarVectorFieldIndex hg z) = -4 ∧
      ((g_ext ^ 4).circleDegree - ∑ k : Fin 2, (g_hole k ^ 4).circleDegree) = -4 ∧
      surfaceEulerChar 0 (1 + 2) *
          ((g_ext ^ 4).circleDegree - ∑ k : Fin 2, (g_hole k ^ 4).circleDegree) = 4 ∧
      surfaceEulerChar 0 (1 + 2) *
          ((g_ext ^ 4).circleDegree - ∑ k : Fin 2, (g_hole k ^ 4).circleDegree) ≠
        ∑ z ∈ ({(0 : ℂ)} : Finset ℂ), planarVectorFieldIndex hg z := by
  dsimp only
  let h : ℂ → ℂ := fun z ↦ (z - (1 / 2 : ℂ)) * (z + (1 / 2 : ℂ)) * starRingEnd ℂ z
  let g : ℂ → ℂ := fun z ↦ h z ^ 4
  let c : Fin 2 → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
  let r : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hg : Continuous g := by dsimp only [g, h]; fun_prop
  have hext_lt : ∀ w : Circle, ‖h (w : ℂ) - (w : ℂ)‖ < ‖(w : ℂ)‖ := fun w ↦ by
    have hwc : (w : ℂ) * starRingEnd ℂ (w : ℂ) = 1 := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    have hsub : h (w : ℂ) - (w : ℂ) = -(1 / 4 : ℂ) * starRingEnd ℂ (w : ℂ) := by
      dsimp only [h]; linear_combination (w : ℂ) * hwc
    rw [hsub, norm_mul, norm_neg, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)],
      Complex.norm_conj, Circle.norm_coe]
    norm_num
  have hext_ne : ∀ w : Circle, h (w : ℂ) ≠ 0 := fun w h0 ↦ by
    have := hext_lt w
    rw [h0, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  let g_ext : C(Circle, Circle) :=
    ⟨fun w ↦ unitCircleOfNeZero (h (w : ℂ)) (hext_ne w),
      continuous_unitCircleOfNeZero (by dsimp only [h]; fun_prop) hext_ne⟩
  have hg_ext_deg : g_ext.circleDegree = 1 := by
    rw [ContinuousMap.circleDegree_def, ← Circle.degree_expLoop]
    refine Circle.degree_eq_of_norm_sub_lt _ Circle.expLoop
      (z := fun t ↦ h (Circle.expLoop t)) (w := fun t ↦ (Circle.expLoop t : ℂ)) ?_ ?_
      (fun t ↦ hext_lt _)
    · intro t
      change (unitCircleOfNeZero (h (Circle.expLoop t)) (hext_ne (Circle.expLoop t)) : ℂ) = _
      rw [coe_unitCircleOfNeZero, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    · intro t
      rw [Circle.norm_coe, Complex.ofReal_one, div_one]
  obtain ⟨h0_ne, h0_deg⟩ := circleDegree_twoHole_branch 1 (Or.inl rfl)
  obtain ⟨h1_ne, h1_deg⟩ := circleDegree_twoHole_branch (-1) (Or.inr rfl)
  let g_hole0 : C(Circle, Circle) :=
    ⟨fun w ↦ unitCircleOfNeZero (h (((1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * (w : ℂ))) (h0_ne w),
      continuous_unitCircleOfNeZero (by dsimp only [h]; fun_prop) h0_ne⟩
  let g_hole1 : C(Circle, Circle) :=
    ⟨fun w ↦ unitCircleOfNeZero (h (((-1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * (w : ℂ))) (h1_ne w),
      continuous_unitCircleOfNeZero (by dsimp only [h]; fun_prop) h1_ne⟩
  let g_hole : Fin 2 → C(Circle, Circle) := ![g_hole0, g_hole1]
  have hg_hole_deg : ∀ k : Fin 2, (g_hole k).circleDegree = 1 := fun k ↦ by
    fin_cases k
    · exact h0_deg
    · exact h1_deg
  have hu_ext : ∀ w : Circle, ((g_ext ^ 4) w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w := fun w ↦ by
    change ((unitCircleOfNeZero (h (w : ℂ)) (hext_ne w) ^ 4 : Circle) : ℂ) = _
    exact coe_pow_four_unitCircleOfNeZero (hext_ne w)
  have hu_hole : ∀ (k : Fin 2) (w : Circle),
      ((g_hole k ^ 4) w : ℂ) =
        (‖g (c k + (r k : ℂ) * (w : ℂ))‖⁻¹ : ℝ) • g (c k + (r k : ℂ) * (w : ℂ)) := fun k w ↦ by
    fin_cases k
    · have hc0 : c 0 + (r 0 : ℂ) * (w : ℂ) =
          ((1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * (w : ℂ) := by
        dsimp only [c, r, Matrix.cons_val_zero]; push_cast; ring
      change ((unitCircleOfNeZero (h (((1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * (w : ℂ)))
          (h0_ne w) ^ 4 : Circle) : ℂ) =
        (‖g (c 0 + (r 0 : ℂ) * (w : ℂ))‖⁻¹ : ℝ) • g (c 0 + (r 0 : ℂ) * (w : ℂ))
      rw [hc0]; exact coe_pow_four_unitCircleOfNeZero (h0_ne w)
    · have hc1 : c 1 + (r 1 : ℂ) * (w : ℂ) =
          ((-1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * (w : ℂ) := by
        dsimp only [c, r, Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; ring
      change ((unitCircleOfNeZero (h (((-1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * (w : ℂ)))
          (h1_ne w) ^ 4 : Circle) : ℂ) =
        (‖g (c 1 + (r 1 : ℂ) * (w : ℂ))‖⁻¹ : ℝ) • g (c 1 + (r 1 : ℂ) * (w : ℂ))
      rw [hc1]; exact coe_pow_four_unitCircleOfNeZero (h1_ne w)
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hZ : ∀ z : ℂ, z ∈ ({(0 : ℂ), (1 / 2 : ℂ), -(1 / 2 : ℂ)} : Finset ℂ) ↔ g z = 0 := fun z ↦ by
    simp only [g, h, Finset.mem_insert, Finset.mem_singleton,
      pow_eq_zero_iff (by norm_num : 4 ≠ 0), mul_eq_zero, map_eq_zero, sub_eq_zero]
    constructor
    · rintro (rfl | rfl | rfl) <;> simp
    · rintro ((h1 | h2) | h3)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2))
      · exact Or.inl h3
  have hZball : ∀ z ∈ ({(0 : ℂ), (1 / 2 : ℂ), -(1 / 2 : ℂ)} : Finset ℂ), ‖z‖ < 1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · simp
    · rw [hnorm_half]; norm_num
    · rw [norm_neg, hnorm_half]; norm_num
  have hdisj : Pairwise fun j k : Fin 2 ↦
      Disjoint (Metric.ball (c j) (r j)) (Metric.ball (c k) (r k)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro z hzj hzk
    have hdist : dist (c j) (c k) = 1 := by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · simp [c, Complex.dist_eq]; norm_num
      · simp [c, Complex.dist_eq]; norm_num
      · exact absurd rfl hjk
    have htri := dist_triangle_left (c j) (c k) z
    have h1 : dist z (c j) < 1 / 4 := Metric.mem_ball.1 hzj
    have h2 : dist z (c k) < 1 / 4 := Metric.mem_ball.1 hzk
    linarith
  have havoid : ∀ (k : Fin 2), ∀ z ∈ Metric.sphere (c k) (r k), g z ≠ 0 := by
    intro k z hz h0
    have hmem := (hZ z).2 h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hsp : dist z (c k) = 1 / 4 := Metric.mem_sphere.1 hz
    fin_cases k <;> rcases hmem with rfl | rfl | rfl <;>
      simp [c, Complex.dist_eq] at hsp <;> norm_num at hsp
  have hZ_int : ∀ z : ℂ, z ∈ ({(0 : ℂ)} : Finset ℂ) ↔
      z ∈ ({(0 : ℂ), (1 / 2 : ℂ), -(1 / 2 : ℂ)} : Finset ℂ) ∧
        ∀ k : Fin 2, z ∉ Metric.ball (c k) (r k) := by
    intro z
    simp only [Finset.mem_insert, Finset.mem_singleton, Metric.mem_ball]
    constructor
    · rintro rfl
      refine ⟨Or.inl rfl, fun k ↦ ?_⟩
      fin_cases k <;> simp [c, r, Complex.dist_eq] <;> norm_num
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · rfl
      · exact absurd (by simp [c, r] : dist (1 / 2 : ℂ) (c 0) < r 0) (hnot 0)
      · exact absurd (by simp [c, r] : dist (-(1 / 2 : ℂ)) (c 1) < r 1) (hnot 1)
  have hidx : (∑ z ∈ ({(0 : ℂ)} : Finset ℂ), planarVectorFieldIndex hg z) = -4 := by
    have h := (crossField_total_index_eq_four_sub_four_mul hg hZ hZball
      (fun _ ↦ by norm_num : ∀ k : Fin 2, 0 < r k) hdisj havoid hZ_int
      g_ext hg_ext_deg hu_ext g_hole hg_hole_deg hu_hole).1
    omega
  have hdeg : (g_ext ^ 4).circleDegree - ∑ k : Fin 2, (g_hole k ^ 4).circleDegree = -4 := by
    rw [circleDegree_pow_four, hg_ext_deg]
    simp [hg_hole_deg]
  have hchi : surfaceEulerChar 0 (1 + 2) = -1 := by
    rw [surfaceEulerChar_planar]; norm_num
  refine ⟨hg, g_ext, g_hole, hchi, hg_ext_deg, hg_hole_deg, hu_ext, hu_hole, hidx, hdeg, ?_, ?_⟩
  · rw [hchi, hdeg]; norm_num
  · rw [hchi, hdeg, hidx]; norm_num

end Papers.arxiv_2010_16381
