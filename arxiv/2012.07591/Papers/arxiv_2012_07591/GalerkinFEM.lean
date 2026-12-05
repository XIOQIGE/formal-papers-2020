module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Nepal, Robert Meyer, Nils Hendrik
   Kröger, Toyohiko Aiki, Adrian Muntean, Yosief Wondmagegne, Ulrich Giese, "A moving boundary
   approach of capturing diffusants penetration into rubber: FEM approximation and comparison
   with laboratory measurements", arXiv:2012.07591, https://arxiv.org/abs/2012.07591. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.GlobalSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2012_07591.WeakFormulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial P¹ Finite Element Discretization and Semi-Discrete ODE System (Section 4)

Formalization of the spatial Galerkin finite element discretization on a uniform mesh of `[0, 1]`
from Section 4:

1. **Uniform mesh and continuous P¹ hat basis `V_k`**: `unitUniformGrid n` (`N = n + 2` nodes
   `0, 1/(n+1), ..., 1` with step `meshStep n = 1/(n+1)`), `femHatBasis n`, Kronecker delta and
   partition-of-unity identities, `femSpace n ⊆ H¹(0, 1)` conformity, and Galerkin ansatz
   `femAnsatz n α τ y = ∑ j, α τ j * femHatBasis n j y`.
2. **Global mass, advection, and stiffness matrices `M, K, A`**:
   `femMassMatrix n`, `femAdvectionMatrix n`, `femStiffnessMatrix n`, exact closed-form tridiagonal
   formulas, skew-symmetry-up-to-boundary identity `K + Kᵀ = e_{n+1} e_{n+1}ᵀ - M`, and
   symmetry, positive definiteness, strict diagonal dominance, and invertibility of `M`.
3. **Galerkin weak form and semi-discrete ODE equivalence**:
   `SolvesGalerkinFEM`, `SolvesSemiDiscreteMatrixODE`, `SolvesSemiDiscreteExplicitODE`, and
   exact equivalences between testing against all `χ ∈ femSpace n`, the implicit system
   `M α' - (h'/h) K α + h⁻² A α - (Bi/h)(b/m₀ - H α₀) e₀ + (h'/h) α_{n+1} e_{n+1} = 0`, and
   the explicit ODE obtained by left-multiplying by `M⁻¹`.

## Main declarations
- `Papers.arxiv_2012_07591.unitUniformGrid`, `meshStep`, `femHatBasis`, `femSpace`, `femAnsatz`
- `Papers.arxiv_2012_07591.femMassMatrix`, `femAdvectionMatrix`, `femStiffnessMatrix`
- `Papers.arxiv_2012_07591.posDef_femMassMatrix`, `strictlyDominantDiagonal_femMassMatrix`,
  `det_femMassMatrix_ne_zero`, `isUnit_femMassMatrix`
- `Papers.arxiv_2012_07591.SolvesGalerkinFEM`, `SolvesSemiDiscreteMatrixODE`,
  `SolvesSemiDiscreteExplicitODE`, `solvesGalerkinFEM_iff_matrixODE`,
  `solvesGalerkinFEM_iff_explicitODE`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2012_07591

open Set Matrix MeasureTheory intervalIntegral FiniteElement
open scoped BigOperators

/-! ### 1. Uniform Subdivision, Hat Basis `φ_i`, and Conforming Subspace `V_k` -/

/-- Uniform mesh step `k = 1 / (N - 1) = 1 / (n + 1)` for `N = n + 2` nodes on `[0, 1]`. -/
def meshStep (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

/-- Definitional unfolding of `meshStep`. -/
theorem meshStep_def (n : ℕ) : meshStep n = 1 / (n + 1 : ℝ) := rfl

@[simp, grind =]
theorem meshStep_apply (n : ℕ) : meshStep n = 1 / (n + 1 : ℝ) := rfl

/-- Positivity of `meshStep n`. -/
theorem meshStep_pos (n : ℕ) : 0 < meshStep n := by
  rw [meshStep_apply]; positivity

/-- Nonzero check for `meshStep n`. -/
theorem meshStep_ne_zero (n : ℕ) : meshStep n ≠ 0 := (meshStep_pos n).ne'

/-- Uniform `(n + 2)`-node subdivision `y_i = i / (n + 1)` of `[0, 1]` (`N = n + 2`). -/
def unitUniformGrid (n : ℕ) : Fin (n + 2) → ℝ :=
  FreeKnotSpline.uniformKnots 0 1 n

/-- Definitional unfolding of `unitUniformGrid`. -/
theorem unitUniformGrid_def (n : ℕ) :
    unitUniformGrid n = FreeKnotSpline.uniformKnots 0 1 n := rfl

@[grind =]
theorem unitUniformGrid_apply (n : ℕ) (i : Fin (n + 2)) :
    unitUniformGrid n i = (i : ℝ) / (n + 1 : ℝ) := by
  simp [unitUniformGrid_def, FreeKnotSpline.uniformKnots_apply]

/-- Explicit step-multiple formula `y_i = i * k`. -/
theorem unitUniformGrid_eq_mul_meshStep (n : ℕ) (i : Fin (n + 2)) :
    unitUniformGrid n i = (i : ℝ) * meshStep n := by
  rw [unitUniformGrid_apply, meshStep_apply, mul_one_div]

@[simp, grind =]
theorem unitUniformGrid_zero (n : ℕ) : unitUniformGrid n 0 = 0 := by
  rw [unitUniformGrid_apply]
  simp

@[simp, grind =]
theorem unitUniformGrid_last (n : ℕ) :
    unitUniformGrid n (Fin.last (n + 1)) = 1 :=
  FreeKnotSpline.uniformKnots_last 0 1 n

/-- Strict monotonicity of `unitUniformGrid n`. -/
theorem strictMono_unitUniformGrid (n : ℕ) : StrictMono (unitUniformGrid n) :=
  FreeKnotSpline.strictMono_uniformKnots zero_lt_one n

/-- `unitUniformGrid n` is an `Order.IsStrictIntervalSubdivision` of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_unitUniformGrid (n : ℕ) :
    Order.IsStrictIntervalSubdivision (unitUniformGrid n) 0 1 :=
  FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots zero_lt_one n

/-- Constant cell width `y_{e+1} - y_e = meshStep n` on `unitUniformGrid n`. -/
@[simp, grind =]
theorem unitUniformGrid_sub_succ_castSucc (n : ℕ) (e : Fin (n + 1)) :
    unitUniformGrid n e.succ - unitUniformGrid n e.castSucc = meshStep n := by
  simp only [unitUniformGrid_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
    meshStep_apply]
  ring

/-- Global continuous piecewise-linear hat basis function `φ_i` on `unitUniformGrid n`. -/
def femHatBasis (n : ℕ) (i : Fin (n + 2)) (y : ℝ) : ℝ :=
  FiniteElement.globalHatBasis (unitUniformGrid n) i y

/-- Definitional unfolding of `femHatBasis`. -/
theorem femHatBasis_def (n : ℕ) (i : Fin (n + 2)) (y : ℝ) :
    femHatBasis n i y = FiniteElement.globalHatBasis (unitUniformGrid n) i y := rfl

@[grind =]
theorem femHatBasis_apply (n : ℕ) (i : Fin (n + 2)) (y : ℝ) :
    femHatBasis n i y = FiniteElement.globalHatBasis (unitUniformGrid n) i y := rfl

/-- Kronecker delta property `φ_i(y_j) = δ_{ij}`. -/
@[simp, grind =]
theorem femHatBasis_node (n : ℕ) (i j : Fin (n + 2)) :
    femHatBasis n i (unitUniformGrid n j) = if i = j then 1 else 0 :=
  FiniteElement.globalHatBasis_knot (strictMono_unitUniformGrid n) i j

/-- Value of `φ_i` at `y = 0`. -/
@[simp, grind =]
theorem femHatBasis_zero (n : ℕ) (i : Fin (n + 2)) :
    femHatBasis n i 0 = if i = 0 then 1 else 0 := by
  have h := femHatBasis_node n i 0
  rwa [unitUniformGrid_zero] at h

/-- Value of `φ_i` at `y = 1`. -/
@[simp, grind =]
theorem femHatBasis_one (n : ℕ) (i : Fin (n + 2)) :
    femHatBasis n i 1 = if i = Fin.last (n + 1) then 1 else 0 := by
  have h := femHatBasis_node n i (Fin.last (n + 1))
  rwa [unitUniformGrid_last] at h

/-- Partition of unity `∑ i, φ_i(y) = 1` for all `y ∈ [0, 1]`. -/
theorem sum_femHatBasis_eq_one (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    ∑ i : Fin (n + 2), femHatBasis n i y = 1 :=
  FiniteElement.sum_globalHatBasis (isStrictIntervalSubdivision_unitUniformGrid n) hy

/-- Continuity of `femHatBasis n i` on `[0, 1]`. -/
theorem continuousOn_femHatBasis (n : ℕ) (i : Fin (n + 2)) :
    ContinuousOn (femHatBasis n i) (Set.Icc 0 1) :=
  FiniteElement.continuousOn_globalHatBasis (isStrictIntervalSubdivision_unitUniformGrid n) i

/-- Sobolev conformity: every hat basis function `φ_i` belongs to `H¹(0, 1)`. -/
theorem isRealH1UnitInterval_femHatBasis (n : ℕ) (i : Fin (n + 2)) :
    IsRealH1UnitInterval (femHatBasis n i) :=
  FiniteElement.isInH1Interval_globalHatBasis (isStrictIntervalSubdivision_unitUniformGrid n) i

/-- Conforming `P¹` finite element subspace `V_k = span {φ_0, ..., φ_{n+1}} ⊆ (ℝ → ℝ)`. -/
def femSpace (n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (femHatBasis n))

/-- Definitional unfolding of `femSpace`. -/
theorem femSpace_def (n : ℕ) :
    femSpace n = Submodule.span ℝ (Set.range (femHatBasis n)) := rfl

/-- Characterization of `χ ∈ femSpace n` via nodal coefficients `c : Fin (n + 2) → ℝ`. -/
theorem mem_femSpace_iff_exists_coeffs {n : ℕ} {χ : ℝ → ℝ} :
    χ ∈ femSpace n ↔
      ∃ c : Fin (n + 2) → ℝ, ∀ y, χ y = ∑ j : Fin (n + 2), c j * femHatBasis n j y := by
  rw [femSpace_def, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun y ↦ by simp [smul_eq_mul]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, funext fun y ↦ by simpa [smul_eq_mul] using (hc y).symm⟩

/-- Every finite element test function `χ ∈ femSpace n` belongs to `H¹(0, 1)`. -/
theorem isRealH1UnitInterval_of_mem_femSpace {n : ℕ} {χ : ℝ → ℝ} (hχ : χ ∈ femSpace n) :
    IsRealH1UnitInterval χ := by
  obtain ⟨c, hc⟩ := mem_femSpace_iff_exists_coeffs.mp hχ
  have heq : (fun y : ℝ ↦ ((χ y : ℝ) : ℂ)) =
      ∑ j : Fin (n + 2), ((c j : ℝ) : ℂ) • fun y : ℝ ↦ ((femHatBasis n j y : ℝ) : ℂ) := by
    ext y; simp [hc]
  rw [isRealH1UnitInterval_iff, heq, ← TauCeti.mem_h1IntervalSubmodule_iff]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (TauCeti.mem_h1IntervalSubmodule_iff.mpr (isRealH1UnitInterval_femHatBasis n j))

/-- Galerkin semi-discrete ansatz `u_k(τ, y) = ∑ j, α_j(τ) φ_j(y)` from Eq. `\eqref{a45}`. -/
def femAnsatz (n : ℕ) (α : ℝ → Fin (n + 2) → ℝ) (τ y : ℝ) : ℝ :=
  ∑ j : Fin (n + 2), α τ j * femHatBasis n j y

/-- Definitional unfolding of `femAnsatz`. -/
theorem femAnsatz_def (n : ℕ) (α : ℝ → Fin (n + 2) → ℝ) (τ y : ℝ) :
    femAnsatz n α τ y = ∑ j : Fin (n + 2), α τ j * femHatBasis n j y := rfl

@[grind =]
theorem femAnsatz_apply (n : ℕ) (α : ℝ → Fin (n + 2) → ℝ) (τ y : ℝ) :
    femAnsatz n α τ y = ∑ j : Fin (n + 2), α τ j * femHatBasis n j y := rfl

@[simp, grind =]
theorem femAnsatz_zero (n : ℕ) (α : ℝ → Fin (n + 2) → ℝ) (τ : ℝ) :
    femAnsatz n α τ 0 = α τ 0 := by
  rw [femAnsatz_apply]
  simp only [femHatBasis_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

@[simp, grind =]
theorem femAnsatz_one (n : ℕ) (α : ℝ → Fin (n + 2) → ℝ) (τ : ℝ) :
    femAnsatz n α τ 1 = α τ (Fin.last (n + 1)) := by
  rw [femAnsatz_apply]
  simp only [femHatBasis_one, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- At `τ = 0` with unit nodal values `α 0 j = 1` (`\eqref{a51}`), `femAnsatz n α 0 y = 1`
for every `y ∈ [0, 1]`. -/
theorem femAnsatz_init_eq_one (n : ℕ) {α : ℝ → Fin (n + 2) → ℝ}
    (hInit : ∀ j : Fin (n + 2), α 0 j = 1) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    femAnsatz n α 0 y = 1 := by
  rw [femAnsatz_apply]
  simpa [hInit] using sum_femHatBasis_eq_one n hy

/-- Time derivative of `femAnsatz n α` when nodal functions `τ ↦ α τ j` are differentiable. -/
theorem deriv_femAnsatz_time {n : ℕ} {α : ℝ → Fin (n + 2) → ℝ} {τ : ℝ}
    (hDiff : ∀ j : Fin (n + 2), DifferentiableAt ℝ (fun τ' ↦ α τ' j) τ) (y : ℝ) :
    deriv (fun τ' ↦ femAnsatz n α τ' y) τ =
      ∑ j : Fin (n + 2), deriv (fun τ' ↦ α τ' j) τ * femHatBasis n j y := by
  have hhas : HasDerivAt (fun τ' ↦ ∑ j : Fin (n + 2), α τ' j * femHatBasis n j y)
      (∑ j : Fin (n + 2), deriv (fun τ' ↦ α τ' j) τ * femHatBasis n j y) τ :=
    HasDerivAt.fun_sum fun j _ ↦ (hDiff j).hasDerivAt.mul_const (femHatBasis n j y)
  simpa only [femAnsatz_apply] using hhas.deriv

/-- Spatial derivative of `femAnsatz n α τ` at `y`: `∂_y u_k(τ, y) = ∑ j, α_j(τ) φ'_j(y)`. -/
theorem deriv_femAnsatz_space (n : ℕ) (α : ℝ → Fin (n + 2) → ℝ) (τ : ℝ) {e : Fin (n + 1)}
    {y : ℝ} (hy : y ∈ Set.Ioo (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ)) :
    deriv (femAnsatz n α τ) y =
      ∑ j : Fin (n + 2), α τ j * deriv (femHatBasis n j) y := by
  have hd : ∀ j : Fin (n + 2), DifferentiableAt ℝ (femHatBasis n j) y := fun j ↦
    (FiniteElement.hasDerivAt_globalHatBasis_of_mem_Ioo
      (strictMono_unitUniformGrid n) j hy).differentiableAt
  have hhas : HasDerivAt (fun z ↦ ∑ j : Fin (n + 2), α τ j * femHatBasis n j z)
      (∑ j : Fin (n + 2), α τ j * deriv (femHatBasis n j) y) y :=
    HasDerivAt.fun_sum fun j _ ↦ (hd j).hasDerivAt.const_mul (α τ j)
  have hfn : femAnsatz n α τ = fun z ↦ ∑ j : Fin (n + 2), α τ j * femHatBasis n j z :=
    funext fun z ↦ femAnsatz_apply n α τ z
  rw [hfn]
  exact hhas.deriv

/-! ### 2. Element & Global FEM Matrices `M`, `K`, `A` and Their Closed Forms -/

/-- Local `2 × 2` element advection matrix `K^e_{r,s} = ∫_a^b y φ_r(y) φ'_s(y) dy`. -/
def elementP1AdvectionMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s ↦
    ∫ y in a..b, y * FiniteElement.linearLagrangeShape a b r y *
      FiniteElement.linearLagrangeShapeDeriv a b s

/-- Definitional unfolding of `elementP1AdvectionMatrix`. -/
theorem elementP1AdvectionMatrix_def (a b : ℝ) :
    elementP1AdvectionMatrix a b = Matrix.of fun r s ↦
      ∫ y in a..b, y * FiniteElement.linearLagrangeShape a b r y *
        FiniteElement.linearLagrangeShapeDeriv a b s := rfl

@[simp, grind =]
theorem elementP1AdvectionMatrix_apply (a b : ℝ) (r s : Fin 2) :
    elementP1AdvectionMatrix a b r s =
      ∫ y in a..b, y * FiniteElement.linearLagrangeShape a b r y *
        FiniteElement.linearLagrangeShapeDeriv a b s := rfl

private lemma integral_y_mul_linearShape {a b : ℝ} (hab : a ≠ b) (r : Fin 2) :
    (∫ y in a..b, y * FiniteElement.linearLagrangeShape a b r y) =
      if r = 0 then (b - a) * (2 * a + b) / 6 else (b - a) * (a + 2 * b) / 6 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hid : ∀ y : ℝ, y = a * FiniteElement.linearLagrangeShape a b 0 y +
      b * FiniteElement.linearLagrangeShape a b 1 y := fun y ↦ by
    simp only [FiniteElement.linearLagrangeShape_zero, FiniteElement.linearLagrangeShape_one]
    field_simp [hba]; ring
  have hfun : (fun y : ℝ ↦ y * FiniteElement.linearLagrangeShape a b r y) =
      fun y : ℝ ↦
        a * (FiniteElement.linearLagrangeShape a b 0 y *
          FiniteElement.linearLagrangeShape a b r y) +
        b * (FiniteElement.linearLagrangeShape a b 1 y *
          FiniteElement.linearLagrangeShape a b r y) := by
    ext y; nth_rw 1 [hid y]; ring
  have hc0 : Continuous (FiniteElement.linearLagrangeShape a b 0) :=
    FiniteElement.continuous_linearLagrangeShape a b 0
  have hc1 : Continuous (FiniteElement.linearLagrangeShape a b 1) :=
    FiniteElement.continuous_linearLagrangeShape a b 1
  have hcr : Continuous (FiniteElement.linearLagrangeShape a b r) :=
    FiniteElement.continuous_linearLagrangeShape a b r
  have hi0 : IntervalIntegrable (fun y : ℝ ↦
      a * (FiniteElement.linearLagrangeShape a b 0 y * FiniteElement.linearLagrangeShape a b r y))
      volume a b := (continuous_const.mul (hc0.mul hcr)).intervalIntegrable a b
  have hi1 : IntervalIntegrable (fun y : ℝ ↦
      b * (FiniteElement.linearLagrangeShape a b 1 y * FiniteElement.linearLagrangeShape a b r y))
      volume a b := (continuous_const.mul (hc1.mul hcr)).intervalIntegrable a b
  rw [hfun, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    FiniteElement.integral_linearLagrangeShape_mul hab 0 r,
    FiniteElement.integral_linearLagrangeShape_mul hab 1 r]
  fin_cases r <;> simp <;> ring

/-- Explicit `2 × 2` closed form for `elementP1AdvectionMatrix a b` (`a ≠ b`). -/
theorem elementP1AdvectionMatrix_eq {a b : ℝ} (hab : a ≠ b) :
    elementP1AdvectionMatrix a b = Matrix.of
      ![![-(2 * a + b) / 6, (2 * a + b) / 6], ![-(a + 2 * b) / 6, (a + 2 * b) / 6]] := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  ext r s
  rw [elementP1AdvectionMatrix_apply, intervalIntegral.integral_mul_const,
    integral_y_mul_linearShape hab r]
  fin_cases r <;> fin_cases s <;>
    simp [FiniteElement.linearLagrangeShapeDeriv_zero,
      FiniteElement.linearLagrangeShapeDeriv_one] <;>
    field_simp [hba] <;> ring

/-- Global `P¹` mass matrix `M_{i,j} = ∫₀¹ φ_i(y) φ_j(y) dy` (Section 4). -/
def femMassMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  FiniteElement.p1MassMatrix (unitUniformGrid n)

/-- Definitional unfolding of `femMassMatrix`. -/
theorem femMassMatrix_def (n : ℕ) :
    femMassMatrix n = FiniteElement.p1MassMatrix (unitUniformGrid n) := rfl

@[simp, grind =]
theorem femMassMatrix_apply (n : ℕ) (i j : Fin (n + 2)) :
    femMassMatrix n i j = ∫ y in (0 : ℝ)..1, femHatBasis n i y * femHatBasis n j y :=
  FiniteElement.p1MassMatrix_apply_eq_integral (isStrictIntervalSubdivision_unitUniformGrid n) i j

/-- Global `P¹` advection matrix `K_{i,j} = ∫₀¹ y φ_i(y) φ'_j(y) dy` (Section 4). -/
def femAdvectionMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ ∫ y in (0 : ℝ)..1, y * femHatBasis n i y * deriv (femHatBasis n j) y

/-- Definitional unfolding of `femAdvectionMatrix`. -/
theorem femAdvectionMatrix_def (n : ℕ) :
    femAdvectionMatrix n = Matrix.of fun i j ↦
      ∫ y in (0 : ℝ)..1, y * femHatBasis n i y * deriv (femHatBasis n j) y := rfl

@[simp, grind =]
theorem femAdvectionMatrix_apply (n : ℕ) (i j : Fin (n + 2)) :
    femAdvectionMatrix n i j =
      ∫ y in (0 : ℝ)..1, y * femHatBasis n i y * deriv (femHatBasis n j) y := rfl

/-- Global `P¹` stiffness matrix `A_{i,j} = ∫₀¹ φ'_i(y) φ'_j(y) dy` (Section 4). -/
def femStiffnessMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  FiniteElement.p1StiffnessMatrix (unitUniformGrid n)

/-- Definitional unfolding of `femStiffnessMatrix`. -/
theorem femStiffnessMatrix_def (n : ℕ) :
    femStiffnessMatrix n = FiniteElement.p1StiffnessMatrix (unitUniformGrid n) := rfl

@[simp, grind =]
theorem femStiffnessMatrix_apply (n : ℕ) (i j : Fin (n + 2)) :
    femStiffnessMatrix n i j =
      ∫ y in (0 : ℝ)..1, deriv (femHatBasis n i) y * deriv (femHatBasis n j) y :=
  FiniteElement.p1StiffnessMatrix_apply_eq_integral
    (isStrictIntervalSubdivision_unitUniformGrid n) i j

private lemma integral_subdivision_unitUniformGrid {n : ℕ} {f : ℝ → ℝ}
    (hf : ∀ e : Fin (n + 1), IntervalIntegrable f volume
      (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ)) :
    (∫ y in (0 : ℝ)..1, f y) =
      ∑ e : Fin (n + 1), ∫ y in unitUniformGrid n e.castSucc..unitUniformGrid n e.succ, f y := by
  let a : ℕ → ℝ := fun k ↦ if h : k < n + 2 then unitUniformGrid n ⟨k, h⟩ else 1
  have ha : ∀ k (hk : k < n + 2), a k = unitUniformGrid n ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := f) (n := n + 1)
    fun k hk ↦ by rw [ha k (by omega), ha (k + 1) (by omega)]; exact hf ⟨k, hk⟩
  rw [ha 0 (by omega), ha (n + 1) (by omega)] at hsum
  have ha0 : unitUniformGrid n ⟨0, Nat.zero_lt_succ (n + 1)⟩ = 0 := unitUniformGrid_zero n
  have han : unitUniformGrid n ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = 1 := unitUniformGrid_last n
  rw [ha0, han] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [ha e.val (by omega), ha (e.val + 1) (by omega)]; rfl

private lemma intervalIntegrable_and_integral_eq_on_Ioo {a b : ℝ} (hab : a < b)
    (f g : ℝ → ℝ) (hg : Continuous g) (heq : ∀ y ∈ Set.Ioo a b, f y = g y) :
    IntervalIntegrable f volume a b ∧ (∫ y in a..b, f y) = ∫ y in a..b, g y := by
  have hnull : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ uIoc a b → y ∈ Set.Ioo a b := by
    rw [uIoc_of_le hab.le, ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton b)
    simp only [Set.mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hy
    exact le_antisymm hy.1.2 (hy.2.resolve_left (not_le_of_gt hy.1.1))
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ uIoc a b → f y = g y := by
    filter_upwards [hnull] with y hy hmem using heq y (hy hmem)
  exact ⟨(hg.intervalIntegrable a b).congr_ae (by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with y hy hmem using (hy hmem).symm),
    intervalIntegral.integral_congr_ae hae⟩

/-- Element-by-element assembly formula for `femAdvectionMatrix n`. -/
theorem femAdvectionMatrix_eq_sum_elem (n : ℕ) (i j : Fin (n + 2)) :
    femAdvectionMatrix n i j = ∑ e : Fin (n + 1), ∑ r : Fin 2, ∑ s : Fin 2,
      if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
        elementP1AdvectionMatrix (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) r s
      else 0 := by
  classical
  have hy := strictMono_unitUniformGrid n
  have hcell (e : Fin (n + 1)) :
      IntervalIntegrable (fun y ↦ y * femHatBasis n i y * deriv (femHatBasis n j) y) volume
        (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) ∧
      (∫ y in unitUniformGrid n e.castSucc..unitUniformGrid n e.succ,
        y * femHatBasis n i y * deriv (femHatBasis n j) y) =
      ∑ r : Fin 2, ∑ s : Fin 2,
        if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
          elementP1AdvectionMatrix (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) r s
        else 0 := by
    have hlt := hy e.castSucc_lt_succ
    have mkZ (hz : ∀ y ∈ Set.Ioo (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ),
          y * femHatBasis n i y * deriv (femHatBasis n j) y = 0)
        (hno : ∀ r s : Fin 2, ¬ (p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j)) :
        IntervalIntegrable (fun y ↦ y * femHatBasis n i y * deriv (femHatBasis n j) y) volume
          (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) ∧
        (∫ y in unitUniformGrid n e.castSucc..unitUniformGrid n e.succ,
          y * femHatBasis n i y * deriv (femHatBasis n j) y) =
        ∑ r : Fin 2, ∑ s : Fin 2,
          if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
            elementP1AdvectionMatrix (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) r s
          else 0 := by
      obtain ⟨hI, hE⟩ := intervalIntegrable_and_integral_eq_on_Ioo hlt
        (fun y ↦ y * femHatBasis n i y * deriv (femHatBasis n j) y) (fun _ ↦ 0) continuous_const hz
      exact ⟨hI, by rw [hE, intervalIntegral.integral_zero]
                    exact (Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
                      ite_eq_right (hno r s)).symm⟩
    by_cases hi : ∃ r : Fin 2, p1LocalToGlobal e r = i
    · obtain ⟨r₀, hr₀⟩ := hi
      by_cases hj : ∃ s : Fin 2, p1LocalToGlobal e s = j
      · obtain ⟨s₀, hs₀⟩ := hj
        let g : ℝ → ℝ := fun y ↦
          y * FiniteElement.linearLagrangeShape (unitUniformGrid n e.castSucc)
                (unitUniformGrid n e.succ) r₀ y *
              FiniteElement.linearLagrangeShapeDeriv (unitUniformGrid n e.castSucc)
                (unitUniformGrid n e.succ) s₀
        have hgCont : Continuous g :=
          (continuous_id.mul
            (FiniteElement.continuous_linearLagrangeShape _ _ r₀)).mul continuous_const
        obtain ⟨hI, hE⟩ := intervalIntegrable_and_integral_eq_on_Ioo hlt
          (fun y ↦ y * femHatBasis n i y * deriv (femHatBasis n j) y) g hgCont fun y hyy ↦ by
            have hmem : y ∈ FiniteElement.elemCell (unitUniformGrid n) e :=
              FiniteElement.mem_elemCell_iff.mpr (Ioo_subset_Icc_self hyy)
            have h1 : femHatBasis n i y =
                FiniteElement.linearLagrangeShape (unitUniformGrid n e.castSucc)
                  (unitUniformGrid n e.succ) r₀ y := by
              change FiniteElement.globalHatBasis (unitUniformGrid n) i y = _
              rw [← hr₀]
              exact FiniteElement.globalHatBasis_eq_linearLagrangeShape hy e r₀ hmem
            have h2 : deriv (femHatBasis n j) y =
                FiniteElement.linearLagrangeShapeDeriv (unitUniformGrid n e.castSucc)
                  (unitUniformGrid n e.succ) s₀ := by
              change deriv (FiniteElement.globalHatBasis (unitUniformGrid n) j) y = _
              rw [← hs₀]
              fin_cases s₀
              · have hd0 := (FiniteElement.hasDerivAt_globalHatBasis_of_mem_Ioo hy
                  e.castSucc hyy).deriv
                simpa [p1LocalToGlobal_zero] using hd0
              · have hd1 := (FiniteElement.hasDerivAt_globalHatBasis_of_mem_Ioo hy
                  e.succ hyy).deriv
                simpa [p1LocalToGlobal_one, Fin.castSucc_lt_succ.ne'] using hd1
            rw [h1, h2]
        refine ⟨hI, hE.trans ?_⟩
        rw [← elementP1AdvectionMatrix_apply (unitUniformGrid n e.castSucc)
          (unitUniformGrid n e.succ) r₀ s₀]
        symm
        rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single s₀]
          · simp [hr₀, hs₀]
          · exact fun s _ hne ↦
              ite_eq_right fun h ↦ hne (p1LocalToGlobal_injective e (h.2.trans hs₀.symm))
          · exact fun h ↦ absurd (Finset.mem_univ s₀) h
        · exact fun r _ hne ↦ Finset.sum_eq_zero fun s _ ↦
            ite_eq_right fun h ↦ hne (p1LocalToGlobal_injective e (h.1.trans hr₀.symm))
        · exact fun h ↦ absurd (Finset.mem_univ r₀) h
      · push Not at hj
        exact mkZ (fun y hyy ↦ by
          have hd := (FiniteElement.hasDerivAt_globalHatBasis_of_mem_Ioo hy j hyy).deriv
          change deriv (femHatBasis n j) y = _ at hd
          have h0 : j ≠ e.castSucc := Ne.symm (by simpa using hj 0)
          have h1 : j ≠ e.succ := Ne.symm (by simpa using hj 1)
          simp [hd, h0, h1]) fun _ s h ↦ hj s h.2
    · push Not at hi
      exact mkZ (fun y hyy ↦ by
        have hmem : y ∈ FiniteElement.elemCell (unitUniformGrid n) e :=
          FiniteElement.mem_elemCell_iff.mpr (Ioo_subset_Icc_self hyy)
        have h0 : i ≠ e.castSucc := Ne.symm (by simpa using hi 0)
        have h1 : i ≠ e.succ := Ne.symm (by simpa using hi 1)
        have hii : femHatBasis n i y = 0 :=
          FiniteElement.globalHatBasis_eq_zero_of_ne_endpoints hy h0 h1 hmem
        rw [hii, mul_zero, zero_mul]) fun r _ h ↦ hi r h.1
  rw [femAdvectionMatrix_apply, integral_subdivision_unitUniformGrid fun e ↦ (hcell e).1]
  exact Finset.sum_congr rfl fun e _ ↦ (hcell e).2

private lemma sum_localToGlobal_eq_tridiag {n : ℕ} (f : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin (n + 2)) :
    (∑ e : Fin (n + 1), ∑ r : Fin 2, ∑ s : Fin 2,
      if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then f e r s else 0) =
    if i.val = 0 then
      if j.val = 0 then f 0 0 0 else if j.val = 1 then f 0 0 1 else 0
    else if i.val = n + 1 then
      if j.val = n then f (Fin.last n) 1 0
      else if j.val = n + 1 then f (Fin.last n) 1 1 else 0
    else
      if j.val + 1 = i.val then
        f ⟨min (i.val - 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ 1 0
      else if j.val = i.val then
        f ⟨min (i.val - 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ 1 1 +
          f ⟨min i.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩ 0 0
      else if j.val = i.val + 1 then
        f ⟨min i.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩ 0 1
      else 0 := by
  classical
  have hiLt : i.val < n + 2 := i.isLt
  have hjLt : j.val < n + 2 := j.isLt
  simp only [Fin.sum_univ_two, p1LocalToGlobal_zero, p1LocalToGlobal_one, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0]
    have hsingle : ∀ e : Fin (n + 1), e ≠ 0 →
        ((if e.val = i.val ∧ e.val = j.val then f e 0 0 else 0) +
          (if e.val = i.val ∧ e.val + 1 = j.val then f e 0 1 else 0)) +
          ((if e.val + 1 = i.val ∧ e.val = j.val then f e 1 0 else 0) +
          (if e.val + 1 = i.val ∧ e.val + 1 = j.val then f e 1 1 else 0)) = 0 := by
      intro e he
      have hev : e.val ≠ 0 := fun h ↦ he (Fin.ext h)
      simp [h0, hev]
    rw [Finset.sum_eq_single 0 (fun e _ he ↦ hsingle e he) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Fin.val_zero, h0, zero_add, Nat.one_ne_zero, false_and, ↓reduceIte, add_zero,
      true_and]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, eq_comm]
  · rw [ite_eq_right h0]
    by_cases hl : i.val = n + 1
    · rw [ite_eq_left hl]
      have hsingle : ∀ e : Fin (n + 1), e ≠ Fin.last n →
          ((if e.val = i.val ∧ e.val = j.val then f e 0 0 else 0) +
            (if e.val = i.val ∧ e.val + 1 = j.val then f e 0 1 else 0)) +
            ((if e.val + 1 = i.val ∧ e.val = j.val then f e 1 0 else 0) +
            (if e.val + 1 = i.val ∧ e.val + 1 = j.val then f e 1 1 else 0)) = 0 := by
        intro e he
        have hev : e.val < n + 1 := e.isLt
        have hen : e.val ≠ n := fun h ↦ he (Fin.ext h)
        have h1 : e.val ≠ i.val := by omega
        have h2 : e.val + 1 ≠ i.val := by omega
        simp [h1, h2]
      rw [Finset.sum_eq_single (Fin.last n) (fun e _ he ↦ hsingle e he)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Fin.val_last, hl]
      by_cases hjn : j.val = n
      · simp [hjn, eq_comm]
      · by_cases hjn1 : j.val = n + 1
        · simp [hjn1, eq_comm]
        · have h3 : ¬ (n = j.val) := by omega
          have h4 : ¬ (n + 1 = j.val) := by omega
          simp [hjn, hjn1, h3, h4]
    · rw [ite_eq_right hl]
      let eL : Fin (n + 1) := ⟨min (i.val - 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
      let eR : Fin (n + 1) := ⟨min i.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩
      have hne : eL ≠ eR := Fin.ne_of_val_ne (by simp [eL, eR]; omega)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ eL),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ eR⟩)]
      have hrest : ∑ e ∈ (Finset.univ.erase eL).erase eR,
          (((if e.val = i.val ∧ e.val = j.val then f e 0 0 else 0) +
            (if e.val = i.val ∧ e.val + 1 = j.val then f e 0 1 else 0)) +
            ((if e.val + 1 = i.val ∧ e.val = j.val then f e 1 0 else 0) +
            (if e.val + 1 = i.val ∧ e.val + 1 = j.val then f e 1 1 else 0))) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have heR : e ≠ eR := (Finset.mem_erase.mp he).1
        have heL : e ≠ eL := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
        have h1 : e.val ≠ i.val := fun h ↦ heR (Fin.ext (by simp [eR]; omega))
        have h2 : e.val + 1 ≠ i.val := fun h ↦ heL (Fin.ext (by simp [eL]; omega))
        simp [h1, h2]
      rw [hrest, add_zero]
      dsimp only [eL, eR]
      have heL0 : ¬ ((⟨min (i.val - 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin (n + 1)).val = i.val) := by dsimp; omega
      have heL1 : (⟨min (i.val - 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin (n + 1)).val + 1 = i.val := by dsimp; omega
      have heR1 : ¬ ((⟨min i.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin (n + 1)).val + 1 = i.val) := by dsimp; omega
      simp only [heL0, heL1, heR1, false_and, ↓reduceIte, zero_add, add_zero, true_and]
      have hL1 : ((⟨min (i.val - 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin (n + 1)).val = j.val) ↔ (j.val + 1 = i.val) := by
        dsimp; omega
      have hR0 : ((⟨min i.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin (n + 1)).val = j.val) ↔ (j.val = i.val) := by
        dsimp; omega
      have hR1 : ((⟨min i.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin (n + 1)).val + 1 = j.val) ↔ (j.val = i.val + 1) := by
        dsimp; omega
      simp_rw [hL1, hR0, hR1]
      split_ifs <;> first | omega | ring

private lemma tridiag_const_symm_entry {n : ℕ} (d o : ℝ)
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (hM : ∀ i j, M i j = ∑ e : Fin (n + 1), ∑ r : Fin 2, ∑ s : Fin 2,
      if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
        Matrix.of ![![d, o], ![o, d]] r s else 0)
    (i j : Fin (n + 2)) :
    M i j =
      if i.val = 0 then
        if j.val = 0 then d else if j.val = 1 then o else 0
      else if i.val = n + 1 then
        if j.val = n then o else if j.val = n + 1 then d else 0
      else
        if j.val + 1 = i.val then o
        else if j.val = i.val then 2 * d
        else if j.val = i.val + 1 then o
        else 0 := by
  rw [hM i j, sum_localToGlobal_eq_tridiag]
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0]
    simp only [h0, ↓reduceIte]
    rfl
  · rw [ite_eq_right h0]
    by_cases hl : i.val = n + 1
    · rw [ite_eq_left hl]
      simp only [hl, ↓reduceIte]
      rfl
    · rw [ite_eq_right hl]
      simp only [hl, ↓reduceIte]
      split_ifs
      · rfl
      · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · rfl
      · rfl

/-- Exact tridiagonal entry formula for the mass matrix `femMassMatrix n` (Section 4):
`M = (k / 6) tridiag(1, [2, 4, ..., 4, 2], 1)`. -/
theorem femMassMatrix_entry (n : ℕ) (i j : Fin (n + 2)) :
    femMassMatrix n i j =
      if i.val = 0 then
        if j.val = 0 then meshStep n / 3
        else if j.val = 1 then meshStep n / 6
        else 0
      else if i.val = n + 1 then
        if j.val = n then meshStep n / 6
        else if j.val = n + 1 then meshStep n / 3
        else 0
      else
        if j.val + 1 = i.val then meshStep n / 6
        else if j.val = i.val then 2 * meshStep n / 3
        else if j.val = i.val + 1 then meshStep n / 6
        else 0 := by
  have hy := strictMono_unitUniformGrid n
  have hM := tridiag_const_symm_entry (meshStep n / 3) (meshStep n / 6) (femMassMatrix n)
    (fun a b ↦ by
      rw [femMassMatrix_def, FiniteElement.p1MassMatrix_eq_sum_elem hy]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [FiniteElement.elementP1MassMatrix_eq (hy e.castSucc_lt_succ).ne,
        unitUniformGrid_sub_succ_castSucc]) i j
  rw [show 2 * (meshStep n / 3) = 2 * meshStep n / 3 by ring] at hM
  exact hM

/-- Exact tridiagonal entry formula for the stiffness matrix `femStiffnessMatrix n` (Section 4):
`A = (1 / k) tridiag(-1, [1, 2, ..., 2, 1], -1)`. -/
theorem femStiffnessMatrix_entry (n : ℕ) (i j : Fin (n + 2)) :
    femStiffnessMatrix n i j =
      if i.val = 0 then
        if j.val = 0 then (meshStep n)⁻¹
        else if j.val = 1 then -(meshStep n)⁻¹
        else 0
      else if i.val = n + 1 then
        if j.val = n then -(meshStep n)⁻¹
        else if j.val = n + 1 then (meshStep n)⁻¹
        else 0
      else
        if j.val + 1 = i.val then -(meshStep n)⁻¹
        else if j.val = i.val then 2 * (meshStep n)⁻¹
        else if j.val = i.val + 1 then -(meshStep n)⁻¹
        else 0 := by
  have hy := strictMono_unitUniformGrid n
  exact tridiag_const_symm_entry (meshStep n)⁻¹ (-(meshStep n)⁻¹) (femStiffnessMatrix n)
    (fun a b ↦ by
      rw [femStiffnessMatrix_def, FiniteElement.p1StiffnessMatrix_eq_sum_elem hy]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [FiniteElement.elementP1StiffnessMatrix_eq (hy e.castSucc_lt_succ).ne,
        unitUniformGrid_sub_succ_castSucc]) i j

/-- Exact tridiagonal entry formula for the true advection matrix
`K_{i,j} = ∫₀¹ y φ_i(y) φ'_j(y) dy` on `[0, 1]` with `N = n + 2` nodes (`y_j = j k`, `k = 1/(n+1)`):
- Top-left `(0, 0)`: `(2k - 3 y₁) / 6 = -k / 6`
- Superdiagonal `(i, i+1)`: `-(2k - 3 y_{i+1}) / 6`
- Subdiagonal `(i, i-1)`: `-(2k + 3 y_{i-1}) / 6` (note `+3 y_{i-1}`, correcting the paper's sign)
- Interior diagonal `(i, i)`: `(4k + 3(y_{i-1} - y_{i+1})) / 6 = -k / 3`
- Bottom-right `(n+1, n+1)`: `(2k + 3 y_n) / 6 = (3 - k) / 6`. -/
theorem femAdvectionMatrix_entry (n : ℕ) (i j : Fin (n + 2)) :
    femAdvectionMatrix n i j =
      if i.val = 0 then
        if j.val = 0 then
          (2 * meshStep n - 3 * unitUniformGrid n ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) / 6
        else if j.val = 1 then
          -((2 * meshStep n -
            3 * unitUniformGrid n ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) / 6)
        else 0
      else if i.val = n + 1 then
        if j.val = n then
          -((2 * meshStep n + 3 * unitUniformGrid n ⟨n, by omega⟩) / 6)
        else if j.val = n + 1 then
          (2 * meshStep n + 3 * unitUniformGrid n ⟨n, by omega⟩) / 6
        else 0
      else
        if j.val + 1 = i.val then
          -((2 * meshStep n +
            3 * unitUniformGrid n ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) / 6)
        else if j.val = i.val then
          (4 * meshStep n + 3 * (
            unitUniformGrid n ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ -
            unitUniformGrid n ⟨min (i.val + 1) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩)) / 6
        else if j.val = i.val + 1 then
          -((2 * meshStep n - 3 * unitUniformGrid n
            ⟨min (i.val + 1) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩) / 6)
        else 0 := by
  have hiLt : i.val < n + 2 := i.isLt
  have hy := strictMono_unitUniformGrid n
  rw [femAdvectionMatrix_eq_sum_elem]
  have helem : ∀ e : Fin (n + 1),
      elementP1AdvectionMatrix (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) =
        Matrix.of
          ![![(2 * meshStep n - 3 * unitUniformGrid n e.succ) / 6,
              -((2 * meshStep n - 3 * unitUniformGrid n e.succ) / 6)],
            ![-((2 * meshStep n + 3 * unitUniformGrid n e.castSucc) / 6),
              (2 * meshStep n + 3 * unitUniformGrid n e.castSucc) / 6]] := fun e ↦ by
    rw [elementP1AdvectionMatrix_eq (hy e.castSucc_lt_succ).ne]
    have hstep : unitUniformGrid n e.succ - unitUniformGrid n e.castSucc = meshStep n :=
      unitUniformGrid_sub_succ_castSucc n e
    have h1 : -(2 * unitUniformGrid n e.castSucc + unitUniformGrid n e.succ) / 6 =
        (2 * meshStep n - 3 * unitUniformGrid n e.succ) / 6 := by linarith
    have h2 : (2 * unitUniformGrid n e.castSucc + unitUniformGrid n e.succ) / 6 =
        -((2 * meshStep n - 3 * unitUniformGrid n e.succ) / 6) := by linarith
    have h3 : -(unitUniformGrid n e.castSucc + 2 * unitUniformGrid n e.succ) / 6 =
        -((2 * meshStep n + 3 * unitUniformGrid n e.castSucc) / 6) := by linarith
    have h4 : (unitUniformGrid n e.castSucc + 2 * unitUniformGrid n e.succ) / 6 =
        (2 * meshStep n + 3 * unitUniformGrid n e.castSucc) / 6 := by linarith
    ext r s
    fin_cases r <;> fin_cases s <;> simp only [Matrix.of_apply]
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  simp_rw [helem]
  rw [sum_localToGlobal_eq_tridiag]
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    have hs0 : (0 : Fin (n + 1)).succ = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ := Fin.ext rfl
    rw [hs0]
    split_ifs <;> simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases hl : i.val = n + 1
    · rw [ite_eq_left hl, ite_eq_left hl]
      have hcl : (Fin.last n : Fin (n + 1)).castSucc = ⟨n, by omega⟩ := Fin.ext rfl
      rw [hcl]
      split_ifs <;> simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [ite_eq_right hl, ite_eq_right hl]
      have hcL : (⟨min (i.val - 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin (n + 1)).castSucc =
          ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ :=
        Fin.ext (by dsimp; omega)
      have hsR : (⟨min i.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)).succ =
          ⟨min (i.val + 1) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hcL, hsR]
      split_ifs <;>
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- Integration-by-parts relation `K_{i,j} + K_{j,i} = δ_{i,n+1} δ_{j,n+1} - M_{i,j}` between the
advection matrix `K` and mass matrix `M`. -/
theorem femAdvectionMatrix_add_transpose (n : ℕ) (i j : Fin (n + 2)) :
    femAdvectionMatrix n i j + femAdvectionMatrix n j i =
      (if i = Fin.last (n + 1) ∧ j = Fin.last (n + 1) then 1 else 0) -
        femMassMatrix n i j := by
  have hy := strictMono_unitUniformGrid n
  rw [femAdvectionMatrix_eq_sum_elem n i j, femAdvectionMatrix_eq_sum_elem n j i]
  have hibp : ∀ (a b : ℝ) (hab : a ≠ b) (r s : Fin 2),
      elementP1AdvectionMatrix a b r s + elementP1AdvectionMatrix a b s r =
        (if r = 1 ∧ s = 1 then b else if r = 0 ∧ s = 0 then -a else 0) -
          FiniteElement.elementP1MassMatrix a b r s := fun a b hab r s ↦ by
    rw [elementP1AdvectionMatrix_eq hab, FiniteElement.elementP1MassMatrix_eq hab]
    fin_cases r <;> fin_cases s <;> simp <;> ring
  have hcell : ∀ e : Fin (n + 1),
      (∑ r : Fin 2, ∑ s : Fin 2,
        ((if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
          elementP1AdvectionMatrix (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) r s
        else 0) +
        (if p1LocalToGlobal e r = j ∧ p1LocalToGlobal e s = i then
          elementP1AdvectionMatrix (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) r s
        else 0))) =
      (∑ r : Fin 2, ∑ s : Fin 2,
        if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
          if r = 1 ∧ s = 1 then unitUniformGrid n e.succ
          else if r = 0 ∧ s = 0 then -unitUniformGrid n e.castSucc
          else 0
        else 0) -
      (∑ r : Fin 2, ∑ s : Fin 2,
        if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
          FiniteElement.elementP1MassMatrix
            (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) r s
        else 0) := fun e ↦ by
    have hswap : (∑ r : Fin 2, ∑ s : Fin 2,
          if p1LocalToGlobal e r = j ∧ p1LocalToGlobal e s = i then
            elementP1AdvectionMatrix (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) r s
          else 0) =
        ∑ r : Fin 2, ∑ s : Fin 2,
          if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
            elementP1AdvectionMatrix (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) s r
          else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        simp [and_comm]
    simp_rw [Finset.sum_add_distrib]
    rw [hswap]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j
    · simp only [h]
      exact hibp _ _ (hy e.castSucc_lt_succ).ne r s
    · simp [h]
  rw [← Finset.sum_add_distrib]
  have hsum_eq : (∑ x : Fin (n + 1),
      ((∑ r : Fin 2, ∑ s : Fin 2,
        if p1LocalToGlobal x r = i ∧ p1LocalToGlobal x s = j then
          elementP1AdvectionMatrix (unitUniformGrid n x.castSucc) (unitUniformGrid n x.succ) r s
        else 0) +
      (∑ r : Fin 2, ∑ s : Fin 2,
        if p1LocalToGlobal x r = j ∧ p1LocalToGlobal x s = i then
          elementP1AdvectionMatrix (unitUniformGrid n x.castSucc) (unitUniformGrid n x.succ) r s
        else 0))) =
      ∑ x : Fin (n + 1), ∑ r : Fin 2, ∑ s : Fin 2,
        ((if p1LocalToGlobal x r = i ∧ p1LocalToGlobal x s = j then
          elementP1AdvectionMatrix (unitUniformGrid n x.castSucc) (unitUniformGrid n x.succ) r s
        else 0) +
        (if p1LocalToGlobal x r = j ∧ p1LocalToGlobal x s = i then
          elementP1AdvectionMatrix (unitUniformGrid n x.castSucc) (unitUniformGrid n x.succ) r s
        else 0)) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_add_distrib).symm
  rw [hsum_eq, Finset.sum_congr rfl fun e _ ↦ hcell e, Finset.sum_sub_distrib,
    ← FiniteElement.p1MassMatrix_eq_sum_elem hy i j, ← femMassMatrix_def]
  congr 1
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  have htel : ∀ e : Fin (n + 1),
      (∑ r : Fin 2, ∑ s : Fin 2,
        if p1LocalToGlobal e r = i ∧ p1LocalToGlobal e s = j then
          if r = 1 ∧ s = 1 then unitUniformGrid n e.succ
          else if r = 0 ∧ s = 0 then -unitUniformGrid n e.castSucc
          else 0
        else 0) =
      (if e.succ = i ∧ e.succ = j then unitUniformGrid n e.succ else 0) -
      (if e.castSucc = i ∧ e.castSucc = j then unitUniformGrid n e.castSucc else 0) := by
    intro e
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [p1LocalToGlobal_zero, p1LocalToGlobal_one, h01, h10, and_self, and_true,
      and_false, ↓reduceIte]
    split_ifs
    all_goals ring
  rw [Finset.sum_congr rfl fun e _ ↦ htel e]
  let G : ℕ → ℝ := fun k ↦
    if hk : k < n + 2 then
      if k = i.val ∧ k = j.val then unitUniformGrid n ⟨k, hk⟩ else 0
    else 0
  have hG1 : ∀ e : Fin (n + 1),
      (if e.succ = i ∧ e.succ = j then unitUniformGrid n e.succ else 0) = G (e.val + 1) := by
    intro e
    dsimp only [G]
    rw [dite_eq_left (by omega : e.val + 1 < n + 2)]
    have hs : (⟨e.val + 1, by omega⟩ : Fin (n + 2)) = e.succ := Fin.ext rfl
    rw [hs]
    simp only [Fin.ext_iff, Fin.val_succ]
  have hG0 : ∀ e : Fin (n + 1),
      (if e.castSucc = i ∧ e.castSucc = j then unitUniformGrid n e.castSucc else 0) =
      G e.val := by
    intro e
    dsimp only [G]
    rw [dite_eq_left (by omega : e.val < n + 2)]
    have hc : (⟨e.val, by omega⟩ : Fin (n + 2)) = e.castSucc := Fin.ext rfl
    rw [hc]
    simp only [Fin.ext_iff, Fin.val_castSucc]
  have hG : ∀ e : Fin (n + 1),
      ((if e.succ = i ∧ e.succ = j then unitUniformGrid n e.succ else 0) -
       (if e.castSucc = i ∧ e.castSucc = j then unitUniformGrid n e.castSucc else 0)) =
      G (e.val + 1) - G e.val := fun e ↦ by
    rw [hG1 e, hG0 e]
  rw [Finset.sum_congr rfl fun e _ ↦ hG e,
    Fin.sum_univ_eq_sum_range (fun k ↦ G (k + 1) - G k) (n + 1),
    Finset.sum_range_sub (fun k ↦ G k) (n + 1)]
  dsimp only [G]
  rw [dite_eq_left (Nat.lt_succ_self (n + 1)), dite_eq_left (Nat.zero_lt_succ (n + 1))]
  have h0_eq : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) = 0 := rfl
  have hel : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
  rw [h0_eq, hel, unitUniformGrid_zero, unitUniformGrid_last]
  simp only [Fin.ext_iff, Fin.val_last, ite_self, sub_zero]
  by_cases hi : i.val = n + 1 <;> by_cases hj : j.val = n + 1 <;> simp [hi, hj, eq_comm]

/-- Symmetry of the mass matrix `femMassMatrix n`. -/
theorem femMassMatrix_isSymm (n : ℕ) : (femMassMatrix n).IsSymm :=
  FiniteElement.p1MassMatrix_isSymm (unitUniformGrid n)

/-- Positive definiteness of the mass matrix `femMassMatrix n` (Section 4). -/
theorem posDef_femMassMatrix (n : ℕ) : (femMassMatrix n).PosDef :=
  FiniteElement.posDef_p1MassMatrix (strictMono_unitUniformGrid n)

/-- Strict diagonal dominance of `femMassMatrix n`:
`|M_{i,i}| > ∑_{j ≠ i} |M_{i,j}|` for every row `i`. -/
theorem strictlyDominantDiagonal_femMassMatrix (n : ℕ) (i : Fin (n + 2)) :
    ∑ j ∈ Finset.univ.erase i, |femMassMatrix n i j| < |femMassMatrix n i i| := by
  have hk := meshStep_pos n
  have hiLt : i.val < n + 2 := i.isLt
  by_cases h0 : i.val = 0
  · let j1 : Fin (n + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
    have hj1 : j1 ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [j1, h0]), Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hj1]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase j1, |femMassMatrix n i j| = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne1 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hne2 : j ≠ j1 := (Finset.mem_erase.mp hj).1
      have hv0 : j.val ≠ 0 := fun h ↦ hne1 (Fin.ext (h.trans h0.symm))
      have hv1 : j.val ≠ 1 := fun h ↦ hne2 (Fin.ext h)
      rw [femMassMatrix_entry]
      simp [h0, hv0, hv1]
    rw [hrest, add_zero, femMassMatrix_entry, femMassMatrix_entry]
    simp only [h0, j1, ↓reduceIte, one_ne_zero]
    rw [abs_of_pos (by linarith : 0 < meshStep n / 6),
      abs_of_pos (by linarith : 0 < meshStep n / 3)]
    linarith
  · by_cases hl : i.val = n + 1
    · let jn : Fin (n + 2) := ⟨n, by omega⟩
      have hjn : jn ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [jn, hl]), Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hjn]
      have hrest : ∑ j ∈ (Finset.univ.erase i).erase jn, |femMassMatrix n i j| = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne1 : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hne2 : j ≠ jn := (Finset.mem_erase.mp hj).1
        have hvn1 : j.val ≠ n + 1 := fun h ↦ hne1 (Fin.ext (h.trans hl.symm))
        have hvn : j.val ≠ n := fun h ↦ hne2 (Fin.ext h)
        rw [femMassMatrix_entry]
        simp [hl, hvn, hvn1]
      rw [hrest, add_zero, femMassMatrix_entry, femMassMatrix_entry]
      simp only [hl, jn, ↓reduceIte, Nat.succ_ne_zero n, Nat.succ_ne_self n]
      rw [abs_of_pos (by linarith : 0 < meshStep n / 6),
        abs_of_pos (by linarith : 0 < meshStep n / 3)]
      linarith
    · let jL : Fin (n + 2) := ⟨i.val - 1, by omega⟩
      let jR : Fin (n + 2) := ⟨i.val + 1, by omega⟩
      have hjL : jL ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [jL]; omega), Finset.mem_univ _⟩
      have hjR : jR ∈ (Finset.univ.erase i).erase jL :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [jL, jR]; omega),
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [jR]), Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hjL, ← Finset.add_sum_erase _ _ hjR]
      have hrest : ∑ j ∈ ((Finset.univ.erase i).erase jL).erase jR, |femMassMatrix n i j| = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hneR : j ≠ jR := (Finset.mem_erase.mp hj).1
        have hneL : j ≠ jL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hnei : j ≠ i :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
        have hv1 : j.val + 1 ≠ i.val := fun h ↦ hneL (Fin.ext (by simp [jL]; omega))
        have hv2 : j.val ≠ i.val := fun h ↦ hnei (Fin.ext h)
        have hv3 : j.val ≠ i.val + 1 := fun h ↦ hneR (Fin.ext h)
        rw [femMassMatrix_entry]
        simp [h0, hl, hv1, hv2, hv3]
      rw [hrest, add_zero, femMassMatrix_entry, femMassMatrix_entry, femMassMatrix_entry]
      dsimp only [jL, jR]
      have hL1 : (⟨i.val - 1, by omega⟩ : Fin (n + 2)).val + 1 = i.val := by dsimp; omega
      have hR1 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)).val + 1 ≠ i.val := by dsimp; omega
      have hR2 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)).val ≠ i.val := by dsimp; omega
      simp only [h0, hl, hL1, hR1, hR2, ↓reduceIte]
      rw [abs_of_pos (by linarith : 0 < meshStep n / 6),
        abs_of_pos (by linarith : 0 < 2 * meshStep n / 3)]
      linarith

/-- Strict positivity of `det (femMassMatrix n)` from positive definiteness. -/
theorem det_femMassMatrix_pos (n : ℕ) : 0 < (femMassMatrix n).det :=
  (posDef_femMassMatrix n).det_pos

/-- Non-singularity `det (femMassMatrix n) ≠ 0` and matrix invertibility (Section 4). -/
theorem det_femMassMatrix_ne_zero (n : ℕ) : (femMassMatrix n).det ≠ 0 :=
  (det_femMassMatrix_pos n).ne'

/-- Unit invertibility `IsUnit (femMassMatrix n)` in `Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ`. -/
theorem isUnit_femMassMatrix (n : ℕ) : IsUnit (femMassMatrix n) :=
  (Matrix.isUnit_iff_isUnit_det (femMassMatrix n)).mpr (Ne.isUnit (det_femMassMatrix_ne_zero n))

/-! ### 3. Galerkin Weak Form and Semi-Discrete ODE System Equivalence -/

/-- Galerkin finite element variational problem `\eqref{a41}`–`\eqref{a44}` and `\eqref{a51}`:
find nodal trajectory `α : ℝ → Fin (n + 2) → ℝ` and front `h : ℝ → ℝ` with `0 < h` and
differentiable nodal curves `τ ↦ α τ j` on `(0, T*)` such that
`u_k(τ, y) = ∑ j, α_j(τ) φ_j(y)` satisfies the projected weak equation for every test function
`χ ∈ femSpace n`, the interface ODE `h'(τ) = A₀ (u_k(τ, 1) - σDim(h(τ)))`, and initial data
`α_j(0) = 1`, `h(0) = h₀`. -/
def SolvesGalerkinFEM (n : ℕ) (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim : ℝ → ℝ)
    (α : ℝ → Fin (n + 2) → ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ τ ∈ Set.Icc 0 Tstar, 0 < h τ) ∧
  DifferentiableOn ℝ h (Set.Ioo 0 Tstar) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar, ∀ j : Fin (n + 2), DifferentiableAt ℝ (fun τ' ↦ α τ' j) τ) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar, ∀ χ : ℝ → ℝ, χ ∈ femSpace n →
    (∫ y in (0 : ℝ)..1, deriv (fun τ' ↦ femAnsatz n α τ' y) τ * χ y) -
      (deriv h τ / h τ) * (∫ y in (0 : ℝ)..1, y * deriv (femAnsatz n α τ) y * χ y) +
      (1 / (h τ) ^ 2) * (∫ y in (0 : ℝ)..1, deriv (femAnsatz n α τ) y * deriv χ y) -
      (1 / h τ) * Bi * (bDim τ - H * femAnsatz n α τ 0) * χ 0 +
      (deriv h τ / h τ) * femAnsatz n α τ 1 * χ 1 = 0) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar, deriv h τ = A₀ * (α τ (Fin.last (n + 1)) - σDim (h τ))) ∧
  (∀ j : Fin (n + 2), α 0 j = 1) ∧
  h 0 = h₀

/-- Definitional expansion of `SolvesGalerkinFEM`. -/
theorem solvesGalerkinFEM_def (n : ℕ) (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim : ℝ → ℝ)
    (α : ℝ → Fin (n + 2) → ℝ) (h : ℝ → ℝ) :
    SolvesGalerkinFEM n Bi A₀ H h₀ Tstar bDim σDim α h =
      ((∀ τ ∈ Set.Icc 0 Tstar, 0 < h τ) ∧
      DifferentiableOn ℝ h (Set.Ioo 0 Tstar) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar, ∀ j : Fin (n + 2), DifferentiableAt ℝ (fun τ' ↦ α τ' j) τ) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar, ∀ χ : ℝ → ℝ, χ ∈ femSpace n →
        (∫ y in (0 : ℝ)..1, deriv (fun τ' ↦ femAnsatz n α τ' y) τ * χ y) -
          (deriv h τ / h τ) * (∫ y in (0 : ℝ)..1, y * deriv (femAnsatz n α τ) y * χ y) +
          (1 / (h τ) ^ 2) * (∫ y in (0 : ℝ)..1, deriv (femAnsatz n α τ) y * deriv χ y) -
          (1 / h τ) * Bi * (bDim τ - H * femAnsatz n α τ 0) * χ 0 +
          (deriv h τ / h τ) * femAnsatz n α τ 1 * χ 1 = 0) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar, deriv h τ = A₀ * (α τ (Fin.last (n + 1)) - σDim (h τ))) ∧
      (∀ j : Fin (n + 2), α 0 j = 1) ∧
      h 0 = h₀) :=
  rfl

/-- Implicit matrix semi-discrete ODE system `\eqref{a48}` and `\eqref{a50}`–`\eqref{a51}`:
`M α'(τ) - (h'(τ)/h(τ)) K α(τ) + h(τ)⁻² A α(τ)
  - (1/h(τ)) Bi (bDim(τ) - H α₀(τ)) e₀ + (h'(τ)/h(τ)) α_{n+1}(τ) e_{n+1} = 0`
together with `h'(τ) = A₀ (α_{n+1}(τ) - σDim(h(τ)))`, `α_j(0) = 1`, `h(0) = h₀`. -/
def SolvesSemiDiscreteMatrixODE (n : ℕ) (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim : ℝ → ℝ)
    (α : ℝ → Fin (n + 2) → ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ τ ∈ Set.Icc 0 Tstar, 0 < h τ) ∧
  DifferentiableOn ℝ h (Set.Ioo 0 Tstar) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar, ∀ j : Fin (n + 2), DifferentiableAt ℝ (fun τ' ↦ α τ' j) τ) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar,
    femMassMatrix n *ᵥ (fun j ↦ deriv (fun τ' ↦ α τ' j) τ) -
      (deriv h τ / h τ) • (femAdvectionMatrix n *ᵥ α τ) +
      (1 / (h τ) ^ 2) • (femStiffnessMatrix n *ᵥ α τ) -
      ((1 / h τ) * Bi * (bDim τ - H * α τ 0)) • (Pi.single 0 1 : Fin (n + 2) → ℝ) +
      ((deriv h τ / h τ) * α τ (Fin.last (n + 1))) •
        (Pi.single (Fin.last (n + 1)) 1 : Fin (n + 2) → ℝ) = 0) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar, deriv h τ = A₀ * (α τ (Fin.last (n + 1)) - σDim (h τ))) ∧
  (∀ j : Fin (n + 2), α 0 j = 1) ∧
  h 0 = h₀

/-- Definitional expansion of `SolvesSemiDiscreteMatrixODE`. -/
theorem solvesSemiDiscreteMatrixODE_def (n : ℕ) (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim : ℝ → ℝ)
    (α : ℝ → Fin (n + 2) → ℝ) (h : ℝ → ℝ) :
    SolvesSemiDiscreteMatrixODE n Bi A₀ H h₀ Tstar bDim σDim α h =
      ((∀ τ ∈ Set.Icc 0 Tstar, 0 < h τ) ∧
      DifferentiableOn ℝ h (Set.Ioo 0 Tstar) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar, ∀ j : Fin (n + 2), DifferentiableAt ℝ (fun τ' ↦ α τ' j) τ) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar,
        femMassMatrix n *ᵥ (fun j ↦ deriv (fun τ' ↦ α τ' j) τ) -
          (deriv h τ / h τ) • (femAdvectionMatrix n *ᵥ α τ) +
          (1 / (h τ) ^ 2) • (femStiffnessMatrix n *ᵥ α τ) -
          ((1 / h τ) * Bi * (bDim τ - H * α τ 0)) • (Pi.single 0 1 : Fin (n + 2) → ℝ) +
          ((deriv h τ / h τ) * α τ (Fin.last (n + 1))) •
            (Pi.single (Fin.last (n + 1)) 1 : Fin (n + 2) → ℝ) = 0) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar, deriv h τ = A₀ * (α τ (Fin.last (n + 1)) - σDim (h τ))) ∧
      (∀ j : Fin (n + 2), α 0 j = 1) ∧
      h 0 = h₀) :=
  rfl

/-- Explicit solved semi-discrete ODE system (corrected Eq. `\eqref{a49}` using `M⁻¹ e₀`):
`α'(τ) = (h'(τ)/h(τ)) M⁻¹ K α(τ) - h(τ)⁻² M⁻¹ A α(τ)
  + (1/h(τ)) Bi (bDim(τ) - H α₀(τ)) M⁻¹ e₀ - (h'(τ)/h(τ)) α_{n+1}(τ) M⁻¹ e_{n+1}`. -/
def SolvesSemiDiscreteExplicitODE (n : ℕ) (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim : ℝ → ℝ)
    (α : ℝ → Fin (n + 2) → ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ τ ∈ Set.Icc 0 Tstar, 0 < h τ) ∧
  DifferentiableOn ℝ h (Set.Ioo 0 Tstar) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar, ∀ j : Fin (n + 2), DifferentiableAt ℝ (fun τ' ↦ α τ' j) τ) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar,
    (fun j ↦ deriv (fun τ' ↦ α τ' j) τ) =
      (deriv h τ / h τ) • ((femMassMatrix n)⁻¹ *ᵥ (femAdvectionMatrix n *ᵥ α τ)) -
      (1 / (h τ) ^ 2) • ((femMassMatrix n)⁻¹ *ᵥ (femStiffnessMatrix n *ᵥ α τ)) +
      ((1 / h τ) * Bi * (bDim τ - H * α τ 0)) •
        ((femMassMatrix n)⁻¹ *ᵥ (Pi.single 0 1 : Fin (n + 2) → ℝ)) -
      ((deriv h τ / h τ) * α τ (Fin.last (n + 1))) •
        ((femMassMatrix n)⁻¹ *ᵥ (Pi.single (Fin.last (n + 1)) 1 : Fin (n + 2) → ℝ))) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar, deriv h τ = A₀ * (α τ (Fin.last (n + 1)) - σDim (h τ))) ∧
  (∀ j : Fin (n + 2), α 0 j = 1) ∧
  h 0 = h₀

/-- Definitional expansion of `SolvesSemiDiscreteExplicitODE`. -/
theorem solvesSemiDiscreteExplicitODE_def (n : ℕ) (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim : ℝ → ℝ)
    (α : ℝ → Fin (n + 2) → ℝ) (h : ℝ → ℝ) :
    SolvesSemiDiscreteExplicitODE n Bi A₀ H h₀ Tstar bDim σDim α h =
      ((∀ τ ∈ Set.Icc 0 Tstar, 0 < h τ) ∧
      DifferentiableOn ℝ h (Set.Ioo 0 Tstar) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar, ∀ j : Fin (n + 2), DifferentiableAt ℝ (fun τ' ↦ α τ' j) τ) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar,
        (fun j ↦ deriv (fun τ' ↦ α τ' j) τ) =
          (deriv h τ / h τ) • ((femMassMatrix n)⁻¹ *ᵥ (femAdvectionMatrix n *ᵥ α τ)) -
          (1 / (h τ) ^ 2) • ((femMassMatrix n)⁻¹ *ᵥ (femStiffnessMatrix n *ᵥ α τ)) +
          ((1 / h τ) * Bi * (bDim τ - H * α τ 0)) •
            ((femMassMatrix n)⁻¹ *ᵥ (Pi.single 0 1 : Fin (n + 2) → ℝ)) -
          ((deriv h τ / h τ) * α τ (Fin.last (n + 1))) •
            ((femMassMatrix n)⁻¹ *ᵥ (Pi.single (Fin.last (n + 1)) 1 : Fin (n + 2) → ℝ))) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar, deriv h τ = A₀ * (α τ (Fin.last (n + 1)) - σDim (h τ))) ∧
      (∀ j : Fin (n + 2), α 0 j = 1) ∧
      h 0 = h₀) :=
  rfl

private lemma deriv_ofReal_fem {f : ℝ → ℝ} (y : ℝ) :
    deriv (fun t : ℝ ↦ ((f t : ℝ) : ℂ)) y = ((deriv f y : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f y
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hf.hasDerivAt).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ ((f t : ℝ) : ℂ)) y := by
      intro hc
      have hre : f = fun t : ℝ ↦ Complex.reCLM ((fun s : ℝ ↦ ((f s : ℝ) : ℂ)) t) := by
        ext t; simp
      exact hf (hre ▸ Complex.reCLM.differentiableAt.comp y hc)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnc,
      Complex.ofReal_zero]

private lemma intervalIntegrable_re_complex {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun y : ℝ ↦ (f y).re) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (Complex.reCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf))

private lemma intervalIntegrable_femHat_mul (n : ℕ) (i j : Fin (n + 2)) :
    IntervalIntegrable (fun y ↦ femHatBasis n i y * femHatBasis n j y) volume 0 1 :=
  ((continuousOn_femHatBasis n i).mul (continuousOn_femHatBasis n j)).intervalIntegrable_of_Icc
    zero_le_one

private lemma intervalIntegrable_femHat_adv (n : ℕ) (i j : Fin (n + 2)) :
    IntervalIntegrable (fun y ↦ y * femHatBasis n i y * deriv (femHatBasis n j) y) volume 0 1 := by
  have hgCont : ContinuousOn (fun y : ℝ ↦ y * femHatBasis n i y) (Set.Icc 0 1) :=
    continuousOn_id.mul (continuousOn_femHatBasis n i)
  have hgL2 : TauCeti.IsInL2Interval 0 1 (fun y : ℝ ↦ ((y * femHatBasis n i y : ℝ) : ℂ)) :=
    TauCeti.isInL2Interval_of_continuousOn (Complex.continuous_ofReal.comp_continuousOn hgCont)
  have hdj : TauCeti.IsInL2Interval 0 1 (deriv fun y : ℝ ↦ ((femHatBasis n j y : ℝ) : ℂ)) :=
    TauCeti.isInL2Interval_iff.mpr (isRealH1UnitInterval_femHatBasis n j).memLp_deriv
  have hmul := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval zero_le_one hgL2 hdj
  exact IntervalIntegrable.congr_ae (intervalIntegrable_re_complex hmul)
    (Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [deriv_ofReal_fem, Complex.star_def, Complex.conj_ofReal]
      simp only [← Complex.ofReal_mul, Complex.ofReal_re])

private lemma intervalIntegrable_femHat_stiff (n : ℕ) (i j : Fin (n + 2)) :
    IntervalIntegrable (fun y ↦ deriv (femHatBasis n i) y * deriv (femHatBasis n j) y)
      volume 0 1 := by
  have hdi : TauCeti.IsInL2Interval 0 1 (deriv fun y : ℝ ↦ ((femHatBasis n i y : ℝ) : ℂ)) :=
    TauCeti.isInL2Interval_iff.mpr (isRealH1UnitInterval_femHatBasis n i).memLp_deriv
  have hdj : TauCeti.IsInL2Interval 0 1 (deriv fun y : ℝ ↦ ((femHatBasis n j y : ℝ) : ℂ)) :=
    TauCeti.isInL2Interval_iff.mpr (isRealH1UnitInterval_femHatBasis n j).memLp_deriv
  have hmul := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval zero_le_one hdi hdj
  exact IntervalIntegrable.congr_ae (intervalIntegrable_re_complex hmul)
    (Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [deriv_ofReal_fem, deriv_ofReal_fem, Complex.star_def, Complex.conj_ofReal]
      simp only [← Complex.ofReal_mul, Complex.ofReal_re])

private lemma ae_uIoc_mem_Ioo_cells (n : ℕ) :
    ∀ᵐ y ∂(volume : Measure ℝ), y ∈ uIoc 0 1 →
      ∃ e : Fin (n + 1), y ∈ Set.Ioo (unitUniformGrid n e.castSucc) (unitUniformGrid n e.succ) := by
  have hnull : ∀ k : Fin (n + 2), volume ({unitUniformGrid n k} : Set ℝ) = 0 :=
    fun k ↦ measure_singleton _
  have hunion : volume (⋃ k : Fin (n + 2), ({unitUniformGrid n k} : Set ℝ)) = 0 :=
    measure_iUnion_null hnull
  filter_upwards [compl_mem_ae_iff.mpr hunion] with y hy hmem
  rw [uIoc_of_le zero_le_one, Set.mem_Ioc] at hmem
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hmem.1.le, hmem.2⟩
  have hsub :=
    (isStrictIntervalSubdivision_unitUniformGrid n).isIntervalSubdivision.iUnion_Icc_castSucc_succ
      (Nat.succ_pos n)
  rw [← hsub, Set.mem_iUnion] at hyIcc
  obtain ⟨e, he⟩ := hyIcc
  refine ⟨e, ?_, ?_⟩
  · refine lt_of_le_of_ne he.1 fun h ↦ hy ?_
    exact Set.mem_iUnion.mpr ⟨e.castSucc, h.symm⟩
  · refine lt_of_le_of_ne he.2 fun h ↦ hy ?_
    exact Set.mem_iUnion.mpr ⟨e.succ, h⟩

private lemma integral_sum_pair_eq {n : ℕ} (a b : Fin (n + 2) → ℝ)
    (K : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ)
    (hK : ∀ i j, IntervalIntegrable (K i j) volume 0 1) :
    (∫ y in (0 : ℝ)..1, ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), a i * b j * K i j y) =
      ∑ i : Fin (n + 2), a i * (∑ j : Fin (n + 2), (∫ y in (0 : ℝ)..1, K i j y) * b j) := by
  have h1 : ∀ i, IntervalIntegrable (fun y ↦ ∑ j : Fin (n + 2), a i * b j * K i j y) volume 0 1 :=
    fun i ↦ by
      have hint : IntervalIntegrable (∑ j : Fin (n + 2), fun y : ℝ ↦ a i * b j * K i j y)
          volume 0 1 :=
        IntervalIntegrable.sum (f := fun j (y : ℝ) ↦ a i * b j * K i j y) Finset.univ
          fun j _ ↦ (hK i j).const_mul (a i * b j)
      have hfn : (∑ j : Fin (n + 2), fun y : ℝ ↦ a i * b j * K i j y) =
          fun y ↦ ∑ j : Fin (n + 2), a i * b j * K i j y :=
        funext fun y ↦ Finset.sum_apply y Finset.univ _
      exact hfn ▸ hint
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ h1 i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hK i j).const_mul (a i * b j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Nodal testing formula for the Galerkin spatial discretization on `V_k = femSpace n`:
testing the weak residual against basis element `φ_i` yields the `i`-th row of
`M α' - (h'/h) K α + h⁻² A α - (Bi/h)(b/m₀ - H α₀) e₀ + (h'/h) α_{n+1} e_{n+1}`. -/
theorem galerkinResidual_basis_eq {n : ℕ} {Bi H : ℝ} (bDim : ℝ → ℝ)
    {α : ℝ → Fin (n + 2) → ℝ} {h : ℝ → ℝ} {τ : ℝ}
    (hDiffα : ∀ j : Fin (n + 2), DifferentiableAt ℝ (fun τ' ↦ α τ' j) τ)
    (i : Fin (n + 2)) :
    (∫ y in (0 : ℝ)..1, deriv (fun τ' ↦ femAnsatz n α τ' y) τ * femHatBasis n i y) -
      (deriv h τ / h τ) *
        (∫ y in (0 : ℝ)..1, y * deriv (femAnsatz n α τ) y * femHatBasis n i y) +
      (1 / (h τ) ^ 2) *
        (∫ y in (0 : ℝ)..1, deriv (femAnsatz n α τ) y * deriv (femHatBasis n i) y) -
      (1 / h τ) * Bi * (bDim τ - H * femAnsatz n α τ 0) * femHatBasis n i 0 +
      (deriv h τ / h τ) * femAnsatz n α τ 1 * femHatBasis n i 1 =
    (femMassMatrix n *ᵥ (fun j ↦ deriv (fun τ' ↦ α τ' j) τ) -
      (deriv h τ / h τ) • (femAdvectionMatrix n *ᵥ α τ) +
      (1 / (h τ) ^ 2) • (femStiffnessMatrix n *ᵥ α τ) -
      ((1 / h τ) * Bi * (bDim τ - H * α τ 0)) • (Pi.single 0 1 : Fin (n + 2) → ℝ) +
      ((deriv h τ / h τ) * α τ (Fin.last (n + 1))) •
        (Pi.single (Fin.last (n + 1)) 1 : Fin (n + 2) → ℝ)) i := by
  have hI1 : (∫ y in (0 : ℝ)..1, deriv (fun τ' ↦ femAnsatz n α τ' y) τ * femHatBasis n i y) =
      (femMassMatrix n *ᵥ (fun j ↦ deriv (fun τ' ↦ α τ' j) τ)) i := by
    have hfun : (fun y : ℝ ↦ deriv (fun τ' ↦ femAnsatz n α τ' y) τ * femHatBasis n i y) =
        fun y : ℝ ↦ ∑ j : Fin (n + 2),
          deriv (fun τ' ↦ α τ' j) τ * (femHatBasis n i y * femHatBasis n j y) := by
      ext y; rw [deriv_femAnsatz_time hDiffα y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun j _ ↦
      (intervalIntegrable_femHat_mul n i j).const_mul _]
    simp only [Matrix.mulVec, dotProduct, femMassMatrix_apply, intervalIntegral.integral_const_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hI2 : (∫ y in (0 : ℝ)..1, y * deriv (femAnsatz n α τ) y * femHatBasis n i y) =
      (femAdvectionMatrix n *ᵥ α τ) i := by
    have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ uIoc 0 1 →
        y * deriv (femAnsatz n α τ) y * femHatBasis n i y =
        ∑ j : Fin (n + 2), α τ j * (y * femHatBasis n i y * deriv (femHatBasis n j) y) := by
      filter_upwards [ae_uIoc_mem_Ioo_cells n] with y hy hmem
      obtain ⟨e, he⟩ := hy hmem
      rw [deriv_femAnsatz_space n α τ he, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_finsetSum fun j _ ↦
      (intervalIntegrable_femHat_adv n i j).const_mul _]
    simp only [Matrix.mulVec, dotProduct, femAdvectionMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  have hI3 : (∫ y in (0 : ℝ)..1, deriv (femAnsatz n α τ) y * deriv (femHatBasis n i) y) =
      (femStiffnessMatrix n *ᵥ α τ) i := by
    have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ uIoc 0 1 →
        deriv (femAnsatz n α τ) y * deriv (femHatBasis n i) y =
        ∑ j : Fin (n + 2), α τ j * (deriv (femHatBasis n i) y * deriv (femHatBasis n j) y) := by
      filter_upwards [ae_uIoc_mem_Ioo_cells n] with y hy hmem
      obtain ⟨e, he⟩ := hy hmem
      rw [deriv_femAnsatz_space n α τ he, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_finsetSum fun j _ ↦
      (intervalIntegrable_femHat_stiff n i j).const_mul _]
    simp only [Matrix.mulVec, dotProduct, femStiffnessMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  rw [hI1, hI2, hI3]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, femAnsatz_zero,
    femAnsatz_one, femHatBasis_zero, femHatBasis_one, Pi.single_apply]

private lemma galerkin_linearity {n : ℕ} {Bi H : ℝ} (bDim : ℝ → ℝ)
    {α : ℝ → Fin (n + 2) → ℝ} {h : ℝ → ℝ} {τ : ℝ}
    (hDiffα : ∀ j : Fin (n + 2), DifferentiableAt ℝ (fun τ' ↦ α τ' j) τ)
    (c : Fin (n + 2) → ℝ) :
    (∫ y in (0 : ℝ)..1,
      deriv (fun τ' ↦ femAnsatz n α τ' y) τ * (∑ i : Fin (n + 2), c i * femHatBasis n i y)) -
    (deriv h τ / h τ) *
      (∫ y in (0 : ℝ)..1,
        y * deriv (femAnsatz n α τ) y * (∑ i : Fin (n + 2), c i * femHatBasis n i y)) +
    (1 / (h τ) ^ 2) *
      (∫ y in (0 : ℝ)..1,
        deriv (femAnsatz n α τ) y * deriv (fun z ↦ ∑ i : Fin (n + 2), c i * femHatBasis n i z) y) -
    (1 / h τ) * Bi * (bDim τ - H * femAnsatz n α τ 0) *
      (∑ i : Fin (n + 2), c i * femHatBasis n i 0) +
    (deriv h τ / h τ) * femAnsatz n α τ 1 * (∑ i : Fin (n + 2), c i * femHatBasis n i 1) =
    ∑ i : Fin (n + 2), c i *
      ((∫ y in (0 : ℝ)..1, deriv (fun τ' ↦ femAnsatz n α τ' y) τ * femHatBasis n i y) -
        (deriv h τ / h τ) *
          (∫ y in (0 : ℝ)..1, y * deriv (femAnsatz n α τ) y * femHatBasis n i y) +
        (1 / (h τ) ^ 2) *
          (∫ y in (0 : ℝ)..1, deriv (femAnsatz n α τ) y * deriv (femHatBasis n i) y) -
        (1 / h τ) * Bi * (bDim τ - H * femAnsatz n α τ 0) * femHatBasis n i 0 +
        (deriv h τ / h τ) * femAnsatz n α τ 1 * femHatBasis n i 1) := by
  have h1 : (∫ y in (0 : ℝ)..1,
      deriv (fun τ' ↦ femAnsatz n α τ' y) τ * (∑ i : Fin (n + 2), c i * femHatBasis n i y)) =
      ∑ i : Fin (n + 2), c i *
        ∫ y in (0 : ℝ)..1, deriv (fun τ' ↦ femAnsatz n α τ' y) τ * femHatBasis n i y := by
    have hfun : (fun y : ℝ ↦ deriv (fun τ' ↦ femAnsatz n α τ' y) τ *
          (∑ i : Fin (n + 2), c i * femHatBasis n i y)) =
        fun y : ℝ ↦ ∑ i : Fin (n + 2),
          c i * (deriv (fun τ' ↦ femAnsatz n α τ' y) τ * femHatBasis n i y) := by
      ext y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hint : ∀ i : Fin (n + 2), IntervalIntegrable
        (fun y ↦ deriv (fun τ' ↦ femAnsatz n α τ' y) τ * femHatBasis n i y) volume 0 1 := fun i ↦ by
      rw [show (fun y ↦ deriv (fun τ' ↦ femAnsatz n α τ' y) τ * femHatBasis n i y) =
          fun y ↦ ∑ j : Fin (n + 2),
            deriv (fun τ' ↦ α τ' j) τ * (femHatBasis n j y * femHatBasis n i y) from by
        ext y; rw [deriv_femAnsatz_time hDiffα y, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring]
      have hint_sum : IntervalIntegrable
          (∑ j : Fin (n + 2), fun y : ℝ ↦
            deriv (fun τ' ↦ α τ' j) τ * (femHatBasis n j y * femHatBasis n i y))
          volume 0 1 :=
        IntervalIntegrable.sum
          (f := fun j (y : ℝ) ↦ deriv (fun τ' ↦ α τ' j) τ * (femHatBasis n j y * femHatBasis n i y))
          Finset.univ fun j _ ↦ (intervalIntegrable_femHat_mul n j i).const_mul _
      have hfn : (∑ j : Fin (n + 2), fun y : ℝ ↦
            deriv (fun τ' ↦ α τ' j) τ * (femHatBasis n j y * femHatBasis n i y)) =
          fun y ↦ ∑ j : Fin (n + 2),
            deriv (fun τ' ↦ α τ' j) τ * (femHatBasis n j y * femHatBasis n i y) :=
        funext fun y ↦ Finset.sum_apply y Finset.univ _
      exact hfn ▸ hint_sum
    rw [hfun, intervalIntegral.integral_finsetSum fun i _ ↦ (hint i).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  have h2 : (∫ y in (0 : ℝ)..1,
      y * deriv (femAnsatz n α τ) y * (∑ i : Fin (n + 2), c i * femHatBasis n i y)) =
      ∑ i : Fin (n + 2), c i *
        ∫ y in (0 : ℝ)..1, y * deriv (femAnsatz n α τ) y * femHatBasis n i y := by
    have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ uIoc 0 1 →
        y * deriv (femAnsatz n α τ) y * (∑ i : Fin (n + 2), c i * femHatBasis n i y) =
        ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          c i * α τ j * (y * femHatBasis n i y * deriv (femHatBasis n j) y) := by
      filter_upwards [ae_uIoc_mem_Ioo_cells n] with y hy hmem
      obtain ⟨e, he⟩ := hy hmem
      rw [deriv_femAnsatz_space n α τ he, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [intervalIntegral.integral_congr_ae hae,
      integral_sum_pair_eq c (α τ) _ (intervalIntegrable_femHat_adv n)]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) ?_
    have hae2 : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ uIoc 0 1 →
        y * deriv (femAnsatz n α τ) y * femHatBasis n i y =
        ∑ j : Fin (n + 2), α τ j * (y * femHatBasis n i y * deriv (femHatBasis n j) y) := by
      filter_upwards [ae_uIoc_mem_Ioo_cells n] with y hy hmem
      obtain ⟨e, he⟩ := hy hmem
      rw [deriv_femAnsatz_space n α τ he, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [intervalIntegral.integral_congr_ae hae2, intervalIntegral.integral_finsetSum fun j _ ↦
      (intervalIntegrable_femHat_adv n i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul, mul_comm]
  have h3 : (∫ y in (0 : ℝ)..1,
      deriv (femAnsatz n α τ) y * deriv (fun z ↦ ∑ i : Fin (n + 2), c i * femHatBasis n i z) y) =
      ∑ i : Fin (n + 2), c i *
        ∫ y in (0 : ℝ)..1, deriv (femAnsatz n α τ) y * deriv (femHatBasis n i) y := by
    have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ uIoc 0 1 →
        deriv (femAnsatz n α τ) y * deriv (fun z ↦ ∑ i : Fin (n + 2), c i * femHatBasis n i z) y =
        ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          c i * α τ j * (deriv (femHatBasis n i) y * deriv (femHatBasis n j) y) := by
      filter_upwards [ae_uIoc_mem_Ioo_cells n] with y hy hmem
      obtain ⟨e, he⟩ := hy hmem
      have hd : ∀ k : Fin (n + 2), DifferentiableAt ℝ (femHatBasis n k) y := fun k ↦
        (FiniteElement.hasDerivAt_globalHatBasis_of_mem_Ioo
          (strictMono_unitUniformGrid n) k he).differentiableAt
      have hdc : deriv (fun z ↦ ∑ k : Fin (n + 2), c k * femHatBasis n k z) y =
          ∑ k : Fin (n + 2), c k * deriv (femHatBasis n k) y :=
        (HasDerivAt.fun_sum fun k _ ↦ (hd k).hasDerivAt.const_mul (c k)).deriv
      rw [deriv_femAnsatz_space n α τ he, hdc, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [intervalIntegral.integral_congr_ae hae,
      integral_sum_pair_eq c (α τ) _ (intervalIntegrable_femHat_stiff n)]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (c i * ·) ?_
    have hae2 : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ uIoc 0 1 →
        deriv (femAnsatz n α τ) y * deriv (femHatBasis n i) y =
        ∑ j : Fin (n + 2), α τ j * (deriv (femHatBasis n i) y * deriv (femHatBasis n j) y) := by
      filter_upwards [ae_uIoc_mem_Ioo_cells n] with y hy hmem
      obtain ⟨e, he⟩ := hy hmem
      rw [deriv_femAnsatz_space n α τ he, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [intervalIntegral.integral_congr_ae hae2, intervalIntegral.integral_finsetSum fun j _ ↦
      (intervalIntegrable_femHat_stiff n i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul, mul_comm]
  rw [h1, h2, h3]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Galerkin Variational – Implicit Matrix ODE Equivalence Theorem**:
testing the semi-discrete Galerkin equation `\eqref{a41}` against all `χ ∈ V_k` is equivalent to
the `N × N` matrix ODE `\eqref{a48}`. -/
theorem solvesGalerkinFEM_iff_matrixODE {n : ℕ} {Bi A₀ H h₀ Tstar : ℝ}
    (bDim σDim : ℝ → ℝ) (α : ℝ → Fin (n + 2) → ℝ) (h : ℝ → ℝ) :
    SolvesGalerkinFEM n Bi A₀ H h₀ Tstar bDim σDim α h ↔
      SolvesSemiDiscreteMatrixODE n Bi A₀ H h₀ Tstar bDim σDim α h := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hpos, hdiffh, hdiffα, hvar, hode, hinitα, hinith⟩
    refine ⟨hpos, hdiffh, hdiffα, fun τ hτ ↦ ?_, hode, hinitα, hinith⟩
    ext i
    rw [Pi.zero_apply, ← galerkinResidual_basis_eq bDim (hdiffα τ hτ) i]
    exact hvar τ hτ (femHatBasis n i) (Submodule.subset_span ⟨i, rfl⟩)
  · rintro ⟨hpos, hdiffh, hdiffα, hmat, hode, hinitα, hinith⟩
    refine ⟨hpos, hdiffh, hdiffα, fun τ hτ χ hχ ↦ ?_, hode, hinitα, hinith⟩
    obtain ⟨c, hc⟩ := mem_femSpace_iff_exists_coeffs.mp hχ
    have hχfun : χ = fun y ↦ ∑ i : Fin (n + 2), c i * femHatBasis n i y := funext hc
    rw [hχfun, galerkin_linearity bDim (hdiffα τ hτ) c]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [galerkinResidual_basis_eq bDim (hdiffα τ hτ) i, hmat τ hτ, Pi.zero_apply, mul_zero]

/-- **Implicit – Explicit Semi-Discrete ODE Equivalence Theorem**:
since `femMassMatrix n` is strictly diagonally dominant and positive definite (hence invertible),
the implicit ODE `\eqref{a48}` holds if and only if the explicit solved ODE (repaired `\eqref{a49}`)
holds. -/
theorem solvesSemiDiscreteMatrixODE_iff_explicitODE {n : ℕ} {Bi A₀ H h₀ Tstar : ℝ}
    (bDim σDim : ℝ → ℝ) (α : ℝ → Fin (n + 2) → ℝ) (h : ℝ → ℝ) :
    SolvesSemiDiscreteMatrixODE n Bi A₀ H h₀ Tstar bDim σDim α h ↔
      SolvesSemiDiscreteExplicitODE n Bi A₀ H h₀ Tstar bDim σDim α h := by
  have hdet : IsUnit (femMassMatrix n).det := Ne.isUnit (det_femMassMatrix_ne_zero n)
  have hmul : (femMassMatrix n)⁻¹ * femMassMatrix n = 1 := Matrix.nonsing_inv_mul _ hdet
  have hmulR : femMassMatrix n * (femMassMatrix n)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hcancelL : ∀ v : Fin (n + 2) → ℝ,
      (femMassMatrix n)⁻¹ *ᵥ (femMassMatrix n *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec v (femMassMatrix n)⁻¹ (femMassMatrix n), hmul, one_mulVec]
  have hcancelR : ∀ v : Fin (n + 2) → ℝ,
      femMassMatrix n *ᵥ ((femMassMatrix n)⁻¹ *ᵥ v) = v := fun v ↦ by
    rw [Matrix.mulVec_mulVec v (femMassMatrix n) (femMassMatrix n)⁻¹, hmulR, one_mulVec]
  refine ⟨?_, ?_⟩
  · rintro ⟨hpos, hdiffh, hdiffα, himp, hode, hinitα, hinith⟩
    refine ⟨hpos, hdiffh, hdiffα, fun τ hτ ↦ ?_, hode, hinitα, hinith⟩
    have heq := congrArg (fun v ↦ (femMassMatrix n)⁻¹ *ᵥ v) (himp τ hτ)
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero,
      hcancelL] at heq
    ext i
    have hi := congr_fun heq i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination hi
  · rintro ⟨hpos, hdiffh, hdiffα, hexp, hode, hinitα, hinith⟩
    refine ⟨hpos, hdiffh, hdiffα, fun τ hτ ↦ ?_, hode, hinitα, hinith⟩
    have heq := congrArg (fun v ↦ femMassMatrix n *ᵥ v) (hexp τ hτ)
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, hcancelR] at heq
    ext i
    have hi := congr_fun heq i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination hi

/-- Complete chain equivalence: Galerkin weak formulation `\eqref{a41}`–`\eqref{a44}`, `\eqref{a51}`
holds if and only if the explicit semi-discrete ODE system holds. -/
theorem solvesGalerkinFEM_iff_explicitODE {n : ℕ} {Bi A₀ H h₀ Tstar : ℝ}
    (bDim σDim : ℝ → ℝ) (α : ℝ → Fin (n + 2) → ℝ) (h : ℝ → ℝ) :
    SolvesGalerkinFEM n Bi A₀ H h₀ Tstar bDim σDim α h ↔
      SolvesSemiDiscreteExplicitODE n Bi A₀ H h₀ Tstar bDim σDim α h :=
  (solvesGalerkinFEM_iff_matrixODE bDim σDim α h).trans
    (solvesSemiDiscreteMatrixODE_iff_explicitODE bDim σDim α h)

end Papers.arxiv_2012_07591
end
