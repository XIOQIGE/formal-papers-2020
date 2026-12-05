module

/- Source paper attribution (adapted work):
Title: Continuation Method with the Trusty Time-stepping Scheme for Linearly Constrained
  Optimization with Noisy Data
Authors: Xin-long Luo, Jia-hui Lv, Geng Sun
Source: arXiv:2005.05965v3, https://arxiv.org/abs/2005.05965
License / Dedication: CC0 1.0 Universal (Public Domain Dedication),
  https://creativecommons.org/publicdomain/zero/1.0/
Legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 4(b) of CC0 1.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
public import PaperLib.Optimization.TrustRegion.QuadraticModel

import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Penalty Function Ill-Conditioning and Projected Gradient Flow (`arXiv:2005.05965v3`)

Formalization of Section 1 (Eq. (1)–Eq. (7)), Section 2.1
(Eq. (8)–Eq. (17) and Remarks 1–2), and the first-order / feasibility termination
criteria (Eq. (80)–Eq. (81)) of Luo, Lv, and Sun, *Continuation Method with the
Trusty Time-stepping Scheme for Linearly Constrained Optimization with Noisy Data*
(`ptctr_bold.tex`).

1. **Problem formulation (Eq. (1), Eq. (80)–Eq. (81))**:
   `LinearEqProblem`, feasibility (`IsFeasible`, `feasibleSet`), local/global solutions
   (`IsLocalSolution`, `IsGlobalSolution`), approximate `ℓ^∞` KKT tolerances (`IsApproxKKT`), and
   full row rank (`FullRowRank`).
2. **Quadratic penalty ill-conditioning (Eq. (2)–Eq. (7))**:
   `penaltyObj`, `hessianMatrix`, `penaltyHessian`, spectral extremes `maxAbsEig` and `minAbsEig`,
   Courant–Fischer eigenvalue bounds (Eq. (4)–Eq. (5)), corrected
   Eq. (6) bounds with a `2 × 2` counterexample refuting the single-`σ` equality, the
   pointwise Eq. (7) ratio bound, and unconditional condition-number divergence
   `tendsto_penaltyHessian_cond_atTop` via Debreu's quadratic-form lemma.
3. **KKT system, Lagrange multipliers, and projection matrix (Eq. (8)–Eq. (17))**:
   `lagrangian`, `IsFirstOrderKKT`, `multiplierMap`, and `projMatrix` (orthogonal kernel projector
   `1 - Aᵀ (A Aᵀ)⁻¹ A` under full row rank, with symmetry, idempotence, `{0, 1}` spectrum, and
   Euclidean operator norm `1` when `A.rank < n`).
4. **DAE system and projected gradient flow (Eq. (11)–Eq. (15), Remarks 1–2)**:
   differentiating `A x(t) = b` along the DAE Eq. (11)–Eq. (12) yields `multiplierMap`
   and the projected gradient ODE Eq. (15); along any flow on `[0, ∞)` the constraint
   `A x(t) = b` is invariant (Remark 1) and `f(x(t))` is monotonically decreasing (Remark 2).

## Main declarations

- `Papers.arxiv_2005_05965.LinearEqProblem`, `IsFeasible`, `feasibleSet`, `IsLocalSolution`,
  `IsGlobalSolution`, `IsApproxKKT`, `FullRowRank`, `fullRowRank_iff_surjective`,
  `fullRowRank_iff_rank_eq`.
- `Papers.arxiv_2005_05965.LinearEqProblem.penaltyObj`, `Papers.arxiv_2005_05965.hessianMatrix`,
  `toEuclideanLin_hessianMatrix`, `isHermitian_hessianMatrix`, `l2_opNorm_hessianMatrix_eq`,
  `Papers.arxiv_2005_05965.LinearEqProblem.penaltyHessian`,
  `toEuclideanLin_penaltyHessian_eq_gradHessian`, `isHermitian_penaltyHessian`.
- `Papers.arxiv_2005_05965.maxAbsEig`, `maxAbsEig_eq_l2_opNorm`,
  `Papers.arxiv_2005_05965.minAbsEig`,
  `minEigenvalue_hessianMatrix_le_penaltyHessian`, `minEigenvalue_penaltyHessian_le_maxAbsEig`,
  `minAbsEig_penaltyHessian_le`,
  `two_mul_sigma_maxEigenvalue_add_minEigenvalue_le_maxEigenvalue_penaltyHessian`,
  `sigma_maxEigenvalue_add_minEigenvalue_le_maxEigenvalue_penaltyHessian`,
  `erratum1_penaltyHessian_single_sigma_ne_maxEigenvalue`,
  `sigma_maxEigenvalue_add_minEigenvalue_div_le_cond`,
  `two_mul_sigma_maxEigenvalue_add_minEigenvalue_div_le_cond`,
  `tendsto_penaltyHessian_cond_atTop`.
- `Papers.arxiv_2005_05965.LinearEqProblem.lagrangian`, `hasGradientAt_lagrangian`,
  `IsFirstOrderKKT`,
  `multiplierMap`, `projMatrix`, `projMatrix_eq_one_sub_transpose_mul_inv_mul`,
  `isHermitian_projMatrix`, `projMatrix_mul_self`, `projMatrix_mul_transpose`,
  `eigenvalues_projMatrix_zero_or_one`, `l2_opNorm_projMatrix_le_one`,
  `l2_opNorm_projMatrix_eq_one`.
- `Papers.arxiv_2005_05965.multiplierMap_eq_and_hasDerivWithinAt_proj_of_dae`,
  `feasible_along_projFlow`, `hasDerivWithinAt_obj_projFlow`, `antitoneOn_obj_projFlow`,
  `exists_penaltyAndFlow_witness_fin1_fin2`.

## Source correspondence

- `ptctr_bold.tex` (`arXiv:2005.05965v3`):
  - Section 1 (Eqs. (1)–(7)): problem setup, penalty objective/Hessian,
    Courant–Fischer bounds, and condition-number divergence. Note: in Eq. (6) (lines 234–243),
    substituting Eq. (3) omits the factor of `2` in front of `σ`; the sharp `2σ` lower bound,
    the `σ` lower bound for `σ ≥ 0`, and a `2 × 2` refutation of the single-`σ` equality are
    proved in `Papers/arxiv_2005_05965/PenaltyAndFlow.lean` (see
    `Papers/arxiv_2005_05965/README.md`, `## Formalization Notes`).
  - Section 2.1 (Eqs. (8)–(17), Remarks 1–2): KKT equations, Lagrangian,
    DAE-to-ODE reduction, projection matrix properties, feasibility invariance, and objective decay.
  - Section 4.1 (Eqs. (80)–(81)): `ℓ^∞` approximate KKT termination criteria.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2005_05965

/-! ### 1. Problem Formulation, Solutions, Termination Criteria, and Full Row Rank -/

/-- Linearly equality-constrained optimization problem `\min_{x \in \mathbb{R}^n} f(x)`
subject to `A x = b`, with `A \in \mathbb{R}^{m \times n}` and `b \in \mathbb{R}^m`. -/
@[ext]
structure LinearEqProblem (m n : ℕ) where
  /-- Objective function `f : \mathbb{R}^n \to \mathbb{R}`. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Linear equality constraint matrix `A \in \mathbb{R}^{m \times n}`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Right-hand side constraint vector `b \in \mathbb{R}^m`. -/
  b : EuclideanSpace ℝ (Fin m)

namespace LinearEqProblem

section Basic

variable {m n : ℕ}

/-- Feasibility predicate `A x = b` for `prob : LinearEqProblem m n`. -/
def IsFeasible (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  prob.A.toEuclideanLin x = prob.b

/-- Definitional unfolding of `LinearEqProblem.IsFeasible`. -/
theorem isFeasible_def (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    prob.IsFeasible x = (prob.A.toEuclideanLin x = prob.b) := rfl

/-- Characterization of `LinearEqProblem.IsFeasible`. -/
@[simp, grind =]
theorem isFeasible_iff (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    prob.IsFeasible x ↔ prob.A.toEuclideanLin x = prob.b := Iff.rfl

/-- Feasible set `{x | prob.A.toEuclideanLin x = prob.b}` of `prob`. -/
def feasibleSet (prob : LinearEqProblem m n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | prob.IsFeasible x}

/-- Definitional unfolding of `LinearEqProblem.feasibleSet`. -/
theorem feasibleSet_def (prob : LinearEqProblem m n) :
    prob.feasibleSet = {x | prob.IsFeasible x} := rfl

/-- Membership characterization for `LinearEqProblem.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff (prob : LinearEqProblem m n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ prob.feasibleSet ↔ prob.IsFeasible x := Iff.rfl

/-- Local optimal solution of `prob`: feasible and a local minimum on `prob.feasibleSet`. -/
def IsLocalSolution (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  prob.IsFeasible x ∧ IsLocalMinOn prob.f prob.feasibleSet x

/-- Definitional unfolding of `LinearEqProblem.IsLocalSolution`. -/
theorem isLocalSolution_def (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    prob.IsLocalSolution x = (prob.IsFeasible x ∧ IsLocalMinOn prob.f prob.feasibleSet x) := rfl

/-- Characterization of `LinearEqProblem.IsLocalSolution`. -/
@[simp, grind =]
theorem isLocalSolution_iff (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    prob.IsLocalSolution x ↔ prob.IsFeasible x ∧ IsLocalMinOn prob.f prob.feasibleSet x := Iff.rfl

/-- Global optimal solution of `prob`: feasible and a global minimum on `prob.feasibleSet`. -/
def IsGlobalSolution (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  prob.IsFeasible x ∧ IsMinOn prob.f prob.feasibleSet x

/-- Definitional unfolding of `LinearEqProblem.IsGlobalSolution`. -/
theorem isGlobalSolution_def (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    prob.IsGlobalSolution x = (prob.IsFeasible x ∧ IsMinOn prob.f prob.feasibleSet x) := rfl

/-- Characterization of `LinearEqProblem.IsGlobalSolution`. -/
@[simp, grind =]
theorem isGlobalSolution_iff (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n)) :
    prob.IsGlobalSolution x ↔ prob.IsFeasible x ∧ IsMinOn prob.f prob.feasibleSet x := Iff.rfl

/-- Every global optimal solution of `prob` is a local optimal solution. -/
theorem IsGlobalSolution.isLocalSolution {prob : LinearEqProblem m n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : prob.IsGlobalSolution x) :
    prob.IsLocalSolution x :=
  ⟨hx.1, hx.2.isLocalMinOn⟩

/-- Approximate first-order KKT and feasibility tolerances (Eq. (80)–Eq. (81)):
`‖∇ f(x) + Aᵀ λ‖_∞ ≤ tol` and `‖A x - b‖_∞ ≤ tol`. -/
def IsApproxKKT (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (tol : ℝ) : Prop :=
  ‖(∇ prob.f x + prob.Aᵀ.toEuclideanLin lam).ofLp‖ ≤ tol ∧
    ‖(prob.A.toEuclideanLin x - prob.b).ofLp‖ ≤ tol

/-- Definitional unfolding of `LinearEqProblem.IsApproxKKT`. -/
theorem isApproxKKT_def (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (tol : ℝ) :
    prob.IsApproxKKT x lam tol =
      (‖(∇ prob.f x + prob.Aᵀ.toEuclideanLin lam).ofLp‖ ≤ tol ∧
        ‖(prob.A.toEuclideanLin x - prob.b).ofLp‖ ≤ tol) := rfl

/-- Characterization of `LinearEqProblem.IsApproxKKT`. -/
@[simp, grind =]
theorem isApproxKKT_iff (prob : LinearEqProblem m n) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (tol : ℝ) :
    prob.IsApproxKKT x lam tol ↔
      ‖(∇ prob.f x + prob.Aᵀ.toEuclideanLin lam).ofLp‖ ≤ tol ∧
        ‖(prob.A.toEuclideanLin x - prob.b).ofLp‖ ≤ tol := Iff.rfl

/-- Coordinatewise `ℓ^∞` characterization of `LinearEqProblem.IsApproxKKT` for `0 ≤ tol`. -/
theorem isApproxKKT_iff_forall_abs_le (prob : LinearEqProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) {tol : ℝ}
    (htol : 0 ≤ tol) :
    prob.IsApproxKKT x lam tol ↔
      (∀ i : Fin n, |(∇ prob.f x + prob.Aᵀ.toEuclideanLin lam) i| ≤ tol) ∧
        (∀ j : Fin m, |(prob.A.toEuclideanLin x - prob.b) j| ≤ tol) := by
  simp only [isApproxKKT_iff, pi_norm_le_iff_of_nonneg htol, Real.norm_eq_abs]

end Basic

end LinearEqProblem

section FullRowRank

variable {m n : ℕ}

/-- Full row rank condition for `A : Matrix (Fin m) (Fin n) ℝ`, defined by injectivity of
`Aᵀ.mulVec`. -/
def FullRowRank (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  Function.Injective Aᵀ.mulVec

/-- Definitional unfolding of `FullRowRank`. -/
theorem fullRowRank_def (A : Matrix (Fin m) (Fin n) ℝ) :
    FullRowRank A = Function.Injective Aᵀ.mulVec := rfl

/-- Characterization of `FullRowRank`. -/
@[simp, grind =]
theorem fullRowRank_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    FullRowRank A ↔ Function.Injective Aᵀ.mulVec := Iff.rfl

/-- Full row rank is equivalent to surjectivity of `A.mulVec`. -/
theorem fullRowRank_iff_surjective (A : Matrix (Fin m) (Fin n) ℝ) :
    FullRowRank A ↔ Function.Surjective A.mulVec :=
  (fullRowRank_iff A).trans (Optimization.injective_transpose_mulVec_iff_surjective_mulVec A)

/-- Full row rank is equivalent to `A.rank = m`. -/
theorem fullRowRank_iff_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) :
    FullRowRank A ↔ A.rank = m := by
  rw [fullRowRank_iff, ← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.rank_conjTranspose_of_field]

/-- Under `FullRowRank A`, the Gram matrix `A * Aᵀ` is positive definite. -/
theorem FullRowRank.posDef_mul_transpose {A : Matrix (Fin m) (Fin n) ℝ} (hA : FullRowRank A) :
    (A * Aᵀ).PosDef :=
  Optimization.posDef_mul_transpose_of_injective ((fullRowRank_iff A).mp hA)

/-- Under `FullRowRank A`, the Gram matrix `A * Aᵀ` is invertible (`IsUnit`). -/
theorem FullRowRank.isUnit_mul_transpose {A : Matrix (Fin m) (Fin n) ℝ} (hA : FullRowRank A) :
    IsUnit (A * Aᵀ) :=
  hA.posDef_mul_transpose.isUnit

/-- Under `FullRowRank A`, `A * (Aᵀ * (A * Aᵀ)⁻¹) = 1`. -/
theorem FullRowRank.mul_rightInverse_eq_one {A : Matrix (Fin m) (Fin n) ℝ} (hA : FullRowRank A) :
    A * (Aᵀ * (A * Aᵀ)⁻¹) = 1 :=
  Optimization.mul_rightInverse_eq_one ((fullRowRank_iff A).mp hA)

/-- Full row rank implies `m ≤ n`. -/
theorem FullRowRank.le_dim {A : Matrix (Fin m) (Fin n) ℝ} (hA : FullRowRank A) : m ≤ n := by
  rw [← (fullRowRank_iff_rank_eq A).mp hA]
  simpa only [Fintype.card_fin] using A.rank_le_card_width

end FullRowRank

/-! ### 2. Penalty Objective, Hessian Matrices, and Ill-Conditioning -/

section PenaltyAndHessian

variable {m n : ℕ}

/-- Quadratic penalty objective `P_σ(x) = f(x) + σ ‖A x - b‖²` (Eq. (2)). -/
noncomputable def LinearEqProblem.penaltyObj (prob : LinearEqProblem m n) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  prob.f x + σ * ‖prob.A.toEuclideanLin x - prob.b‖ ^ 2

/-- Definitional unfolding of `LinearEqProblem.penaltyObj`. -/
theorem LinearEqProblem.penaltyObj_def (prob : LinearEqProblem m n) (σ : ℝ) :
    prob.penaltyObj σ = fun x ↦ prob.f x + σ * ‖prob.A.toEuclideanLin x - prob.b‖ ^ 2 := rfl

/-- Evaluation formula for `LinearEqProblem.penaltyObj`. -/
@[simp, grind =]
theorem LinearEqProblem.penaltyObj_apply (prob : LinearEqProblem m n) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    prob.penaltyObj σ x = prob.f x + σ * ‖prob.A.toEuclideanLin x - prob.b‖ ^ 2 := rfl

private lemma hasGradientAt_penaltyTerm (prob : LinearEqProblem m n) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ σ * ‖prob.A.toEuclideanLin y - prob.b‖ ^ 2)
      ((2 * σ) • prob.Aᵀ.toEuclideanLin (prob.A.toEuclideanLin x - prob.b)) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    prob.A.toEuclideanLin.toContinuousLinearMap
  have hsub : HasFDerivAt (fun y ↦ L y - prob.b) L x := L.hasFDerivAt.sub_const prob.b
  have hsq : HasFDerivAt (fun y ↦ σ * ‖L y - prob.b‖ ^ 2)
      (σ • ((2 : ℕ) • (innerSL ℝ (L x - prob.b)).comp L)) x :=
    hsub.norm_sq.const_mul σ
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsq.congr_fderiv ?_
  ext v
  have hadj : ⟪L x - prob.b, prob.A.toEuclideanLin v⟫_ℝ =
      ⟪prob.Aᵀ.toEuclideanLin (prob.A.toEuclideanLin x - prob.b), v⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rfl
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, real_inner_smul_left]
  change σ * (2 * ⟪L x - prob.b, prob.A.toEuclideanLin v⟫_ℝ) = _
  rw [hadj]
  ring

/-- Gradient rule (`HasGradientAt`) for `prob.penaltyObj σ` at `x`. -/
theorem hasGradientAt_penaltyObj (prob : LinearEqProblem m n) (σ : ℝ)
    {x g : EuclideanSpace ℝ (Fin n)} (hf : HasGradientAt prob.f g x) :
    HasGradientAt (prob.penaltyObj σ)
      (g + (2 * σ) • prob.Aᵀ.toEuclideanLin (prob.A.toEuclideanLin x - prob.b)) x := by
  rw [LinearEqProblem.penaltyObj_def, hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).add
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_penaltyTerm prob σ x))

/-- Formula for `∇ (prob.penaltyObj σ) x` when `prob.f` is differentiable at `x`. -/
theorem gradient_penaltyObj (prob : LinearEqProblem m n) (σ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ prob.f x) :
    ∇ (prob.penaltyObj σ) x =
      ∇ prob.f x + (2 * σ) • prob.Aᵀ.toEuclideanLin (prob.A.toEuclideanLin x - prob.b) :=
  (hasGradientAt_penaltyObj prob σ hf.hasGradientAt).gradient

/-- Hessian matrix `∇² f(x)` in the standard Euclidean basis, representing
`Optimization.gradHessian f x`. -/
noncomputable def hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm
    (Optimization.gradHessian f x :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x = Matrix.toEuclideanLin.symm
      (Optimization.gradHessian f x :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap := rfl

/-- As a linear map on `EuclideanSpace ℝ (Fin n)`, `hessianMatrix f x` equals
`Optimization.gradHessian f x`. -/
theorem toEuclideanLin_hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix f x).toEuclideanLin =
      (Optimization.gradHessian f x :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- Evaluation formula for `(hessianMatrix f x).toEuclideanLin`. -/
@[simp, grind =]
theorem toEuclideanLin_hessianMatrix_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix f x).toEuclideanLin v = Optimization.gradHessian f x v := by
  rw [toEuclideanLin_hessianMatrix]; rfl

/-- If `f` is `C²` at `x`, then `hessianMatrix f x` is real symmetric (`IsHermitian`). -/
theorem isHermitian_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_hessianMatrix]
  exact Optimization.isSymmetric_gradHessian hf le_rfl

/-- The Euclidean operator norm of `hessianMatrix f x` equals `‖Optimization.gradHessian f x‖`. -/
theorem l2_opNorm_hessianMatrix_eq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖hessianMatrix f x‖ = ‖Optimization.gradHessian f x‖ := by
  rw [Matrix.l2_opNorm_def]
  congr 1
  exact ContinuousLinearMap.ext fun v ↦ toEuclideanLin_hessianMatrix_apply f x v

/-- Hessian matrix `H_σ(x) = ∇² f(x) + 2σ Aᵀ A` of the penalty objective (Eq. (3)). -/
noncomputable def LinearEqProblem.penaltyHessian (prob : LinearEqProblem m n) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  hessianMatrix prob.f x + (2 * σ) • (prob.Aᵀ * prob.A)

/-- Definitional unfolding of `LinearEqProblem.penaltyHessian`. -/
theorem LinearEqProblem.penaltyHessian_def (prob : LinearEqProblem m n) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    prob.penaltyHessian σ x = hessianMatrix prob.f x + (2 * σ) • (prob.Aᵀ * prob.A) := rfl

/-- Evaluation formula for `(prob.penaltyHessian σ x).toEuclideanLin`. -/
@[simp, grind =]
theorem LinearEqProblem.toEuclideanLin_penaltyHessian_apply (prob : LinearEqProblem m n) (σ : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    (prob.penaltyHessian σ x).toEuclideanLin v =
      Optimization.gradHessian prob.f x v +
        (2 * σ) • prob.Aᵀ.toEuclideanLin (prob.A.toEuclideanLin v) := by
  rw [penaltyHessian_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    toEuclideanLin_hessianMatrix_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- When `prob.f` is `C²` at `x`, `(prob.penaltyHessian σ x).toEuclideanLin` equals the gradient
Hessian of `prob.penaltyObj σ` at `x` (Eq. (3)). -/
theorem toEuclideanLin_penaltyHessian_eq_gradHessian (prob : LinearEqProblem m n) (σ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x) :
    (prob.penaltyHessian σ x).toEuclideanLin =
      (Optimization.gradHessian (prob.penaltyObj σ) x :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap := by
  let gPen : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (2 * σ) • prob.Aᵀ.toEuclideanLin (prob.A.toEuclideanLin y - prob.b)
  have hevt_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ prob.f y := by
    have h1 : ContDiffAt ℝ 1 prob.f x := hf.of_le (by norm_num)
    exact (h1.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt one_ne_zero
  have hevt_grad : ∇ (prob.penaltyObj σ) =ᶠ[𝓝 x] fun y ↦ ∇ prob.f y + gPen y :=
    hevt_diff.mono fun y hy ↦ gradient_penaltyObj prob σ hy
  have hgrad_f_diff : DifferentiableAt ℝ (∇ prob.f) x :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((2 * σ) • (prob.Aᵀ * prob.A)).toEuclideanLin.toContinuousLinearMap
  have hT_apply : ∀ v : EuclideanSpace ℝ (Fin n),
      T v = (2 * σ) • prob.Aᵀ.toEuclideanLin (prob.A.toEuclideanLin v) := fun v ↦ by
    change ((2 * σ) • (prob.Aᵀ * prob.A)).toEuclideanLin v = _
    rw [map_smul, LinearMap.smul_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hgPen_deriv : HasFDerivAt gPen T x := by
    have hgPen_eq : gPen = fun y ↦ T y - (2 * σ) • prob.Aᵀ.toEuclideanLin prob.b := by
      ext y i
      simp [gPen, hT_apply, map_sub, smul_sub]
    rw [hgPen_eq]
    exact T.hasFDerivAt.sub_const _
  have hsum_deriv : HasFDerivAt (fun y ↦ ∇ prob.f y + gPen y)
      (Optimization.gradHessian prob.f x + T) x := by
    rw [Optimization.gradHessian_def]
    exact hgrad_f_diff.hasFDerivAt.add hgPen_deriv
  have hgh : Optimization.gradHessian (prob.penaltyObj σ) x =
      Optimization.gradHessian prob.f x + T := by
    rw [Optimization.gradHessian_def, hevt_grad.fderiv_eq]
    exact hsum_deriv.fderiv
  rw [hgh]
  ext v i
  simp [hT_apply]

/-- If `prob.f` is `C²` at `x`, then `prob.penaltyHessian σ x` is real symmetric (`IsHermitian`). -/
theorem isHermitian_penaltyHessian (prob : LinearEqProblem m n) (σ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x) :
    (prob.penaltyHessian σ x).IsHermitian := by
  rw [LinearEqProblem.penaltyHessian_def]
  exact (isHermitian_hessianMatrix hf).add
    ((Matrix.posSemidef_transpose_mul_self prob.A).isHermitian.smul (IsSelfAdjoint.all (2 * σ)))

end PenaltyAndHessian

/-! ### 3. Spectral Extremes `maxAbsEig` and `minAbsEig` -/

section SpectralExtremes

variable {n : ℕ} [NeZero n]

/-- Largest eigenvalue magnitude `max |μ_min(B)| |μ_max(B)|` of a real symmetric matrix `B`. -/
noncomputable def maxAbsEig (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) : ℝ :=
  max |hB.minEigenvalue| |hB.maxEigenvalue|

/-- Definitional unfolding of `maxAbsEig`. -/
theorem maxAbsEig_def (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    maxAbsEig B hB = max |hB.minEigenvalue| |hB.maxEigenvalue| := rfl

/-- `maxAbsEig B hB` equals the Euclidean operator norm `‖B‖`. -/
theorem maxAbsEig_eq_l2_opNorm (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    maxAbsEig B hB = ‖B‖ :=
  hB.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue.symm

/-- `maxAbsEig B hB` equals `max_{1 ≤ i ≤ n} |μ_i(B)|`. -/
theorem maxAbsEig_eq_sup' (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    maxAbsEig B hB = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hB.eigenvalues i|) := by
  rw [maxAbsEig_eq_l2_opNorm, hB.l2_opNorm_eq_norm_eigenvalues]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |hB.eigenvalues i|) (Finset.mem_univ 0)))).2 fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun j ↦ |hB.eigenvalues j|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hB.eigenvalues i

/-- `maxAbsEig B hB` is unconditionally nonnegative. -/
theorem maxAbsEig_nonneg (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    0 ≤ maxAbsEig B hB := by
  rw [maxAbsEig_def]
  exact le_max_of_le_left (abs_nonneg _)

/-- Every eigenvalue magnitude `|hB.eigenvalues i|` is bounded above by `maxAbsEig B hB`. -/
theorem abs_eigenvalues_le_maxAbsEig (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    (i : Fin n) : |hB.eigenvalues i| ≤ maxAbsEig B hB := by
  rw [maxAbsEig_eq_sup']
  exact Finset.le_sup' (fun j ↦ |hB.eigenvalues j|) (Finset.mem_univ i)

/-- `|hB.minEigenvalue| ≤ maxAbsEig B hB`. -/
theorem abs_minEigenvalue_le_maxAbsEig (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    |hB.minEigenvalue| ≤ maxAbsEig B hB :=
  le_max_left _ _

/-- `|hB.maxEigenvalue| ≤ maxAbsEig B hB`. -/
theorem abs_maxEigenvalue_le_maxAbsEig (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    |hB.maxEigenvalue| ≤ maxAbsEig B hB :=
  le_max_right _ _

/-- `-maxAbsEig B hB ≤ hB.minEigenvalue`. -/
theorem neg_maxAbsEig_le_minEigenvalue (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    -maxAbsEig B hB ≤ hB.minEigenvalue := by
  linarith [neg_abs_le hB.minEigenvalue, abs_minEigenvalue_le_maxAbsEig B hB]

/-- `hB.maxEigenvalue ≤ maxAbsEig B hB`. -/
theorem maxEigenvalue_le_maxAbsEig (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    hB.maxEigenvalue ≤ maxAbsEig B hB :=
  (le_abs_self hB.maxEigenvalue).trans (abs_maxEigenvalue_le_maxAbsEig B hB)

/-- `maxAbsEig` of the zero matrix is `0`. -/
@[simp, grind =]
theorem maxAbsEig_zero (hZ : (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian) :
    maxAbsEig 0 hZ = 0 := by
  rw [maxAbsEig_eq_l2_opNorm, norm_zero]

/-- `maxAbsEig` of the identity matrix is `1`. -/
@[simp, grind =]
theorem maxAbsEig_one (hI : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian) :
    maxAbsEig 1 hI = 1 := by
  have hmin : hI.minEigenvalue = 1 :=
    (hI.minEigenvalue_congr rfl Matrix.isHermitian_one).trans Matrix.IsHermitian.minEigenvalue_one
  have hmax : hI.maxEigenvalue = 1 := Matrix.IsHermitian.maxEigenvalue_one
  rw [maxAbsEig_def, hmin, hmax, abs_one, max_self]

/-- `maxAbsEig` is invariant under matrix negation. -/
theorem maxAbsEig_neg (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    maxAbsEig (-B) hB.neg = maxAbsEig B hB := by
  rw [maxAbsEig_eq_l2_opNorm, maxAbsEig_eq_l2_opNorm, norm_neg]

/-- Smallest eigenvalue magnitude `min_{1 ≤ i ≤ n} |μ_i(B)|` of a real symmetric matrix `B`. -/
noncomputable def minAbsEig (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |hB.eigenvalues i|)

/-- Definitional unfolding of `minAbsEig`. -/
theorem minAbsEig_def (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    minAbsEig B hB = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |hB.eigenvalues i|) := rfl

/-- `minAbsEig B hB` is unconditionally nonnegative. -/
theorem minAbsEig_nonneg (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    0 ≤ minAbsEig B hB := by
  rw [minAbsEig_def]
  exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ abs_nonneg _

/-- `minAbsEig B hB ≤ |hB.eigenvalues i|` for every index `i`. -/
theorem minAbsEig_le_abs_eigenvalues (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    (i : Fin n) : minAbsEig B hB ≤ |hB.eigenvalues i| := by
  rw [minAbsEig_def]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- `minAbsEig B hB ≤ |hB.minEigenvalue|`. -/
theorem minAbsEig_le_abs_minEigenvalue (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    minAbsEig B hB ≤ |hB.minEigenvalue| := by
  obtain ⟨i, hi⟩ := hB.isLeast_range_eigenvalues_minEigenvalue.1
  rw [← hi]
  exact minAbsEig_le_abs_eigenvalues B hB i

/-- `minAbsEig B hB ≤ |hB.maxEigenvalue|`. -/
theorem minAbsEig_le_abs_maxEigenvalue (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    minAbsEig B hB ≤ |hB.maxEigenvalue| := by
  obtain ⟨i, hi⟩ := hB.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi]
  exact minAbsEig_le_abs_eigenvalues B hB i

/-- `0 < minAbsEig B hB` if and only if every eigenvalue of `B` is nonzero. -/
@[simp, grind =]
theorem minAbsEig_pos_iff (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    0 < minAbsEig B hB ↔ ∀ i : Fin n, hB.eigenvalues i ≠ 0 := by
  rw [minAbsEig_def, Finset.lt_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left, abs_pos, ne_eq]

/-- For a positive-definite matrix `B`, `0 < minAbsEig B hB`. -/
theorem minAbsEig_pos_of_posDef {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    0 < minAbsEig B hB.isHermitian :=
  (minAbsEig_pos_iff B hB.isHermitian).mpr fun i ↦ (hB.eigenvalues_pos i).ne'

/-- `minAbsEig` of the zero matrix is `0`. -/
@[simp, grind =]
theorem minAbsEig_zero (hZ : (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian) :
    minAbsEig 0 hZ = 0 := by
  refine le_antisymm ?_ (minAbsEig_nonneg 0 hZ)
  have hle := minAbsEig_le_abs_eigenvalues 0 hZ 0
  have heig : hZ.eigenvalues 0 = 0 := by rw [hZ.eigenvalues_eq_zero_iff.mpr rfl]; rfl
  rwa [heig, abs_zero] at hle

/-- `minAbsEig` of the identity matrix is `1`. -/
@[simp, grind =]
theorem minAbsEig_one (hI : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian) :
    minAbsEig 1 hI = 1 := by
  have heig : ∀ i : Fin n, hI.eigenvalues i = 1 := fun i ↦ by
    have hv := hI.mulVec_eigenvectorBasis i
    rw [one_mulVec] at hv
    have hne : (hI.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
      have hn := hI.eigenvectorBasis.norm_eq_one i
      rw [show hI.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
      exact zero_ne_one hn
    exact (smul_left_injective ℝ hne (by simpa only [one_smul] using hv)).symm
  refine le_antisymm ?_ ?_
  · have hle := minAbsEig_le_abs_eigenvalues 1 hI 0
    rwa [heig 0, abs_one] at hle
  · rw [minAbsEig_def]
    exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by rw [heig i, abs_one]

end SpectralExtremes

/-! ### 4. Penalty Hessian Ill-Conditioning (Eq. (4)–Eq. (7)) -/

section IllConditioning

private lemma inner_penaltyHessian_eq {m n : ℕ} (prob : LinearEqProblem m n) (σ : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (prob.penaltyHessian σ x).toEuclideanLin v⟫_ℝ =
      ⟪v, (hessianMatrix prob.f x).toEuclideanLin v⟫_ℝ +
        (2 * σ) * ‖prob.A.toEuclideanLin v‖ ^ 2 := by
  have hadj : ⟪v, prob.Aᵀ.toEuclideanLin (prob.A.toEuclideanLin v)⟫_ℝ =
      ‖prob.A.toEuclideanLin v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [LinearEqProblem.toEuclideanLin_penaltyHessian_apply, inner_add_right, inner_smul_right,
    toEuclideanLin_hessianMatrix_apply, hadj]

private lemma exists_unit_ker_of_rank_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hArank : A.rank < n) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ A.toEuclideanLin u = 0 := by
  have hsum := A.toEuclideanLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin] at hsum
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) := by omega
  have hker_ne : LinearMap.ker A.toEuclideanLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy_ne
  refine ⟨‖y‖⁻¹ • y, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy_norm], ?_⟩
  rw [map_smul, LinearMap.mem_ker.mp hy_mem, smul_zero]

/-- Lower bound `μ_min(∇² f(x)) ≤ μ_min(H_σ(x))` for `0 ≤ σ` (Eq. (4)). -/
theorem minEigenvalue_hessianMatrix_le_penaltyHessian {m n : ℕ} [NeZero n]
    (prob : LinearEqProblem m n) {σ : ℝ} (hσ : 0 ≤ σ) {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 prob.f x) :
    (isHermitian_hessianMatrix hf).minEigenvalue ≤
      (isHermitian_penaltyHessian prob σ hf).minEigenvalue := by
  have hH := isHermitian_penaltyHessian prob σ hf
  have hHf := isHermitian_hessianMatrix hf
  obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace ℝ (Fin n) := hH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hv_eig : (prob.penaltyHessian σ x).toEuclideanLin v = hH.minEigenvalue • v := by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, hi] using hH.mulVec_eigenvectorBasis i
  have hv_ray : ⟪v, (prob.penaltyHessian σ x).toEuclideanLin v⟫_ℝ = hH.minEigenvalue := by
    rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  have hf_ray : hHf.minEigenvalue ≤ ⟪v, (hessianMatrix prob.f x).toEuclideanLin v⟫_ℝ := by
    simpa only [RCLike.re_to_real, hv_norm, one_pow, mul_one] using
      hHf.minEigenvalue_mul_norm_sq_le_re_inner v
  have hnonneg : 0 ≤ (2 * σ) * ‖prob.A.toEuclideanLin v‖ ^ 2 := by positivity
  linarith [inner_penaltyHessian_eq prob σ x v]

/-- Upper bound `μ_min(H_σ(x)) ≤ μ_max(∇² f(x))` when `prob.A.rank < n` (Eq. (4)). -/
theorem minEigenvalue_penaltyHessian_le_maxEigenvalue_hessianMatrix {m n : ℕ} [NeZero n]
    (prob : LinearEqProblem m n) (σ : ℝ) (hArank : prob.A.rank < n)
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x) :
    (isHermitian_penaltyHessian prob σ hf).minEigenvalue ≤
      (isHermitian_hessianMatrix hf).maxEigenvalue := by
  have hH := isHermitian_penaltyHessian prob σ hf
  have hHf := isHermitian_hessianMatrix hf
  obtain ⟨u, hu_norm, hu_ker⟩ := exists_unit_ker_of_rank_lt prob.A hArank
  have hlow : hH.minEigenvalue ≤ ⟪u, (prob.penaltyHessian σ x).toEuclideanLin u⟫_ℝ := by
    simpa only [RCLike.re_to_real, hu_norm, one_pow, mul_one] using
      hH.minEigenvalue_mul_norm_sq_le_re_inner u
  have hup : ⟪u, (hessianMatrix prob.f x).toEuclideanLin u⟫_ℝ ≤ hHf.maxEigenvalue := by
    simpa only [RCLike.re_to_real, hu_norm, one_pow, mul_one] using
      hHf.re_inner_le_maxEigenvalue_mul_norm_sq u
  have hquad := inner_penaltyHessian_eq prob σ x u
  rw [hu_ker, norm_zero, sq, mul_zero, mul_zero, add_zero] at hquad
  linarith

/-- Upper bound `μ_min(H_σ(x)) ≤ M(x)` when `prob.A.rank < n` (Eq. (4)). -/
theorem minEigenvalue_penaltyHessian_le_maxAbsEig {m n : ℕ} [NeZero n]
    (prob : LinearEqProblem m n) (σ : ℝ) (hArank : prob.A.rank < n)
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x) :
    (isHermitian_penaltyHessian prob σ hf).minEigenvalue ≤
      maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf) :=
  (minEigenvalue_penaltyHessian_le_maxEigenvalue_hessianMatrix prob σ hArank hf).trans
    (maxEigenvalue_le_maxAbsEig _ _)

/-- Boundedness of `|μ_min(H_σ(x))|` by `M(x)` (Eq. (5)). -/
theorem abs_minEigenvalue_penaltyHessian_le {m n : ℕ} [NeZero n]
    (prob : LinearEqProblem m n) {σ : ℝ} (hσ : 0 ≤ σ) (hArank : prob.A.rank < n)
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x) :
    |(isHermitian_penaltyHessian prob σ hf).minEigenvalue| ≤
      maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf) := by
  refine abs_le.mpr ⟨?_, minEigenvalue_penaltyHessian_le_maxAbsEig prob σ hArank hf⟩
  exact (neg_maxAbsEig_le_minEigenvalue _ _).trans
    (minEigenvalue_hessianMatrix_le_penaltyHessian prob hσ hf)

/-- Minimum eigenvalue magnitude bound `min_i |μ_i(H_σ(x))| ≤ M(x)` (Eq. (5)). -/
theorem minAbsEig_penaltyHessian_le {m n : ℕ} [NeZero n]
    (prob : LinearEqProblem m n) {σ : ℝ} (hσ : 0 ≤ σ) (hArank : prob.A.rank < n)
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x) :
    minAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf) ≤
      maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf) :=
  (minAbsEig_le_abs_minEigenvalue _ _).trans
    (abs_minEigenvalue_penaltyHessian_le prob hσ hArank hf)

/-- Sharp lower bound `2σ μ_max(Aᵀ A) + μ_min(∇² f(x)) ≤ μ_max(H_σ(x))` for any `σ : ℝ`
(corrected factor of `2` in Eq. (6)). -/
theorem two_mul_sigma_maxEigenvalue_add_minEigenvalue_le_maxEigenvalue_penaltyHessian
    {m n : ℕ} [NeZero n] (prob : LinearEqProblem m n) (σ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x) :
    2 * σ * (Matrix.posSemidef_transpose_mul_self prob.A).isHermitian.maxEigenvalue +
        (isHermitian_hessianMatrix hf).minEigenvalue ≤
      (isHermitian_penaltyHessian prob σ hf).maxEigenvalue := by
  have hAtA := (Matrix.posSemidef_transpose_mul_self prob.A).isHermitian
  have hHf := isHermitian_hessianMatrix hf
  have hH := isHermitian_penaltyHessian prob σ hf
  obtain ⟨i, hi⟩ := hAtA.isGreatest_range_eigenvalues_maxEigenvalue.1
  let y : EuclideanSpace ℝ (Fin n) := hAtA.eigenvectorBasis i
  have hy_norm : ‖y‖ = 1 := hAtA.eigenvectorBasis.norm_eq_one i
  have hy_eig : (prob.Aᵀ * prob.A).toEuclideanLin y = hAtA.maxEigenvalue • y := by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, hi] using hAtA.mulVec_eigenvectorBasis i
  have hAy_sq : ‖prob.A.toEuclideanLin y‖ ^ 2 = hAtA.maxEigenvalue := by
    have hinner : ⟪y, (prob.Aᵀ * prob.A).toEuclideanLin y⟫_ℝ = ‖prob.A.toEuclideanLin y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [← hinner, hy_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hy_norm,
      one_pow, mul_one]
  have hf_ray : hHf.minEigenvalue ≤ ⟪y, (hessianMatrix prob.f x).toEuclideanLin y⟫_ℝ := by
    simpa only [RCLike.re_to_real, hy_norm, one_pow, mul_one] using
      hHf.minEigenvalue_mul_norm_sq_le_re_inner y
  have hH_ray : ⟪y, (prob.penaltyHessian σ x).toEuclideanLin y⟫_ℝ ≤ hH.maxEigenvalue := by
    simpa only [RCLike.re_to_real, hy_norm, one_pow, mul_one] using
      hH.re_inner_le_maxEigenvalue_mul_norm_sq y
  have hquad := inner_penaltyHessian_eq prob σ x y
  rw [hAy_sq] at hquad
  linarith

/-- Lower bound `σ μ_max(Aᵀ A) + μ_min(∇² f(x)) ≤ μ_max(H_σ(x))` for `0 ≤ σ`
(Eq. (6)). -/
theorem sigma_maxEigenvalue_add_minEigenvalue_le_maxEigenvalue_penaltyHessian
    {m n : ℕ} [NeZero n] (prob : LinearEqProblem m n) {σ : ℝ} (hσ : 0 ≤ σ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x) :
    σ * (Matrix.posSemidef_transpose_mul_self prob.A).isHermitian.maxEigenvalue +
        (isHermitian_hessianMatrix hf).minEigenvalue ≤
      (isHermitian_penaltyHessian prob σ hf).maxEigenvalue := by
  have hAtA := Matrix.posSemidef_transpose_mul_self prob.A
  have hmax_nn : 0 ≤ hAtA.isHermitian.maxEigenvalue := by
    rw [Matrix.IsHermitian.maxEigenvalue_def]
    exact hAtA.eigenvalues₀_nonneg _
  have hle : σ * hAtA.isHermitian.maxEigenvalue ≤ 2 * σ * hAtA.isHermitian.maxEigenvalue := by
    nlinarith
  linarith [two_mul_sigma_maxEigenvalue_add_minEigenvalue_le_maxEigenvalue_penaltyHessian prob σ hf]

/-- Counterexample refuting the single-`σ` equality in Eq. (6) (line 234 of
`ptctr_bold.tex`): for `m = 2, n = 2`, `A = diag(1, 0)` (with `A.rank = 1 < min 2 2`),
`f(x) = (1/2)‖x‖²`, and `σ = 1`, `μ_max(H_1(x)) = 3 ≠ 2 = μ_max(∇² f(x) + 1 • (Aᵀ A))`. -/
theorem erratum1_penaltyHessian_single_sigma_ne_maxEigenvalue (x : EuclideanSpace ℝ (Fin 2)) :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let prob : LinearEqProblem 2 2 := ⟨fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2, A, 0⟩
    ∃ (hP : (prob.penaltyHessian 1 x).IsHermitian)
      (hS : (hessianMatrix prob.f x + (1 : ℝ) • (Aᵀ * A)).IsHermitian),
      A.rank = 1 ∧ A.rank < min 2 2 ∧ ContDiffAt ℝ 2 prob.f x ∧
      hP.maxEigenvalue = 3 ∧ hS.maxEigenvalue = 2 ∧
      hP.maxEigenvalue ≠ hS.maxEigenvalue := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let prob : LinearEqProblem 2 2 := ⟨f, A, 0⟩
  have hf_cont : ContDiff ℝ 2 f := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hf : ContDiffAt ℝ 2 prob.f x := hf_cont.contDiffAt
  have hHf_eq : hessianMatrix prob.f x = 1 := by
    apply Matrix.toEuclideanLin.injective
    ext v i
    rw [toEuclideanLin_hessianMatrix_apply, (Optimization.gradHessian_half_norm_sq x).2,
      Matrix.toLpLin_one, LinearMap.id_apply, ContinuousLinearMap.id_apply]
  have hA_diag : A = Matrix.diagonal ![(1 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAtA : Aᵀ * A = Matrix.diagonal ![(1 : ℝ), 0] := by
    rw [hA_diag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hArank : A.rank = 1 := by
    rw [hA_diag, Matrix.rank_diagonal, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ ![(1 : ℝ), 0] i ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.card_singleton]
  have hP_eq : prob.penaltyHessian 1 x = Matrix.diagonal ![(3 : ℝ), 1] := by
    rw [LinearEqProblem.penaltyHessian_def, hHf_eq, hAtA]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hS_eq : hessianMatrix prob.f x + (1 : ℝ) • (Aᵀ * A) = Matrix.diagonal ![(2 : ℝ), 1] := by
    rw [hHf_eq, hAtA]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hP_sym : (prob.penaltyHessian 1 x).IsSymm := by
    rw [hP_eq]; exact Matrix.isSymm_diagonal _
  have hS_sym : (hessianMatrix prob.f x + (1 : ℝ) • (Aᵀ * A)).IsSymm := by
    rw [hS_eq]; exact Matrix.isSymm_diagonal _
  have hP_herm : (prob.penaltyHessian 1 x).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr hP_sym
  have hS_herm : (hessianMatrix prob.f x + (1 : ℝ) • (Aᵀ * A)).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr hS_sym
  have hP_max : hP_herm.maxEigenvalue = 3 := by
    rw [hP_herm.maxEigenvalue_fin_two, hP_eq]
    simp only [RCLike.re_to_real, Matrix.trace_diagonal, Matrix.det_diagonal,
      Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((3 + 1 : ℝ) ^ 2 - 4 * (3 * 1)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hS_max : hS_herm.maxEigenvalue = 2 := by
    rw [hS_herm.maxEigenvalue_fin_two, hS_eq]
    simp only [RCLike.re_to_real, Matrix.trace_diagonal, Matrix.det_diagonal,
      Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((2 + 1 : ℝ) ^ 2 - 4 * (2 * 1)) = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hP_herm, hS_herm, hArank, by rw [hArank]; decide, hf, hP_max, hS_max, ?_⟩
  rw [hP_max, hS_max]
  norm_num

private lemma div_le_maxEigenvalue_div_minAbsEig {m n : ℕ} [NeZero n]
    (prob : LinearEqProblem m n) {σ a : ℝ} (hσ : 0 ≤ σ) (hArank : prob.A.rank < n)
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x)
    (hmin_pos : 0 < minAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf))
    (hM_pos : 0 < maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf))
    (ha_nonneg : 0 ≤ a) (ha_le : a ≤ (isHermitian_penaltyHessian prob σ hf).maxEigenvalue) :
    a / maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf) ≤
      (isHermitian_penaltyHessian prob σ hf).maxEigenvalue /
        minAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf) :=
  (div_le_div_of_nonneg_right ha_le hM_pos.le).trans
    (div_le_div_of_nonneg_left (ha_nonneg.trans ha_le) hmin_pos
      (minAbsEig_penaltyHessian_le prob hσ hArank hf))

/-- Pointwise Eq. (7) ratio lower bound in terms of
`μ_max(H_σ(x)) / min_i |μ_i(H_σ(x))|`. -/
theorem sigma_maxEigenvalue_add_minEigenvalue_div_le_maxEigenvalue_div_minAbsEig
    {m n : ℕ} [NeZero n] (prob : LinearEqProblem m n) {σ : ℝ} (hσ : 0 ≤ σ)
    (hArank : prob.A.rank < n) {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x)
    (hmin_pos : 0 < minAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf))
    (hM_pos : 0 < maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf))
    (hnum : 0 ≤ σ * (Matrix.posSemidef_transpose_mul_self prob.A).isHermitian.maxEigenvalue +
      (isHermitian_hessianMatrix hf).minEigenvalue) :
    (σ * (Matrix.posSemidef_transpose_mul_self prob.A).isHermitian.maxEigenvalue +
        (isHermitian_hessianMatrix hf).minEigenvalue) /
        maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf) ≤
      (isHermitian_penaltyHessian prob σ hf).maxEigenvalue /
        minAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf) :=
  div_le_maxEigenvalue_div_minAbsEig prob hσ hArank hf hmin_pos hM_pos hnum
    (sigma_maxEigenvalue_add_minEigenvalue_le_maxEigenvalue_penaltyHessian prob hσ hf)

/-- Pointwise Eq. (7) condition-number lower bound
`(σ μ_max(Aᵀ A) + μ_min(∇² f(x))) / M(x) ≤ maxAbsEig(H_σ(x)) / minAbsEig(H_σ(x))`. -/
theorem sigma_maxEigenvalue_add_minEigenvalue_div_le_cond
    {m n : ℕ} [NeZero n] (prob : LinearEqProblem m n) {σ : ℝ} (hσ : 0 ≤ σ)
    (hArank : prob.A.rank < n) {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x)
    (hmin_pos : 0 < minAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf))
    (hM_pos : 0 < maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf))
    (hnum : 0 ≤ σ * (Matrix.posSemidef_transpose_mul_self prob.A).isHermitian.maxEigenvalue +
      (isHermitian_hessianMatrix hf).minEigenvalue) :
    (σ * (Matrix.posSemidef_transpose_mul_self prob.A).isHermitian.maxEigenvalue +
        (isHermitian_hessianMatrix hf).minEigenvalue) /
        maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf) ≤
      maxAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf) /
        minAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf) :=
  (sigma_maxEigenvalue_add_minEigenvalue_div_le_maxEigenvalue_div_minAbsEig
    prob hσ hArank hf hmin_pos hM_pos hnum).trans
    (div_le_div_of_nonneg_right (maxEigenvalue_le_maxAbsEig _ _) hmin_pos.le)

/-- Sharp `2σ` pointwise Eq. (7) condition-number lower bound
`(2σ μ_max(Aᵀ A) + μ_min(∇² f(x))) / M(x) ≤ maxAbsEig(H_σ(x)) / minAbsEig(H_σ(x))`. -/
theorem two_mul_sigma_maxEigenvalue_add_minEigenvalue_div_le_cond
    {m n : ℕ} [NeZero n] (prob : LinearEqProblem m n) {σ : ℝ} (hσ : 0 ≤ σ)
    (hArank : prob.A.rank < n) {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x)
    (hmin_pos : 0 < minAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf))
    (hM_pos : 0 < maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf))
    (hnum : 0 ≤ 2 * σ * (Matrix.posSemidef_transpose_mul_self prob.A).isHermitian.maxEigenvalue +
      (isHermitian_hessianMatrix hf).minEigenvalue) :
    (2 * σ * (Matrix.posSemidef_transpose_mul_self prob.A).isHermitian.maxEigenvalue +
        (isHermitian_hessianMatrix hf).minEigenvalue) /
        maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf) ≤
      maxAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf) /
        minAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf) :=
  (div_le_maxEigenvalue_div_minAbsEig prob hσ hArank hf hmin_pos hM_pos hnum
    (two_mul_sigma_maxEigenvalue_add_minEigenvalue_le_maxEigenvalue_penaltyHessian
      prob σ hf)).trans
    (div_le_div_of_nonneg_right (maxEigenvalue_le_maxAbsEig _ _) hmin_pos.le)

/-- **Ill-conditioning divergence (Eq. (7))**: if `0 < prob.A.rank < n`, `prob.f` is
`C²` at `x`, `0 < maxAbsEig (hessianMatrix prob.f x)`, and `hessianMatrix prob.f x` is positive
definite on `ker(prob.A) \ {0}`, then the condition number
`maxAbsEig (H_σ(x)) / minAbsEig (H_σ(x))` diverges to `+∞` as `σ → +∞`. -/
theorem tendsto_penaltyHessian_cond_atTop {m n : ℕ} [NeZero n]
    (prob : LinearEqProblem m n) (hArank_pos : 0 < prob.A.rank) (hArank_lt : prob.A.rank < n)
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 prob.f x)
    (hM_pos : 0 < maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf))
    (hpos : ∀ d : EuclideanSpace ℝ (Fin n), d ≠ 0 → prob.A.toEuclideanLin d = 0 →
      0 < ⟪d, (hessianMatrix prob.f x).toEuclideanLin d⟫_ℝ) :
    Tendsto (fun σ ↦
      maxAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf) /
        minAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf))
      atTop atTop := by
  have hB_symm : (hessianMatrix prob.f x).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (isHermitian_hessianMatrix hf)
  have hpos_vec : ∀ d : Fin n → ℝ, d ≠ 0 → (prob.Aᵀ)ᵀ *ᵥ d = 0 →
      0 < d ⬝ᵥ ((hessianMatrix prob.f x) *ᵥ d) := by
    intro d hd hker
    rw [Matrix.transpose_transpose] at hker
    let xd : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 d
    have hxd_ne : xd ≠ 0 := fun h0 ↦ hd (congrArg WithLp.ofLp h0)
    have hxd_ker : prob.A.toEuclideanLin xd = 0 := WithLp.ofLp_injective 2 hker
    have hinner := hpos xd hxd_ne hxd_ker
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner
  obtain ⟨ρ₀, hρ₀, hdebreu⟩ :=
    Optimization.exists_posDef_add_smul_mul_transpose_of_pos_on_ker hB_symm hpos_vec
  have hAtA := Matrix.posSemidef_transpose_mul_self prob.A
  have hAne : prob.A ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.rank_zero] at hArank_pos
    exact Nat.lt_irrefl 0 hArank_pos
  have hAnorm_pos : 0 < ‖prob.A‖ := norm_pos_iff.mpr hAne
  have hAtA_max_eq : hAtA.isHermitian.maxEigenvalue = ‖prob.A‖ ^ 2 := by
    rw [Matrix.IsHermitian.maxEigenvalue_def,
      Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hAtA_max_pos : 0 < hAtA.isHermitian.maxEigenvalue := by
    rw [hAtA_max_eq]; exact sq_pos_of_pos hAnorm_pos
  let μmin : ℝ := (isHermitian_hessianMatrix hf).minEigenvalue
  let M : ℝ := maxAbsEig (hessianMatrix prob.f x) (isHermitian_hessianMatrix hf)
  let σ₀ : ℝ := max (ρ₀ / 2) (max 0 (-μmin / hAtA.isHermitian.maxEigenvalue))
  have hbound_ev : ∀ᶠ σ in atTop,
      (σ * hAtA.isHermitian.maxEigenvalue + μmin) / M ≤
        maxAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf) /
          minAbsEig (prob.penaltyHessian σ x) (isHermitian_penaltyHessian prob σ hf) := by
    refine (eventually_ge_atTop σ₀).mono fun σ hσ ↦ ?_
    have hσ_nonneg : 0 ≤ σ := (le_max_left _ _).trans ((le_max_right _ _).trans hσ)
    have h2σ : ρ₀ ≤ 2 * σ := by linarith [(le_max_left _ _).trans hσ]
    have hpd : (prob.penaltyHessian σ x).PosDef := by
      simpa only [LinearEqProblem.penaltyHessian_def, Matrix.transpose_transpose] using
        hdebreu (2 * σ) h2σ
    have hmin_pos : 0 < minAbsEig (prob.penaltyHessian σ x)
        (isHermitian_penaltyHessian prob σ hf) :=
      minAbsEig_pos_of_posDef hpd
    have hnum_nonneg : 0 ≤ σ * hAtA.isHermitian.maxEigenvalue + μmin := by
      have hdiv : -μmin / hAtA.isHermitian.maxEigenvalue ≤ σ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hσ)
      have hmul := (div_le_iff₀ hAtA_max_pos).mp hdiv
      linarith
    exact sigma_maxEigenvalue_add_minEigenvalue_div_le_cond
      prob hσ_nonneg hArank_lt hf hmin_pos hM_pos hnum_nonneg
  have htend_lin :
      Tendsto (fun σ ↦ (σ * hAtA.isHermitian.maxEigenvalue + μmin) / M) atTop atTop :=
    ((tendsto_id.atTop_mul_const hAtA_max_pos).atTop_add tendsto_const_nhds).atTop_div_const hM_pos
  exact tendsto_atTop_mono' atTop hbound_ev htend_lin

end IllConditioning

/-! ### 5. Lagrangian, First-Order KKT Conditions, Multiplier Map, and Projection Matrix -/

section KKTAndProjection

variable {m n : ℕ}

/-- Lagrangian function `L(x, λ) = f(x) + ⟪λ, A x - b⟫` (Eq. (10)). -/
noncomputable def LinearEqProblem.lagrangian (prob : LinearEqProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  prob.f x + ⟪lam, prob.A.toEuclideanLin x - prob.b⟫_ℝ

/-- Definitional unfolding of `LinearEqProblem.lagrangian`. -/
theorem LinearEqProblem.lagrangian_def (prob : LinearEqProblem m n) :
    prob.lagrangian = fun x lam ↦ prob.f x + ⟪lam, prob.A.toEuclideanLin x - prob.b⟫_ℝ := rfl

/-- Evaluation formula for `LinearEqProblem.lagrangian`. -/
@[simp, grind =]
theorem LinearEqProblem.lagrangian_apply (prob : LinearEqProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    prob.lagrangian x lam = prob.f x + ⟪lam, prob.A.toEuclideanLin x - prob.b⟫_ℝ := rfl

/-- Gradient rule (`HasGradientAt`) for `x ↦ prob.lagrangian x lam` (Eq. (8)). -/
theorem hasGradientAt_lagrangian (prob : LinearEqProblem m n)
    {x g : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hf : HasGradientAt prob.f g x) :
    HasGradientAt (fun y ↦ prob.lagrangian y lam) (g + prob.Aᵀ.toEuclideanLin lam) x := by
  have hlin : HasGradientAt (fun y ↦ ⟪lam, prob.A.toEuclideanLin y - prob.b⟫_ℝ)
      (prob.Aᵀ.toEuclideanLin lam) x := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      prob.A.toEuclideanLin.toContinuousLinearMap
    have hsub : HasFDerivAt (fun y ↦ L y - prob.b) L x := L.hasFDerivAt.sub_const prob.b
    have hinner := (innerSL ℝ lam).hasFDerivAt.comp x hsub
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hinner.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]
    change ⟪lam, prob.A.toEuclideanLin v⟫_ℝ = ⟪prob.Aᵀ.toEuclideanLin lam, v⟫_ℝ
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [LinearEqProblem.lagrangian_def, hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).add (hasGradientAt_iff_hasFDerivAt.mp hlin)

/-- Formula for `∇ (fun y ↦ prob.lagrangian y lam) x` when `prob.f` is differentiable at `x`. -/
theorem gradient_lagrangian (prob : LinearEqProblem m n)
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ prob.f x) :
    ∇ (fun y ↦ prob.lagrangian y lam) x = ∇ prob.f x + prob.Aᵀ.toEuclideanLin lam :=
  (hasGradientAt_lagrangian prob lam hf.hasGradientAt).gradient

/-- First-order Karush–Kuhn–Tucker conditions `\nabla f(x) + Aᵀ λ = 0` and `A x = b`
(Eq. (8)–Eq. (9)). -/
def LinearEqProblem.IsFirstOrderKKT (prob : LinearEqProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∇ prob.f x + prob.Aᵀ.toEuclideanLin lam = 0 ∧ prob.A.toEuclideanLin x = prob.b

/-- Definitional unfolding of `LinearEqProblem.IsFirstOrderKKT`. -/
theorem LinearEqProblem.isFirstOrderKKT_def (prob : LinearEqProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    prob.IsFirstOrderKKT x lam =
      (∇ prob.f x + prob.Aᵀ.toEuclideanLin lam = 0 ∧ prob.A.toEuclideanLin x = prob.b) := rfl

/-- Characterization of `LinearEqProblem.IsFirstOrderKKT`. -/
@[simp, grind =]
theorem LinearEqProblem.isFirstOrderKKT_iff (prob : LinearEqProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    prob.IsFirstOrderKKT x lam ↔
      ∇ prob.f x + prob.Aᵀ.toEuclideanLin lam = 0 ∧ prob.A.toEuclideanLin x = prob.b := Iff.rfl

/-- Equivalence between `IsFirstOrderKKT` and vanishing Lagrangian gradient plus feasibility. -/
theorem isFirstOrderKKT_iff_gradient_lagrangian (prob : LinearEqProblem m n)
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ prob.f x) :
    prob.IsFirstOrderKKT x lam ↔
      ∇ (fun y ↦ prob.lagrangian y lam) x = 0 ∧ prob.IsFeasible x := by
  rw [LinearEqProblem.isFirstOrderKKT_iff, gradient_lagrangian prob lam hf,
    LinearEqProblem.isFeasible_iff]

/-- Exact KKT conditions coincide with `IsApproxKKT` at tolerance `0`. -/
theorem isApproxKKT_zero_iff_isFirstOrderKKT (prob : LinearEqProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    prob.IsApproxKKT x lam 0 ↔ prob.IsFirstOrderKKT x lam := by
  rw [LinearEqProblem.isApproxKKT_iff, LinearEqProblem.isFirstOrderKKT_iff]
  simp only [norm_le_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨WithLp.ofLp_injective 2 h1, sub_eq_zero.mp (WithLp.ofLp_injective 2 h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨congrArg WithLp.ofLp h1, by rw [h2, sub_self, WithLp.ofLp_zero]⟩

/-- Any first-order KKT pair satisfies `IsApproxKKT` for every tolerance `0 ≤ tol`. -/
theorem LinearEqProblem.IsFirstOrderKKT.isApproxKKT {prob : LinearEqProblem m n}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (h : prob.IsFirstOrderKKT x lam) {tol : ℝ} (htol : 0 ≤ tol) :
    prob.IsApproxKKT x lam tol := by
  simp only [LinearEqProblem.isApproxKKT_iff, h.1, h.2, sub_self, WithLp.ofLp_zero, norm_zero]
  exact ⟨htol, htol⟩

/-- Explicit Lagrange multiplier map `λ(x) = -(A Aᵀ)⁻¹ A ∇ f(x)` (Eq. (14)). -/
noncomputable def LinearEqProblem.multiplierMap (prob : LinearEqProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  -((prob.A * prob.Aᵀ)⁻¹ * prob.A).toEuclideanLin (∇ prob.f x)

/-- Definitional unfolding of `LinearEqProblem.multiplierMap`. -/
theorem LinearEqProblem.multiplierMap_def (prob : LinearEqProblem m n) :
    prob.multiplierMap =
      fun x ↦ -((prob.A * prob.Aᵀ)⁻¹ * prob.A).toEuclideanLin (∇ prob.f x) := rfl

/-- Evaluation formula for `LinearEqProblem.multiplierMap`. -/
@[simp, grind =]
theorem LinearEqProblem.multiplierMap_apply (prob : LinearEqProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) :
    prob.multiplierMap x = -((prob.A * prob.Aᵀ)⁻¹ * prob.A).toEuclideanLin (∇ prob.f x) := rfl

/-- Solving `A (∇ f(x) + Aᵀ λ) = 0` under full row rank uniquely determines
`λ = prob.multiplierMap x` (Eq. (13)–Eq. (14)). -/
theorem eq_multiplierMap_of_mul_add_transpose_eq_zero {prob : LinearEqProblem m n}
    (hA : FullRowRank prob.A) {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (h : prob.A.toEuclideanLin (∇ prob.f x + prob.Aᵀ.toEuclideanLin lam) = 0) :
    lam = prob.multiplierMap x := by
  have hu := hA.isUnit_mul_transpose
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hsum : prob.A.toEuclideanLin (∇ prob.f x) +
      (prob.A * prob.Aᵀ).toEuclideanLin lam = 0 := by
    rwa [map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same] at h
  have hlam : (prob.A * prob.Aᵀ).toEuclideanLin lam = -prob.A.toEuclideanLin (∇ prob.f x) :=
    eq_neg_of_add_eq_zero_right hsum
  have hinv := congrArg (prob.A * prob.Aᵀ)⁻¹.toEuclideanLin hlam
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdet,
    Matrix.toLpLin_one, LinearMap.id_apply, map_neg, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same] at hinv
  exact hinv

/-- Under full row rank, a KKT multiplier at `x` is unique and equals `prob.multiplierMap x`. -/
theorem LinearEqProblem.IsFirstOrderKKT.eq_multiplierMap {prob : LinearEqProblem m n}
    (hA : FullRowRank prob.A) {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hkkt : prob.IsFirstOrderKKT x lam) : lam = prob.multiplierMap x :=
  eq_multiplierMap_of_mul_add_transpose_eq_zero hA (by rw [hkkt.1, map_zero])

/-- Under full row rank, KKT multipliers at a given `x` are unique. -/
theorem LinearEqProblem.IsFirstOrderKKT.unique_multiplier {prob : LinearEqProblem m n}
    (hA : FullRowRank prob.A) {x : EuclideanSpace ℝ (Fin n)}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin m)} (h₁ : prob.IsFirstOrderKKT x lam₁)
    (h₂ : prob.IsFirstOrderKKT x lam₂) : lam₁ = lam₂ :=
  (h₁.eq_multiplierMap hA).trans (h₂.eq_multiplierMap hA).symm

/-- Orthogonal null-space projection matrix `P` (Eq. (16)), defined via
`Optimization.kerProjector A`. -/
noncomputable def projMatrix (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.kerProjector A

/-- Definitional unfolding of `projMatrix`. -/
theorem projMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) :
    projMatrix A = Optimization.kerProjector A := rfl

/-- As a linear map on `EuclideanSpace ℝ (Fin n)`, `projMatrix A` equals the orthogonal
projection onto `ker(A.toEuclideanLin)`. -/
theorem toEuclideanLin_projMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    (projMatrix A).toEuclideanLin =
      (Submodule.starProjection (LinearMap.ker A.toEuclideanLin)).toLinearMap :=
  Optimization.toEuclideanLin_kerProjector A

/-- Evaluation formula for `(projMatrix A).toEuclideanLin`. -/
@[simp, grind =]
theorem toEuclideanLin_projMatrix_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (projMatrix A).toEuclideanLin x =
      Submodule.starProjection (LinearMap.ker A.toEuclideanLin) x :=
  Optimization.toEuclideanLin_kerProjector_apply A x

/-- Closed-form projection matrix `P = I - Aᵀ (A Aᵀ)⁻¹ A` under `FullRowRank A`
(Eq. (16)). -/
theorem projMatrix_eq_one_sub_transpose_mul_inv_mul {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : FullRowRank A) :
    projMatrix A = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A :=
  Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul ((fullRowRank_iff A).mp hA)

/-- `projMatrix A` is real symmetric (`IsHermitian`). -/
theorem isHermitian_projMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    (projMatrix A).IsHermitian :=
  Optimization.isHermitian_kerProjector A

/-- `projMatrix A` is idempotent: `P * P = P`. -/
theorem projMatrix_mul_self (A : Matrix (Fin m) (Fin n) ℝ) :
    projMatrix A * projMatrix A = projMatrix A :=
  Optimization.kerProjector_mul_self A

/-- Right-multiplication by `projMatrix A` annihilates `A`: `A * P = 0`. -/
theorem mul_projMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    A * projMatrix A = 0 :=
  Optimization.mul_kerProjector A

/-- Left-multiplication by `projMatrix A` annihilates `Aᵀ`: `P * Aᵀ = 0`. -/
theorem projMatrix_mul_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    projMatrix A * Aᵀ = 0 :=
  Optimization.kerProjector_mul_transpose A

/-- Every eigenvalue of `projMatrix A` is `0` or `1`. -/
theorem eigenvalues_projMatrix_zero_or_one (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    (isHermitian_projMatrix A).eigenvalues i = 0 ∨
      (isHermitian_projMatrix A).eigenvalues i = 1 := by
  have hP := isHermitian_projMatrix A
  let μ : ℝ := hP.eigenvalues i
  let v : EuclideanSpace ℝ (Fin n) := hP.eigenvectorBasis i
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hn : ‖v‖ = 1 := hP.eigenvectorBasis.norm_eq_one i
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hPv : (projMatrix A).toEuclideanLin v = μ • v := by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hP.mulVec_eigenvectorBasis i
  have hP2v : (projMatrix A).toEuclideanLin ((projMatrix A).toEuclideanLin v) =
      (projMatrix A).toEuclideanLin v := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, projMatrix_mul_self]
  rw [hPv, map_smul, hPv, smul_smul] at hP2v
  have hsq : μ * μ = μ := smul_left_injective ℝ hv_ne hP2v
  have hfac : μ * (μ - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The Euclidean operator norm of `projMatrix A` is at most `1`. -/
theorem l2_opNorm_projMatrix_le_one (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖projMatrix A‖ ≤ 1 :=
  Optimization.l2_opNorm_kerProjector_le_one A

/-- Under `A.rank < n`, the Euclidean operator norm of `projMatrix A` equals `1`
(Eq. (17)). -/
theorem l2_opNorm_projMatrix_eq_one {A : Matrix (Fin m) (Fin n) ℝ} (hArank : A.rank < n) :
    ‖projMatrix A‖ = 1 := by
  refine le_antisymm (l2_opNorm_projMatrix_le_one A) ?_
  obtain ⟨u, hu_norm, hu_ker⟩ := exists_unit_ker_of_rank_lt A hArank
  have hPu : (projMatrix A).toEuclideanLin u = u := by
    rw [toEuclideanLin_projMatrix_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_ker.mpr hu_ker)
  have hle : ‖(projMatrix A).toEuclideanLin u‖ ≤ ‖projMatrix A‖ * ‖u‖ :=
    Matrix.l2_opNorm_mulVec (projMatrix A) u
  rwa [hPu, hu_norm, mul_one] at hle

/-- Substituting `prob.multiplierMap x` into the Lagrangian gradient recovers the projected
gradient `(projMatrix prob.A).toEuclideanLin (∇ prob.f x)` (Eq. (11)–Eq. (15)). -/
theorem add_transpose_multiplierMap_eq_projMatrix {prob : LinearEqProblem m n}
    (hA : FullRowRank prob.A) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ prob.f x + prob.Aᵀ.toEuclideanLin (prob.multiplierMap x) =
      (projMatrix prob.A).toEuclideanLin (∇ prob.f x) := by
  rw [projMatrix_eq_one_sub_transpose_mul_inv_mul hA, map_sub, LinearMap.sub_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_assoc, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, LinearEqProblem.multiplierMap_apply, map_neg, sub_eq_add_neg]

/-- Necessary first-order KKT condition for a local solution of `prob` under full row rank
and differentiability of `prob.f` at `x`. -/
theorem isFirstOrderKKT_multiplierMap_of_isLocalSolution {prob : LinearEqProblem m n}
    (hA : FullRowRank prob.A) {x : EuclideanSpace ℝ (Fin n)}
    (hsol : prob.IsLocalSolution x) (hf : DifferentiableAt ℝ prob.f x) :
    prob.IsFirstOrderKKT x (prob.multiplierMap x) := by
  have hfeas : prob.A.toEuclideanLin x = prob.b := hsol.1
  have horth : ∀ v ∈ LinearMap.ker prob.A.toEuclideanLin, ⟪∇ prob.f x, v⟫_ℝ = 0 := by
    intro v hv
    have hline_feas : ∀ t : ℝ, x + t • v ∈ prob.feasibleSet := fun t ↦ by
      rw [LinearEqProblem.mem_feasibleSet_iff, LinearEqProblem.isFeasible_iff, map_add, map_smul,
        LinearMap.mem_ker.mp hv, smul_zero, add_zero, hfeas]
    have hloc : IsLocalMin (fun t : ℝ ↦ prob.f (x + t • v)) 0 := by
      have hmin : IsLocalMinOn prob.f prob.feasibleSet (x + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hsol.2
      have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
      have htend : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝[prob.feasibleSet] (x + (0 : ℝ) • v)) :=
        tendsto_inf.mpr ⟨by simpa only [zero_smul, add_zero] using hcont.tendsto,
          tendsto_principal.mpr (Eventually.of_forall hline_feas)⟩
      exact hmin.comp_of_tendsto (g := fun t : ℝ ↦ x + t • v) htend
    have hderiv : HasDerivAt (fun t : ℝ ↦ prob.f (x + t • v)) ⟪∇ prob.f x, v⟫_ℝ 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        convert ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x <;> simp
      have hfd : HasFDerivAt prob.f
          (InnerProductSpace.toDual ℝ _ (∇ prob.f x)) (x + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hf.hasGradientAt.hasFDerivAt
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hfd.comp_hasDerivAt 0 hline
    exact hloc.hasDerivAt_eq_zero hderiv
  have hP0 : (projMatrix prob.A).toEuclideanLin (∇ prob.f x) = 0 := by
    rw [toEuclideanLin_projMatrix_apply]
    exact (Submodule.starProjection_apply_eq_zero_iff
      (K := LinearMap.ker prob.A.toEuclideanLin)).mpr
      ((Submodule.mem_orthogonal' (LinearMap.ker prob.A.toEuclideanLin) (∇ prob.f x)).mpr horth)
  refine ⟨?_, hfeas⟩
  rw [add_transpose_multiplierMap_eq_projMatrix hA x, hP0]

end KKTAndProjection

/-! ### 6. DAE-to-ODE Bridge and Projected Gradient Flow Properties (Remarks 1–2) -/

section ProjectedFlow

variable {m n : ℕ}

/-- **DAE-to-ODE reduction (Eq. (11)–Eq. (15))**: differentiating `A x(t) = b` along
a trajectory solving Eq. (11) on `s` at `t ∈ s` (with `UniqueDiffWithinAt ℝ s t`) under
full row rank yields `lam t = prob.multiplierMap (x t)` (Eq. (14)) and the projected
gradient ODE Eq. (15). -/
theorem multiplierMap_eq_and_hasDerivWithinAt_proj_of_dae (prob : LinearEqProblem m n)
    (hA : FullRowRank prob.A) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (lam : ℝ → EuclideanSpace ℝ (Fin m)) {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hs : UniqueDiffWithinAt ℝ s t)
    (hdae : HasDerivWithinAt x (-(∇ prob.f (x t) + prob.Aᵀ.toEuclideanLin (lam t))) s t)
    (halg : ∀ τ ∈ s, prob.A.toEuclideanLin (x τ) = prob.b) :
    lam t = prob.multiplierMap (x t) ∧
      HasDerivWithinAt x (-((projMatrix prob.A).toEuclideanLin (∇ prob.f (x t)))) s t := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    prob.A.toEuclideanLin.toContinuousLinearMap
  have hAx_deriv : HasDerivWithinAt (fun τ ↦ prob.A.toEuclideanLin (x τ))
      (prob.A.toEuclideanLin (-(∇ prob.f (x t) + prob.Aᵀ.toEuclideanLin (lam t)))) s t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t hdae
  have hconst_deriv : HasDerivWithinAt (fun _ : ℝ ↦ prob.b)
      (prob.A.toEuclideanLin (-(∇ prob.f (x t) + prob.Aᵀ.toEuclideanLin (lam t)))) s t :=
    hAx_deriv.congr (fun τ hτ ↦ (halg τ hτ).symm) (halg t ht).symm
  have hzero : prob.A.toEuclideanLin (-(∇ prob.f (x t) + prob.Aᵀ.toEuclideanLin (lam t))) = 0 :=
    hs.eq_deriv _ hconst_deriv (hasDerivWithinAt_const t s prob.b)
  rw [map_neg, neg_eq_zero] at hzero
  have hlam : lam t = prob.multiplierMap (x t) :=
    eq_multiplierMap_of_mul_add_transpose_eq_zero hA hzero
  refine ⟨hlam, ?_⟩
  rwa [hlam, add_transpose_multiplierMap_eq_projMatrix hA (x t)] at hdae

/-- Specialization of `multiplierMap_eq_and_hasDerivWithinAt_proj_of_dae` to `s = Set.Ici 0`. -/
theorem multiplierMap_eq_and_hasDerivWithinAt_proj_of_dae_Ici (prob : LinearEqProblem m n)
    (hA : FullRowRank prob.A) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (lam : ℝ → EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 ≤ t)
    (hdae : HasDerivWithinAt x
      (-(∇ prob.f (x t) + prob.Aᵀ.toEuclideanLin (lam t))) (Set.Ici 0) t)
    (halg : ∀ τ : ℝ, 0 ≤ τ → prob.A.toEuclideanLin (x τ) = prob.b) :
    lam t = prob.multiplierMap (x t) ∧
      HasDerivWithinAt x (-((projMatrix prob.A).toEuclideanLin (∇ prob.f (x t)))) (Set.Ici 0) t :=
  multiplierMap_eq_and_hasDerivWithinAt_proj_of_dae prob hA x lam ht
    (uniqueDiffOn_Ici 0 t ht) hdae (fun τ hτ ↦ halg τ hτ)

/-- **Remark 1**: along a solution `x` of the projected gradient ODE Eq. (15) on `Set.Ici 0`,
`A (dx/dt) = 0`, so if `A x(0) = b`, then `A x(t) = b` for all `t ≥ 0`. -/
theorem feasible_along_projFlow (prob : LinearEqProblem m n) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (-((projMatrix prob.A).toEuclideanLin (∇ prob.f (x t)))) (Set.Ici 0) t)
    (hx0 : prob.A.toEuclideanLin (x 0) = prob.b) :
    ∀ t : ℝ, 0 ≤ t → prob.A.toEuclideanLin (x t) = prob.b := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    prob.A.toEuclideanLin.toContinuousLinearMap
  have hg : ∀ t ∈ Set.Ici (0 : ℝ),
      HasFDerivWithinAt (fun s ↦ prob.A.toEuclideanLin (x s))
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m)) (Set.Ici 0) t := by
    intro t ht
    have hcomp := (L.hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)).hasFDerivWithinAt
    have hzero : L (-((projMatrix prob.A).toEuclideanLin (∇ prob.f (x t)))) = 0 := by
      change prob.A.toEuclideanLin (-((projMatrix prob.A).toEuclideanLin (∇ prob.f (x t)))) = 0
      rw [map_neg, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, mul_projMatrix, map_zero,
        LinearMap.zero_apply, neg_zero]
    rw [hzero, ContinuousLinearMap.toSpanSingleton_zero] at hcomp
    exact hcomp
  intro t ht
  have hnorm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
    hg (fun _ _ ↦ by simp) (convex_Ici 0) Set.self_mem_Ici ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm.trans hx0

/-- **Remark 2 (derivative formula)**: along a solution `x` of Eq. (15) on `Set.Ici 0` where
`prob.f` is differentiable at every `x(t)` (`t ≥ 0`), `t ↦ prob.f (x t)` has derivative within
`Set.Ici 0` equal to `-‖(projMatrix prob.A).toEuclideanLin (∇ prob.f (x t))‖²`. -/
theorem hasDerivWithinAt_obj_projFlow (prob : LinearEqProblem m n)
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (-((projMatrix prob.A).toEuclideanLin (∇ prob.f (x t)))) (Set.Ici 0) t)
    (hf : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ prob.f (x t)) :
    ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ prob.f (x s))
        (-‖(projMatrix prob.A).toEuclideanLin (∇ prob.f (x t))‖ ^ 2) (Set.Ici 0) t := by
  intro t ht
  have hcomp := (hf t ht).hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)
  refine hcomp.congr_deriv ?_
  let P : Matrix (Fin n) (Fin n) ℝ := projMatrix prob.A
  let g : EuclideanSpace ℝ (Fin n) := ∇ prob.f (x t)
  have hsym : (P.toEuclideanLin : _ →ₗ[ℝ] _).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_projMatrix prob.A)
  have hidem : P.toEuclideanLin (P.toEuclideanLin g) = P.toEuclideanLin g := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, projMatrix_mul_self]
  calc (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g) (-(P.toEuclideanLin g))
      = ⟪g, -(P.toEuclideanLin g)⟫_ℝ := rfl
    _ = -⟪g, P.toEuclideanLin g⟫_ℝ := inner_neg_right _ _
    _ = -⟪g, P.toEuclideanLin (P.toEuclideanLin g)⟫_ℝ := by rw [hidem]
    _ = -⟪P.toEuclideanLin g, P.toEuclideanLin g⟫_ℝ := by rw [hsym g (P.toEuclideanLin g)]
    _ = -‖P.toEuclideanLin g‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]

/-- **Remark 2 (monotonicity)**: along a solution `x` of Eq. (15) on `Set.Ici 0` where
`prob.f` is differentiable at every `x(t)` (`t ≥ 0`), `t ↦ prob.f (x t)` is monotonically
nonincreasing (`AntitoneOn`) on `Set.Ici 0`. -/
theorem antitoneOn_obj_projFlow (prob : LinearEqProblem m n)
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (-((projMatrix prob.A).toEuclideanLin (∇ prob.f (x t)))) (Set.Ici 0) t)
    (hf : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ prob.f (x t)) :
    AntitoneOn (fun t ↦ prob.f (x t)) (Set.Ici 0) := by
  have hderiv := hasDerivWithinAt_obj_projFlow prob x hode hf
  have hcont : ContinuousOn (fun t ↦ prob.f (x t)) (Set.Ici 0) :=
    fun t ht ↦ (hderiv t ht).continuousWithinAt
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
    (fun t _ ↦ neg_nonpos.mpr (sq_nonneg _))

end ProjectedFlow

/-! ### 7. Concrete Intended-Domain Witness (`Fin 1 × Fin 2`) -/

section Witness

/-- Concrete `Fin 1 × Fin 2` witness validating the problem structure, full row rank,
`‖projMatrix A‖ = 1`, KKT optimality and global optimality at `x^* = (1, 0)`, penalty Hessian
ill-conditioning divergence `Tendsto (cond(H_σ(x^*))) atTop atTop`, and the projected gradient
trajectory `x(t) = (1, exp(-t))` satisfying Remarks 1 and 2. -/
theorem exists_penaltyAndFlow_witness_fin1_fin2 :
    ∃ (prob : LinearEqProblem 1 2) (xStar : EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      FullRowRank prob.A ∧ 0 < prob.A.rank ∧ prob.A.rank < 2 ∧
      ‖projMatrix prob.A‖ = 1 ∧
      prob.IsGlobalSolution xStar ∧
      prob.IsFirstOrderKKT xStar (prob.multiplierMap xStar) ∧
      ∃ (hf : ContDiffAt ℝ 2 prob.f xStar),
        Tendsto (fun σ ↦
          maxAbsEig (prob.penaltyHessian σ xStar) (isHermitian_penaltyHessian prob σ hf) /
            minAbsEig (prob.penaltyHessian σ xStar) (isHermitian_penaltyHessian prob σ hf))
          atTop atTop ∧
        (∀ t : ℝ, 0 ≤ t → prob.A.toEuclideanLin (x t) = prob.b) ∧
        AntitoneOn (fun t ↦ prob.f (x t)) (Set.Ici 0) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let prob : LinearEqProblem 1 2 := ⟨f, A, b⟩
  let xStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1, Real.exp (-t)]
  have hA_inj : Function.Injective Aᵀ.mulVec := fun y₁ y₂ heq ↦ by
    ext r; fin_cases r
    simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heq 0
  have hFull : FullRowRank prob.A := (fullRowRank_iff prob.A).mpr hA_inj
  have hArank : prob.A.rank = 1 := (fullRowRank_iff_rank_eq prob.A).mp hFull
  have hPnorm : ‖projMatrix prob.A‖ = 1 := l2_opNorm_projMatrix_eq_one (by omega)
  have hxStar_feas : prob.IsFeasible xStar := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i
    change ∑ j : Fin 2, A 0 j * xStar.ofLp j = b.ofLp 0
    rw [Fin.sum_univ_two]
    simp [A, b, xStar]
  have hxStar_min : IsMinOn prob.f prob.feasibleSet xStar := by
    intro y hy
    have hy0 : y.ofLp 0 = 1 := by
      have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hy
      change ∑ j : Fin 2, A 0 j * y.ofLp j = b.ofLp 0 at hcoord
      rw [Fin.sum_univ_two] at hcoord
      simpa [A, b] using hcoord
    have hnorm_x : ‖xStar‖ ^ 2 = 1 := by simp [xStar]
    have hnorm_y : 1 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hy0, one_pow]
      linarith [sq_nonneg (y.ofLp 1)]
    change (1 / 2 : ℝ) * ‖xStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2
    linarith
  have hglob : prob.IsGlobalSolution xStar := ⟨hxStar_feas, hxStar_min⟩
  have hf_cont : ContDiff ℝ 2 prob.f := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hf_at : ContDiffAt ℝ 2 prob.f xStar := hf_cont.contDiffAt
  have hkkt : prob.IsFirstOrderKKT xStar (prob.multiplierMap xStar) :=
    isFirstOrderKKT_multiplierMap_of_isLocalSolution hFull hglob.isLocalSolution
      (hf_at.differentiableAt (by norm_num))
  have hHf_eq : hessianMatrix prob.f xStar = 1 := by
    apply Matrix.toEuclideanLin.injective
    ext v i
    rw [toEuclideanLin_hessianMatrix_apply, (Optimization.gradHessian_half_norm_sq xStar).2,
      Matrix.toLpLin_one, LinearMap.id_apply, ContinuousLinearMap.id_apply]
  have hM_pos : 0 < maxAbsEig (hessianMatrix prob.f xStar) (isHermitian_hessianMatrix hf_at) := by
    have h1 := maxAbsEig_one (hHf_eq ▸ isHermitian_hessianMatrix hf_at)
    simpa only [hHf_eq] using h1.symm ▸ one_pos
  have hpos_ker : ∀ d : EuclideanSpace ℝ (Fin 2), d ≠ 0 → prob.A.toEuclideanLin d = 0 →
      0 < ⟪d, (hessianMatrix prob.f xStar).toEuclideanLin d⟫_ℝ := by
    intro d hd _
    rw [hHf_eq, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hd)
  have htend := tendsto_penaltyHessian_cond_atTop prob (by omega) (by omega) hf_at hM_pos hpos_ker
  have hP_eq : projMatrix prob.A = Matrix.diagonal ![(0 : ℝ), 1] := by
    rw [projMatrix_eq_one_sub_transpose_mul_inv_mul hFull]
    have hAAt : prob.A * prob.Aᵀ = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [prob, A, Matrix.mul_apply]
    rw [hAAt, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [prob, A, Matrix.mul_apply]
  have hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (-((projMatrix prob.A).toEuclideanLin (∇ prob.f (x t))))
        (Set.Ici 0) t := by
    intro t _
    have hgrad_xt : ∇ prob.f (x t) = x t := (Optimization.gradHessian_half_norm_sq (x t)).1
    have hrhs : -((projMatrix prob.A).toEuclideanLin (∇ prob.f (x t))) =
        WithLp.toLp 2 ![0, -Real.exp (-t)] := by
      rw [hgrad_xt, hP_eq]
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [x, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hrhs]
    have hvec : HasDerivAt (fun s : ℝ ↦ (![1, Real.exp (-s)] : Fin 2 → ℝ))
        ![0, -Real.exp (-t)] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hasDerivAt_const t (1 : ℝ)
      · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using HasDerivAt.exp ((hasDerivAt_id t).neg)
        exact hexp
    let eCLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.toContinuousLinearMap
    exact (eCLM.hasFDerivAt.comp_hasDerivAt t hvec).hasDerivWithinAt
  have hx0 : prob.A.toEuclideanLin (x 0) = prob.b := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i
    change ∑ j : Fin 2, A 0 j * (x 0).ofLp j = b.ofLp 0
    rw [Fin.sum_univ_two]
    simp [A, b, x]
  have hfeas_flow := feasible_along_projFlow prob x hode hx0
  have hanti_flow := antitoneOn_obj_projFlow prob x hode
    (fun t _ ↦ hf_cont.differentiable (by norm_num) (x t))
  exact ⟨prob, xStar, x, hFull, by omega, by omega, hPnorm, hglob, hkkt, hf_at, htend,
    hfeas_flow, hanti_flow⟩

end Witness

end Papers.arxiv_2005_05965
