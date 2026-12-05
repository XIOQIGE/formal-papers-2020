module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corban Harwood and Ethan Jensen, "Eigenvector decomposition to determine the existence, shape, and
location of numerical oscillations in Parabolic PDEs", arXiv:2012.14640v1 (2020),
https://arxiv.org/abs/2012.14640v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Normed

/-!
# Rational Time-Stepping Schemes, Matrix Exponentials, and Taylor Polynomials

Formalization of the foundational matrix-scheme, exponential-ODE, affine-iteration, and
rational-symbol results from Harwood and Jensen (`arXiv:2012.14640v1`, December 2020):

1. Eigenpair invariance for rational polynomial functions $A = p(B) q(B)^{-1}$ of a square matrix
   $B$ whenever $q(B)$ is invertible (generalizing the Appendix theorem without requiring $B$
   itself to be invertible).
2. Matrix-exponential differentiation and semigroup stepping for the semi-discrete linear ODE
   $\frac{d}{dt}(e^{tA} u_0) = A e^{tA} u_0$.
3. Closed-form geometric-sum and centered steady-state representations of affine two-level time
   stepping $u_{n+1} = M u_n + B$, invertibility of $I - M$ under stability $M^n \to 0$, and
   convergence $u_n \to (I - M)^{-1} B$.
4. Taylor–Runge–Kutta polynomials $T_d(x) = \sum_{m=0}^d x^m / m!$, strict positivity of even
   orders $T_{2m}(x) > 0$, strict monotonicity of odd orders $T_{2m+1}$, positivity and
   monotonicity of Backward Euler and Crank–Nicolson evaluators, and positive definiteness /
   invertibility of the implicit denominators $I - B$ and $I - \frac{1}{2} B$ when $-B$ is
   positive semidefinite.

## Main declarations

* Rational matrix eigenpairs: `Papers.arxiv_2012_14640.rationalStepMatrix`,
  `Papers.arxiv_2012_14640.rationalStepMatrix_def`,
  `Papers.arxiv_2012_14640.rationalStepMatrix_one_denom`,
  `Papers.arxiv_2012_14640.rationalStepMatrix_eq_inv_mul`,
  `Papers.arxiv_2012_14640.mulVec_aeval_of_mulVec_eq_smul`,
  `Papers.arxiv_2012_14640.eval_denom_ne_zero_of_mulVec_eq_smul`,
  `Papers.arxiv_2012_14640.mulVec_rationalStepMatrix_of_mulVec_eq_smul`,
  `Papers.arxiv_2012_14640.rationalStepMatrix_mulVec_of_mulVec_eq_smul`,
  `Papers.arxiv_2012_14640.hasEigenvector_rationalStepMatrix`,
  `Papers.arxiv_2012_14640.hasEigenvalue_rationalStepMatrix`.
* Semi-discrete ODE: `Papers.arxiv_2012_14640.hasDerivAt_exp_smul_mulVec`,
  `Papers.arxiv_2012_14640.exp_smul_step_mulVec`.
* Affine time-stepping and steady states: `Papers.arxiv_2012_14640.affineStepSeq`,
  `Papers.arxiv_2012_14640.affineStepSeq_def`, `Papers.arxiv_2012_14640.affineStepSeq_zero`,
  `Papers.arxiv_2012_14640.affineStepSeq_succ`,
  `Papers.arxiv_2012_14640.affineStepSeq_eq_geom_sum`,
  `Papers.arxiv_2012_14640.affineStepSeq_eq_sub_inv_of_isUnit`,
  `Papers.arxiv_2012_14640.affineStepSeq_eq_pow_sub_steady_of_isUnit`,
  `Papers.arxiv_2012_14640.isUnit_one_sub_of_tendsto_pow_zero`,
  `Papers.arxiv_2012_14640.mulVec_one_sub_inv_add_eq`,
  `Papers.arxiv_2012_14640.tendsto_affineStepSeq_of_tendsto_pow_zero`,
  `Papers.arxiv_2012_14640.affineStepSeq_sub_steadyState`.
* Taylor–RK polynomials and implicit schemes: `Papers.arxiv_2012_14640.taylorPoly`,
  `Papers.arxiv_2012_14640.taylorPoly_def`, `Papers.arxiv_2012_14640.taylorPoly_eval`,
  `Papers.arxiv_2012_14640.taylorPoly_zero`, `Papers.arxiv_2012_14640.taylorPoly_succ`,
  `Papers.arxiv_2012_14640.taylorPoly_one`, `Papers.arxiv_2012_14640.taylorPoly_two`,
  `Papers.arxiv_2012_14640.taylorPoly_three`, `Papers.arxiv_2012_14640.taylorPoly_five`,
  `Papers.arxiv_2012_14640.taylorPoly_eval_zero`,
  `Papers.arxiv_2012_14640.derivative_taylorPoly_succ`,
  `Papers.arxiv_2012_14640.taylorPoly_even_pos`,
  `Papers.arxiv_2012_14640.taylorPoly_odd_strictMono`,
  `Papers.arxiv_2012_14640.backwardEulerDenom`, `Papers.arxiv_2012_14640.backwardEulerDenom_def`,
  `Papers.arxiv_2012_14640.backwardEulerDenom_eval`,
  `Papers.arxiv_2012_14640.backwardEulerEval`, `Papers.arxiv_2012_14640.backwardEulerEval_def`,
  `Papers.arxiv_2012_14640.backwardEulerEval_pos`,
  `Papers.arxiv_2012_14640.crankNicolsonNum`, `Papers.arxiv_2012_14640.crankNicolsonNum_def`,
  `Papers.arxiv_2012_14640.crankNicolsonNum_eval`,
  `Papers.arxiv_2012_14640.crankNicolsonDenom`,
  `Papers.arxiv_2012_14640.crankNicolsonDenom_def`,
  `Papers.arxiv_2012_14640.crankNicolsonDenom_eval`,
  `Papers.arxiv_2012_14640.crankNicolsonEval`, `Papers.arxiv_2012_14640.crankNicolsonEval_def`,
  `Papers.arxiv_2012_14640.crankNicolsonEval_eq_eval_mul_inv`,
  `Papers.arxiv_2012_14640.crankNicolsonEval_strictMonoOn`,
  `Papers.arxiv_2012_14640.posDef_one_sub_of_neg_posSemidef`,
  `Papers.arxiv_2012_14640.isUnit_aeval_backwardEulerDenom`,
  `Papers.arxiv_2012_14640.posDef_one_sub_half_smul_of_neg_posSemidef`,
  `Papers.arxiv_2012_14640.isUnit_aeval_crankNicolsonDenom`,
  `Papers.arxiv_2012_14640.exists_dirichletLaplacianTwo_crankNicolson_witness`.

## Source correspondence

Corresponds to `FinalDraft.tex`:
* Appendix Theorem 4 (lines 240–280):
  `rationalStepMatrix`, `rationalStepMatrix_eq_inv_mul`, `eval_denom_ne_zero_of_mulVec_eq_smul`,
  `mulVec_rationalStepMatrix_of_mulVec_eq_smul`, `hasEigenvector_rationalStepMatrix`,
  `hasEigenvalue_rationalStepMatrix`.
* Section 2.3 (lines 80–97): `hasDerivAt_exp_smul_mulVec`, `exp_smul_step_mulVec`,
  `taylorPoly`, `taylorPoly_one`, `taylorPoly_two`, `taylorPoly_three`, `backwardEulerDenom`,
  `crankNicolsonNum`, `crankNicolsonDenom`.
* Section 3 (lines 106–118): `affineStepSeq`, `affineStepSeq_eq_geom_sum`,
  `affineStepSeq_eq_sub_inv_of_isUnit`, `affineStepSeq_eq_pow_sub_steady_of_isUnit`,
  `isUnit_one_sub_of_tendsto_pow_zero`, `mulVec_one_sub_inv_add_eq`,
  `tendsto_affineStepSeq_of_tendsto_pow_zero`, `affineStepSeq_sub_steadyState`.
* Sections 3.1–3.2 and Table 1 (lines 132–141, 352–359): `taylorPoly_five`,
  `taylorPoly_even_pos`, `taylorPoly_odd_strictMono`, `backwardEulerEval`,
  `backwardEulerEval_pos`, `crankNicolsonEval`, `crankNicolsonEval_strictMonoOn`,
  `posDef_one_sub_of_neg_posSemidef`, `isUnit_aeval_backwardEulerDenom`,
  `posDef_one_sub_half_smul_of_neg_posSemidef`, `isUnit_aeval_crankNicolsonDenom`.

## Formalization notes

Formalization note on Appendix Theorem 4 (lines 240–280): the source theorem statement asks for
$B$ to be invertible, whereas the proof sets $A = p(B) q(B)^{-1}$, uses $A q(B) = p(B)$, and
divides by $q(\lambda_B)$. Invertibility of $B$ is neither required nor sufficient for $q(B)$ to
be invertible (e.g., $B = I$ and $q(X) = X - 1$). The theorems here assume
`IsUnit (Polynomial.aeval B q)` directly and deduce `q.eval lam ≠ 0`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2012_14640

/-! ### 1. Eigenpairs of Rational Polynomial Functions of Matrices -/

section RationalEigenpairs

/-- The rational matrix function `p(B) * q(B)⁻¹` associated with polynomials `p, q : Polynomial K`
and a square matrix `B : Matrix n n K`. -/
noncomputable def rationalStepMatrix {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (p q : Polynomial K) (B : Matrix n n K) : Matrix n n K :=
  Polynomial.aeval B p * (Polynomial.aeval B q)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2012_14640.rationalStepMatrix`. -/
theorem rationalStepMatrix_def {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (p q : Polynomial K) (B : Matrix n n K) :
    rationalStepMatrix p q B = Polynomial.aeval B p * (Polynomial.aeval B q)⁻¹ :=
  rfl

/-- Evaluating `Papers.arxiv_2012_14640.rationalStepMatrix` with denominator `1` reduces to
`Polynomial.aeval B p`. -/
@[simp, grind =]
theorem rationalStepMatrix_one_denom {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (p : Polynomial K) (B : Matrix n n K) :
    rationalStepMatrix p 1 B = Polynomial.aeval B p := by
  rw [rationalStepMatrix_def, map_one, inv_one, Matrix.mul_one]

/-- When `Polynomial.aeval B q` is a unit, the numerator and inverse denominator commute:
`rationalStepMatrix p q B = (Polynomial.aeval B q)⁻¹ * Polynomial.aeval B p`. -/
theorem rationalStepMatrix_eq_inv_mul {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {p q : Polynomial K} {B : Matrix n n K} (hq : IsUnit (Polynomial.aeval B q)) :
    rationalStepMatrix p q B = (Polynomial.aeval B q)⁻¹ * Polynomial.aeval B p := by
  have hdet : IsUnit (Polynomial.aeval B q).det := (Matrix.isUnit_iff_isUnit_det _).mp hq
  have hcomm : Polynomial.aeval B p * Polynomial.aeval B q =
      Polynomial.aeval B q * Polynomial.aeval B p := by
    rw [← map_mul, ← map_mul, mul_comm]
  rw [rationalStepMatrix_def]
  calc
    Polynomial.aeval B p * (Polynomial.aeval B q)⁻¹
        = (Polynomial.aeval B q)⁻¹ * Polynomial.aeval B q *
            (Polynomial.aeval B p * (Polynomial.aeval B q)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (Polynomial.aeval B q)⁻¹ * (Polynomial.aeval B q * Polynomial.aeval B p) *
            (Polynomial.aeval B q)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (Polynomial.aeval B q)⁻¹ * (Polynomial.aeval B p * Polynomial.aeval B q) *
            (Polynomial.aeval B q)⁻¹ := by
          rw [hcomm]
    _ = (Polynomial.aeval B q)⁻¹ * Polynomial.aeval B p := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]

/-- If `B *ᵥ x = lam • x`, then for every polynomial `p`, `Polynomial.aeval B p *ᵥ x =
p.eval lam • x`. -/
theorem mulVec_aeval_of_mulVec_eq_smul
    {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {B : Matrix n n K} {lam : K} {x : n → K}
    (hx : B *ᵥ x = lam • x) (p : Polynomial K) :
    Polynomial.aeval B p *ᵥ x = p.eval lam • x := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, Polynomial.eval_C]
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial m a hm =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_smul, hm]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, smul_smul, mul_comm]

/-- If `Polynomial.aeval B q` is invertible and `x ≠ 0` satisfies `B *ᵥ x = lam • x`, then
`q.eval lam ≠ 0`. -/
theorem eval_denom_ne_zero_of_mulVec_eq_smul
    {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {q : Polynomial K} {B : Matrix n n K} {lam : K} {x : n → K}
    (hq : IsUnit (Polynomial.aeval B q)) (hx0 : x ≠ 0) (hx : B *ᵥ x = lam • x) :
    q.eval lam ≠ 0 := by
  intro hq0
  have hmul : Polynomial.aeval B q *ᵥ x = 0 := by
    rw [mulVec_aeval_of_mulVec_eq_smul hx, hq0, zero_smul]
  obtain ⟨u, hu⟩ := hq
  have hx' : x = 0 := by
    calc
      x = (1 : Matrix n n K) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (↑u⁻¹ * ↑u : Matrix n n K) *ᵥ x := by rw [Units.inv_mul]
      _ = (↑u⁻¹ : Matrix n n K) *ᵥ (Polynomial.aeval B q *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, hu]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact hx0 hx'

/-- If `Polynomial.aeval B q` is invertible, `A = Polynomial.aeval B p * (Polynomial.aeval B q)⁻¹`,
and `x ≠ 0` satisfies `B *ᵥ x = lam • x`, then `q.eval lam ≠ 0` and
`A *ᵥ x = (p.eval lam * (q.eval lam)⁻¹) • x`. -/
theorem mulVec_rationalStepMatrix_of_mulVec_eq_smul
    {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {p q : Polynomial K} {A B : Matrix n n K} {lam : K} {x : n → K}
    (hq : IsUnit (Polynomial.aeval B q))
    (hA : A = Polynomial.aeval B p * (Polynomial.aeval B q)⁻¹)
    (hx0 : x ≠ 0) (hx : B *ᵥ x = lam • x) :
    q.eval lam ≠ 0 ∧ A *ᵥ x = (p.eval lam * (q.eval lam)⁻¹) • x := by
  have hqlam : q.eval lam ≠ 0 := eval_denom_ne_zero_of_mulVec_eq_smul hq hx0 hx
  refine ⟨hqlam, ?_⟩
  have hdet : IsUnit (Polynomial.aeval B q).det := (Matrix.isUnit_iff_isUnit_det _).mp hq
  have hAq : A * Polynomial.aeval B q = Polynomial.aeval B p := by
    rw [hA, Matrix.nonsing_inv_mul_cancel_right _ _ hdet]
  have h1 : q.eval lam • (A *ᵥ x) = p.eval lam • x := by
    calc
      q.eval lam • (A *ᵥ x) = A *ᵥ (q.eval lam • x) := (Matrix.mulVec_smul A _ _).symm
      _ = A *ᵥ (Polynomial.aeval B q *ᵥ x) := by rw [mulVec_aeval_of_mulVec_eq_smul hx]
      _ = (A * Polynomial.aeval B q) *ᵥ x := Matrix.mulVec_mulVec x A _
      _ = Polynomial.aeval B p *ᵥ x := by rw [hAq]
      _ = p.eval lam • x := mulVec_aeval_of_mulVec_eq_smul hx p
  calc
    A *ᵥ x = ((q.eval lam)⁻¹ * q.eval lam) • (A *ᵥ x) := by
        rw [inv_mul_cancel₀ hqlam, one_smul]
    _ = (q.eval lam)⁻¹ • (q.eval lam • (A *ᵥ x)) := (smul_smul _ _ _).symm
    _ = (q.eval lam)⁻¹ • (p.eval lam • x) := by rw [h1]
    _ = (p.eval lam * (q.eval lam)⁻¹) • x := by rw [smul_smul, mul_comm]

/-- Specialization of `Papers.arxiv_2012_14640.mulVec_rationalStepMatrix_of_mulVec_eq_smul` to
`rationalStepMatrix p q B`. -/
theorem rationalStepMatrix_mulVec_of_mulVec_eq_smul
    {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {p q : Polynomial K} {B : Matrix n n K} {lam : K} {x : n → K}
    (hq : IsUnit (Polynomial.aeval B q)) (hx0 : x ≠ 0) (hx : B *ᵥ x = lam • x) :
    q.eval lam ≠ 0 ∧
      rationalStepMatrix p q B *ᵥ x = (p.eval lam * (q.eval lam)⁻¹) • x :=
  mulVec_rationalStepMatrix_of_mulVec_eq_smul hq (rationalStepMatrix_def p q B) hx0 hx

/-- Every eigenvector `x` of `B` with eigenvalue `lam` is an eigenvector of
`rationalStepMatrix p q B` with eigenvalue `p.eval lam * (q.eval lam)⁻¹`, provided
`Polynomial.aeval B q` is invertible. -/
theorem hasEigenvector_rationalStepMatrix
    {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {p q : Polynomial K} {B : Matrix n n K} {lam : K} {x : n → K}
    (hq : IsUnit (Polynomial.aeval B q))
    (hx : Module.End.HasEigenvector (Matrix.toLin' B) lam x) :
    Module.End.HasEigenvector (Matrix.toLin' (rationalStepMatrix p q B))
      (p.eval lam * (q.eval lam)⁻¹) x := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hx ⊢
  exact ⟨(rationalStepMatrix_mulVec_of_mulVec_eq_smul hq hx.2 hx.1).2, hx.2⟩

/-- Every eigenvalue `lam` of `B` maps to an eigenvalue `p.eval lam * (q.eval lam)⁻¹` of
`rationalStepMatrix p q B`, provided `Polynomial.aeval B q` is invertible. -/
theorem hasEigenvalue_rationalStepMatrix
    {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {p q : Polynomial K} {B : Matrix n n K} {lam : K}
    (hq : IsUnit (Polynomial.aeval B q))
    (hlam : Module.End.HasEigenvalue (Matrix.toLin' B) lam) :
    Module.End.HasEigenvalue (Matrix.toLin' (rationalStepMatrix p q B))
      (p.eval lam * (q.eval lam)⁻¹) := by
  obtain ⟨x, hx⟩ := hlam.exists_hasEigenvector
  exact Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_rationalStepMatrix hq hx)

end RationalEigenpairs

/-! ### 2. Semi-Discrete Linear ODE and Matrix Exponential Stepping -/

section SemiDiscreteODE

/-- The matrix-exponential trajectory `t ↦ NormedSpace.exp (t • A) *ᵥ u₀` solves the linear ODE
`u'(t) = A *ᵥ u(t)` at every `t : ℝ`. -/
theorem hasDerivAt_exp_smul_mulVec {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (u₀ : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp (s • A) *ᵥ u₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ u₀)) t := by
  open scoped Matrix.Norms.Operator in
  let evalCLM : Matrix (Fin k) (Fin k) ℝ →L[ℝ] (Fin k → ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M *ᵥ u₀
        map_add' := fun M N ↦ Matrix.add_mulVec M N u₀
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M u₀ }
      ‖u₀‖ (fun M ↦ (Matrix.linfty_opNorm_mulVec M u₀).trans_eq (mul_comm _ _))
  open scoped Matrix.Norms.Operator in
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have hcomp := evalCLM.hasFDerivAt.comp_hasDerivAt t hexp
  change HasDerivAt (fun s ↦ NormedSpace.exp (s • A) *ᵥ u₀)
    ((A * NormedSpace.exp (t • A)) *ᵥ u₀) t at hcomp
  rwa [← Matrix.mulVec_mulVec] at hcomp

/-- Time-step semigroup property of the matrix-exponential solution:
`exp ((t + dt) • A) *ᵥ u₀ = exp (dt • A) *ᵥ (exp (t • A) *ᵥ u₀)`. -/
theorem exp_smul_step_mulVec {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (u₀ : Fin k → ℝ) (t dt : ℝ) :
    NormedSpace.exp ((t + dt) • A) *ᵥ u₀ =
      NormedSpace.exp (dt • A) *ᵥ (NormedSpace.exp (t • A) *ᵥ u₀) := by
  have hcomm : Commute (dt • A) (t • A) := ((Commute.refl A).smul_left dt).smul_right t
  rw [add_comm t dt, add_smul, Matrix.exp_add_of_commute _ _ hcomm, Matrix.mulVec_mulVec]

end SemiDiscreteODE

/-! ### 3. Affine Time-Stepping Sequence, Stability, and Steady States -/

section AffineStepping

/-- The affine two-level time-stepping sequence defined by `u₀` at step `0` and
`u_{n+1} = M *ᵥ u_n + B`. -/
def affineStepSeq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (B u₀ : Fin k → ℝ) :
    ℕ → Fin k → ℝ
  | 0 => u₀
  | n + 1 => M *ᵥ affineStepSeq M B u₀ n + B

/-- Definitional recursion characterization of `Papers.arxiv_2012_14640.affineStepSeq`. -/
theorem affineStepSeq_def {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (B u₀ : Fin k → ℝ) :
    affineStepSeq M B u₀ 0 = u₀ ∧
      ∀ n : ℕ, affineStepSeq M B u₀ (n + 1) = M *ᵥ affineStepSeq M B u₀ n + B :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Initial value of `Papers.arxiv_2012_14640.affineStepSeq` at step `0`. -/
@[simp, grind =]
theorem affineStepSeq_zero {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (B u₀ : Fin k → ℝ) :
    affineStepSeq M B u₀ 0 = u₀ :=
  rfl

/-- One-step recurrence of `Papers.arxiv_2012_14640.affineStepSeq`. -/
@[simp, grind =]
theorem affineStepSeq_succ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (B u₀ : Fin k → ℝ) (n : ℕ) :
    affineStepSeq M B u₀ (n + 1) = M *ᵥ affineStepSeq M B u₀ n + B :=
  rfl

/-- Geometric-sum expansion of the affine time-stepping sequence:
`u_n = M ^ n *ᵥ u₀ + (∑ m ∈ Finset.range n, M ^ m) *ᵥ B`. -/
theorem affineStepSeq_eq_geom_sum {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (B u₀ : Fin k → ℝ)
    (n : ℕ) :
    affineStepSeq M B u₀ n = M ^ n *ᵥ u₀ + (∑ m ∈ Finset.range n, M ^ m) *ᵥ B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [affineStepSeq_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← pow_succ', add_assoc]
    congr 1
    have hsum : M * (∑ m ∈ Finset.range n, M ^ m) + 1 = ∑ m ∈ Finset.range (n + 1), M ^ m := by
      rw [Finset.mul_sum, Finset.sum_range_succ']
      simp [pow_succ']
    rw [← hsum, Matrix.add_mulVec, Matrix.one_mulVec]

private lemma isUnit_sub_one_iff_isUnit_one_sub {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    IsUnit (M - 1) ↔ IsUnit (1 - M) := by
  rw [← neg_sub (1 : Matrix (Fin k) (Fin k) ℝ) M]
  exact ⟨fun h ↦ neg_neg (1 - M) ▸ h.neg, IsUnit.neg⟩

private lemma inv_sub_one_eq_neg_inv_one_sub {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsUnit (1 - M)) :
    (M - 1)⁻¹ = -(1 - M)⁻¹ := by
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  refine Matrix.inv_eq_left_inv ?_
  calc
    (-(1 - M)⁻¹) * (M - 1) = (-(1 - M)⁻¹) * (-(1 - M)) := by rw [neg_sub]
    _ = (1 - M)⁻¹ * (1 - M) := neg_mul_neg _ _
    _ = 1 := Matrix.nonsing_inv_mul _ hdet

/-- Closed-form geometric-sum formula when `M - 1` is invertible:
`u_n = M ^ n *ᵥ u₀ + ((M ^ n - 1) * (M - 1)⁻¹) *ᵥ B`. -/
theorem affineStepSeq_eq_sub_inv_of_isUnit {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsUnit (M - 1)) (B u₀ : Fin k → ℝ) (n : ℕ) :
    affineStepSeq M B u₀ n = M ^ n *ᵥ u₀ + ((M ^ n - 1) * (M - 1)⁻¹) *ᵥ B := by
  have hdet : IsUnit (M - 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hgeom : (∑ m ∈ Finset.range n, M ^ m) = (M ^ n - 1) * (M - 1)⁻¹ := by
    calc
      (∑ m ∈ Finset.range n, M ^ m)
          = ((∑ m ∈ Finset.range n, M ^ m) * (M - 1)) * (M - 1)⁻¹ := by
            rw [Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
      _ = (M ^ n - 1) * (M - 1)⁻¹ := by rw [geom_sum_mul M n]
  rw [affineStepSeq_eq_geom_sum, hgeom]

/-- Centered steady-state decomposition when `M - 1` is invertible:
`u_n = M ^ n *ᵥ (u₀ - (1 - M)⁻¹ *ᵥ B) + (1 - M)⁻¹ *ᵥ B`. -/
theorem affineStepSeq_eq_pow_sub_steady_of_isUnit {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsUnit (M - 1)) (B u₀ : Fin k → ℝ) (n : ℕ) :
    affineStepSeq M B u₀ n = M ^ n *ᵥ (u₀ - (1 - M)⁻¹ *ᵥ B) + (1 - M)⁻¹ *ᵥ B := by
  have hM1 : IsUnit (1 - M) := (isUnit_sub_one_iff_isUnit_one_sub M).mp hM
  rw [affineStepSeq_eq_sub_inv_of_isUnit hM, inv_sub_one_eq_neg_inv_one_sub hM1]
  have hterm : ((M ^ n - 1) * (-(1 - M)⁻¹)) *ᵥ B =
      (1 - M)⁻¹ *ᵥ B - M ^ n *ᵥ ((1 - M)⁻¹ *ᵥ B) := by
    rw [mul_neg, ← neg_mul, neg_sub, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hterm, Matrix.mulVec_sub]
  abel

/-- If `M ^ n → 0` as `n → ∞`, then `1 - M` is invertible. -/
theorem isUnit_one_sub_of_tendsto_pow_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : Filter.Tendsto (fun n ↦ M ^ n) Filter.atTop (nhds 0)) : IsUnit (1 - M) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : (1 - M) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hfix : M *ᵥ (x - y) = x - y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  have hpow : ∀ n : ℕ, M ^ n *ᵥ (x - y) = x - y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hfix]
  have hcont : Continuous (fun N : Matrix (Fin k) (Fin k) ℝ ↦ N *ᵥ (x - y)) :=
    continuous_id.matrix_mulVec continuous_const
  have htend : Filter.Tendsto (fun n ↦ M ^ n *ᵥ (x - y)) Filter.atTop (nhds 0) := by
    have h0 := (hcont.tendsto 0).comp hM
    rw [Function.comp_def] at h0
    have hz : (0 : Matrix (Fin k) (Fin k) ℝ) *ᵥ (x - y) = 0 := Matrix.zero_mulVec _
    rwa [hz] at h0
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ x - y) Filter.atTop (nhds 0) :=
    htend.congr hpow
  exact sub_eq_zero.mp (tendsto_const_nhds_iff.mp hconst)

/-- When `1 - M` is invertible, `(1 - M)⁻¹ *ᵥ B` is a fixed point of the affine step
`u ↦ M *ᵥ u + B`. -/
theorem mulVec_one_sub_inv_add_eq {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsUnit (1 - M)) (B : Fin k → ℝ) :
    M *ᵥ ((1 - M)⁻¹ *ᵥ B) + B = (1 - M)⁻¹ *ᵥ B := by
  have hdet : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have h1 : ((1 - M) * (1 - M)⁻¹) *ᵥ B = B := by
    rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec] at h1
  exact (sub_eq_iff_eq_add'.mp h1).symm

/-- If `M ^ n → 0` as `n → ∞`, then `affineStepSeq M B u₀ n` converges to the steady state
`(1 - M)⁻¹ *ᵥ B`. -/
theorem tendsto_affineStepSeq_of_tendsto_pow_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : Filter.Tendsto (fun n ↦ M ^ n) Filter.atTop (nhds 0)) (B u₀ : Fin k → ℝ) :
    Filter.Tendsto (fun n ↦ affineStepSeq M B u₀ n) Filter.atTop (nhds ((1 - M)⁻¹ *ᵥ B)) := by
  have h1 : IsUnit (1 - M) := isUnit_one_sub_of_tendsto_pow_zero hM
  have hMsub : IsUnit (M - 1) := (isUnit_sub_one_iff_isUnit_one_sub M).mpr h1
  have hfun : (fun n ↦ affineStepSeq M B u₀ n) =
      fun n ↦ M ^ n *ᵥ (u₀ - (1 - M)⁻¹ *ᵥ B) + (1 - M)⁻¹ *ᵥ B := by
    ext n i
    exact congrFun (affineStepSeq_eq_pow_sub_steady_of_isUnit hMsub B u₀ n) i
  rw [hfun]
  have hcont : Continuous (fun N : Matrix (Fin k) (Fin k) ℝ ↦
      N *ᵥ (u₀ - (1 - M)⁻¹ *ᵥ B) + (1 - M)⁻¹ *ᵥ B) :=
    (continuous_id.matrix_mulVec continuous_const).add continuous_const
  have htend := (hcont.tendsto 0).comp hM
  rw [Function.comp_def] at htend
  have hz : (0 : Matrix (Fin k) (Fin k) ℝ) *ᵥ (u₀ - (1 - M)⁻¹ *ᵥ B) + (1 - M)⁻¹ *ᵥ B =
      (1 - M)⁻¹ *ᵥ B := by
    rw [Matrix.zero_mulVec, zero_add]
  rwa [hz] at htend

/-- Subtracting any steady state `uBar` satisfying `M *ᵥ uBar + B = uBar` reduces the affine
iteration error to `M ^ n *ᵥ (u₀ - uBar)`. -/
theorem affineStepSeq_sub_steadyState {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {B u₀ uBar : Fin k → ℝ} (hu : M *ᵥ uBar + B = uBar) (n : ℕ) :
    affineStepSeq M B u₀ n - uBar = M ^ n *ᵥ (u₀ - uBar) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [affineStepSeq_succ, pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    calc
      M *ᵥ affineStepSeq M B u₀ n + B - uBar
          = (M *ᵥ affineStepSeq M B u₀ n + B) - (M *ᵥ uBar + B) := by rw [hu]
      _ = M *ᵥ affineStepSeq M B u₀ n - M *ᵥ uBar := add_sub_add_right_eq_sub _ _ _
      _ = M *ᵥ (affineStepSeq M B u₀ n - uBar) := (Matrix.mulVec_sub M _ _).symm

end AffineStepping

/-! ### 4. Taylor–RK Polynomials, Rational Evaluators, and Implicit Denominators -/

section TaylorAndRationalSchemes

/-- Truncated Taylor polynomial `T_d(X) = ∑_{m=0}^d (m!)⁻¹ X^m` representing the `d`-stage
explicit Taylor / Runge–Kutta amplification symbol. -/
noncomputable def taylorPoly (d : ℕ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range (d + 1), Polynomial.C ((m.factorial : ℝ)⁻¹) * Polynomial.X ^ m

/-- Definitional unfolding of `Papers.arxiv_2012_14640.taylorPoly`. -/
theorem taylorPoly_def (d : ℕ) :
    taylorPoly d =
      ∑ m ∈ Finset.range (d + 1), Polynomial.C ((m.factorial : ℝ)⁻¹) * Polynomial.X ^ m :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_14640.taylorPoly`. -/
theorem taylorPoly_eval (d : ℕ) (x : ℝ) :
    (taylorPoly d).eval x = ∑ m ∈ Finset.range (d + 1), (m.factorial : ℝ)⁻¹ * x ^ m := by
  rw [taylorPoly_def, Polynomial.eval_finsetSum]
  simp

/-- Degree-`0` Taylor polynomial equals `1`. -/
@[simp, grind =]
theorem taylorPoly_zero : taylorPoly 0 = 1 := by
  simp [taylorPoly_def]

/-- Recurrence relation `taylorPoly (d + 1) = taylorPoly d + C (((d + 1)!)⁻¹) * X ^ (d + 1)`. -/
theorem taylorPoly_succ (d : ℕ) :
    taylorPoly (d + 1) =
      taylorPoly d + Polynomial.C (((d + 1).factorial : ℝ)⁻¹) * Polynomial.X ^ (d + 1) := by
  rw [taylorPoly_def, Finset.sum_range_succ, taylorPoly_def]

/-- Degree-`1` Taylor polynomial (Forward Euler): `1 + X`. -/
theorem taylorPoly_one : taylorPoly 1 = 1 + Polynomial.X := by
  rw [taylorPoly_succ, taylorPoly_zero]
  norm_num

/-- Degree-`2` Taylor polynomial (2-stage RK2): `1 + X + C (1 / 2) * X ^ 2`. -/
theorem taylorPoly_two :
    taylorPoly 2 = 1 + Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2 := by
  rw [taylorPoly_succ, taylorPoly_one]
  norm_num

/-- Degree-`3` Taylor polynomial (3-stage RK3): `1 + X + C (1 / 2) * X ^ 2 + C (1 / 6) * X ^ 3`. -/
theorem taylorPoly_three :
    taylorPoly 3 =
      1 + Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 6) * Polynomial.X ^ 3 := by
  rw [taylorPoly_succ, taylorPoly_two]
  norm_num [Nat.factorial]

/-- Degree-`5` Taylor polynomial (5-stage RK5). -/
theorem taylorPoly_five :
    taylorPoly 5 =
      1 + Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 6) * Polynomial.X ^ 3 + Polynomial.C (1 / 24) * Polynomial.X ^ 4 +
        Polynomial.C (1 / 120) * Polynomial.X ^ 5 := by
  have h4 : taylorPoly 4 =
      1 + Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 6) * Polynomial.X ^ 3 + Polynomial.C (1 / 24) * Polynomial.X ^ 4 := by
    rw [taylorPoly_succ, taylorPoly_three]
    norm_num [Nat.factorial]
  rw [taylorPoly_succ, h4]
  norm_num [Nat.factorial]

/-- Every Taylor–RK polynomial evaluates to `1` at `0`. -/
@[simp, grind =]
theorem taylorPoly_eval_zero (d : ℕ) : (taylorPoly d).eval 0 = 1 := by
  rw [taylorPoly_eval, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    simp [zero_pow hm0]
  · simp

/-- Formal derivative of `taylorPoly (d + 1)` equals `taylorPoly d`. -/
theorem derivative_taylorPoly_succ (d : ℕ) :
    Polynomial.derivative (taylorPoly (d + 1)) = taylorPoly d := by
  rw [taylorPoly_def, map_sum, Finset.sum_range_succ', taylorPoly_def]
  simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow_succ, ← mul_assoc, ← map_mul]
  have hfac : ((m + 1).factorial : ℝ)⁻¹ * ((m : ℝ) + 1) = (m.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [hfac]

private lemma coeff_taylorPoly (d i : ℕ) :
    (taylorPoly d).coeff i = if i ≤ d then (i.factorial : ℝ)⁻¹ else 0 := by
  rw [taylorPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  have hsum : (∑ x ∈ Finset.range (d + 1), if i = x then (x.factorial : ℝ)⁻¹ else 0) =
      ∑ x ∈ Finset.range (d + 1), if x = i then (x.factorial : ℝ)⁻¹ else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by simp only [eq_comm]
  rw [hsum, Finset.sum_ite_eq']
  simp

private lemma taylorPoly_natDegree (d : ℕ) : (taylorPoly d).natDegree = d := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    rw [coeff_taylorPoly]
    simp [not_le.mpr hi]
  · rw [coeff_taylorPoly]
    simp [Nat.factorial_ne_zero]

private lemma taylorPoly_leadingCoeff (d : ℕ) :
    (taylorPoly d).leadingCoeff = (d.factorial : ℝ)⁻¹ := by
  rw [Polynomial.leadingCoeff, taylorPoly_natDegree, coeff_taylorPoly]
  simp

private lemma exists_root_taylorPoly_odd (m : ℕ) :
    ∃ c : ℝ, (taylorPoly (2 * m + 1)).eval c = 0 := by
  let P := taylorPoly (2 * m + 1)
  let Q := P.comp (-Polynomial.X)
  have hPdeg : P.natDegree = 2 * m + 1 := taylorPoly_natDegree (2 * m + 1)
  have hQdeg_nat : Q.natDegree = 2 * m + 1 := by
    dsimp [Q]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one,
      hPdeg]
  have hQdeg_pos : 0 < Q.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, hQdeg_nat]
    omega
  have hQlead : Q.leadingCoeff ≤ 0 := by
    dsimp [Q]
    rw [Polynomial.leadingCoeff_comp (by simp), Polynomial.leadingCoeff_neg,
      Polynomial.leadingCoeff_X, hPdeg, taylorPoly_leadingCoeff]
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hpow, mul_neg_one, neg_nonpos]
    positivity
  have htend : Filter.Tendsto (fun x ↦ Q.eval x) Filter.atTop Filter.atBot :=
    Q.tendsto_atBot_of_leadingCoeff_nonpos hQdeg_pos hQlead
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (Filter.Iio_mem_atBot 0))
  let a := -(max N 1)
  have ha_neg : a < 0 := by
    have : 1 ≤ max N 1 := le_max_right N 1
    linarith
  have ha_eval : P.eval a < 0 := by
    have hQa : Q.eval (max N 1) < 0 := hN (max N 1) (le_max_left N 1)
    simpa [Q, a] using hQa
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (P.eval a) (P.eval 0) :=
    ⟨ha_eval.le, by simp [P]⟩
  obtain ⟨c, _, hc⟩ :=
    intermediate_value_Icc ha_neg.le P.differentiable.continuous.continuousOn hzero_mem
  exact ⟨c, hc⟩

private lemma taylorPoly_even_pos_and_odd_strictMono (m : ℕ) :
    (∀ x : ℝ, 0 < (taylorPoly (2 * m)).eval x) ∧
      StrictMono (fun x : ℝ ↦ (taylorPoly (2 * m + 1)).eval x) := by
  induction m with
  | zero =>
    constructor
    · intro x
      simp
    · intro x y hxy
      simpa [taylorPoly_one] using hxy
  | succ m ih =>
    obtain ⟨_, hmono_m⟩ := ih
    have heven_succ : ∀ x : ℝ, 0 < (taylorPoly (2 * (m + 1))).eval x := by
      obtain ⟨c, hc⟩ := exists_root_taylorPoly_odd m
      have hc_ne : c ≠ 0 := by
        intro h0
        rw [h0, taylorPoly_eval_zero] at hc
        exact one_ne_zero hc
      let f : ℝ → ℝ := fun x ↦ (taylorPoly (2 * m + 2)).eval x
      have hf_deriv : ∀ x : ℝ, deriv f x = (taylorPoly (2 * m + 1)).eval x := fun x ↦ by
        have hd := (taylorPoly (2 * m + 2)).hasDerivAt x
        rw [derivative_taylorPoly_succ (2 * m + 1)] at hd
        exact hd.deriv
      have hf_anti : AntitoneOn f (Set.Iic c) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic c)
          (taylorPoly (2 * m + 2)).differentiable.continuous.continuousOn
          (taylorPoly (2 * m + 2)).differentiable.differentiableOn fun x hx ↦ ?_
        rw [hf_deriv x, ← hc]
        exact hmono_m.monotone (Set.mem_Iic.mp (interior_subset hx))
      have hf_mono : MonotoneOn f (Set.Ici c) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici c)
          (taylorPoly (2 * m + 2)).differentiable.continuous.continuousOn
          (taylorPoly (2 * m + 2)).differentiable.differentiableOn fun x hx ↦ ?_
        rw [hf_deriv x, ← hc]
        exact hmono_m.monotone (Set.mem_Ici.mp (interior_subset hx))
      have hmin : ∀ x : ℝ, f c ≤ f x := fun x ↦ by
        rcases le_total x c with hxc | hcx
        · exact hf_anti hxc le_rfl hxc
        · exact hf_mono le_rfl hcx hcx
      have hfc_pos : 0 < f c := by
        dsimp [f]
        rw [taylorPoly_succ (2 * m + 1), Polynomial.eval_add, hc, zero_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hsq : c ^ (2 * m + 2) = (c ^ (m + 1)) ^ 2 := by ring
        rw [hsq]
        have hcpow : c ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hc_ne
        exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
          (sq_pos_of_ne_zero hcpow)
      intro x
      have h2 : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [h2]
      exact hfc_pos.trans_le (hmin x)
    refine ⟨heven_succ, ?_⟩
    refine strictMono_of_hasDerivAt_pos (f' := fun x ↦ (taylorPoly (2 * (m + 1))).eval x)
      (fun x ↦ ?_) heven_succ
    have hd := (taylorPoly (2 * (m + 1) + 1)).hasDerivAt x
    rwa [derivative_taylorPoly_succ (2 * (m + 1))] at hd

/-- Every even-order Taylor–RK polynomial is strictly positive on all of `ℝ`:
`0 < (taylorPoly (2 * m)).eval x`. -/
theorem taylorPoly_even_pos (m : ℕ) (x : ℝ) : 0 < (taylorPoly (2 * m)).eval x :=
  (taylorPoly_even_pos_and_odd_strictMono m).1 x

/-- Every odd-order Taylor–RK polynomial is strictly increasing on `ℝ`. -/
theorem taylorPoly_odd_strictMono (m : ℕ) :
    StrictMono (fun x ↦ (taylorPoly (2 * m + 1)).eval x) :=
  (taylorPoly_even_pos_and_odd_strictMono m).2

/-- Denominator polynomial `1 - X` of the implicit Backward Euler scheme. -/
noncomputable def backwardEulerDenom : Polynomial ℝ :=
  1 - Polynomial.X

/-- Definitional unfolding of `Papers.arxiv_2012_14640.backwardEulerDenom`. -/
theorem backwardEulerDenom_def : backwardEulerDenom = 1 - Polynomial.X :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_14640.backwardEulerDenom`. -/
@[simp, grind =]
theorem backwardEulerDenom_eval (x : ℝ) : backwardEulerDenom.eval x = 1 - x := by
  simp [backwardEulerDenom_def]

/-- Scalar amplification factor `(1 - x)⁻¹` of the Backward Euler scheme. -/
noncomputable def backwardEulerEval (x : ℝ) : ℝ :=
  (1 - x)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2012_14640.backwardEulerEval`. -/
theorem backwardEulerEval_def (x : ℝ) : backwardEulerEval x = (1 - x)⁻¹ :=
  rfl

/-- For `x ≤ 0`, the Backward Euler amplification factor is strictly positive. -/
theorem backwardEulerEval_pos {x : ℝ} (hx : x ≤ 0) : 0 < backwardEulerEval x := by
  rw [backwardEulerEval_def, inv_pos]
  linarith

/-- Numerator polynomial `1 + (1 / 2) * X` of the Crank–Nicolson scheme. -/
noncomputable def crankNicolsonNum : Polynomial ℝ :=
  1 + Polynomial.C (1 / 2) * Polynomial.X

/-- Definitional unfolding of `Papers.arxiv_2012_14640.crankNicolsonNum`. -/
theorem crankNicolsonNum_def :
    crankNicolsonNum = 1 + Polynomial.C (1 / 2) * Polynomial.X :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_14640.crankNicolsonNum`. -/
@[simp, grind =]
theorem crankNicolsonNum_eval (x : ℝ) : crankNicolsonNum.eval x = 1 + x / 2 := by
  simp only [crankNicolsonNum_def, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Denominator polynomial `1 - (1 / 2) * X` of the Crank–Nicolson scheme. -/
noncomputable def crankNicolsonDenom : Polynomial ℝ :=
  1 - Polynomial.C (1 / 2) * Polynomial.X

/-- Definitional unfolding of `Papers.arxiv_2012_14640.crankNicolsonDenom`. -/
theorem crankNicolsonDenom_def :
    crankNicolsonDenom = 1 - Polynomial.C (1 / 2) * Polynomial.X :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_14640.crankNicolsonDenom`. -/
@[simp, grind =]
theorem crankNicolsonDenom_eval (x : ℝ) : crankNicolsonDenom.eval x = 1 - x / 2 := by
  simp only [crankNicolsonDenom_def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Scalar amplification factor `(1 + x / 2) / (1 - x / 2)` of the Crank–Nicolson scheme. -/
noncomputable def crankNicolsonEval (x : ℝ) : ℝ :=
  (1 + x / 2) / (1 - x / 2)

/-- Definitional unfolding of `Papers.arxiv_2012_14640.crankNicolsonEval`. -/
theorem crankNicolsonEval_def (x : ℝ) :
    crankNicolsonEval x = (1 + x / 2) / (1 - x / 2) :=
  rfl

/-- Relation between `crankNicolsonEval` and the polynomial numerator/denominator evaluation. -/
theorem crankNicolsonEval_eq_eval_mul_inv (x : ℝ) :
    crankNicolsonEval x = crankNicolsonNum.eval x * (crankNicolsonDenom.eval x)⁻¹ := by
  rw [crankNicolsonEval_def, div_eq_mul_inv, crankNicolsonNum_eval, crankNicolsonDenom_eval]

/-- The Crank–Nicolson scalar amplification factor `(1 + x / 2) / (1 - x / 2)` is strictly
increasing on `Set.Iio 2`. -/
theorem crankNicolsonEval_strictMonoOn : StrictMonoOn crankNicolsonEval (Set.Iio 2) := by
  intro x hx y hy hxy
  rw [Set.mem_Iio] at hx hy
  have hxpos : 0 < 1 - x / 2 := by linarith
  have hypos : 0 < 1 - y / 2 := by linarith
  rw [crankNicolsonEval_def, crankNicolsonEval_def, div_lt_div_iff₀ hxpos hypos]
  nlinarith

/-- If `-B` is positive semidefinite, then `1 - B` is positive definite. -/
theorem posDef_one_sub_of_neg_posSemidef {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : (-B).PosSemidef) : (1 - B).PosDef := by
  rw [sub_eq_add_neg]
  exact Matrix.PosDef.one.add_posSemidef hB

/-- If `-B` is positive semidefinite, then the Backward Euler denominator
`Polynomial.aeval B backwardEulerDenom = 1 - B` is invertible. -/
theorem isUnit_aeval_backwardEulerDenom {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : (-B).PosSemidef) : IsUnit (Polynomial.aeval B backwardEulerDenom) := by
  have hpd : (1 - B).PosDef := posDef_one_sub_of_neg_posSemidef hB
  rw [backwardEulerDenom_def, map_sub, map_one, Polynomial.aeval_X]
  exact hpd.isUnit

/-- If `-B` is positive semidefinite, then `1 - (1 / 2 : ℝ) • B` is positive definite. -/
theorem posDef_one_sub_half_smul_of_neg_posSemidef {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : (-B).PosSemidef) : (1 - (1 / 2 : ℝ) • B).PosDef := by
  rw [sub_eq_add_neg, ← smul_neg]
  exact Matrix.PosDef.one.add_posSemidef (hB.smul (by norm_num))

/-- If `-B` is positive semidefinite, then the Crank–Nicolson denominator
`Polynomial.aeval B crankNicolsonDenom = 1 - (1 / 2 : ℝ) • B` is invertible. -/
theorem isUnit_aeval_crankNicolsonDenom {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : (-B).PosSemidef) : IsUnit (Polynomial.aeval B crankNicolsonDenom) := by
  have hpd : (1 - (1 / 2 : ℝ) • B).PosDef := posDef_one_sub_half_smul_of_neg_posSemidef hB
  have haeval : Polynomial.aeval B crankNicolsonDenom = 1 - (1 / 2 : ℝ) • B := by
    rw [crankNicolsonDenom_def, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [haeval]
  exact hpd.isUnit

end TaylorAndRationalSchemes

/-! ### 5. Non-Vacuity Witness on the 2 × 2 Discrete Dirichlet Laplacian -/

section Witness

/-- Concrete `k = 2` non-vacuity witness: the discrete 1D Dirichlet Laplacian `T₀` has `-T₀`
positive semidefinite, invertible Backward Euler and Crank–Nicolson denominators, and maps
eigenpair `(-1, (1, 1))` to the Crank–Nicolson eigenpair `(1 / 3, (1, 1))`. -/
theorem exists_dirichletLaplacianTwo_crankNicolson_witness :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      x ≠ 0 ∧ (-B).PosSemidef ∧
        IsUnit (Polynomial.aeval B backwardEulerDenom) ∧
        IsUnit (Polynomial.aeval B crankNicolsonDenom) ∧
        rationalStepMatrix crankNicolsonNum crankNicolsonDenom B *ᵥ x =
          crankNicolsonEval (-1) • x := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (-2 : ℝ) else 1
  let x : Fin 2 → ℝ := fun _ ↦ 1
  have hpsd : (-B).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun y ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [B]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, B, Matrix.neg_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have hid : y 0 * (-(-2 * y 0 + 1 * y 1)) + y 1 * (-(1 * y 0 + -2 * y 1)) =
          y 0 ^ 2 + (y 0 - y 1) ^ 2 + y 1 ^ 2 := by ring
      linarith [sq_nonneg (y 0), sq_nonneg (y 0 - y 1), sq_nonneg (y 1)]
  have hbe : IsUnit (Polynomial.aeval B backwardEulerDenom) :=
    isUnit_aeval_backwardEulerDenom hpsd
  have hcn : IsUnit (Polynomial.aeval B crankNicolsonDenom) :=
    isUnit_aeval_crankNicolsonDenom hpsd
  have heig : B *ᵥ x = (-1 : ℝ) • x := by
    ext i
    fin_cases i <;> simp [B, x, Matrix.mulVec, dotProduct] <;> norm_num
  have hx0 : x ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num [x] at this
  have hstep := (rationalStepMatrix_mulVec_of_mulVec_eq_smul (p := crankNicolsonNum)
    hcn hx0 heig).2
  rw [← crankNicolsonEval_eq_eval_mul_inv] at hstep
  exact ⟨B, x, hx0, hpsd, hbe, hcn, hstep⟩

end Witness

end Papers.arxiv_2012_14640
