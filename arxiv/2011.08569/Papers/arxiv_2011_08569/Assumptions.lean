module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Meng and Xiuxian Li, "Aug-PDG: Linear Convergence of Convex Optimization with Inequality
Constraints", arXiv:2011.08569 (v1), https://arxiv.org/abs/2011.08569. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_08569.AugmentedLagrangian
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Assumptions, Constraint Jacobians, Lyapunov Matrix, and Stepsize Parameters

Formalization of Assumptions 1–3, active-constraint Jacobian spectral bounds, the quadratic
gradient growth condition, the coupled quadratic Lyapunov matrix `Q_δ`, and the repaired
stepsize and linear-rate parameters for the discrete-time `Aug-PDG` theorem:

1. **Assumption 1 (repaired optimal-solution LICQ, Jacobian, and `κ`)**:
   `Papers.arxiv_2011_08569.HasActiveLICQ`, `Papers.arxiv_2011_08569.jacobianMat`,
   `Papers.arxiv_2011_08569.activeJacobianMat`, `Papers.arxiv_2011_08569.kappaParam`,
   `Papers.arxiv_2011_08569.kappaParam_pos`,
   `Papers.arxiv_2011_08569.existsUnique_kktMultiplier`, and
   `Papers.arxiv_2011_08569.unique_optimal_of_isKKT_of_quadGrowth`.
2. **Assumption 2 (quadratic gradient growth)**: `Papers.arxiv_2011_08569.HasQuadraticGradGrowth`
   and `Papers.arxiv_2011_08569.hasQuadraticGradGrowth_of_strongConvexOn`.
3. **Assumption 3 (smoothness, bounded constraint gradients, bounds (11)–(12))**:
   `Papers.arxiv_2011_08569.lgParam`, `Papers.arxiv_2011_08569.bgParam`,
   `Papers.arxiv_2011_08569.l2_opNorm_jacobianMat_le`,
   `Papers.arxiv_2011_08569.norm_g_sub_le`, and
   `Papers.arxiv_2011_08569.kappaParam_le_bgParam_sq`.
4. **Lyapunov matrix `Q_δ` and repaired parameters**: `Papers.arxiv_2011_08569.lyapunovMat`,
   `Papers.arxiv_2011_08569.posDef_lyapunovMat`, `Papers.arxiv_2011_08569.condQDelta`,
   `Papers.arxiv_2011_08569.tendsto_condQDelta_zero`, repaired parameters (`piStarVal`,
   `theta1Tilde`, `paramA1`–`paramA5`, `paramB1`, `paramB2`, `rateC1`–`rateC3`), `ValidDelta`,
   `ValidAlpha`, positivity of `rateC1`, `rateC2`, `rateC3`, and parameter existence
   `exists_validDelta_validAlpha`.

## Main declarations

- `Papers.arxiv_2011_08569.HasActiveLICQ`, `Papers.arxiv_2011_08569.hasActiveLICQ_iff_hasLICQ`,
  `Papers.arxiv_2011_08569.jacobianMat`, `Papers.arxiv_2011_08569.activeJacobianMat`,
  `Papers.arxiv_2011_08569.posDef_activeGram`, `Papers.arxiv_2011_08569.kappaParam`,
  `Papers.arxiv_2011_08569.kappaParam_pos`,
  `Papers.arxiv_2011_08569.existsUnique_kktMultiplier`,
  `Papers.arxiv_2011_08569.unique_optimal_of_isKKT_of_quadGrowth`.
- `Papers.arxiv_2011_08569.HasQuadraticGradGrowth`,
  `Papers.arxiv_2011_08569.hasQuadraticGradGrowth_of_strongConvexOn`.
- `Papers.arxiv_2011_08569.lgParam`, `Papers.arxiv_2011_08569.bgParam`,
  `Papers.arxiv_2011_08569.l2_opNorm_jacobianMat_le`, `Papers.arxiv_2011_08569.norm_g_sub_le`,
  `Papers.arxiv_2011_08569.kappaParam_le_bgParam_sq`.
- `Papers.arxiv_2011_08569.lyapunovMat`, `Papers.arxiv_2011_08569.posDef_lyapunovMat`,
  `Papers.arxiv_2011_08569.condQDelta`, `Papers.arxiv_2011_08569.one_le_condQDelta`,
  `Papers.arxiv_2011_08569.condQDelta_le`, `Papers.arxiv_2011_08569.tendsto_condQDelta_zero`,
  `Papers.arxiv_2011_08569.piStarVal`, `Papers.arxiv_2011_08569.theta1Tilde`,
  `Papers.arxiv_2011_08569.paramA1`, `Papers.arxiv_2011_08569.paramA2`,
  `Papers.arxiv_2011_08569.paramA3`, `Papers.arxiv_2011_08569.paramA4`,
  `Papers.arxiv_2011_08569.paramA5`, `Papers.arxiv_2011_08569.paramB1`,
  `Papers.arxiv_2011_08569.paramB2`, `Papers.arxiv_2011_08569.rateC1`,
  `Papers.arxiv_2011_08569.rateC2`, `Papers.arxiv_2011_08569.rateC3`,
  `Papers.arxiv_2011_08569.ValidDelta`, `Papers.arxiv_2011_08569.ValidAlpha`,
  `Papers.arxiv_2011_08569.rateC1_pos`, `Papers.arxiv_2011_08569.rateC2_pos`,
  `Papers.arxiv_2011_08569.rateC3_pos`, `Papers.arxiv_2011_08569.rate_min_lt_one`,
  `Papers.arxiv_2011_08569.exists_validDelta_validAlpha`.

## Source correspondence

Anchored to `Linear_Convergence_Nonlinear_Constriants.tex` (`arXiv:2011.08569v1`):

- Section 3.1, Assumption 1 & equation (9): `HasActiveLICQ`, `jacobianMat`,
  `activeJacobianMat`, `kappaParam`, `existsUnique_kktMultiplier`,
  `unique_optimal_of_isKKT_of_quadGrowth`.
- Section 3.1, Assumption 2 & equation (10): `HasQuadraticGradGrowth`,
  `hasQuadraticGradGrowth_of_strongConvexOn`.
- Section 3.1, Assumption 3 & equations (11)–(12): `lgParam`, `bgParam`,
  `l2_opNorm_jacobianMat_le`, `norm_g_sub_le`.
- Section 3.1–3.2, Theorem 1 (equations (13)–(16)) & Lyapunov matrix `Q_δ` (equation (18)):
  `lyapunovMat`, `condQDelta`, `piStarVal`, `theta1Tilde`, `paramA1`–`paramA5`, `paramB1`,
  `paramB2`, `rateC1`–`rateC3`, `ValidDelta`, `ValidAlpha`, `exists_validDelta_validAlpha`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details:
- Assumption 1: repaired from "unique feasible solution $x^*$" to unique optimal solution $x^*$
  (proved automatic from KKT optimality, convex constraints, and Assumption 2 in
  `unique_optimal_of_isKKT_of_quadGrowth`).
- Theorem 1 parameters: `paramA1` uses `2 * l ^ 2 + 4 * θ₁ ^ 2` (matching proof equation (28)),
  `ValidAlpha` uses `2 * (μ - a3 * δ) / (b1 + 2 * a4 * δ)` so `rateC1` is positive, `ValidDelta`
  and `rateC3` use `B_g ^ 2` in place of `L_g ^ 2`, `rateC3` includes
  `-1 / 2 * α * δ * B_g ^ 2 * (1 - π*)`, and `theta1Tilde` includes `L_g * √C * d₀` for the
  nonlinear gradient-difference bound (equation (38)).
-/

@[expose] public section

noncomputable section

open Filter Matrix Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2011_08569

/-! ### 1. Assumption 1: Active LICQ, Jacobians, `κ`, and KKT Uniqueness -/

section AssumptionOne

variable {n m : ℕ}

/-- Linear Independence Constraint Qualification (LICQ) at `x`: the active constraint gradients
`{∇ g_i(x) | g_i(x) = 0}` are linearly independent in `EuclideanSpace ℝ (Fin n)`. -/
def HasActiveLICQ (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ (fun i : {i : Fin m // g i x = 0} ↦ ∇ (g i.1) x)

/-- Definitional unfolding of `Papers.arxiv_2011_08569.HasActiveLICQ`. -/
theorem hasActiveLICQ_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasActiveLICQ g x =
      LinearIndependent ℝ (fun i : {i : Fin m // g i x = 0} ↦ ∇ (g i.1) x) := rfl

@[simp, grind =] theorem hasActiveLICQ_iff (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasActiveLICQ g x ↔
      LinearIndependent ℝ (fun i : {i : Fin m // g i x = 0} ↦ ∇ (g i.1) x) := Iff.rfl

private lemma gradient_neg_at {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ -h y) x = -∇ h x := by
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ (-h) x) =
    -((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ h x))
  rw [fderiv_neg, map_neg]

/-- Bridge between `HasActiveLICQ` and `Optimization.NonlinearProgram.HasLICQ`. -/
theorem hasActiveLICQ_iff_hasLICQ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasActiveLICQ g x ↔ (toNonlinearProgram f g).HasLICQ x := by
  rw [hasActiveLICQ_iff, (toNonlinearProgram f g).hasLICQ_iff_gradient x]
  let e : {j : Fin m // (toNonlinearProgram f g).ineqCon j x = 0} ≃
      Empty ⊕ {j : Fin m // (toNonlinearProgram f g).ineqCon j x = 0} :=
    (Equiv.emptySum Empty {j : Fin m // (toNonlinearProgram f g).ineqCon j x = 0}).symm
  let eSub : {i : Fin m // g i x = 0} ≃
      {j : Fin m // (toNonlinearProgram f g).ineqCon j x = 0} :=
    Equiv.subtypeEquivRight fun i ↦ by simp [toNonlinearProgram_ineqCon]
  constructor
  · intro h
    have hneg : LinearIndependent ℝ (fun i : {i : Fin m // g i x = 0} ↦ -(∇ (g i.1) x)) :=
      h.neg
    have hcomp : Sum.elim (fun i : Empty ↦ ∇ ((toNonlinearProgram f g).eqCon i) x)
        (fun j : {j : Fin m // (toNonlinearProgram f g).ineqCon j x = 0} ↦
          ∇ ((toNonlinearProgram f g).ineqCon j.1) x) =
        (fun i : {i : Fin m // g i x = 0} ↦ -(∇ (g i.1) x)) ∘ eSub.symm ∘ e.symm := by
      funext k
      rcases k with (i | j)
      · exact i.elim
      · have hcon : (toNonlinearProgram f g).ineqCon j.1 = fun y ↦ -g j.1 y := rfl
        simp only [Sum.elim_inr, Function.comp_apply, e, eSub, Equiv.symm_symm,
          Equiv.emptySum_apply_inr, Equiv.subtypeEquivRight_symm_apply]
        rw [hcon]
        exact gradient_neg_at (g j.1) x
    rw [hcomp]
    exact hneg.comp _ (eSub.symm.injective.comp e.symm.injective)
  · intro h
    have hcomp : (fun i : {i : Fin m // g i x = 0} ↦ -(∇ (g i.1) x)) =
        Sum.elim (fun i : Empty ↦ ∇ ((toNonlinearProgram f g).eqCon i) x)
          (fun j : {j : Fin m // (toNonlinearProgram f g).ineqCon j x = 0} ↦
            ∇ ((toNonlinearProgram f g).ineqCon j.1) x) ∘ e ∘ eSub := by
      funext i
      have hcon : (toNonlinearProgram f g).ineqCon i.1 = fun y ↦ -g i.1 y := rfl
      simp only [Function.comp_apply, e, eSub, Equiv.emptySum_symm_apply,
        Equiv.subtypeEquivRight_apply, Sum.elim_inr]
      rw [hcon]
      exact (gradient_neg_at (g i.1) x).symm
    have hneg : LinearIndependent ℝ (fun i : {i : Fin m // g i x = 0} ↦ -(∇ (g i.1) x)) := by
      rw [hcomp]
      exact h.comp _ (e.injective.comp eSub.injective)
    have hpos := hneg.neg
    have heq : (-fun i : {i : Fin m // g i x = 0} ↦ -(∇ (g i.1) x)) =
        fun i : {i : Fin m // g i x = 0} ↦ ∇ (g i.1) x := by
      funext i; simp
    rwa [heq] at hpos

/-- Jacobian matrix `J` of `g` at `x`, whose `i`-th row is `∇ g_i(x)`. -/
def jacobianMat (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (∇ (g i) x) j

/-- Definitional unfolding of `Papers.arxiv_2011_08569.jacobianMat`. -/
theorem jacobianMat_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMat g x = Matrix.of fun i j ↦ (∇ (g i) x) j := rfl

@[simp, grind =] theorem jacobianMat_apply (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    jacobianMat g x i j = (∇ (g i) x) j := rfl

/-- Action of `jacobianMat g x` on a vector `v`: `(J *ᵥ v) i = ⟪∇ (g i) x, v⟫_ℝ`. -/
theorem jacobianMat_mulVec_apply (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (jacobianMat g x *ᵥ v.ofLp) i = ⟪∇ (g i) x, v⟫_ℝ := by
  rw [mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [jacobianMat_apply, mul_comm]

/-- Action of `(jacobianMat g x)ᵀ` on `u`: `(Jᵀ *ᵥ u) = ∑ i, u i • ∇ (g i) x`. -/
theorem jacobianMat_transpose_mulVec (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 ((jacobianMat g x)ᵀ *ᵥ u.ofLp) = ∑ i : Fin m, u i • ∇ (g i) x := by
  ext j
  simp only [mulVec, transpose_apply, jacobianMat_apply, dotProduct, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Active-constraint Jacobian matrix `J_I` of `g` at `x`, restricted to rows in
`activeSet g x`. -/
def activeJacobianMat (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix {i : Fin m // g i x = 0} (Fin n) ℝ :=
  Matrix.of fun i j ↦ (∇ (g i.1) x) j

/-- Definitional unfolding of `Papers.arxiv_2011_08569.activeJacobianMat`. -/
theorem activeJacobianMat_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeJacobianMat g x = Matrix.of fun i j ↦ (∇ (g i.1) x) j := rfl

@[simp, grind =] theorem activeJacobianMat_apply (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : {i : Fin m // g i x = 0}) (j : Fin n) :
    activeJacobianMat g x i j = (∇ (g i.1) x) j := rfl

/-- The active Gram matrix `J_I * J_Iᵀ` is real symmetric (`IsHermitian`). -/
theorem isHermitian_activeGram (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (activeJacobianMat g x * (activeJacobianMat g x)ᵀ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Under `HasActiveLICQ g x`, the active Gram matrix `J_I * J_Iᵀ` is positive definite. -/
theorem posDef_activeGram {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hlicq : HasActiveLICQ g x) :
    (activeJacobianMat g x * (activeJacobianMat g x)ᵀ).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_activeGram g x) fun u hu ↦ ?_
  have hdot : u ⬝ᵥ ((activeJacobianMat g x * (activeJacobianMat g x)ᵀ) *ᵥ u) =
      ((activeJacobianMat g x)ᵀ *ᵥ u) ⬝ᵥ ((activeJacobianMat g x)ᵀ *ᵥ u) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [star_trivial]
  rw [hdot]
  have hvec : WithLp.toLp 2 ((activeJacobianMat g x)ᵀ *ᵥ u) =
      ∑ i : {i : Fin m // g i x = 0}, u i • ∇ (g i.1) x := by
    ext j
    simp only [mulVec, transpose_apply, activeJacobianMat_apply, dotProduct, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hne : ∑ i : {i : Fin m // g i x = 0}, u i • ∇ (g i.1) x ≠ 0 := by
    intro hzero
    exact hu (funext (Fintype.linearIndependent_iff.mp hlicq u hzero))
  have hneLp : (WithLp.toLp 2 ((activeJacobianMat g x)ᵀ *ᵥ u) :
      EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    rwa [hvec]
  have hsq : ((activeJacobianMat g x)ᵀ *ᵥ u) ⬝ᵥ ((activeJacobianMat g x)ᵀ *ᵥ u) =
      ‖(WithLp.toLp 2 ((activeJacobianMat g x)ᵀ *ᵥ u) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  rw [hsq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hneLp)

/-- Smallest eigenvalue `κ := λ_min(J_I * J_Iᵀ)` when `activeSet g x` is nonempty (and `0`
otherwise). -/
def kappaParam (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if hI : Nonempty {i : Fin m // g i x = 0} then
    (isHermitian_activeGram g x).minEigenvalue
  else 0

/-- Definitional unfolding of `Papers.arxiv_2011_08569.kappaParam`. -/
theorem kappaParam_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    kappaParam g x =
      @dite ℝ (Nonempty {i : Fin m // g i x = 0}) (Classical.propDecidable _)
        (fun _ ↦ (isHermitian_activeGram g x).minEigenvalue) (fun _ ↦ 0) := by
  classical
  rfl

/-- When the active set at `x` is nonempty, `kappaParam g x` equals the smallest eigenvalue of the
active Gram matrix `J_I * J_Iᵀ`. -/
theorem kappaParam_eq_minEigenvalue {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} [Nonempty {i : Fin m // g i x = 0}] :
    kappaParam g x = (isHermitian_activeGram g x).minEigenvalue := by
  classical
  rw [kappaParam]
  split_ifs
  rfl

/-- Under `HasActiveLICQ g x` and nonempty active set, `0 < kappaParam g x`. -/
theorem kappaParam_pos {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hI : (activeSet g x).Nonempty) (hlicq : HasActiveLICQ g x) :
    0 < kappaParam g x := by
  classical
  have hne : Nonempty {i : Fin m // g i x = 0} :=
    let ⟨i, hi⟩ := hI; ⟨⟨i, hi⟩⟩
  rw [kappaParam_eq_minEigenvalue]
  exact (posDef_activeGram hlicq).minEigenvalue_pos

/-- Loewner lower bound `κ • 1 ≤ J_I * J_Iᵀ` when `activeSet g x` is nonempty. -/
theorem kappaParam_smul_one_le_activeGram {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hI : (activeSet g x).Nonempty) :
    kappaParam g x • (1 : Matrix {i : Fin m // g i x = 0} {i : Fin m // g i x = 0} ℝ) ≤
      activeJacobianMat g x * (activeJacobianMat g x)ᵀ := by
  classical
  have hne : Nonempty {i : Fin m // g i x = 0} :=
    let ⟨i, hi⟩ := hI; ⟨⟨i, hi⟩⟩
  rw [kappaParam]
  split_ifs
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one,
      (Matrix.isHermitian_iff_isSymm.mp (isHermitian_activeGram g x)).eq]
  · rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      sub_nonneg]
    exact (isHermitian_activeGram g x).minEigenvalue_mul_dotProduct_le u

private lemma hasStrictFDerivAt_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {φ : E → ℝ} {dφ : E → E}
    (hLip : TauCeti.HasLipschitzGrad L φ dφ) (x : E) :
    HasStrictFDerivAt φ (fderiv ℝ φ x) x := by
  have hcont : ContinuousAt (fderiv ℝ φ) x := by
    have heq : fderiv ℝ φ = fun z ↦ innerSL ℝ (dφ z) := by
      ext z v
      rw [(hLip.hasFDerivAt z).fderiv]
    rw [heq]
    have hcont_d : ContinuousAt dφ x := by
      have hL := LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) (f := dφ) fun u v ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal L hLip.nonneg] using hLip.lipschitz u v
      exact hL.continuous.continuousAt
    have hin : Continuous (fun w : E ↦ (innerSL ℝ w : E →L[ℝ] ℝ)) :=
      (InnerProductSpace.toDualMap ℝ E).continuous
    exact hin.continuousAt.comp hcont_d
  have hd : ∀ z : E, HasFDerivAt φ (fderiv ℝ φ z) z := fun z ↦
    (hLip.hasFDerivAt z).fderiv ▸ hLip.hasFDerivAt z
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall hd) hcont

/-- Existence and uniqueness of KKT multipliers at a constrained minimizer `x*` under LICQ
and smooth objective and constraints. -/
theorem existsUnique_kktMultiplier {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {l : ℝ} {LgVec : Fin m → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hfeas : IsFeasible g xStar)
    (hmin : IsLocalMinOn f {x | IsFeasible g x} xStar)
    (hfLip : TauCeti.HasLipschitzGrad l f (∇ f))
    (hgLip : ∀ i : Fin m, TauCeti.HasLipschitzGrad (LgVec i) (g i) (∇ (g i)))
    (hlicq : HasActiveLICQ g xStar) :
    ∃! lamStar : EuclideanSpace ℝ (Fin m), IsKKT f g xStar lamStar := by
  let P := toNonlinearProgram f g
  have hPfeas : P.IsFeasible xStar := (isFeasible_toNonlinearProgram_iff f g xStar).mpr hfeas
  have hPmin : IsLocalMinOn P.obj P.feasibleSet xStar := by
    simpa [P, Optimization.NonlinearProgram.feasibleSet_def, isFeasible_toNonlinearProgram_iff]
      using hmin
  have hObj : DifferentiableAt ℝ P.obj xStar := (hfLip.hasFDerivAt xStar).differentiableAt
  have hIneq : ∀ j : Fin m, HasStrictFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) xStar) xStar :=
    fun j ↦ by
      have hneg : TauCeti.HasLipschitzGrad (LgVec j) (fun y ↦ -g j y) (fun y ↦ -∇ (g j) y) := by
        refine ⟨(hgLip j).nonneg, fun y ↦ ?_, fun u v ↦ ?_⟩
        · convert ((hgLip j).hasFDerivAt y).fun_neg using 1
          ext v; simp
        · rw [neg_sub_neg, norm_sub_rev]
          exact (hgLip j).lipschitz u v
      exact hasStrictFDerivAt_of_hasLipschitzGrad hneg xStar
  have hPlicq : P.HasLICQ xStar := (hasActiveLICQ_iff_hasLICQ f g xStar).mp hlicq
  obtain ⟨⟨μ, lam⟩, hkkt, huniq⟩ :=
    P.existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ hPfeas hPmin hObj isEmptyElim hIneq hPlicq
  refine ⟨WithLp.toLp 2 lam, (isKKTPoint_toNonlinearProgram_iff f g xStar _).mp hkkt,
    fun lam' hlam' ↦ ?_⟩
  have heq := huniq (isEmptyElim, lam'.ofLp)
    ((isKKTPoint_toNonlinearProgram_iff f g xStar lam').mpr hlam')
  have h2 : lam'.ofLp = lam := congrArg Prod.snd heq
  exact WithLp.ofLp_injective 2 h2

end AssumptionOne

/-! ### 2. Assumption 2: Quadratic Gradient Growth and Optimality Uniqueness -/

section AssumptionTwo

variable {n m : ℕ}

/-- **Assumption 2 (`\label{assump2}`)**: `f` satisfies quadratic gradient growth at `x*` with
modulus `μ > 0`, i.e., `μ * ‖x - x*‖ ^ 2 ≤ ⟪∇ f x - ∇ f x*, x - x*⟫_ℝ` for all `x`. -/
def HasQuadraticGradGrowth (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
    μ * ‖x - xStar‖ ^ 2 ≤ ⟪∇ f x - ∇ f xStar, x - xStar⟫_ℝ

/-- Definitional unfolding of `Papers.arxiv_2011_08569.HasQuadraticGradGrowth`. -/
theorem hasQuadraticGradGrowth_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    HasQuadraticGradGrowth f xStar μ =
      (0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        μ * ‖x - xStar‖ ^ 2 ≤ ⟪∇ f x - ∇ f xStar, x - xStar⟫_ℝ) := rfl

@[simp, grind =] theorem hasQuadraticGradGrowth_iff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    HasQuadraticGradGrowth f xStar μ ↔
      0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        μ * ‖x - xStar‖ ^ 2 ≤ ⟪∇ f x - ∇ f xStar, x - xStar⟫_ℝ := Iff.rfl

/-- Every `μ`-strongly convex differentiable function satisfies quadratic gradient growth with
parameter `μ`. -/
theorem hasQuadraticGradGrowth_of_strongConvexOn {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) (hd : ∀ x, DifferentiableAt ℝ f x)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    HasQuadraticGradGrowth f xStar μ := by
  refine ⟨hμ, fun x ↦ ?_⟩
  have hfd : ∀ z : EuclideanSpace ℝ (Fin n), HasFDerivAt f (innerSL ℝ (∇ f z)) z := fun z ↦ by
    have hg := hasGradientAt_iff_hasFDerivAt.mp (hd z).hasGradientAt
    have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f z) =
        innerSL ℝ (∇ f z) := ContinuousLinearMap.ext fun _ ↦ rfl
    rwa [heq] at hg
  have h1 := hf.add_inner_add_half_le_of_hasFDerivAt (hfd x) xStar
  have h2 := hf.add_inner_add_half_le_of_hasFDerivAt (hfd xStar) x
  rw [norm_sub_rev xStar x] at h1
  have hin : ⟪∇ f x - ∇ f xStar, x - xStar⟫_ℝ =
      -⟪∇ f x, xStar - x⟫_ℝ - ⟪∇ f xStar, x - xStar⟫_ℝ := by
    rw [inner_sub_left, show xStar - x = -(x - xStar) by abel, inner_neg_right]
    ring
  linarith

/-- Every KKT point `x*` of convex inequality constraints under quadratic gradient growth
`HasQuadraticGradGrowth f x* μ` (`μ > 0`) is the unique global minimizer of problem (1). -/
theorem unique_optimal_of_isKKT_of_quadGrowth {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hkkt : IsKKT f g xStar lamStar) (hgrowth : HasQuadraticGradGrowth f xStar μ)
    (hfDiff : ∀ x, DifferentiableAt ℝ f x) (hfContGrad : Continuous (∇ f))
    (hgConv : ∀ i : Fin m, ConvexOn ℝ univ (g i))
    (hgDiff : ∀ i : Fin m, ∀ x, DifferentiableAt ℝ (g i) x) :
    ∀ x : EuclideanSpace ℝ (Fin n), IsFeasible g x → x ≠ xStar → f xStar < f x := by
  intro x hx hne
  obtain ⟨hμ, hq⟩ := hgrowth
  obtain ⟨hxStar, hlam, hcomp, hstat⟩ := hkkt
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xStar + t • (x - xStar)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (f ∘ γ) ⟪∇ f (γ t), x - xStar⟫_ℝ t := fun t _ ↦ by
    have hline : HasDerivAt γ (x - xStar) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (x - xStar)).const_add xStar
    have hfx : HasFDerivAt f (innerSL ℝ (∇ f (γ t))) (γ t) := by
      have hg := hasGradientAt_iff_hasFDerivAt.mp (hfDiff (γ t)).hasGradientAt
      have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f (γ t)) =
          innerSL ℝ (∇ f (γ t)) := ContinuousLinearMap.ext fun _ ↦ rfl
      rwa [heq] at hg
    simpa [Function.comp_def] using hfx.comp_hasDerivAt t hline
  have hcont_integrand : Continuous fun t : ℝ ↦ ⟪∇ f (γ t), x - xStar⟫_ℝ := by
    have hγc : Continuous γ := by fun_prop
    exact (hfContGrad.comp hγc).inner continuous_const
  have hftc : (∫ t in (0 : ℝ)..1, ⟪∇ f (γ t), x - xStar⟫_ℝ) = f x - f xStar := by
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (by simpa [Set.uIcc_of_le zero_le_one] using ht))
      (hcont_integrand.intervalIntegrable 0 1)
    simpa [γ] using hres
  have hbase : 0 ≤ ⟪∇ f xStar, x - xStar⟫_ℝ := by
    have hneg : ∇ f xStar = -(∑ i : Fin m, lamStar i • ∇ (g i) xStar) :=
      eq_neg_of_add_eq_zero_left hstat
    rw [hneg, inner_neg_left, sum_inner, neg_nonneg]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [real_inner_smul_left]
    have hgi : g i xStar + ⟪∇ (g i) xStar, x - xStar⟫_ℝ ≤ g i x := by
      have hd : HasFDerivAt (g i) (innerSL ℝ (∇ (g i) xStar)) xStar := by
        have hgi' := hasGradientAt_iff_hasFDerivAt.mp (hgDiff i xStar).hasGradientAt
        have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (g i) xStar) =
            innerSL ℝ (∇ (g i) xStar) := ContinuousLinearMap.ext fun _ ↦ rfl
        rwa [heq] at hgi'
      exact (hgConv i).add_inner_le_of_hasFDerivAt hd x
    have hmul : lamStar i * ⟪∇ (g i) xStar, x - xStar⟫_ℝ ≤
        lamStar i * (g i x - g i xStar) :=
      mul_le_mul_of_nonneg_left (by linarith) (hlam i)
    have hrhs : lamStar i * (g i x - g i xStar) = lamStar i * g i x := by
      rw [mul_sub, hcomp i, sub_zero]
    rw [hrhs] at hmul
    exact hmul.trans (mul_nonpos_of_nonneg_of_nonpos (hlam i) (hx i))
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1,
      t * (μ * ‖x - xStar‖ ^ 2) ≤ ⟪∇ f (γ t), x - xStar⟫_ℝ := fun t ht ↦ by
    have hsplit : ⟪∇ f (γ t), x - xStar⟫_ℝ =
        ⟪∇ f (γ t) - ∇ f xStar, x - xStar⟫_ℝ + ⟪∇ f xStar, x - xStar⟫_ℝ := by
      rw [inner_sub_left]; ring
    rw [hsplit]
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp only [γ, zero_smul, add_zero, sub_self, inner_zero_left, zero_add, zero_mul]
      exact hbase
    · have hgt : γ t - xStar = t • (x - xStar) := by simp [γ]
      have hqt := hq (γ t)
      rw [hgt, norm_smul, Real.norm_of_nonneg htpos.le, mul_pow, real_inner_smul_right] at hqt
      have hdiv : μ * (t * ‖x - xStar‖ ^ 2) ≤ ⟪∇ f (γ t) - ∇ f xStar, x - xStar⟫_ℝ := by
        have hmul : t * (μ * (t * ‖x - xStar‖ ^ 2)) ≤
            t * ⟪∇ f (γ t) - ∇ f xStar, x - xStar⟫_ℝ := by linarith
        exact le_of_mul_le_mul_left hmul htpos
      linarith
  have hint : (∫ t in (0 : ℝ)..1, t * (μ * ‖x - xStar‖ ^ 2)) ≤
      ∫ t in (0 : ℝ)..1, ⟪∇ f (γ t), x - xStar⟫_ℝ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (hcont_integrand.intervalIntegrable 0 1) hlow
  have hlhs : (∫ t in (0 : ℝ)..1, t * (μ * ‖x - xStar‖ ^ 2)) =
      (1 / 2 : ℝ) * (μ * ‖x - xStar‖ ^ 2) := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num
  have hpos : 0 < (1 / 2 : ℝ) * (μ * ‖x - xStar‖ ^ 2) := by
    have hnorm : 0 < ‖x - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    positivity
  linarith

end AssumptionTwo

/-! ### 3. Assumption 3: Lipschitz Gradients, Bounded Constraint Gradients, and Jacobian Bounds -/

section AssumptionThree

variable {n m : ℕ}

/-- Combined constraint gradient Lipschitz constant `L_g := √(∑ i, L_{g i} ^ 2)`. -/
def lgParam (LgVec : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, LgVec i ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2011_08569.lgParam`. -/
theorem lgParam_def (LgVec : Fin m → ℝ) :
    lgParam LgVec = Real.sqrt (∑ i : Fin m, LgVec i ^ 2) := rfl

@[simp] theorem lgParam_nonneg (LgVec : Fin m → ℝ) : 0 ≤ lgParam LgVec :=
  Real.sqrt_nonneg _

/-- Combined constraint gradient norm bound `B_g := √(∑ i, B_{g i} ^ 2)`. -/
def bgParam (BgVec : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, BgVec i ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2011_08569.bgParam`. -/
theorem bgParam_def (BgVec : Fin m → ℝ) :
    bgParam BgVec = Real.sqrt (∑ i : Fin m, BgVec i ^ 2) := rfl

@[simp] theorem bgParam_nonneg (BgVec : Fin m → ℝ) : 0 ≤ bgParam BgVec :=
  Real.sqrt_nonneg _

/-- If `m > 0` and each `B_{gi} > 0`, then `0 < bgParam BgVec`. -/
theorem bgParam_pos [NeZero m] {BgVec : Fin m → ℝ} (hB : ∀ i : Fin m, 0 < BgVec i) :
    0 < bgParam BgVec := by
  rw [bgParam_def]
  refine Real.sqrt_pos.mpr ?_
  exact Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hB i)) Finset.univ_nonempty

/-- Equation (11): `‖jacobianMat g x‖ ≤ B_g` under `∀ i, ‖∇ g_i(x)‖ ≤ B_{gi}`. -/
theorem l2_opNorm_jacobianMat_le {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {BgVec : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hgrad : ∀ i : Fin m, ‖∇ (g i) x‖ ≤ BgVec i) :
    ‖jacobianMat g x‖ ≤ bgParam BgVec := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (bgParam_nonneg BgVec) fun v ↦ ?_
  have hsq : ‖(jacobianMat g x).toEuclideanLin v‖ ^ 2 ≤ (bgParam BgVec * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin m, ‖((jacobianMat g x).toEuclideanLin v) i‖ ^ 2 ≤
        BgVec i ^ 2 * ‖v‖ ^ 2 := fun i ↦ by
      have happ : ((jacobianMat g x).toEuclideanLin v) i = ⟪∇ (g i) x, v⟫_ℝ :=
        jacobianMat_mulVec_apply g x v i
      rw [happ, Real.norm_eq_abs, sq_abs]
      have hcs : |⟪∇ (g i) x, v⟫_ℝ| ≤ ‖∇ (g i) x‖ * ‖v‖ := abs_real_inner_le_norm _ _
      have hle : |⟪∇ (g i) x, v⟫_ℝ| ≤ BgVec i * ‖v‖ :=
        hcs.trans (mul_le_mul_of_nonneg_right (hgrad i) (norm_nonneg v))
      have hsq' := pow_le_pow_left₀ (abs_nonneg _) hle 2
      simpa [sq_abs, mul_pow] using hsq'
    calc ∑ i : Fin m, ‖((jacobianMat g x).toEuclideanLin v) i‖ ^ 2
        ≤ ∑ i : Fin m, BgVec i ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin m, BgVec i ^ 2) * ‖v‖ ^ 2 := by rw [Finset.sum_mul]
      _ = (bgParam BgVec * ‖v‖) ^ 2 := by
          rw [mul_pow, bgParam_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (bgParam_nonneg BgVec) (norm_nonneg v))).mp hsq

/-- Coordinatewise Lipschitz bound `|g_i(x) - g_i(y)| ≤ B_{gi} * ‖x - y‖` under
`∀ z, ‖∇ g_i(z)‖ ≤ B_{gi}`. -/
theorem abs_g_sub_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {Bg : ℝ}
    (hgDiff : ∀ z : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ g z)
    (hgrad : ∀ z : EuclideanSpace ℝ (Fin n), ‖∇ g z‖ ≤ Bg)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |g x - g y| ≤ Bg * ‖x - y‖ := by
  have hfderiv : ∀ z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ g z‖ ≤ Bg := fun z ↦ by
    have hd : fderiv ℝ g z = innerSL ℝ (∇ g z) := by
      have hgr := hasGradientAt_iff_hasFDerivAt.mp (hgDiff z).hasGradientAt
      have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ g z) =
          innerSL ℝ (∇ g z) := ContinuousLinearMap.ext fun _ ↦ rfl
      rw [heq] at hgr
      exact hgr.fderiv
    rw [hd, innerSL_apply_norm]
    exact hgrad z
  have hmvi := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g)
    (fun z _ ↦ hgDiff z) (fun z _ ↦ hfderiv z) convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, dist_eq_norm] using hmvi

/-- Equation (12): `‖g(x) - g(y)‖ ≤ B_g * ‖x - y‖` under `∀ i z, ‖∇ g_i(z)‖ ≤ B_{gi}`. -/
theorem norm_g_sub_le {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {BgVec : Fin m → ℝ}
    (hgDiff : ∀ i : Fin m, ∀ z : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ (g i) z)
    (hgrad : ∀ i : Fin m, ∀ z : EuclideanSpace ℝ (Fin n), ‖∇ (g i) z‖ ≤ BgVec i)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 (fun i ↦ g i x - g i y) : EuclideanSpace ℝ (Fin m))‖ ≤
      bgParam BgVec * ‖x - y‖ := by
  have hcomp : ∀ i : Fin m, |g i x - g i y| ≤ BgVec i * ‖x - y‖ := fun i ↦
    abs_g_sub_le (hgDiff i) (hgrad i) x y
  have hsq : ‖(WithLp.toLp 2 (fun i ↦ g i x - g i y) : EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤
      (bgParam BgVec * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin m, ‖g i x - g i y‖ ^ 2 ≤ BgVec i ^ 2 * ‖x - y‖ ^ 2 := fun i ↦ by
      simpa [Real.norm_eq_abs, mul_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hcomp i) 2
    calc ∑ i : Fin m, ‖g i x - g i y‖ ^ 2
        ≤ ∑ i : Fin m, BgVec i ^ 2 * ‖x - y‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin m, BgVec i ^ 2) * ‖x - y‖ ^ 2 := by rw [Finset.sum_mul]
      _ = (bgParam BgVec * ‖x - y‖) ^ 2 := by
          rw [mul_pow, bgParam_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (bgParam_nonneg BgVec) (norm_nonneg _))).mp hsq

/-- Under nonempty active set and gradient bounds `‖∇ g_i(x*)‖ ≤ B_{gi}`, `κ ≤ B_g ^ 2`. -/
theorem kappaParam_le_bgParam_sq {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {BgVec : Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hI : (activeSet g xStar).Nonempty)
    (hgrad : ∀ i : Fin m, ‖∇ (g i) xStar‖ ≤ BgVec i) :
    kappaParam g xStar ≤ bgParam BgVec ^ 2 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  have : Nonempty {i : Fin m // g i xStar = 0} := ⟨⟨i₀, hi₀⟩⟩
  let e : {i : Fin m // g i xStar = 0} → ℝ := Pi.single ⟨i₀, hi₀⟩ (1 : ℝ)
  have he_dot : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
  have hmin := (isHermitian_activeGram g xStar).minEigenvalue_mul_dotProduct_le e
  rw [he_dot, mul_one] at hmin
  have hgram : e ⬝ᵥ ((activeJacobianMat g xStar * (activeJacobianMat g xStar)ᵀ) *ᵥ e) =
      ‖∇ (g i₀) xStar‖ ^ 2 := by
    have h1 : e ⬝ᵥ ((activeJacobianMat g xStar * (activeJacobianMat g xStar)ᵀ) *ᵥ e) =
        ((activeJacobianMat g xStar)ᵀ *ᵥ e) ⬝ᵥ ((activeJacobianMat g xStar)ᵀ *ᵥ e) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    rw [h1, EuclideanSpace.norm_sq_eq]
    have hvec : ∀ j : Fin n, ((activeJacobianMat g xStar)ᵀ *ᵥ e) j = (∇ (g i₀) xStar) j :=
      fun j ↦ by simp [e, mulVec, dotProduct, activeJacobianMat_apply, Pi.single_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hvec j, Real.norm_eq_abs, sq_abs, sq]
  have hkappa : kappaParam g xStar = (isHermitian_activeGram g xStar).minEigenvalue := by
    rw [kappaParam]
    split_ifs
    rfl
  rw [hkappa]
  calc (isHermitian_activeGram g xStar).minEigenvalue
      ≤ ‖∇ (g i₀) xStar‖ ^ 2 := hgram ▸ hmin
    _ ≤ BgVec i₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgrad i₀) 2
    _ ≤ ∑ i : Fin m, BgVec i ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (BgVec i)) (Finset.mem_univ i₀)
    _ = bgParam BgVec ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).symm

end AssumptionThree

/-! ### 4. Lyapunov Matrix `Q_δ`, Condition Number `C`, and Repaired Parameters -/

section LyapunovAndParams

variable {n m : ℕ}

/-- Coupled off-diagonal Lyapunov matrix `Q_δ = [I_n, δ Jᵀ; δ J, I_m]`. -/
def lyapunovMat (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 (δ • Jᵀ) (δ • J) 1

/-- Definitional unfolding of `Papers.arxiv_2011_08569.lyapunovMat`. -/
theorem lyapunovMat_def (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    lyapunovMat J δ = Matrix.fromBlocks 1 (δ • Jᵀ) (δ • J) 1 := rfl

/-- `lyapunovMat J δ` is real symmetric (`IsHermitian`). -/
theorem isHermitian_lyapunovMat (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    (lyapunovMat J δ).IsHermitian := by
  rw [lyapunovMat_def]
  refine Matrix.IsHermitian.fromBlocks isHermitian_one ?_ isHermitian_one
  simp [conjTranspose_eq_transpose_of_trivial]

private lemma dotProduct_sumElim_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (a₁ a₂ : α → ℝ) (b₁ b₂ : β → ℝ) :
    Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := by
  rw [dotProduct, Fintype.sum_sum_type]
  rfl

/-- Quadratic-form expansion of `lyapunovMat J δ` on `(u, v)`. -/
theorem lyapunovMat_dotProduct_eq (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    (Sum.elim u.ofLp v.ofLp) ⬝ᵥ (lyapunovMat J δ *ᵥ Sum.elim u.ofLp v.ofLp) =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * δ * ⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ := by
  have hun : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hvn : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hin : ⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ = (J *ᵥ u.ofLp) ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [lyapunovMat_def, fromBlocks_mulVec, one_mulVec, one_mulVec, dotProduct_sumElim_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [dotProduct_add, dotProduct_add, hun, hvn, hin, smul_mulVec, smul_mulVec,
    dotProduct_smul, dotProduct_smul, dotProduct_mulVec, vecMul_transpose,
    dotProduct_comm v.ofLp (J *ᵥ u.ofLp)]
  ring

/-- Two-sided quadratic-form bounds for `lyapunovMat J δ` when `‖J‖ ≤ B_g`:
`(1 - |δ| * B_g) * (‖u‖^2 + ‖v‖^2) ≤ zᵀ Q_δ z ≤ (1 + |δ| * B_g) * (‖u‖^2 + ‖v‖^2)`. -/
theorem lyapunovMat_quad_bounds {J : Matrix (Fin m) (Fin n) ℝ} {Bg : ℝ} (hJ : ‖J‖ ≤ Bg)
    (δ : ℝ) (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    (1 - |δ| * Bg) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
      (Sum.elim u.ofLp v.ofLp) ⬝ᵥ (lyapunovMat J δ *ᵥ Sum.elim u.ofLp v.ofLp) ∧
    (Sum.elim u.ofLp v.ofLp) ⬝ᵥ (lyapunovMat J δ *ᵥ Sum.elim u.ofLp v.ofLp) ≤
      (1 + |δ| * Bg) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [lyapunovMat_dotProduct_eq]
  have hcs : |⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ| ≤ Bg * (‖u‖ * ‖v‖) := by
    have h1 := abs_real_inner_le_norm (WithLp.toLp 2 (J *ᵥ u.ofLp)) v
    have h2 : ‖(WithLp.toLp 2 (J *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin m))‖ ≤ ‖J‖ * ‖u‖ :=
      Matrix.l2_opNorm_mulVec J u
    have h3 : ‖(WithLp.toLp 2 (J *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin m))‖ ≤ Bg * ‖u‖ :=
      h2.trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg u))
    exact h1.trans ((mul_le_mul_of_nonneg_right h3 (norm_nonneg v)).trans_eq (mul_assoc _ _ _))
  have h2uv : 2 * (‖u‖ * ‖v‖) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have habs : |2 * δ * ⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ| ≤
      |δ| * Bg * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    calc |2 * δ * ⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ|
        = 2 * |δ| * |⟪WithLp.toLp 2 (J *ᵥ u.ofLp), v⟫_ℝ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg two_pos.le]
      _ ≤ 2 * |δ| * (Bg * (‖u‖ * ‖v‖)) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = |δ| * Bg * (2 * (‖u‖ * ‖v‖)) := by ring
      _ ≤ |δ| * Bg * (‖u‖ ^ 2 + ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h2uv (by
            exact mul_nonneg (abs_nonneg δ) ((norm_nonneg J).trans hJ))
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

/-- For `|δ| * B_g < 1` (with `‖J‖ ≤ B_g`), `lyapunovMat J δ` is positive definite. -/
theorem posDef_lyapunovMat {J : Matrix (Fin m) (Fin n) ℝ} {Bg : ℝ} (hJ : ‖J‖ ≤ Bg)
    {δ : ℝ} (hδ : |δ| * Bg < 1) : (lyapunovMat J δ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_lyapunovMat J δ) fun w hw ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ w (Sum.inl i))
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ w (Sum.inr j))
  have hw_eq : w = Sum.elim u.ofLp v.ofLp := by
    ext (i | j) <;> rfl
  have huv_pos : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hu_sq : ‖u‖ ^ 2 = 0 := by linarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
    have hv_sq : ‖v‖ ^ 2 = 0 := by linarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
    have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hu_sq)
    have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)
    apply hw
    rw [hw_eq, hu0, hv0]
    ext (i | j) <;> simp
  rw [hw_eq]
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hδ) huv_pos)
    (lyapunovMat_quad_bounds hJ δ u v).1

/-- Minimum eigenvalue lower bound `1 - |δ| * B_g ≤ λ_min(Q_δ)`. -/
theorem minEigenvalue_lyapunovMat_ge [Nonempty (Fin n ⊕ Fin m)] {J : Matrix (Fin m) (Fin n) ℝ}
    {Bg : ℝ} (hJ : ‖J‖ ≤ Bg) (δ : ℝ) :
    1 - |δ| * Bg ≤ (isHermitian_lyapunovMat J δ).minEigenvalue := by
  have hH := isHermitian_lyapunovMat J δ
  obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
  let e : EuclideanSpace ℝ (Fin n ⊕ Fin m) := hH.eigenvectorBasis i
  have he_norm : ‖e‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have he_dot : e.ofLp ⬝ᵥ e.ofLp = 1 := by
    have h := EuclideanSpace.norm_sq_eq e
    rw [he_norm, one_pow] at h
    simpa [dotProduct, sq] using h.symm
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ e.ofLp (Sum.inl k))
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun k ↦ e.ofLp (Sum.inr k))
  have he_eq : e.ofLp = Sum.elim u.ofLp v.ofLp := by ext (k | k) <;> rfl
  have huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
    rw [← he_dot, he_eq, dotProduct_sumElim_sumElim]
    have hun : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hvn : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [hun, hvn]
  have heig : e.ofLp ⬝ᵥ (lyapunovMat J δ *ᵥ e.ofLp) = hH.minEigenvalue := by
    rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, he_dot, mul_one, hi]
  rw [← heig, he_eq]
  simpa [huv] using (lyapunovMat_quad_bounds hJ δ u v).1

/-- Maximum eigenvalue upper bound `λ_max(Q_δ) ≤ 1 + |δ| * B_g`. -/
theorem maxEigenvalue_lyapunovMat_le [Nonempty (Fin n ⊕ Fin m)] {J : Matrix (Fin m) (Fin n) ℝ}
    {Bg : ℝ} (hJ : ‖J‖ ≤ Bg) (δ : ℝ) :
    (isHermitian_lyapunovMat J δ).maxEigenvalue ≤ 1 + |δ| * Bg := by
  have hH := isHermitian_lyapunovMat J δ
  obtain ⟨i, hi⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let e : EuclideanSpace ℝ (Fin n ⊕ Fin m) := hH.eigenvectorBasis i
  have he_norm : ‖e‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have he_dot : e.ofLp ⬝ᵥ e.ofLp = 1 := by
    have h := EuclideanSpace.norm_sq_eq e
    rw [he_norm, one_pow] at h
    simpa [dotProduct, sq] using h.symm
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ e.ofLp (Sum.inl k))
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun k ↦ e.ofLp (Sum.inr k))
  have he_eq : e.ofLp = Sum.elim u.ofLp v.ofLp := by ext (k | k) <;> rfl
  have huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
    rw [← he_dot, he_eq, dotProduct_sumElim_sumElim]
    have hun : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hvn : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [hun, hvn]
  have heig : e.ofLp ⬝ᵥ (lyapunovMat J δ *ᵥ e.ofLp) = hH.maxEigenvalue := by
    rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, he_dot, mul_one, hi]
  rw [← heig, he_eq]
  simpa [huv] using (lyapunovMat_quad_bounds hJ δ u v).2

/-- Condition number `C := λ_max(Q_δ) / λ_min(Q_δ)` when `n + m > 0` (and `1` if `n + m = 0`). -/
def condQDelta (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) : ℝ := by
  classical
  exact if hnm : Nonempty (Fin n ⊕ Fin m) then
    (isHermitian_lyapunovMat J δ).maxEigenvalue / (isHermitian_lyapunovMat J δ).minEigenvalue
  else 1

/-- Formula for `condQDelta J δ` when `Fin n ⊕ Fin m` is nonempty (`n + m > 0`). -/
theorem condQDelta_eq_div (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) [Nonempty (Fin n ⊕ Fin m)] :
    condQDelta J δ =
      (isHermitian_lyapunovMat J δ).maxEigenvalue /
        (isHermitian_lyapunovMat J δ).minEigenvalue := by
  classical
  rw [condQDelta]
  split_ifs
  rfl

/-- Formula for `condQDelta J δ` when `n = 0` and `m = 0`. -/
theorem condQDelta_eq_one (J : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) [IsEmpty (Fin n ⊕ Fin m)] :
    condQDelta J δ = 1 := by
  classical
  rw [condQDelta]
  split_ifs with hnm
  · exact absurd hnm (not_nonempty_iff.mpr inferInstance)
  · rfl

/-- Lower bound `1 ≤ condQDelta J δ` when `|δ| * ‖J‖ < 1`. -/
theorem one_le_condQDelta {J : Matrix (Fin m) (Fin n) ℝ} {Bg : ℝ} (hJ : ‖J‖ ≤ Bg)
    {δ : ℝ} (hδ : |δ| * Bg < 1) : 1 ≤ condQDelta J δ := by
  classical
  rw [condQDelta]
  split_ifs with hnm
  · have hpos : (lyapunovMat J δ).PosDef := posDef_lyapunovMat hJ hδ
    have hmin_pos : 0 < (isHermitian_lyapunovMat J δ).minEigenvalue := hpos.minEigenvalue_pos
    exact (one_le_div hmin_pos).mpr (isHermitian_lyapunovMat J δ).minEigenvalue_le_maxEigenvalue
  · exact le_rfl

/-- Upper bound `condQDelta J δ ≤ (1 + |δ| * B_g) / (1 - |δ| * B_g)` when `|δ| * B_g < 1`. -/
theorem condQDelta_le {J : Matrix (Fin m) (Fin n) ℝ} {Bg : ℝ} (hJ : ‖J‖ ≤ Bg)
    {δ : ℝ} (hδ : |δ| * Bg < 1) :
    condQDelta J δ ≤ (1 + |δ| * Bg) / (1 - |δ| * Bg) := by
  classical
  rw [condQDelta]
  split_ifs with hnm
  · have hlow : 0 < 1 - |δ| * Bg := sub_pos.mpr hδ
    have hmin : 1 - |δ| * Bg ≤ (isHermitian_lyapunovMat J δ).minEigenvalue :=
      minEigenvalue_lyapunovMat_ge hJ δ
    have hmax : (isHermitian_lyapunovMat J δ).maxEigenvalue ≤ 1 + |δ| * Bg :=
      maxEigenvalue_lyapunovMat_le hJ δ
    have hnum_nn : 0 ≤ 1 + |δ| * Bg := by
      have : 0 ≤ |δ| * Bg := mul_nonneg (abs_nonneg δ) ((norm_nonneg J).trans hJ)
      linarith
    exact div_le_div₀ hnum_nn hmax hlow hmin
  · have h1 : 1 - |δ| * Bg ≤ 1 + |δ| * Bg := by
      have : 0 ≤ |δ| * Bg := mul_nonneg (abs_nonneg δ) ((norm_nonneg J).trans hJ)
      linarith
    exact (one_le_div (sub_pos.mpr hδ)).mpr h1

/-- As `δ → 0`, `condQDelta J δ → 1`. -/
theorem tendsto_condQDelta_zero (J : Matrix (Fin m) (Fin n) ℝ) :
    Tendsto (fun δ : ℝ ↦ condQDelta J δ) (𝓝 0) (𝓝 1) := by
  have hrad : ∀ᶠ δ : ℝ in 𝓝 0, |δ| * ‖J‖ < 1 := by
    have hc : Continuous fun δ : ℝ ↦ |δ| * ‖J‖ := by fun_prop
    have ht : Tendsto (fun δ : ℝ ↦ |δ| * ‖J‖) (𝓝 0) (𝓝 (|(0 : ℝ)| * ‖J‖)) :=
      hc.continuousAt.tendsto
    have ht0 : Tendsto (fun δ : ℝ ↦ |δ| * ‖J‖) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero, zero_mul] using ht
    exact ht0.eventually (Iio_mem_nhds one_pos)
  have hupper : Tendsto (fun δ : ℝ ↦ (1 + |δ| * ‖J‖) / (1 - |δ| * ‖J‖)) (𝓝 0) (𝓝 1) := by
    have hc : ContinuousAt (fun δ : ℝ ↦ (1 + |δ| * ‖J‖) / (1 - |δ| * ‖J‖)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa only [abs_zero, zero_mul, add_zero, sub_zero, div_one] using hc.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hrad] with δ hδ
    exact one_le_condQDelta le_rfl hδ
  · filter_upwards [hrad] with δ hδ
    exact condQDelta_le le_rfl hδ

/-- Inactive-constraint damping parameter
`π* = [ρ * max_{i ∈ Iᶜ} g_i(x*) / (√C * d₀) + 1]_+ ^ 2` when `Iᶜ` is nonempty, else `0`. -/
def piStarVal (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ρ C d₀ : ℝ) : ℝ := by
  classical
  exact if hIc : ∃ i : Fin m, i ∉ activeSet g xStar then
    let s : Finset (Fin m) := Finset.univ.filter fun i ↦ i ∉ activeSet g xStar
    have hs : s.Nonempty := let ⟨i, hi⟩ := hIc; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    max (ρ * s.sup' hs (fun i ↦ g i xStar) / (Real.sqrt C * d₀) + 1) 0 ^ 2
  else 0

theorem piStarVal_nonneg (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ρ C d₀ : ℝ) :
    0 ≤ piStarVal g xStar ρ C d₀ := by
  classical
  rw [piStarVal]
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem piStarVal_lt_one {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hfeas : IsFeasible g xStar) {ρ C d₀ : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C) (hd₀ : 0 < d₀) :
    piStarVal g xStar ρ C d₀ < 1 := by
  classical
  rw [piStarVal]
  split_ifs with hIc
  · set s : Finset (Fin m) := Finset.univ.filter fun i ↦ i ∉ activeSet g xStar
    have hs : s.Nonempty :=
      let ⟨i, hi⟩ := hIc; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀, himax⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ g i xStar)
    have hnot : i₀ ∉ activeSet g xStar := (Finset.mem_filter.mp hi₀).2
    have hgi_lt : g i₀ xStar < 0 := lt_of_le_of_ne (hfeas i₀) hnot
    have hsup_neg : s.sup' hs (fun i ↦ g i xStar) < 0 := himax ▸ hgi_lt
    have hden_pos : 0 < Real.sqrt C * d₀ := mul_pos (Real.sqrt_pos.mpr hC) hd₀
    have hfrac_neg : ρ * s.sup' hs (fun i ↦ g i xStar) / (Real.sqrt C * d₀) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hρ hsup_neg) hden_pos
    have hlt1 : max (ρ * s.sup' hs (fun i ↦ g i xStar) / (Real.sqrt C * d₀) + 1) 0 < 1 :=
      max_lt (by linarith) zero_lt_one
    have hnn : 0 ≤ max (ρ * s.sup' hs (fun i ↦ g i xStar) / (Real.sqrt C * d₀) + 1) 0 :=
      le_max_right _ 0
    nlinarith
  · exact zero_lt_one

/-- Coordinatewise inactive-constraint upper bound by `piStarVal`: for `i ∉ activeSet g xStar`
with `g i xStar ≤ 0`, `0 < ρ`, `0 < s ≤ Real.sqrt C * d₀`,
`max (ρ * g i xStar / s + 1) 0 ^ 2 ≤ piStarVal g xStar ρ C d₀`. -/
theorem posPart_div_sq_le_piStarVal {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ρ C d₀ s : ℝ} (hρ : 0 < ρ)
    (hs_pos : 0 < s) (hs_le : s ≤ Real.sqrt C * d₀) {i : Fin m}
    (hi : i ∉ activeSet g xStar) (hgi : g i xStar ≤ 0) :
    max (ρ * g i xStar / s + 1) 0 ^ 2 ≤ piStarVal g xStar ρ C d₀ := by
  classical
  rw [piStarVal]
  have hIc : ∃ j : Fin m, j ∉ activeSet g xStar := ⟨i, hi⟩
  simp only [hIc, ↓reduceDIte]
  set S : Finset (Fin m) := Finset.univ.filter fun j ↦ j ∉ activeSet g xStar
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hle_sup : g i xStar ≤ S.sup' hS (fun j ↦ g j xStar) :=
    Finset.le_sup' (fun j ↦ g j xStar) hiS
  have hden_pos : 0 < Real.sqrt C * d₀ := lt_of_lt_of_le hs_pos hs_le
  have hnum_nonpos : ρ * g i xStar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ.le hgi
  have hdiv1 : ρ * g i xStar / s ≤ ρ * g i xStar / (Real.sqrt C * d₀) := by
    rw [div_le_div_iff₀ hs_pos hden_pos]
    nlinarith
  have hdiv2 : ρ * g i xStar / (Real.sqrt C * d₀) ≤
      ρ * S.sup' hS (fun j ↦ g j xStar) / (Real.sqrt C * d₀) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle_sup hρ.le) hden_pos.le
  have hm : max (ρ * g i xStar / s + 1) 0 ≤
      max (ρ * S.sup' hS (fun j ↦ g j xStar) / (Real.sqrt C * d₀) + 1) 0 :=
    max_le_max_right 0 (by linarith)
  exact pow_le_pow_left₀ (le_max_right _ 0) hm 2

/-- Repaired gradient-Lipschitz coupling parameter
`θ̃₁ := ρ * B_g ^ 2 + L_g * (‖λ*‖ + √C * d₀)` bounding `∇_x U_ρ(x_k, λ_k) - ∇_x U_ρ(x*, λ_k)`
along the bounded trajectory `‖λ_k - λ*‖ ≤ √C * d₀`. -/
def theta1Tilde (ρ Bg Lg lamStarNorm C d₀ : ℝ) : ℝ :=
  ρ * Bg ^ 2 + Lg * (lamStarNorm + Real.sqrt C * d₀)

/-- Definitional unfolding of `Papers.arxiv_2011_08569.theta1Tilde`. -/
theorem theta1Tilde_def (ρ Bg Lg lamStarNorm C d₀ : ℝ) :
    theta1Tilde ρ Bg Lg lamStarNorm C d₀ = ρ * Bg ^ 2 + Lg * (lamStarNorm + Real.sqrt C * d₀) :=
  rfl

/-- Repaired parameter `a₁ := 2 * l ^ 2 + 4 * θ̃₁ ^ 2` (matching proof bound (28)). -/
def paramA1 (l θ₁ : ℝ) : ℝ := 2 * l ^ 2 + 4 * θ₁ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2011_08569.paramA1`. -/
theorem paramA1_def (l θ₁ : ℝ) : paramA1 l θ₁ = 2 * l ^ 2 + 4 * θ₁ ^ 2 := rfl

/-- Parameter `a₂ := 4 * B_g ^ 2`. -/
def paramA2 (Bg : ℝ) : ℝ := 4 * Bg ^ 2

/-- Definitional unfolding of `Papers.arxiv_2011_08569.paramA2`. -/
theorem paramA2_def (Bg : ℝ) : paramA2 Bg = 4 * Bg ^ 2 := rfl

/-- Parameter `a₃ := 2*B_g^2*l^2/κ + 2*B_g^2*θ̃₁^2/κ + 2*B_g^2/(κ*ρ^2) + κ*B_g^2*ρ^2/4`. -/
def paramA3 (Bg l θ₁ κ ρ : ℝ) : ℝ :=
  2 * Bg ^ 2 * l ^ 2 / κ + 2 * Bg ^ 2 * θ₁ ^ 2 / κ + 2 * Bg ^ 2 / (κ * ρ ^ 2) +
    κ * Bg ^ 2 * ρ ^ 2 / 4

/-- Definitional unfolding of `Papers.arxiv_2011_08569.paramA3`. -/
theorem paramA3_def (Bg l θ₁ κ ρ : ℝ) :
    paramA3 Bg l θ₁ κ ρ =
      2 * Bg ^ 2 * l ^ 2 / κ + 2 * Bg ^ 2 * θ₁ ^ 2 / κ + 2 * Bg ^ 2 / (κ * ρ ^ 2) +
        κ * Bg ^ 2 * ρ ^ 2 / 4 := rfl

/-- Parameter `a₄ := B_g^2 * l^2 / 2 + B_g^2 * θ̃₁^2 + 2 * B_g^2`. -/
def paramA4 (Bg l θ₁ : ℝ) : ℝ :=
  Bg ^ 2 * l ^ 2 / 2 + Bg ^ 2 * θ₁ ^ 2 + 2 * Bg ^ 2

/-- Definitional unfolding of `Papers.arxiv_2011_08569.paramA4`. -/
theorem paramA4_def (Bg l θ₁ : ℝ) :
    paramA4 Bg l θ₁ = Bg ^ 2 * l ^ 2 / 2 + Bg ^ 2 * θ₁ ^ 2 + 2 * Bg ^ 2 := rfl

/-- Parameter `a₅ := B_g^2 + 2 / ρ^2`. -/
def paramA5 (Bg ρ : ℝ) : ℝ := Bg ^ 2 + 2 / ρ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2011_08569.paramA5`. -/
theorem paramA5_def (Bg ρ : ℝ) : paramA5 Bg ρ = Bg ^ 2 + 2 / ρ ^ 2 := rfl

/-- Parameter `b₁ := a₁ + 2 * B_g^2`. -/
def paramB1 (l θ₁ Bg : ℝ) : ℝ := paramA1 l θ₁ + 2 * Bg ^ 2

/-- Definitional unfolding of `Papers.arxiv_2011_08569.paramB1`. -/
theorem paramB1_def (l θ₁ Bg : ℝ) : paramB1 l θ₁ Bg = paramA1 l θ₁ + 2 * Bg ^ 2 := rfl

/-- Parameter `b₂ := a₂ + 2 / ρ^2`. -/
def paramB2 (Bg ρ : ℝ) : ℝ := paramA2 Bg + 2 / ρ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2011_08569.paramB2`. -/
theorem paramB2_def (Bg ρ : ℝ) : paramB2 Bg ρ = paramA2 Bg + 2 / ρ ^ 2 := rfl

/-- Rate upper bound `c₁ := μ * α - a₃ * δ * α - b₁ * α^2 / 2 - a₄ * δ * α^2`. -/
def rateC1 (μ l θ₁ Bg κ ρ δ α : ℝ) : ℝ :=
  μ * α - paramA3 Bg l θ₁ κ ρ * δ * α - paramB1 l θ₁ Bg * α ^ 2 / 2 -
    paramA4 Bg l θ₁ * δ * α ^ 2

/-- Definitional unfolding of `Papers.arxiv_2011_08569.rateC1`. -/
theorem rateC1_def (μ l θ₁ Bg κ ρ δ α : ℝ) :
    rateC1 μ l θ₁ Bg κ ρ δ α =
      μ * α - paramA3 Bg l θ₁ κ ρ * δ * α - paramB1 l θ₁ Bg * α ^ 2 / 2 -
        paramA4 Bg l θ₁ * δ * α ^ 2 := rfl

/-- Rate upper bound `c₂ := κ * δ * α / 4 - b₂ * α^2 / 2 - a₅ * δ * α^2`. -/
def rateC2 (Bg κ ρ δ α : ℝ) : ℝ :=
  κ * δ * α / 4 - paramB2 Bg ρ * α ^ 2 / 2 - paramA5 Bg ρ * δ * α ^ 2

/-- Definitional unfolding of `Papers.arxiv_2011_08569.rateC2`. -/
theorem rateC2_def (Bg κ ρ δ α : ℝ) :
    rateC2 Bg κ ρ δ α =
      κ * δ * α / 4 - paramB2 Bg ρ * α ^ 2 / 2 - paramA5 Bg ρ * δ * α ^ 2 := rfl

/-- Repaired rate upper bound `c₃` including the `-(1/2) * α * δ * B_g^2 * (1 - π*)` term
from the Schur-complement estimate. -/
def rateC3 (Bg κ ρ piStar δ α : ℝ) : ℝ :=
  α / (2 * ρ) * (1 - piStar) -
    (δ * α * κ + paramB2 Bg ρ * α ^ 2 + 2 * paramA5 Bg ρ * δ * α ^ 2) / 2 -
    4 * α * δ * Bg ^ 2 - 1 / 2 * α * δ * Bg ^ 2 * (1 - piStar)

/-- Definitional unfolding of `Papers.arxiv_2011_08569.rateC3`. -/
theorem rateC3_def (Bg κ ρ piStar δ α : ℝ) :
    rateC3 Bg κ ρ piStar δ α =
      α / (2 * ρ) * (1 - piStar) -
        (δ * α * κ + paramB2 Bg ρ * α ^ 2 + 2 * paramA5 Bg ρ * δ * α ^ 2) / 2 -
        4 * α * δ * Bg ^ 2 - 1 / 2 * α * δ * Bg ^ 2 * (1 - piStar) := rfl

/-- Repaired admissibility predicate for the Lyapunov coupling parameter `δ`. -/
def ValidDelta (μ l θ₁ Bg κ ρ piStar δ : ℝ) : Prop :=
  0 < δ ∧
    δ < μ / (2 * paramA3 Bg l θ₁ κ ρ) ∧
    δ < (1 - piStar) / (2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piStar))) ∧
    δ < Bg⁻¹

/-- Definitional unfolding of `Papers.arxiv_2011_08569.ValidDelta`. -/
theorem validDelta_def (μ l θ₁ Bg κ ρ piStar δ : ℝ) :
    ValidDelta μ l θ₁ Bg κ ρ piStar δ =
      (0 < δ ∧
        δ < μ / (2 * paramA3 Bg l θ₁ κ ρ) ∧
        δ < (1 - piStar) / (2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piStar))) ∧
        δ < Bg⁻¹) := rfl

@[simp, grind =] theorem validDelta_iff (μ l θ₁ Bg κ ρ piStar δ : ℝ) :
    ValidDelta μ l θ₁ Bg κ ρ piStar δ ↔
      0 < δ ∧
        δ < μ / (2 * paramA3 Bg l θ₁ κ ρ) ∧
        δ < (1 - piStar) / (2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piStar))) ∧
        δ < Bg⁻¹ := Iff.rfl

/-- Repaired admissibility predicate for the `Aug-PDG` stepsize `α`. -/
def ValidAlpha (μ l θ₁ Bg κ ρ piStar δ α : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ α < ρ ∧
    α < 2 * (μ - paramA3 Bg l θ₁ κ ρ * δ) / (paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ) ∧
    α < κ * δ / (2 * paramB2 Bg ρ + 4 * paramA5 Bg ρ * δ) ∧
    α < (1 - piStar) / (2 * ρ * (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ))

/-- Definitional unfolding of `Papers.arxiv_2011_08569.ValidAlpha`. -/
theorem validAlpha_def (μ l θ₁ Bg κ ρ piStar δ α : ℝ) :
    ValidAlpha μ l θ₁ Bg κ ρ piStar δ α =
      (0 < α ∧ α < 1 ∧ α < ρ ∧
        α < 2 * (μ - paramA3 Bg l θ₁ κ ρ * δ) / (paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ) ∧
        α < κ * δ / (2 * paramB2 Bg ρ + 4 * paramA5 Bg ρ * δ) ∧
        α < (1 - piStar) / (2 * ρ * (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ))) := rfl

@[simp, grind =] theorem validAlpha_iff (μ l θ₁ Bg κ ρ piStar δ α : ℝ) :
    ValidAlpha μ l θ₁ Bg κ ρ piStar δ α ↔
      0 < α ∧ α < 1 ∧ α < ρ ∧
        α < 2 * (μ - paramA3 Bg l θ₁ κ ρ * δ) / (paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ) ∧
        α < κ * δ / (2 * paramB2 Bg ρ + 4 * paramA5 Bg ρ * δ) ∧
        α < (1 - piStar) / (2 * ρ * (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ)) := Iff.rfl

theorem paramA3_pos {Bg l θ₁ κ ρ : ℝ} (hBg : 0 < Bg) (hκ : 0 < κ) (hρ : 0 < ρ) :
    0 < paramA3 Bg l θ₁ κ ρ := by
  rw [paramA3]
  have h1 : 0 ≤ 2 * Bg ^ 2 * l ^ 2 / κ := by positivity
  have h2 : 0 ≤ 2 * Bg ^ 2 * θ₁ ^ 2 / κ := by positivity
  have h3 : 0 < 2 * Bg ^ 2 / (κ * ρ ^ 2) := by positivity
  have h4 : 0 < κ * Bg ^ 2 * ρ ^ 2 / 4 := by positivity
  linarith

theorem paramB1_pos {l θ₁ Bg : ℝ} (hBg : 0 < Bg) : 0 < paramB1 l θ₁ Bg := by
  rw [paramB1, paramA1]
  have h1 : 0 ≤ 2 * l ^ 2 + 4 * θ₁ ^ 2 := by positivity
  have h2 : 0 < 2 * Bg ^ 2 := by positivity
  linarith

theorem paramA4_nonneg {Bg l θ₁ : ℝ} : 0 ≤ paramA4 Bg l θ₁ := by
  rw [paramA4]; positivity

theorem paramB2_pos {Bg ρ : ℝ} (hBg : 0 < Bg) (hρ : 0 < ρ) : 0 < paramB2 Bg ρ := by
  rw [paramB2, paramA2]; positivity

theorem paramA5_pos {Bg ρ : ℝ} (hBg : 0 < Bg) (hρ : 0 < ρ) : 0 < paramA5 Bg ρ := by
  rw [paramA5]; positivity

/-- Positivity of `rateC1` under repaired `ValidDelta` and `ValidAlpha`. -/
theorem rateC1_pos {μ l θ₁ Bg κ ρ piStar δ α : ℝ} (hBg : 0 < Bg)
    (hδ : ValidDelta μ l θ₁ Bg κ ρ piStar δ) (hα : ValidAlpha μ l θ₁ Bg κ ρ piStar δ α) :
    0 < rateC1 μ l θ₁ Bg κ ρ δ α := by
  have hb1 : 0 < paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ := by
    have hb1p := paramB1_pos (l := l) (θ₁ := θ₁) hBg
    have ha4n := paramA4_nonneg (Bg := Bg) (l := l) (θ₁ := θ₁)
    linarith [mul_nonneg (mul_nonneg two_pos.le ha4n) hδ.1.le]
  have hlt := (lt_div_iff₀ hb1).mp hα.2.2.2.1
  rw [rateC1]
  have heq : μ * α - paramA3 Bg l θ₁ κ ρ * δ * α - paramB1 l θ₁ Bg * α ^ 2 / 2 -
      paramA4 Bg l θ₁ * δ * α ^ 2 =
      α / 2 * (2 * (μ - paramA3 Bg l θ₁ κ ρ * δ) -
        α * (paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ)) := by ring
  rw [heq]
  exact mul_pos (half_pos hα.1) (sub_pos.mpr hlt)

/-- Positivity of `rateC2` under `ValidDelta` and `ValidAlpha`. -/
theorem rateC2_pos {μ l θ₁ Bg κ ρ piStar δ α : ℝ} (hBg : 0 < Bg) (hρ : 0 < ρ)
    (hδ : ValidDelta μ l θ₁ Bg κ ρ piStar δ) (hα : ValidAlpha μ l θ₁ Bg κ ρ piStar δ α) :
    0 < rateC2 Bg κ ρ δ α := by
  have hb2 : 0 < 2 * paramB2 Bg ρ + 4 * paramA5 Bg ρ * δ := by
    have hb2p := paramB2_pos hBg hρ
    have ha5p := paramA5_pos hBg hρ
    linarith [mul_nonneg (mul_nonneg four_pos.le ha5p.le) hδ.1.le]
  have hlt := (lt_div_iff₀ hb2).mp hα.2.2.2.2.1
  rw [rateC2]
  have heq : κ * δ * α / 4 - paramB2 Bg ρ * α ^ 2 / 2 - paramA5 Bg ρ * δ * α ^ 2 =
      α / 4 * (κ * δ - α * (2 * paramB2 Bg ρ + 4 * paramA5 Bg ρ * δ)) := by ring
  rw [heq]
  exact mul_pos (div_pos hα.1 four_pos) (sub_pos.mpr hlt)

/-- Positivity of `rateC3` under repaired `ValidDelta` and `ValidAlpha`. -/
theorem rateC3_pos {μ l θ₁ Bg κ ρ piStar δ α : ℝ} (hBg : 0 < Bg) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hpi : piStar < 1)
    (hδ : ValidDelta μ l θ₁ Bg κ ρ piStar δ) (hα : ValidAlpha μ l θ₁ Bg κ ρ piStar δ α) :
    0 < rateC3 Bg κ ρ piStar δ α := by
  have h1pi : 0 < 1 - piStar := sub_pos.mpr hpi
  have hdenδ : 0 < 2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piStar)) := by positivity
  have hltδ := (lt_div_iff₀ hdenδ).mp hδ.2.2.1
  have hdenα : 0 < 2 * ρ * (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ) := by
    have hb2p := paramB2_pos hBg hρ
    have ha5p := paramA5_pos hBg hρ
    have hsum_pos : 0 < paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ := by linarith [mul_pos ha5p hδ.1]
    positivity
  have hltα := (lt_div_iff₀ hdenα).mp hα.2.2.2.2.2
  have hsum : δ * (2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piStar))) +
      α * (2 * ρ * (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ)) < 2 * (1 - piStar) := by linarith
  have hdiv : (δ * (2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piStar))) +
      α * (2 * ρ * (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ))) * (α / (4 * ρ)) <
      2 * (1 - piStar) * (α / (4 * ρ)) :=
    mul_lt_mul_of_pos_right hsum (div_pos hα.1 (mul_pos four_pos hρ))
  have hident : (δ * (2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piStar))) +
      α * (2 * ρ * (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ))) * (α / (4 * ρ)) =
      (δ * α * κ + paramB2 Bg ρ * α ^ 2 + 2 * paramA5 Bg ρ * δ * α ^ 2) / 2 +
        4 * α * δ * Bg ^ 2 + 1 / 2 * α * δ * Bg ^ 2 * (1 - piStar) := by
    field_simp [hρ.ne']
    ring
  have hrhs : 2 * (1 - piStar) * (α / (4 * ρ)) = α / (2 * ρ) * (1 - piStar) := by
    field_simp [hρ.ne']
    ring
  rw [rateC3]
  linarith

/-- Any `γ ≤ rateC2` automatically satisfies `γ < 1` whenever `κ ≤ Bg ^ 2`. -/
theorem rate_min_lt_one {μ l θ₁ Bg κ ρ piStar δ α γ : ℝ} (hBg : 0 < Bg) (hκ : 0 < κ)
    (hκBg : κ ≤ Bg ^ 2) (hρ : 0 < ρ) (hδ : ValidDelta μ l θ₁ Bg κ ρ piStar δ)
    (hα : ValidAlpha μ l θ₁ Bg κ ρ piStar δ α) (hγ : γ ≤ rateC2 Bg κ ρ δ α) : γ < 1 := by
  have hb2 : 4 * Bg ^ 2 ≤ paramB2 Bg ρ := by
    rw [paramB2, paramA2]
    linarith [show 0 < 2 / ρ ^ 2 by positivity]
  have ha5 : 0 < paramA5 Bg ρ * δ := mul_pos (paramA5_pos hBg hρ) hδ.1
  have hden : 8 * Bg ^ 2 < 2 * paramB2 Bg ρ + 4 * paramA5 Bg ρ * δ := by linarith
  have hα_lt : α < δ / 8 := by
    have h1 := hα.2.2.2.2.1
    have h2 : κ * δ / (2 * paramB2 Bg ρ + 4 * paramA5 Bg ρ * δ) ≤ δ / 8 := by
      rw [div_le_div_iff₀ (by linarith [sq_pos_of_pos hBg]) (by positivity)]
      nlinarith [hδ.1, hκBg]
    exact h1.trans_le h2
  have hδ2 : δ ^ 2 < (Bg⁻¹) ^ 2 := pow_lt_pow_left₀ hδ.2.2.2 hδ.1.le two_ne_zero
  have hκδ2 : κ * δ ^ 2 < 1 := by
    have h1 : κ * δ ^ 2 < Bg ^ 2 * (Bg⁻¹) ^ 2 := by
      have hmul1 := mul_lt_mul_of_pos_left hδ2 hκ
      have hmul2 := mul_le_mul_of_nonneg_right hκBg (sq_nonneg Bg⁻¹)
      linarith
    have hinv : Bg ^ 2 * (Bg⁻¹) ^ 2 = 1 := by field_simp [hBg.ne']
    linarith
  have hc2 : rateC2 Bg κ ρ δ α < κ * δ * α / 4 := by
    rw [rateC2]
    have hsub : 0 < paramB2 Bg ρ * α ^ 2 / 2 + paramA5 Bg ρ * δ * α ^ 2 := by
      have hb2p := paramB2_pos hBg hρ
      have ha5p := paramA5_pos hBg hρ
      have hα2 := sq_pos_of_pos hα.1
      positivity
    linarith
  have hfin : κ * δ * α / 4 < 1 := by
    have h1 : κ * δ * α / 4 < κ * δ * (δ / 8) / 4 := by
      have hmul := mul_lt_mul_of_pos_left hα_lt (mul_pos hκ hδ.1)
      linarith
    have h2 : κ * δ * (δ / 8) / 4 = κ * δ ^ 2 / 32 := by ring
    linarith
  exact hγ.trans_lt (hc2.trans hfin)

/-- **Joint parameter inhabitation**: for every valid problem with `0 < ρ`, `0 < μ`, `0 < Bg`,
`0 ≤ Lg`, `0 < κ`, `κ ≤ Bg ^ 2`, `IsFeasible g x*`, and `0 < d₀`, there exist repaired `δ, α, γ`
satisfying `ValidDelta`, `ValidAlpha`, `0 < γ < 1`, and `γ ≤ min c₁ (min c₂ c₃)`. -/
theorem exists_validDelta_validAlpha {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hfeas : IsFeasible g xStar)
    {ρ μ l Bg Lg κ lamStarNorm d₀ : ℝ}
    (J : Matrix (Fin m) (Fin n) ℝ) (hJ : ‖J‖ ≤ Bg)
    (hρ : 0 < ρ) (hμ : 0 < μ) (hBg : 0 < Bg) (hLg : 0 ≤ Lg)
    (hκ : 0 < κ) (hκBg : κ ≤ Bg ^ 2) (hlam : 0 ≤ lamStarNorm) (hd₀ : 0 < d₀) :
    ∃ δ α γ : ℝ,
      let C := condQDelta J δ
      let piStar := piStarVal g xStar ρ C d₀
      let θ₁ := theta1Tilde ρ Bg Lg lamStarNorm C d₀
      ValidDelta μ l θ₁ Bg κ ρ piStar δ ∧
      ValidAlpha μ l θ₁ Bg κ ρ piStar δ α ∧
      0 < γ ∧ γ < 1 ∧
      γ ≤ min (rateC1 μ l θ₁ Bg κ ρ δ α) (min (rateC2 Bg κ ρ δ α) (rateC3 Bg κ ρ piStar δ α)) := by
  have hC1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, condQDelta J δ < 2 :=
    (tendsto_condQDelta_zero J).mono_left nhdsWithin_le_nhds |>.eventually (Iio_mem_nhds one_lt_two)
  have hC0 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 1 ≤ condQDelta J δ := by
    have hrad : ∀ᶠ δ : ℝ in 𝓝 0, |δ| * Bg < 1 := by
      have hc : Continuous fun δ : ℝ ↦ |δ| * Bg := by fun_prop
      have ht : Tendsto (fun δ : ℝ ↦ |δ| * Bg) (𝓝 0) (𝓝 (|(0 : ℝ)| * Bg)) :=
        hc.continuousAt.tendsto
      have ht0 : Tendsto (fun δ : ℝ ↦ |δ| * Bg) (𝓝 0) (𝓝 0) := by
        simpa only [abs_zero, zero_mul] using ht
      exact ht0.eventually (Iio_mem_nhds one_pos)
    filter_upwards [nhdsWithin_le_nhds hrad] with δ hδ
    exact one_le_condQDelta hJ hδ
  let piMax := piStarVal g xStar ρ 2 d₀
  have hpiMax_lt : piMax < 1 := piStarVal_lt_one hfeas hρ two_pos hd₀
  let θMax := theta1Tilde ρ Bg Lg lamStarNorm 2 d₀
  let δ₀ := min (μ / (2 * paramA3 Bg l θMax κ ρ))
    (min ((1 - piMax) / (2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piMax)))) Bg⁻¹)
  have hδ₀_pos : 0 < δ₀ := by
    have ha3 := paramA3_pos (l := l) (θ₁ := θMax) hBg hκ hρ
    have h1pi : 0 < 1 - piMax := sub_pos.mpr hpiMax_lt
    positivity
  have hIoo : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo 0 δ₀ := Ioo_mem_nhdsGT hδ₀_pos
  obtain ⟨δ, hδ_Ioo, hδ_C2, hδ_C1⟩ := (hIoo.and (hC1.and hC0)).exists
  have hδpos : 0 < δ := hδ_Ioo.1
  have hδlt : δ < δ₀ := hδ_Ioo.2
  have hpi_mono : piStarVal g xStar ρ (condQDelta J δ) d₀ ≤ piMax := by
    classical
    simp only [piMax, piStarVal]
    split_ifs with hIc
    · set s : Finset (Fin m) := Finset.univ.filter fun i ↦ i ∉ activeSet g xStar
      have hs : s.Nonempty :=
        let ⟨i, hi⟩ := hIc; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      obtain ⟨i₀, hi₀, himax⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ g i xStar)
      have hnot : i₀ ∉ activeSet g xStar := (Finset.mem_filter.mp hi₀).2
      have hgi_neg : s.sup' hs (fun i ↦ g i xStar) < 0 := himax ▸ lt_of_le_of_ne (hfeas i₀) hnot
      have hsqrt_le : Real.sqrt (condQDelta J δ) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hδ_C2.le
      have hsqrt_pos : 0 < Real.sqrt (condQDelta J δ) := Real.sqrt_pos.mpr (by linarith)
      have hden_le : Real.sqrt (condQDelta J δ) * d₀ ≤ Real.sqrt 2 * d₀ :=
        mul_le_mul_of_nonneg_right hsqrt_le hd₀.le
      have hnum_neg : ρ * s.sup' hs (fun i ↦ g i xStar) < 0 := mul_neg_of_pos_of_neg hρ hgi_neg
      have hfrac : ρ * s.sup' hs (fun i ↦ g i xStar) / (Real.sqrt (condQDelta J δ) * d₀) ≤
          ρ * s.sup' hs (fun i ↦ g i xStar) / (Real.sqrt 2 * d₀) := by
        rw [div_le_div_iff₀ (mul_pos hsqrt_pos hd₀) (mul_pos (Real.sqrt_pos.mpr two_pos) hd₀)]
        nlinarith
      have hm : max (ρ * s.sup' hs (fun i ↦ g i xStar) / (Real.sqrt (condQDelta J δ) * d₀) + 1) 0 ≤
          max (ρ * s.sup' hs (fun i ↦ g i xStar) / (Real.sqrt 2 * d₀) + 1) 0 :=
        max_le_max_right 0 (by linarith)
      exact pow_le_pow_left₀ (le_max_right _ 0) hm 2
    · exact le_rfl
  have hθ_mono : theta1Tilde ρ Bg Lg lamStarNorm (condQDelta J δ) d₀ ≤ θMax := by
    dsimp only [θMax]
    rw [theta1Tilde, theta1Tilde]
    have hsqrt : Real.sqrt (condQDelta J δ) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hδ_C2.le
    gcongr
  have hθ_nn : 0 ≤ theta1Tilde ρ Bg Lg lamStarNorm (condQDelta J δ) d₀ := by
    rw [theta1Tilde]
    have hsq := Real.sqrt_nonneg (condQDelta J δ)
    positivity
  have ha3_mono : paramA3 Bg l (theta1Tilde ρ Bg Lg lamStarNorm (condQDelta J δ) d₀) κ ρ ≤
      paramA3 Bg l θMax κ ρ := by
    rw [paramA3, paramA3]
    have hsq : theta1Tilde ρ Bg Lg lamStarNorm (condQDelta J δ) d₀ ^ 2 ≤ θMax ^ 2 :=
      pow_le_pow_left₀ hθ_nn hθ_mono 2
    gcongr
  have hδ_valid : ValidDelta μ l (theta1Tilde ρ Bg Lg lamStarNorm (condQDelta J δ) d₀) Bg κ ρ
      (piStarVal g xStar ρ (condQDelta J δ) d₀) δ := by
    refine ⟨hδpos, ?_, ?_, ?_⟩
    · have h1 := hδlt.trans_le (min_le_left _ _)
      have ha3_pos := paramA3_pos (l := l)
        (θ₁ := theta1Tilde ρ Bg Lg lamStarNorm (condQDelta J δ) d₀) hBg hκ hρ
      have ha3_max := paramA3_pos (l := l) (θ₁ := θMax) hBg hκ hρ
      exact h1.trans_le (div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith))
    · have h2 := hδlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h1pi_le : 1 - piMax ≤ 1 - piStarVal g xStar ρ (condQDelta J δ) d₀ := by linarith
      have h1pi_pos : 0 < 1 - piMax := sub_pos.mpr hpiMax_lt
      have h1pi_cur : 0 < 1 - piStarVal g xStar ρ (condQDelta J δ) d₀ := by linarith
      have hden1 : 0 < 2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piMax)) := by positivity
      have hden2 : 0 < 2 * ρ * (κ + 8 * Bg ^ 2 +
          Bg ^ 2 * (1 - piStarVal g xStar ρ (condQDelta J δ) d₀)) := by positivity
      have hquot : (1 - piMax) / (2 * ρ * (κ + 8 * Bg ^ 2 + Bg ^ 2 * (1 - piMax))) ≤
          (1 - piStarVal g xStar ρ (condQDelta J δ) d₀) /
            (2 * ρ * (κ + 8 * Bg ^ 2 +
              Bg ^ 2 * (1 - piStarVal g xStar ρ (condQDelta J δ) d₀))) := by
        rw [div_le_div_iff₀ hden1 hden2]
        have hmul : 0 < 2 * ρ * (κ + 8 * Bg ^ 2) := by positivity
        nlinarith
      exact h2.trans_le hquot
    · exact hδlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set C := condQDelta J δ
  set piStar := piStarVal g xStar ρ C d₀
  set θ₁ := theta1Tilde ρ Bg Lg lamStarNorm C d₀
  have hpi_lt : piStar < 1 := piStarVal_lt_one hfeas hρ (by linarith) hd₀
  have h1pi_pos : 0 < 1 - piStar := sub_pos.mpr hpi_lt
  have hμ_sub : 0 < μ - paramA3 Bg l θ₁ κ ρ * δ := by
    have h1 := (lt_div_iff₀ (mul_pos two_pos (paramA3_pos hBg hκ hρ))).mp hδ_valid.2.1
    linarith
  have hb1_pos : 0 < paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ := by
    linarith [paramB1_pos (l := l) (θ₁ := θ₁) hBg,
      mul_nonneg (mul_nonneg two_pos.le (paramA4_nonneg (Bg := Bg) (l := l) (θ₁ := θ₁))) hδpos.le]
  have hb2_pos : 0 < 2 * paramB2 Bg ρ + 4 * paramA5 Bg ρ * δ := by
    linarith [paramB2_pos hBg hρ, mul_pos (paramA5_pos hBg hρ) hδpos]
  have hb2'_pos : 0 < 2 * ρ * (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ) := by
    have hsum_pos : 0 < paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ := by
      linarith [paramB2_pos hBg hρ, mul_pos (paramA5_pos hBg hρ) hδpos]
    positivity
  let α₀ := min 1 (min ρ (min (2 * (μ - paramA3 Bg l θ₁ κ ρ * δ) /
    (paramB1 l θ₁ Bg + 2 * paramA4 Bg l θ₁ * δ))
    (min (κ * δ / (2 * paramB2 Bg ρ + 4 * paramA5 Bg ρ * δ))
      ((1 - piStar) / (2 * ρ * (paramB2 Bg ρ + 2 * paramA5 Bg ρ * δ))))))
  have hα₀_pos : 0 < α₀ := by
    refine lt_min one_pos (lt_min hρ (lt_min (div_pos (by linarith) hb1_pos)
      (lt_min (div_pos (mul_pos hκ hδpos) hb2_pos) (div_pos h1pi_pos hb2'_pos))))
  let α := α₀ / 2
  have hα_pos : 0 < α := half_pos hα₀_pos
  have hα_lt : α < α₀ := half_lt_self hα₀_pos
  have hα_valid : ValidAlpha μ l θ₁ Bg κ ρ piStar δ α :=
    ⟨hα_pos,
      hα_lt.trans_le (min_le_left _ _),
      hα_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hα_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hα_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))),
      hα_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))⟩
  let γ := min (rateC1 μ l θ₁ Bg κ ρ δ α) (min (rateC2 Bg κ ρ δ α) (rateC3 Bg κ ρ piStar δ α))
  have hc1 := rateC1_pos hBg hδ_valid hα_valid
  have hc2 := rateC2_pos hBg hρ hδ_valid hα_valid
  have hc3 := rateC3_pos hBg hκ hρ hpi_lt hδ_valid hα_valid
  have hγ_pos : 0 < γ := lt_min hc1 (lt_min hc2 hc3)
  have hγ_lt : γ < 1 := rate_min_lt_one hBg hκ hκBg hρ hδ_valid hα_valid
    ((min_le_right _ _).trans (min_le_left _ _))
  exact ⟨δ, α, γ, hδ_valid, hα_valid, hγ_pos, hγ_lt, le_rfl⟩

end LyapunovAndParams

end Papers.arxiv_2011_08569

end
