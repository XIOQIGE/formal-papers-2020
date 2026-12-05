module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Yi-yan Yao, "Primal-dual
   path-following methods and the trust-region updating strategy for linear programming with
   noisy data", arXiv:2006.07568, https://arxiv.org/abs/2006.07568. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous Newton Flow and Central-Path Duality for Linear Programming

This module formalizes Section 1 and Subsection 2.1 of Xin-long Luo and Yi-yan Yao,
*"Primal-dual path-following methods and the trust-region updating strategy for linear programming
with noisy data"* (`arXiv:2006.07568`), covering the standard-form linear programming KKT system,
perturbed central-path residual, exact Fréchet derivative (Jacobian), central-path duality-gap and
suboptimality bounds, and the continuous Newton differential-algebraic flow with its exponential
residual decay, cluster-point optimality/feasibility, and finite-time non-convergence properties.

## Main declarations

- `Papers.arxiv_2006_07568.PrimalDualSpace`, `Papers.arxiv_2006_07568.ResidualSpace`,
  `Papers.arxiv_2006_07568.euclidNormSq`:
  primal–dual space $\mathbb{R}^n \times \mathbb{R}^m \times \mathbb{R}^n$, residual space
  $\mathbb{R}^m \times \mathbb{R}^n \times \mathbb{R}^n$, and squared block-Euclidean norm.
- `Papers.arxiv_2006_07568.kktResidual`, `Papers.arxiv_2006_07568.perturbedKktResidual`,
  `Papers.arxiv_2006_07568.kktJacobianCLM`,
  `Papers.arxiv_2006_07568.hasFDerivAt_perturbedKktResidual`:
  unperturbed KKT map $F(z)$, perturbed central-path map $F_\mu(z)$, Jacobian operator $J(z)$, and
  exact Fréchet differentiability $DF_\mu(z) = J(z)$.
- `Papers.arxiv_2006_07568.StrictlyFeasible`, `Papers.arxiv_2006_07568.IsKktOptimal`,
  `Papers.arxiv_2006_07568.isKktOptimal_iff_lpOptimal`,
  `Papers.arxiv_2006_07568.mem_strictlyFeasible_and_comp_iff_isCentralPathPoint`:
  strictly primal–dual feasible region $\mathbb{F}^0$, KKT optimality, and equivalences with
  `LinearProgramming` optimality and central-path points.
- `Papers.arxiv_2006_07568.lp_weak_duality_of_isKktOptimal`,
  `Papers.arxiv_2006_07568.centralPath_dualityGap_and_suboptimality`:
  LP weak duality and central-path suboptimality bound $|c^\top x(\mu) - c^\top x^\ast| \le n \mu$.
- `Papers.arxiv_2006_07568.IsContinuousNewtonFlowOn`,
  `Papers.arxiv_2006_07568.IsContinuousNewtonFlow`,
  `Papers.arxiv_2006_07568.perturbedKktResidual_along_flow`,
  `Papers.arxiv_2006_07568.perturbedKktResidual_block_decay`,
  `Papers.arxiv_2006_07568.euclidNormSq_perturbedKktResidual_along_flow`,
  `Papers.arxiv_2006_07568.tendsto_euclidNormSq_perturbedKktResidual_zero`,
  `Papers.arxiv_2006_07568.tendsto_norm_perturbedKktResidual_zero`,
  `Papers.arxiv_2006_07568.perturbedKktResidual_eq_zero_of_mapClusterPt`,
  `Papers.arxiv_2006_07568.mem_strictlyFeasible_of_mapClusterPt`,
  `Papers.arxiv_2006_07568.not_tendsto_perturbedKktResidual_sol_finite_interval`,
  `Papers.arxiv_2006_07568.exists_continuousNewtonFlow_solution`:
  continuous Newton flow $-J(z)\dot{z} = F_\mu(z)$, exponential decay
  $F_\mu(z(t)) = e^{-t} F_\mu(z_0)$, limit-point KKT/feasibility characterization, impossibility
  of finite-time convergence from non-equilibrium initial points, and a concrete benchmark witness.

## Source correspondence

Formalizes Section 1 and Subsection 2.1 (`ptctrlp_jcm.tex`, lines 149–400) of `arXiv:2006.07568`:
- Equations (1) and (2)–(7): `PrimalDualSpace`, `ResidualSpace`, `kktResidual`,
  `perturbedKktResidual`, `kktJacobianCLM`, `hasFDerivAt_perturbedKktResidual`, `StrictlyFeasible`,
  `IsKktOptimal`, and bridges to `LinearProgramming`.
- Equations (9)–(12): `lp_weak_duality_of_isKktOptimal` and
  `centralPath_dualityGap_and_suboptimality`.
- Equations (13)–(15): `IsContinuousNewtonFlowOn`, `IsContinuousNewtonFlow`, and
  `neg_kktJacobianCLM_eq_iff_isUnreducedNewtonStep`.
- Property 2.1 and Equations (16)–(17):
  `perturbedKktResidual_along_flow`, `perturbedKktResidual_block_decay`,
  `euclidNormSq_perturbedKktResidual_along_flow`, `tendsto_euclidNormSq_perturbedKktResidual_zero`,
  `tendsto_norm_perturbedKktResidual_zero`, `perturbedKktResidual_eq_zero_of_mapClusterPt`,
  `mem_strictlyFeasible_of_mapClusterPt`, and
  `not_tendsto_perturbedKktResidual_sol_finite_interval`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2006_07568

/-! ### 1. Primal–Dual Carrier, Residual Space, and Squared Euclidean Norm -/

/-- Ambient primal–dual Euclidean product space `ℝⁿ × ℝᵐ × ℝⁿ` for standard-form LP triples
`(x, y, s)`. -/
abbrev PrimalDualSpace (m n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)

/-- Codomain Euclidean product space `ℝᵐ × ℝⁿ × ℝⁿ` for the KKT and perturbed central-path
residuals `(A x - b, Aᵀ y + s - c, x * s - μ e)`. -/
abbrev ResidualSpace (m n : ℕ) :=
  EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- Squared block-Euclidean norm `‖z.1‖² + ‖z.2.1‖² + ‖z.2.2‖²` on a three-block Euclidean
product (covering both `PrimalDualSpace m n` and `ResidualSpace m n`). -/
noncomputable def euclidNormSq {p q r : ℕ}
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin r)) : ℝ :=
  ‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2

/-- Definitional unfolding of `euclidNormSq`. -/
theorem euclidNormSq_def {p q r : ℕ}
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin r)) :
    euclidNormSq z = ‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2 := rfl

/-- The squared Euclidean norm of `0` is `0`. -/
@[simp, grind =] theorem euclidNormSq_zero {p q r : ℕ} :
    euclidNormSq
      (0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin r)) = 0 := by
  simp [euclidNormSq_def]

/-- Nonnegativity of `euclidNormSq`. -/
theorem euclidNormSq_nonneg {p q r : ℕ}
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin r)) :
    0 ≤ euclidNormSq z := by
  rw [euclidNormSq_def]; positivity

/-- Vanishing of `euclidNormSq z` characterizes `z = 0`. -/
theorem euclidNormSq_eq_zero_iff {p q r : ℕ}
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin r)) :
    euclidNormSq z = 0 ↔ z = 0 := by
  rw [euclidNormSq_def]
  have h1 : 0 ≤ ‖z.1‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖z.2.1‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖z.2.2‖ ^ 2 := sq_nonneg _
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))))

/-- Quadratic scaling `euclidNormSq (c • z) = c ^ 2 * euclidNormSq z`. -/
theorem euclidNormSq_smul {p q r : ℕ} (c : ℝ)
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin r)) :
    euclidNormSq (c • z) = c ^ 2 * euclidNormSq z := by
  simp only [euclidNormSq_def, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- The product max-norm squared is bounded above by `euclidNormSq`. -/
theorem norm_sq_le_euclidNormSq {p q r : ℕ}
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin r)) :
    ‖z‖ ^ 2 ≤ euclidNormSq z := by
  change max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖) ^ 2 ≤ _
  rw [euclidNormSq_def]
  rcases le_total ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖) with h1 | h1
  · rw [max_eq_right h1]
    rcases le_total ‖z.2.1‖ ‖z.2.2‖ with h2 | h2
    · rw [max_eq_right h2]; linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2.1‖]
    · rw [max_eq_left h2]; linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2.2‖]
  · rw [max_eq_left h1]; linarith [sq_nonneg ‖z.2.1‖, sq_nonneg ‖z.2.2‖]

/-- `euclidNormSq z` is bounded above by `3 * ‖z‖ ^ 2`. -/
theorem euclidNormSq_le_three_mul_norm_sq {p q r : ℕ}
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin r)) :
    euclidNormSq z ≤ 3 * ‖z‖ ^ 2 := by
  rw [euclidNormSq_def]
  have h1 : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2
  have h2 : ‖z.2.1‖ ^ 2 ≤ ‖z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le z.2).trans (norm_snd_le z)) 2
  have h3 : ‖z.2.2‖ ^ 2 ≤ ‖z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le z.2).trans (norm_snd_le z)) 2
  linarith

/-! ### 2. KKT Residual, Perturbed Central-Path System, Jacobian, and Feasibility -/

/-- Unperturbed KKT residual map `F(x, y, s) = (A x - b, Aᵀ y + s - c, x * s)`. -/
def kktResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (z : PrimalDualSpace m n) : ResidualSpace m n :=
  (WithLp.toLp 2 (A *ᵥ z.1.ofLp - b),
    WithLp.toLp 2 (Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp - c),
    WithLp.toLp 2 (z.1.ofLp * z.2.2.ofLp))

/-- Definitional unfolding of `kktResidual`. -/
theorem kktResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (z : PrimalDualSpace m n) :
    kktResidual A b c z =
      (WithLp.toLp 2 (A *ᵥ z.1.ofLp - b),
        WithLp.toLp 2 (Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp - c),
        WithLp.toLp 2 (z.1.ofLp * z.2.2.ofLp)) := rfl

/-- Primal residual block of `kktResidual`. -/
@[simp, grind =] theorem kktResidual_fst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualSpace m n) :
    (kktResidual A b c z).1 = WithLp.toLp 2 (A *ᵥ z.1.ofLp - b) := rfl

/-- Dual residual block of `kktResidual`. -/
@[simp, grind =] theorem kktResidual_snd_fst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualSpace m n) :
    (kktResidual A b c z).2.1 = WithLp.toLp 2 (Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp - c) := rfl

/-- Complementarity residual block of `kktResidual`. -/
@[simp, grind =] theorem kktResidual_snd_snd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualSpace m n) :
    (kktResidual A b c z).2.2 = WithLp.toLp 2 (z.1.ofLp * z.2.2.ofLp) := rfl

/-- Perturbed central-path KKT residual map
`F_μ(x, y, s) = (A x - b, Aᵀ y + s - c, x * s - μ e)`. -/
def perturbedKktResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualSpace m n) : ResidualSpace m n :=
  (WithLp.toLp 2 (A *ᵥ z.1.ofLp - b),
    WithLp.toLp 2 (Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp - c),
    WithLp.toLp 2 (z.1.ofLp * z.2.2.ofLp - fun _ ↦ μ))

/-- Definitional unfolding of `perturbedKktResidual`. -/
theorem perturbedKktResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualSpace m n) :
    perturbedKktResidual A b c μ z =
      (WithLp.toLp 2 (A *ᵥ z.1.ofLp - b),
        WithLp.toLp 2 (Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp - c),
        WithLp.toLp 2 (z.1.ofLp * z.2.2.ofLp - fun _ ↦ μ)) := rfl

/-- Primal residual block of `perturbedKktResidual`. -/
@[simp, grind =] theorem perturbedKktResidual_fst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualSpace m n) :
    (perturbedKktResidual A b c μ z).1 = WithLp.toLp 2 (A *ᵥ z.1.ofLp - b) := rfl

/-- Dual residual block of `perturbedKktResidual`. -/
@[simp, grind =] theorem perturbedKktResidual_snd_fst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualSpace m n) :
    (perturbedKktResidual A b c μ z).2.1 =
      WithLp.toLp 2 (Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp - c) := rfl

/-- Perturbed complementarity residual block of `perturbedKktResidual`. -/
@[simp, grind =] theorem perturbedKktResidual_snd_snd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualSpace m n) :
    (perturbedKktResidual A b c μ z).2.2 =
      WithLp.toLp 2 (z.1.ofLp * z.2.2.ofLp - fun _ ↦ μ) := rfl

/-- At `μ = 0`, `perturbedKktResidual` reduces to `kktResidual`. -/
@[simp, grind =] theorem perturbedKktResidual_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualSpace m n) :
    perturbedKktResidual A b c 0 z = kktResidual A b c z := by
  refine Prod.ext rfl (Prod.ext rfl (PiLp.ext fun i ↦ ?_))
  simp

/-- Jacobian continuous linear operator `J(z)(dx, dy, ds) = (A dx, Aᵀ dy + ds, s * dx + x * ds)`
of `kktResidual` and `perturbedKktResidual` at `z`. -/
noncomputable def kktJacobianCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : PrimalDualSpace m n) : PrimalDualSpace m n →L[ℝ] ResidualSpace m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dz ↦
        (WithLp.toLp 2 (A *ᵥ dz.1.ofLp),
          WithLp.toLp 2 (Aᵀ *ᵥ dz.2.1.ofLp + dz.2.2.ofLp),
          WithLp.toLp 2 (z.2.2.ofLp * dz.1.ofLp + z.1.ofLp * dz.2.2.ofLp))
      map_add' := fun dz₁ dz₂ ↦ by
        refine Prod.ext (PiLp.ext fun i ↦ ?_)
          (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
        · simp [Matrix.mulVec_add]
        · simp [Matrix.mulVec_add]; ring
        · simp; ring
      map_smul' := fun r dz ↦ by
        refine Prod.ext (PiLp.ext fun i ↦ ?_)
          (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
        · simp [Matrix.mulVec_smul]
        · simp [Matrix.mulVec_smul]
        · simp }

/-- Evaluation formula for `kktJacobianCLM`. -/
theorem kktJacobianCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z dz : PrimalDualSpace m n) :
    kktJacobianCLM A z dz =
      (WithLp.toLp 2 (A *ᵥ dz.1.ofLp),
        WithLp.toLp 2 (Aᵀ *ᵥ dz.2.1.ofLp + dz.2.2.ofLp),
        WithLp.toLp 2 (z.2.2.ofLp * dz.1.ofLp + z.1.ofLp * dz.2.2.ofLp)) := rfl

/-- First block projection of `kktJacobianCLM`. -/
@[simp, grind =] theorem kktJacobianCLM_fst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z dz : PrimalDualSpace m n) :
    (kktJacobianCLM A z dz).1 = WithLp.toLp 2 (A *ᵥ dz.1.ofLp) := rfl

/-- Second block projection of `kktJacobianCLM`. -/
@[simp, grind =] theorem kktJacobianCLM_snd_fst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z dz : PrimalDualSpace m n) :
    (kktJacobianCLM A z dz).2.1 = WithLp.toLp 2 (Aᵀ *ᵥ dz.2.1.ofLp + dz.2.2.ofLp) := rfl

/-- Third block projection of `kktJacobianCLM`. -/
@[simp, grind =] theorem kktJacobianCLM_snd_snd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z dz : PrimalDualSpace m n) :
    (kktJacobianCLM A z dz).2.2 =
      WithLp.toLp 2 (z.2.2.ofLp * dz.1.ofLp + z.1.ofLp * dz.2.2.ofLp) := rfl

private lemma norm_toLp_mul_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (u.ofLp * v.ofLp)‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (u.ofLp * v.ofLp)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖(u.ofLp * v.ofLp) i‖ ^ 2
        = ∑ i : Fin n, ‖u.ofLp i‖ ^ 2 * ‖v.ofLp i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [mul_pow]
      _ ≤ ∑ i : Fin n, ‖u.ofLp i‖ ^ 2 * ∑ j : Fin n, ‖v.ofLp j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v.ofLp j‖) (Finset.mem_univ i))
            (sq_nonneg _)
      _ = (∑ i : Fin n, ‖u.ofLp i‖ ^ 2) * ∑ j : Fin n, ‖v.ofLp j‖ ^ 2 :=
          (Finset.sum_mul _ _ _).symm
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))

/-- Exact Fréchet differentiability of `perturbedKktResidual A b c μ` with derivative
`kktJacobianCLM A z` at every point `z`. -/
theorem hasFDerivAt_perturbedKktResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : PrimalDualSpace m n) :
    HasFDerivAt (perturbedKktResidual A b c μ) (kktJacobianCLM A z) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ dz : PrimalDualSpace m n,
      perturbedKktResidual A b c μ (z + dz) - perturbedKktResidual A b c μ z -
        kktJacobianCLM A z dz =
      (0, 0, WithLp.toLp 2 (dz.1.ofLp * dz.2.2.ofLp)) := by
    intro dz
    refine Prod.ext (PiLp.ext fun i ↦ ?_)
      (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
    · simp [Matrix.mulVec_add]
    · simp [Matrix.mulVec_add]; ring
    · simp; ring
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun dz hdz ↦ ?_⟩
  rw [dist_zero_right] at hdz
  rw [hrem dz]
  have hnorm_rem :
      ‖((0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin n)),
          WithLp.toLp 2 (dz.1.ofLp * dz.2.2.ofLp))‖ ≤ ‖dz.1‖ * ‖dz.2.2‖ := by
    rw [Prod.norm_def, Prod.norm_def]; simp [norm_toLp_mul_le]
  calc ‖((0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin n)),
          WithLp.toLp 2 (dz.1.ofLp * dz.2.2.ofLp))‖
      ≤ ‖dz.1‖ * ‖dz.2.2‖ := hnorm_rem
    _ ≤ ‖dz‖ * ‖dz‖ :=
        mul_le_mul (norm_fst_le dz) ((norm_snd_le dz.2).trans (norm_snd_le dz))
          (norm_nonneg dz.2.2) (norm_nonneg dz)
    _ ≤ ε * ‖dz‖ := mul_le_mul_of_nonneg_right hdz.le (norm_nonneg dz)

/-- Strictly primal–dual feasible region `𝔽⁰ = {(x, y, s) | A x = b, Aᵀ y + s = c, x > 0, s > 0}`
of the standard-form linear program. -/
def StrictlyFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) : Set (PrimalDualSpace m n) :=
  {z | A *ᵥ z.1.ofLp = b ∧ Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp = c ∧
    (∀ i, 0 < z.1.ofLp i) ∧ ∀ i, 0 < z.2.2.ofLp i}

/-- Definitional unfolding of `StrictlyFeasible`. -/
theorem strictlyFeasible_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) :
    StrictlyFeasible A b c =
      {z | A *ᵥ z.1.ofLp = b ∧ Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp = c ∧
        (∀ i, 0 < z.1.ofLp i) ∧ ∀ i, 0 < z.2.2.ofLp i} := rfl

/-- Membership characterization for `StrictlyFeasible`. -/
@[simp, grind =] theorem mem_strictlyFeasible_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualSpace m n) :
    z ∈ StrictlyFeasible A b c ↔
      A *ᵥ z.1.ofLp = b ∧ Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp = c ∧
        (∀ i, 0 < z.1.ofLp i) ∧ ∀ i, 0 < z.2.2.ofLp i := Iff.rfl

/-- Karush–Kuhn–Tucker (KKT) optimality condition for a standard-form LP triple `z = (x, y, s)`:
`A x = b`, `Aᵀ y + s = c`, `x_i s_i = 0`, `x ≥ 0`, and `s ≥ 0`. -/
def IsKktOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (z : PrimalDualSpace m n) : Prop :=
  A *ᵥ z.1.ofLp = b ∧ Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp = c ∧
    (∀ i, z.1.ofLp i * z.2.2.ofLp i = 0) ∧
    (∀ i, 0 ≤ z.1.ofLp i) ∧ ∀ i, 0 ≤ z.2.2.ofLp i

/-- Definitional unfolding of `IsKktOptimal`. -/
theorem isKktOptimal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (z : PrimalDualSpace m n) :
    IsKktOptimal A b c z =
      (A *ᵥ z.1.ofLp = b ∧ Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp = c ∧
        (∀ i, z.1.ofLp i * z.2.2.ofLp i = 0) ∧
        (∀ i, 0 ≤ z.1.ofLp i) ∧ ∀ i, 0 ≤ z.2.2.ofLp i) := rfl

/-- Characterization of `IsKktOptimal`. -/
@[simp, grind =] theorem isKktOptimal_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualSpace m n) :
    IsKktOptimal A b c z ↔
      A *ᵥ z.1.ofLp = b ∧ Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp = c ∧
        (∀ i, z.1.ofLp i * z.2.2.ofLp i = 0) ∧
        (∀ i, 0 ≤ z.1.ofLp i) ∧ ∀ i, 0 ≤ z.2.2.ofLp i := Iff.rfl

/-- `IsKktOptimal A b c z` holds if and only if `kktResidual A b c z = 0` and `(x, s) ≥ 0`. -/
theorem isKktOptimal_iff_kktResidual_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (z : PrimalDualSpace m n) :
    IsKktOptimal A b c z ↔
      kktResidual A b c z = 0 ∧ (∀ i, 0 ≤ z.1.ofLp i) ∧ ∀ i, 0 ≤ z.2.2.ofLp i := by
  rw [isKktOptimal_iff, kktResidual_def, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, ← (WithLp.equiv 2 _).apply_eq_iff_eq]
  simp [funext_iff, sub_eq_zero, and_assoc]

/-- Equivalence between `IsKktOptimal A b c z` and simultaneous primal and dual LP optimality
with matching dual slack `s = dualSlack A c y`. -/
theorem isKktOptimal_iff_lpOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (z : PrimalDualSpace m n) :
    IsKktOptimal A b c z ↔
      LinearProgramming.IsPrimalOptimal A b c z.1.ofLp ∧
        LinearProgramming.IsDualOptimal A b c z.2.1.ofLp ∧
        z.2.2.ofLp = LinearProgramming.dualSlack A c z.2.1.ofLp := by
  rw [isKktOptimal_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hAx, hATy, hcomp, hx0, hs0⟩
    have hs_eq : z.2.2.ofLp = LinearProgramming.dualSlack A c z.2.1.ofLp := by
      rw [LinearProgramming.dualSlack_def, ← hATy, add_sub_cancel_left]
    have hx_feas : LinearProgramming.IsPrimalFeasible A b z.1.ofLp := ⟨hAx, hx0⟩
    have hy_feas : LinearProgramming.IsDualFeasible A c z.2.1.ofLp :=
      LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr fun j ↦ hs_eq ▸ hs0 j
    have hcs : ∀ j, LinearProgramming.dualSlack A c z.2.1.ofLp j * z.1.ofLp j = 0 := fun j ↦ by
      rw [← hs_eq, mul_comm]; exact hcomp j
    exact ⟨LinearProgramming.isPrimalOptimal_of_complementary_slackness hx_feas hy_feas hcs,
      LinearProgramming.isDualOptimal_of_complementary_slackness hx_feas hy_feas hcs, hs_eq⟩
  · rintro ⟨hx_opt, hy_opt, hs_eq⟩
    have hx_feas := hx_opt.isPrimalFeasible
    have hy_feas := hy_opt.isDualFeasible
    obtain ⟨y', hy'_feas, hy'_eq⟩ :=
      LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hx_opt
    have hgap : c ⬝ᵥ z.1.ofLp = b ⬝ᵥ z.2.1.ofLp :=
      le_antisymm (hy'_eq ▸ hy_opt.dotProduct_le hy'_feas)
        (LinearProgramming.weak_duality hx_feas hy_feas)
    have hcs := (LinearProgramming.complementary_slackness_iff hx_feas hy_feas).mp hgap
    refine ⟨hx_feas.mulVec_eq, ?_, fun i ↦ ?_, hx_feas.nonneg, fun i ↦ ?_⟩
    · rw [hs_eq, LinearProgramming.transpose_mulVec_add_dualSlack]
    · rw [hs_eq, mul_comm]; exact hcs i
    · exact hs_eq ▸ hy_feas.dualSlack_nonneg i

/-- Equivalence between `z ∈ StrictlyFeasible A b c` with `x * s = μ e` and
`LinearProgramming.IsCentralPathPoint A b c μ x y s`. -/
theorem mem_strictlyFeasible_and_comp_iff_isCentralPathPoint {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ)
    (z : PrimalDualSpace m n) :
    (z ∈ StrictlyFeasible A b c ∧ z.1.ofLp * z.2.2.ofLp = fun _ ↦ μ) ↔
      LinearProgramming.IsCentralPathPoint A b c μ z.1.ofLp z.2.1.ofLp z.2.2.ofLp := by
  rw [mem_strictlyFeasible_iff, LinearProgramming.isCentralPathPoint_iff]
  exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ ↦ ⟨h1, h2, h3, h4, fun j ↦ congrFun h5 j⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨h1, h2, h3, h4⟩, funext h5⟩⟩

/-! ### 3. Weak Duality and Central-Path Optimality Gap -/

/-- Weak LP duality against a KKT optimal triple `zStar`: for any primal feasible `x` and dual
feasible `(y, s)`, `b ⬝ᵥ yStar ≤ c ⬝ᵥ x`, `b ⬝ᵥ yStar = c ⬝ᵥ xStar`, and
`b ⬝ᵥ y ≤ c ⬝ᵥ xStar`. -/
theorem lp_weak_duality_of_isKktOptimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ} {s : Fin n → ℝ}
    {zStar : PrimalDualSpace m n}
    (hx : LinearProgramming.IsPrimalFeasible A b x)
    (hy : Aᵀ *ᵥ y + s = c ∧ ∀ i, 0 ≤ s i)
    (hzStar : IsKktOptimal A b c zStar) :
    b ⬝ᵥ zStar.2.1.ofLp ≤ c ⬝ᵥ x ∧
      b ⬝ᵥ zStar.2.1.ofLp = c ⬝ᵥ zStar.1.ofLp ∧
      b ⬝ᵥ y ≤ c ⬝ᵥ zStar.1.ofLp := by
  have hy_slack : LinearProgramming.dualSlack A c y = s := by
    rw [LinearProgramming.dualSlack_def, ← hy.1, add_sub_cancel_left]
  have hy_feas : LinearProgramming.IsDualFeasible A c y :=
    LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr fun j ↦ hy_slack ▸ hy.2 j
  have hxStar : LinearProgramming.IsPrimalFeasible A b zStar.1.ofLp :=
    ⟨hzStar.1, hzStar.2.2.2.1⟩
  have hyStar_slack : LinearProgramming.dualSlack A c zStar.2.1.ofLp = zStar.2.2.ofLp := by
    rw [LinearProgramming.dualSlack_def, ← hzStar.2.1, add_sub_cancel_left]
  have hyStar : LinearProgramming.IsDualFeasible A c zStar.2.1.ofLp :=
    LinearProgramming.isDualFeasible_iff_dualSlack_nonneg.mpr fun j ↦
      hyStar_slack ▸ hzStar.2.2.2.2 j
  have hgap : c ⬝ᵥ zStar.1.ofLp = b ⬝ᵥ zStar.2.1.ofLp :=
    (LinearProgramming.complementary_slackness_iff hxStar hyStar).mpr fun j ↦ by
      rw [hyStar_slack, mul_comm]; exact hzStar.2.2.1 j
  exact ⟨LinearProgramming.weak_duality hx hyStar, hgap.symm,
    LinearProgramming.weak_duality hxStar hy_feas⟩

/-- Central-path duality gap and primal suboptimality bound: for any strictly feasible central-path
point `zMu` with `x(μ) * s(μ) = μ e` and any KKT optimal point `zStar`:
(a) `b ⬝ᵥ yStar ≤ c ⬝ᵥ x(μ)`, `b ⬝ᵥ yStar = c ⬝ᵥ xStar`, and `b ⬝ᵥ y(μ) ≤ c ⬝ᵥ xStar`;
(b) `0 ≤ x(μ) ⬝ᵥ s(μ)` and `x(μ) ⬝ᵥ s(μ) = c ⬝ᵥ x(μ) - b ⬝ᵥ y(μ)`;
(c) `|c ⬝ᵥ x(μ) - c ⬝ᵥ xStar| ≤ c ⬝ᵥ x(μ) - b ⬝ᵥ y(μ) = x(μ) ⬝ᵥ s(μ) = n μ`. -/
theorem centralPath_dualityGap_and_suboptimality {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {μ : ℝ} {zMu zStar : PrimalDualSpace m n}
    (hzMu : zMu ∈ StrictlyFeasible A b c) (hcomp : zMu.1.ofLp * zMu.2.2.ofLp = fun _ ↦ μ)
    (hzStar : IsKktOptimal A b c zStar) :
    (b ⬝ᵥ zStar.2.1.ofLp ≤ c ⬝ᵥ zMu.1.ofLp ∧
      b ⬝ᵥ zStar.2.1.ofLp = c ⬝ᵥ zStar.1.ofLp ∧
      b ⬝ᵥ zMu.2.1.ofLp ≤ c ⬝ᵥ zStar.1.ofLp) ∧
    (0 ≤ zMu.1.ofLp ⬝ᵥ zMu.2.2.ofLp ∧
      zMu.1.ofLp ⬝ᵥ zMu.2.2.ofLp = c ⬝ᵥ zMu.1.ofLp - b ⬝ᵥ zMu.2.1.ofLp) ∧
    (|c ⬝ᵥ zMu.1.ofLp - c ⬝ᵥ zStar.1.ofLp| ≤ c ⬝ᵥ zMu.1.ofLp - b ⬝ᵥ zMu.2.1.ofLp ∧
      c ⬝ᵥ zMu.1.ofLp - b ⬝ᵥ zMu.2.1.ofLp = zMu.1.ofLp ⬝ᵥ zMu.2.2.ofLp ∧
      zMu.1.ofLp ⬝ᵥ zMu.2.2.ofLp = (n : ℝ) * μ) := by
  have hxMu : LinearProgramming.IsPrimalFeasible A b zMu.1.ofLp :=
    ⟨hzMu.1, fun i ↦ (hzMu.2.2.1 i).le⟩
  have hyMu : Aᵀ *ᵥ zMu.2.1.ofLp + zMu.2.2.ofLp = c ∧ ∀ i, 0 ≤ zMu.2.2.ofLp i :=
    ⟨hzMu.2.1, fun i ↦ (hzMu.2.2.2 i).le⟩
  have hweak := lp_weak_duality_of_isKktOptimal hxMu hyMu hzStar
  have hnonneg : 0 ≤ zMu.1.ofLp ⬝ᵥ zMu.2.2.ofLp :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hzMu.2.2.1 i).le (hzMu.2.2.2 i).le
  have hslack : LinearProgramming.dualSlack A c zMu.2.1.ofLp = zMu.2.2.ofLp := by
    rw [LinearProgramming.dualSlack_def, ← hzMu.2.1, add_sub_cancel_left]
  have hgap : zMu.1.ofLp ⬝ᵥ zMu.2.2.ofLp = c ⬝ᵥ zMu.1.ofLp - b ⬝ᵥ zMu.2.1.ofLp := by
    rw [LinearProgramming.primalObj_sub_dualObj_eq zMu.2.1.ofLp hxMu, hslack, dotProduct_comm]
  have habs : |c ⬝ᵥ zMu.1.ofLp - c ⬝ᵥ zStar.1.ofLp| ≤ c ⬝ᵥ zMu.1.ofLp - b ⬝ᵥ zMu.2.1.ofLp := by
    rw [abs_of_nonneg (by linarith [hweak.1, hweak.2.1])]
    linarith [hweak.2.2]
  have hnmu : zMu.1.ofLp ⬝ᵥ zMu.2.2.ofLp = (n : ℝ) * μ := by
    simp only [dotProduct, show ∀ i, zMu.1.ofLp i * zMu.2.2.ofLp i = μ from congrFun hcomp,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨hweak, ⟨hnonneg, hgap⟩, ⟨habs, hgap.symm, hnmu⟩⟩

/-! ### 4. Continuous Newton Flow and Exponential Residual Decay -/

/-- Continuous Newton differential-algebraic flow `-J(z(t)) z'(t) = F_μ(z(t))` on a domain
`I ⊆ ℝ`. -/
def IsContinuousNewtonFlowOn {m n : ℕ} (I : Set ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : ℝ → PrimalDualSpace m n) : Prop :=
  DifferentiableOn ℝ z I ∧
    ∀ t ∈ I, -kktJacobianCLM A (z t) (derivWithin z I t) = perturbedKktResidual A b c μ (z t)

/-- Definitional unfolding of `IsContinuousNewtonFlowOn`. -/
theorem isContinuousNewtonFlowOn_def {m n : ℕ} (I : Set ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : ℝ → PrimalDualSpace m n) :
    IsContinuousNewtonFlowOn I A b c μ z =
      (DifferentiableOn ℝ z I ∧
        ∀ t ∈ I, -kktJacobianCLM A (z t) (derivWithin z I t) =
          perturbedKktResidual A b c μ (z t)) := rfl

/-- Characterization of `IsContinuousNewtonFlowOn`. -/
@[simp, grind =] theorem isContinuousNewtonFlowOn_iff {m n : ℕ} (I : Set ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ)
    (z : ℝ → PrimalDualSpace m n) :
    IsContinuousNewtonFlowOn I A b c μ z ↔
      DifferentiableOn ℝ z I ∧
        ∀ t ∈ I, -kktJacobianCLM A (z t) (derivWithin z I t) =
          perturbedKktResidual A b c μ (z t) := Iff.rfl

/-- Global continuous Newton flow `-J(z(t)) z'(t) = F_μ(z(t))` on `[0, ∞)`. -/
def IsContinuousNewtonFlow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (μ : ℝ) (z : ℝ → PrimalDualSpace m n) : Prop :=
  IsContinuousNewtonFlowOn (Set.Ici 0) A b c μ z

/-- Definitional unfolding of `IsContinuousNewtonFlow`. -/
theorem isContinuousNewtonFlow_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (μ : ℝ) (z : ℝ → PrimalDualSpace m n) :
    IsContinuousNewtonFlow A b c μ z = IsContinuousNewtonFlowOn (Set.Ici 0) A b c μ z := rfl

/-- Characterization of `IsContinuousNewtonFlow`. -/
@[simp, grind =] theorem isContinuousNewtonFlow_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) (z : ℝ → PrimalDualSpace m n) :
    IsContinuousNewtonFlow A b c μ z ↔ IsContinuousNewtonFlowOn (Set.Ici 0) A b c μ z := Iff.rfl

/-- Equivalence between `-J(z) dz = F_μ(z)` and `Optimization.InteriorPoint.IsUnreducedNewtonStep`
with zero Hessian `Q = 0`. -/
theorem neg_kktJacobianCLM_eq_iff_isUnreducedNewtonStep {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ)
    (z dz : PrimalDualSpace m n) :
    -kktJacobianCLM A z dz = perturbedKktResidual A b c μ z ↔
      Optimization.InteriorPoint.IsUnreducedNewtonStep (0 : Matrix (Fin n) (Fin n) ℝ) A
        z.1.ofLp z.2.2.ofLp (-(A *ᵥ z.1.ofLp - b))
        (-(Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp - c))
        (-(z.1.ofLp * z.2.2.ofLp - fun _ ↦ μ))
        dz.1.ofLp dz.2.1.ofLp dz.2.2.ofLp := by
  rw [Optimization.InteriorPoint.isUnreducedNewtonStep_iff, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_zero, Matrix.zero_mulVec, zero_add]
  have h1 : -(kktJacobianCLM A z dz).1 = (perturbedKktResidual A b c μ z).1 ↔
      A *ᵥ dz.1.ofLp = -(A *ᵥ z.1.ofLp - b) := by
    rw [kktJacobianCLM_fst, perturbedKktResidual_fst, neg_eq_iff_eq_neg, ← WithLp.toLp_neg,
      ← (WithLp.equiv 2 _).apply_eq_iff_eq]; rfl
  have h2 : -(kktJacobianCLM A z dz).2.1 = (perturbedKktResidual A b c μ z).2.1 ↔
      Aᵀ *ᵥ dz.2.1.ofLp + dz.2.2.ofLp = -(Aᵀ *ᵥ z.2.1.ofLp + z.2.2.ofLp - c) := by
    rw [kktJacobianCLM_snd_fst, perturbedKktResidual_snd_fst, neg_eq_iff_eq_neg,
      ← WithLp.toLp_neg, ← (WithLp.equiv 2 _).apply_eq_iff_eq]; rfl
  have h3 : -(kktJacobianCLM A z dz).2.2 = (perturbedKktResidual A b c μ z).2.2 ↔
      (fun j ↦ z.2.2.ofLp j * dz.1.ofLp j + z.1.ofLp j * dz.2.2.ofLp j) =
        -(z.1.ofLp * z.2.2.ofLp - fun _ ↦ μ) := by
    rw [kktJacobianCLM_snd_snd, perturbedKktResidual_snd_snd, neg_eq_iff_eq_neg,
      ← WithLp.toLp_neg, ← (WithLp.equiv 2 _).apply_eq_iff_eq]; rfl
  rw [h1, h2, h3]

private lemma continuous_perturbedKktResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ) :
    Continuous (perturbedKktResidual A b c μ) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (hasFDerivAt_perturbedKktResidual A b c μ z).continuousAt

private lemma perturbedKktResidual_eq_exp_neg_smul_of_Icc {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ} {μ T : ℝ}
    {z : ℝ → PrimalDualSpace m n} (hT : 0 < T)
    (hcont : ContinuousOn z (Set.Icc 0 T))
    (hflow : IsContinuousNewtonFlowOn (Set.Ioo 0 T) A b c μ z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    perturbedKktResidual A b c μ (z t) = Real.exp (-t) • perturbedKktResidual A b c μ (z 0) := by
  let Fμ := perturbedKktResidual A b c μ
  let g : ℝ → ResidualSpace m n := fun τ ↦ Real.exp τ • Fμ (z τ)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    Real.continuous_exp.continuousOn.smul
      ((continuous_perturbedKktResidual A b c μ).comp_continuousOn hcont)
  have hg_hasDeriv : ∀ τ ∈ Set.Ioo 0 T, HasDerivAt g 0 τ := by
    intro τ hτ
    have hz_diff : DifferentiableAt ℝ z τ :=
      (hflow.1 τ hτ).differentiableAt (isOpen_Ioo.mem_nhds hτ)
    have hode : -kktJacobianCLM A (z τ) (deriv z τ) = Fμ (z τ) := by
      have h := hflow.2 τ hτ
      rwa [derivWithin_of_isOpen isOpen_Ioo hτ] at h
    have hF_deriv : HasDerivAt (fun s ↦ Fμ (z s)) (kktJacobianCLM A (z τ) (deriv z τ)) τ :=
      (hasFDerivAt_perturbedKktResidual A b c μ (z τ)).comp_hasDerivAt τ hz_diff.hasDerivAt
    have hsmul : HasDerivAt g
        (Real.exp τ • kktJacobianCLM A (z τ) (deriv z τ) + Real.exp τ • Fμ (z τ)) τ :=
      (Real.hasDerivAt_exp τ).smul hF_deriv
    have hzero : Real.exp τ • kktJacobianCLM A (z τ) (deriv z τ) + Real.exp τ • Fμ (z τ) = 0 := by
      rw [← smul_add, ← hode, add_neg_cancel, smul_zero]
    rwa [hzero] at hsmul
  have hconst : ∀ ⦃u v : ℝ⦄, u ∈ Set.Ioo 0 T → v ∈ Set.Ioo 0 T → g u = g v :=
    fun _ _ hu hv ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ hτ ↦ (hg_hasDeriv τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hg_hasDeriv τ hτ).deriv) hu hv
  let m₀ : ℝ := T / 2
  have hm₀ : m₀ ∈ Set.Ioo 0 T := ⟨div_pos hT zero_lt_two, half_lt_self hT⟩
  have h_eq_m₀ : ∀ ⦃s : ℝ⦄, s ∈ Set.Icc 0 T → g s = g m₀ := fun s hs ↦ by
    have hneBot : (nhdsWithin s (Set.Ioo 0 T)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hT.ne]; exact hs)
    exact tendsto_nhds_unique
      ((hg_cont s hs).mono_left (nhdsWithin_mono s Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hconst hτ hm₀).symm))
  have hgt : g t = g 0 := (h_eq_m₀ ht).trans (h_eq_m₀ ⟨le_rfl, hT.le⟩).symm
  calc Fμ (z t)
      = (Real.exp (-t) * Real.exp t) • Fμ (z t) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-t) • g t := by rw [smul_smul]
    _ = Real.exp (-t) • g 0 := by rw [hgt]
    _ = Real.exp (-t) • Fμ (z 0) := by simp [g]

/-- Exact exponential decay `F_μ(z(t)) = exp(-t) • F_μ(z(0))` along any global continuous Newton
flow trajectory for `t ≥ 0`. -/
theorem perturbedKktResidual_along_flow {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {μ : ℝ} {z : ℝ → PrimalDualSpace m n}
    (hflow : IsContinuousNewtonFlow A b c μ z) {t : ℝ} (ht : 0 ≤ t) :
    perturbedKktResidual A b c μ (z t) = Real.exp (-t) • perturbedKktResidual A b c μ (z 0) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · refine perturbedKktResidual_eq_exp_neg_smul_of_Icc ht_pos
      (hflow.1.continuousOn.mono fun _ h ↦ h.1) ?_ ⟨ht_pos.le, le_rfl⟩
    refine ⟨hflow.1.mono fun _ h ↦ h.1.le, fun τ hτ ↦ ?_⟩
    have hnhds : Set.Ici (0 : ℝ) ∈ nhds τ :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ) fun _ h ↦ h.1.le
    have h1 := hflow.2 τ hτ.1.le
    rw [derivWithin_of_mem_nhds hnhds] at h1
    rw [derivWithin_of_isOpen isOpen_Ioo hτ, h1]

/-- Coordinatewise `exp(-t)` decay of every component across all three blocks of
`perturbedKktResidual A b c μ (z t)` along a continuous Newton flow trajectory. -/
theorem perturbedKktResidual_block_decay {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {μ : ℝ} {z : ℝ → PrimalDualSpace m n}
    (hflow : IsContinuousNewtonFlow A b c μ z) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i : Fin m, (perturbedKktResidual A b c μ (z t)).1.ofLp i =
      Real.exp (-t) * (perturbedKktResidual A b c μ (z 0)).1.ofLp i) ∧
    (∀ j : Fin n, (perturbedKktResidual A b c μ (z t)).2.1.ofLp j =
      Real.exp (-t) * (perturbedKktResidual A b c μ (z 0)).2.1.ofLp j) ∧
    (∀ j : Fin n, (perturbedKktResidual A b c μ (z t)).2.2.ofLp j =
      Real.exp (-t) * (perturbedKktResidual A b c μ (z 0)).2.2.ofLp j) := by
  have h := perturbedKktResidual_along_flow hflow ht
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simpa using congrArg (fun w : ResidualSpace m n ↦ w.1.ofLp i) h
  · simpa using congrArg (fun w : ResidualSpace m n ↦ w.2.1.ofLp j) h
  · simpa using congrArg (fun w : ResidualSpace m n ↦ w.2.2.ofLp j) h

/-- Squared Euclidean residual decay
`euclidNormSq (F_μ(z(t))) = exp(-2t) * euclidNormSq (F_μ(z(0)))` along a continuous Newton flow
trajectory. -/
theorem euclidNormSq_perturbedKktResidual_along_flow {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {μ : ℝ} {z : ℝ → PrimalDualSpace m n}
    (hflow : IsContinuousNewtonFlow A b c μ z) {t : ℝ} (ht : 0 ≤ t) :
    euclidNormSq (perturbedKktResidual A b c μ (z t)) =
      Real.exp (-2 * t) * euclidNormSq (perturbedKktResidual A b c μ (z 0)) := by
  rw [perturbedKktResidual_along_flow hflow ht, euclidNormSq_smul, ← Real.exp_nat_mul]
  ring_nf

/-- Convergence of `euclidNormSq (F_μ(z(t)))` to `0` as `t → ∞`. -/
theorem tendsto_euclidNormSq_perturbedKktResidual_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ} {μ : ℝ}
    {z : ℝ → PrimalDualSpace m n} (hflow : IsContinuousNewtonFlow A b c μ z) :
    Filter.Tendsto (fun t ↦ euclidNormSq (perturbedKktResidual A b c μ (z t)))
      Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id)
  have hmul : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (-2 * t) * euclidNormSq (perturbedKktResidual A b c μ (z 0)))
      Filter.atTop (nhds 0) := by
    simpa using hexp.mul_const (euclidNormSq (perturbedKktResidual A b c μ (z 0)))
  refine hmul.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
  exact (euclidNormSq_perturbedKktResidual_along_flow hflow ht).symm

/-- Convergence of `‖F_μ(z(t))‖` to `0` as `t → ∞`. -/
theorem tendsto_norm_perturbedKktResidual_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ} {μ : ℝ}
    {z : ℝ → PrimalDualSpace m n} (hflow : IsContinuousNewtonFlow A b c μ z) :
    Filter.Tendsto (fun t ↦ ‖perturbedKktResidual A b c μ (z t)‖) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hmul : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (-t) * ‖perturbedKktResidual A b c μ (z 0)‖)
      Filter.atTop (nhds 0) := by
    simpa using hexp.mul_const ‖perturbedKktResidual A b c μ (z 0)‖
  refine hmul.congr' (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
  dsimp only
  rw [perturbedKktResidual_along_flow hflow ht, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos (-t)).le]

/-- Every cluster point `zStar` of a continuous Newton flow trajectory as `t → ∞` satisfies
`perturbedKktResidual A b c μ zStar = 0`. -/
theorem perturbedKktResidual_eq_zero_of_mapClusterPt {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ} {μ : ℝ}
    {z : ℝ → PrimalDualSpace m n} {zStar : PrimalDualSpace m n}
    (hflow : IsContinuousNewtonFlow A b c μ z)
    (hz : MapClusterPt zStar Filter.atTop z) :
    perturbedKktResidual A b c μ zStar = 0 := by
  let Fμ := perturbedKktResidual A b c μ
  have hFμ_zero : Filter.Tendsto Fμ (Filter.map z Filter.atTop) (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_perturbedKktResidual_zero hflow)
  have hL : (nhds (Fμ zStar) ⊓ nhds (0 : ResidualSpace m n)).NeBot :=
    hz.map (continuous_perturbedKktResidual A b c μ).continuousAt hFμ_zero
  exact tendsto_nhds_unique (f := id) inf_le_left inf_le_right

/-- If `0 < μ` and `(x(t), s(t)) > 0` for all `t ≥ 0` along a continuous Newton flow trajectory,
then every cluster point `zStar` as `t → ∞` lies in `StrictlyFeasible A b c`. -/
theorem mem_strictlyFeasible_of_mapClusterPt {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ} {μ : ℝ}
    {z : ℝ → PrimalDualSpace m n} {zStar : PrimalDualSpace m n}
    (hflow : IsContinuousNewtonFlow A b c μ z)
    (hz : MapClusterPt zStar Filter.atTop z)
    (hμ : 0 < μ)
    (hpos : ∀ t ≥ 0, (∀ i, 0 < (z t).1.ofLp i) ∧ (∀ i, 0 < (z t).2.2.ofLp i)) :
    zStar ∈ StrictlyFeasible A b c := by
  have hres := perturbedKktResidual_eq_zero_of_mapClusterPt hflow hz
  have hAx : A *ᵥ zStar.1.ofLp = b := by
    have h1 : (perturbedKktResidual A b c μ zStar).1 = 0 := by rw [hres]; rfl
    rw [perturbedKktResidual_fst, ← (WithLp.equiv 2 _).apply_eq_iff_eq] at h1
    exact sub_eq_zero.mp h1
  have hATy : Aᵀ *ᵥ zStar.2.1.ofLp + zStar.2.2.ofLp = c := by
    have h2 : (perturbedKktResidual A b c μ zStar).2.1 = 0 := by rw [hres]; rfl
    rw [perturbedKktResidual_snd_fst, ← (WithLp.equiv 2 _).apply_eq_iff_eq] at h2
    exact sub_eq_zero.mp h2
  have hcomp : ∀ i, zStar.1.ofLp i * zStar.2.2.ofLp i = μ := by
    have h3 : (perturbedKktResidual A b c μ zStar).2.2 = 0 := by rw [hres]; rfl
    rw [perturbedKktResidual_snd_snd, ← (WithLp.equiv 2 _).apply_eq_iff_eq] at h3
    exact fun i ↦ sub_eq_zero.mp (congrFun h3 i)
  have hL : (nhds zStar ⊓ Filter.map z Filter.atTop).NeBot := hz
  have hx_nonneg (i : Fin n) : 0 ≤ zStar.1.ofLp i :=
    ge_of_tendsto
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
        continuous_fst).continuousAt.tendsto.mono_left inf_le_left)
      (Filter.mem_inf_of_right (g := Filter.map z Filter.atTop)
        ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ((hpos t ht).1 i).le))
  have hs_nonneg (i : Fin n) : 0 ≤ zStar.2.2.ofLp i :=
    ge_of_tendsto
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
        (continuous_snd.comp continuous_snd)).continuousAt.tendsto.mono_left inf_le_left)
      (Filter.mem_inf_of_right (g := Filter.map z Filter.atTop)
        ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ((hpos t ht).2 i).le))
  refine ⟨hAx, hATy, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine lt_of_le_of_ne (hx_nonneg i) fun hx0 ↦ hμ.ne ?_
    simpa [← hx0] using hcomp i
  · refine lt_of_le_of_ne (hs_nonneg i) fun hs0 ↦ hμ.ne ?_
    simpa [← hs0] using hcomp i

/-- Impossibility of finite-time convergence to a zero of `F_μ`: for any `T > 0`, if `z` is
continuous on `[0, T]`, solves the continuous Newton flow on `(0, T)`, and `F_μ(z(0)) ≠ 0`, then
`F_μ(z(T)) ≠ 0`, and for any `zStar` with `F_μ(zStar) = 0`, `z(T) ≠ zStar` and `z(t)` cannot
tend to `zStar` as `t → T⁻`. -/
theorem not_tendsto_perturbedKktResidual_sol_finite_interval {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ} {μ T : ℝ}
    {z : ℝ → PrimalDualSpace m n} (hT : 0 < T)
    (hcont : ContinuousOn z (Set.Icc 0 T))
    (hflow : IsContinuousNewtonFlowOn (Set.Ioo 0 T) A b c μ z)
    (hz0 : perturbedKktResidual A b c μ (z 0) ≠ 0) :
    perturbedKktResidual A b c μ (z T) ≠ 0 ∧
      ∀ zStar, perturbedKktResidual A b c μ zStar = 0 →
        z T ≠ zStar ∧ ¬ Filter.Tendsto z (nhdsWithin T (Set.Iio T)) (nhds zStar) := by
  have hresT :
      perturbedKktResidual A b c μ (z T) = Real.exp (-T) • perturbedKktResidual A b c μ (z 0) :=
    perturbedKktResidual_eq_exp_neg_smul_of_Icc hT hcont hflow ⟨hT.le, le_rfl⟩
  have hne : perturbedKktResidual A b c μ (z T) ≠ 0 := by
    rw [hresT]; exact smul_ne_zero (Real.exp_ne_zero (-T)) hz0
  refine ⟨hne, fun zStar hzStar ↦ ?_⟩
  have hTzStar : z T ≠ zStar := fun heq ↦ hne (heq ▸ hzStar)
  refine ⟨hTzStar, fun htend ↦ ?_⟩
  have hle : nhdsWithin T (Set.Iio T) ≤ nhdsWithin T (Set.Icc 0 T) := by
    rw [nhdsWithin_le_iff]
    exact Filter.mem_of_superset
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)) self_mem_nhdsWithin)
      fun t ⟨ht0, htT⟩ ↦ ⟨ht0.le, htT.le⟩
  have hcontT : Filter.Tendsto z (nhdsWithin T (Set.Iio T)) (nhds (z T)) :=
    (hcont T ⟨hT.le, le_rfl⟩).mono_left hle
  have hneBot : (nhdsWithin T (Set.Iio T)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
  exact hTzStar (tendsto_nhds_unique hcontT htend)

/-- Concrete `1 × 1` non-vacuity benchmark witness: an explicit non-constant exponentially decaying
trajectory `z(t) = (1, exp(-t), 1 + exp(-t))` solving the continuous Newton flow on `[0, ∞)` with
nonzero initial residual, strictly positive `(x(t), s(t)) > 0`, and strictly feasible central-path
limit `(1, 0, 1)`, alongside a KKT optimal point `(1, 1, 0)`. -/
theorem exists_continuousNewtonFlow_solution :
    ∃ z : ℝ → PrimalDualSpace 1 1,
      IsContinuousNewtonFlow (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ 1) (fun _ ↦ 1) 1 z ∧
      perturbedKktResidual (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ 1) (fun _ ↦ 1) 1 (z 0) ≠ 0 ∧
      (∀ t ≥ 0, (∀ i, 0 < (z t).1.ofLp i) ∧ (∀ i, 0 < (z t).2.2.ofLp i)) ∧
      (∃ zStar : PrimalDualSpace 1 1,
        MapClusterPt zStar Filter.atTop z ∧
        zStar ∈ StrictlyFeasible (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) (fun _ ↦ 1) ∧
        perturbedKktResidual (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (fun _ ↦ 1) (fun _ ↦ 1) 1 zStar = 0) ∧
      (∃ zOpt : PrimalDualSpace 1 1,
        IsKktOptimal (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) (fun _ ↦ 1) zOpt) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let c : Fin 1 → ℝ := fun _ ↦ 1
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let z : ℝ → PrimalDualSpace 1 1 :=
    fun t ↦ (e₁, Real.exp (-t) • e₁, (1 + Real.exp (-t)) • e₁)
  have hz_deriv : ∀ t : ℝ,
      HasDerivAt z ((0 : EuclideanSpace ℝ (Fin 1)), (-Real.exp (-t)) • e₁, (-Real.exp (-t)) • e₁)
        t := fun t ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h3 : HasDerivAt (fun τ : ℝ ↦ (1 + Real.exp (-τ)) • e₁) ((-Real.exp (-t)) • e₁) t := by
      simpa using (hexp.const_add 1).smul_const e₁
    exact (hasDerivAt_const t e₁).prodMk ((hexp.smul_const e₁).prodMk h3)
  have hflow : IsContinuousNewtonFlow A b c 1 z := by
    rw [isContinuousNewtonFlow_iff, isContinuousNewtonFlowOn_iff]
    refine ⟨fun t _ ↦ (hz_deriv t).differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
    rw [(hz_deriv t).differentiableAt.derivWithin (uniqueDiffOn_Ici 0 t ht), (hz_deriv t).deriv]
    refine Prod.ext (PiLp.ext fun i ↦ ?_)
      (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
    · simp [z, A, b, e₁]
    · simp [z, A, c, e₁]; ring
    · simp [z, e₁]
  have hz0 : perturbedKktResidual A b c 1 (z 0) ≠ 0 := fun h0 ↦ by
    have h3 := congrArg (fun w : ResidualSpace 1 1 ↦ w.2.2.ofLp 0) h0
    simp [z, e₁] at h3
  have hpos : ∀ t ≥ 0, (∀ i, 0 < (z t).1.ofLp i) ∧ (∀ i, 0 < (z t).2.2.ofLp i) := fun t _ ↦
    ⟨fun i ↦ by simp [z, e₁], fun i ↦ by
      simp only [z, e₁, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_one]; positivity⟩
  let zStar : PrimalDualSpace 1 1 := (e₁, 0, e₁)
  have hzStar_tend : Filter.Tendsto z Filter.atTop (nhds zStar) := by
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    have h2 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t) • e₁) Filter.atTop (nhds 0) := by
      simpa using hexp.smul_const e₁
    have h3 : Filter.Tendsto (fun t : ℝ ↦ (1 + Real.exp (-t)) • e₁) Filter.atTop (nhds e₁) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hexp).smul_const e₁
    rw [nhds_prod_eq, nhds_prod_eq]
    exact tendsto_const_nhds.prodMk (h2.prodMk h3)
  have hzStar_feas : zStar ∈ StrictlyFeasible A b c :=
    ⟨by ext i; simp [A, b, zStar, e₁], by ext i; simp [A, c, zStar, e₁],
      fun i ↦ by simp [zStar, e₁], fun i ↦ by simp [zStar, e₁]⟩
  have hzStar_res : perturbedKktResidual A b c 1 zStar = 0 := by
    refine Prod.ext (PiLp.ext fun i ↦ ?_)
      (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_)) <;>
      simp [A, b, c, zStar, e₁]
  let zOpt : PrimalDualSpace 1 1 := (e₁, e₁, 0)
  have hzOpt : IsKktOptimal A b c zOpt :=
    ⟨by ext i; simp [A, b, zOpt, e₁], by ext i; simp [A, c, zOpt, e₁],
      fun i ↦ by simp [zOpt, e₁], fun i ↦ by simp [zOpt, e₁], fun i ↦ by simp [zOpt]⟩
  exact ⟨z, hflow, hz0, hpos, ⟨zStar, hzStar_tend.mapClusterPt, hzStar_feas, hzStar_res⟩,
    ⟨zOpt, hzOpt⟩⟩

end Papers.arxiv_2006_07568
