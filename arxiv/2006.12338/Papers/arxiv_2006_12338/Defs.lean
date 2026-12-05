module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Ferdinando Fioretto,
   Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson, "Differentially Private Convex
   Optimization with Feasibility Guarantees", arXiv:2006.12338 (v1),
   https://arxiv.org/abs/2006.12338. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import PaperLib.Optimization.ChanceConstrained.Basic

import Mathlib.Analysis.Convex.Basic

/-!
# Definitions for Differentially Private Convex Optimization with Feasibility Guarantees

Core mathematical structures, query specifications, stochastic chance-constrained optimization
models, randomized query mechanisms, iterative rejection-sampling composition operators, and
energy network flow models for Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck,
Jalal Kazempour, and Pierre Pinson, *Differentially Private Convex Optimization with Feasibility
Guarantees* (`arXiv:2006.12338v1`), formalized under standard Lean axioms.

## Main declarations

- **Base problem & sensitivity**: `BaseProblem`, `BaseProblem.feasibleSet`,
  `BaseProblem.IsFeasible`, `BaseProblem.IsOptimal`, `AlphaIndistinguishable`,
  `HasL1Sensitivity`, `HasL2Sensitivity`, `IsAlphaDPOn`, `IsPureAlphaDPOn`,
  `l1VecNorm`, `l2VecNorm`.
- **Affine recourse & query constraints**: `affineRecourse`, `IsDiagSelector`,
  `selectorMatrix`, `diagOnesOuter`, `IdentityRecourseSet`, `IsDisjointSumMatrix`,
  `SumRecourseSet`, `IsImplementableQuery`.
- **Chance-constrained program & balance equations**: `IsChanceConstrainedFeasible`,
  `SatisfiesBalanceEquations`, `expectedCost`, `optimalityLoss`, `expectedOptimalityLoss`.
- **PIQ / PSQ & Gaussian / iterative composition mechanisms**: `piqMaskedLaplaceNoise`,
  `piqLaplaceNoise`, `piqReleaseMeasure`, `psqReleaseMeasure`, `isotropicGaussianNoise`,
  `piqGaussianMeasure`, `psqGaussianMeasure`, `iterStepBound`, `sequentialAcceptSelect`.
- **Reformulations & variance control**: `quadraticCost`, `analyticQuadraticExpectedCost`,
  `SatisfiesAnalyticSOCP`, `lossVarianceTradeoffObj`, `totalSolutionVariance`,
  `solutionStdDevFrobenius`, `variableVarianceTradeoffObj`.
- **Energy resource allocation (DC-OPF)**: `EnergyNetwork`, `EnergyNetwork.edgeFlow`,
  `EnergyNetwork.laplacian`, `EnergyNetwork.IsFeasibleAllocation`,
  `EnergyNetwork.IsOptimalAllocation`.

## Source correspondence

- `arxiv.tex`:
  - Equation `(1)` (`\label{base_problem}`, lines 294–299) and Section 2
    (`\label{sec:preliminaries}`, lines 327–354): `BaseProblem`, `AlphaIndistinguishable`,
    `HasL1Sensitivity`, `HasL2Sensitivity`.
  - Equation `(2)` (`\label{rand_sol}`, lines 376–378), Definition 1 (`\label{def:identity_query}`,
    lines 382–407), Definition 2 (`\label{def:sum_query}`, lines 409–424), Equations `(3a)`–`(3c)`
    (`\label{cc_problem_v2}`, lines 431–437), and Equation `(4)` (`\label{balance}`, lines 444–447):
    `affineRecourse`, `IsDiagSelector`, `IdentityRecourseSet`, `IsDisjointSumMatrix`,
    `SumRecourseSet`, `IsChanceConstrainedFeasible`, `SatisfiesBalanceEquations`,
    `IsImplementableQuery`.
  - Algorithms 1–2 (`\label{alg:identity}`, `\label{alg:linear}`, lines 486–530) and Algorithms 3–4
    (`\label{alg:identity2}`, `\label{alg:linear2}`, lines 1062–1107): `piqLaplaceNoise`,
    `piqReleaseMeasure`, `psqReleaseMeasure`, `piqGaussianMeasure`, `psqGaussianMeasure`,
    `iterStepBound`, `sequentialAcceptSelect`.
  - Equations `(10a)`–`(10d)` (`\label{problem_det}`, lines 625–635): `EnergyNetwork`,
    `EnergyNetwork.edgeFlow`, `EnergyNetwork.laplacian`, `EnergyNetwork.IsFeasibleAllocation`.

## Formalization notes

See `Papers/arxiv-2006.12338/README.md` (`## Formalization Notes`) for notes on parenthesization in
Equation (5) of Theorem 3 (`S(z̃(d) + Z(d)ξ)` vs `S(z̃(d) + Z(d))ξ`) and the noise-scale typo in
line 2 of Algorithm 4 (`T Δ_α / ε` vs `T Δ_α ε`).
-/

public section

namespace Papers.arxiv_2006_12338

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix ENNReal NNReal

/-! ### 1. Vector $\ell_1$ and $\ell_2$ norms and matrix helpers -/

section NormsAndHelpers

variable {ι : Type*}

/-- The $\ell_1$ norm $\sum_{i} |v_i|$ of a finitely indexed real vector
$v : \iota \to \mathbb{R}$. -/
def l1VecNorm [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, |v i|

theorem l1VecNorm_def [Fintype ι] (v : ι → ℝ) :
    l1VecNorm v = ∑ i : ι, |v i| := by rfl

@[simp]
theorem l1VecNorm_apply [Fintype ι] (v : ι → ℝ) :
    l1VecNorm v = ∑ i : ι, |v i| := by rfl

/-- The $\ell_1$ vector norm is nonnegative. -/
theorem l1VecNorm_nonneg [Fintype ι] (v : ι → ℝ) : 0 ≤ l1VecNorm v :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)

/-- The $\ell_1$ vector norm of the zero vector is zero. -/
theorem l1VecNorm_zero [Fintype ι] : l1VecNorm (0 : ι → ℝ) = 0 := by
  simp

/-- Symmetry $\|v - w\|_1 = \|w - v\|_1$ for `l1VecNorm`. -/
theorem l1VecNorm_sub_comm [Fintype ι] (v w : ι → ℝ) :
    l1VecNorm (v - w) = l1VecNorm (w - v) :=
  Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (v i) (w i)

/-- The $\ell_2$ Euclidean norm $\sqrt{\sum_i v_i^2}$ of a finitely indexed real vector
$v : \iota \to \mathbb{R}$, matching the canonical norm on `EuclideanSpace ℝ ι`. -/
noncomputable def l2VecNorm [Fintype ι] (v : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖

theorem l2VecNorm_def [Fintype ι] (v : ι → ℝ) :
    l2VecNorm v = ‖WithLp.toLp 2 v‖ := by rfl

/-- Explicit sum-of-squares formula for `l2VecNorm`. -/
theorem l2VecNorm_eq_sqrt_sum_sq [Fintype ι] (v : ι → ℝ) :
    l2VecNorm v = Real.sqrt (∑ i : ι, v i ^ 2) := by
  rw [l2VecNorm_def, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- The $\ell_2$ vector norm is nonnegative. -/
theorem l2VecNorm_nonneg [Fintype ι] (v : ι → ℝ) : 0 ≤ l2VecNorm v := by
  rw [l2VecNorm_def]
  exact norm_nonneg _

@[simp]
theorem l2VecNorm_zero [Fintype ι] : l2VecNorm (0 : ι → ℝ) = 0 := by
  rw [l2VecNorm_def]
  simp

/-- Symmetry $\|v - w\|_2 = \|w - v\|_2$ for `l2VecNorm`. -/
theorem l2VecNorm_sub_comm [Fintype ι] (v w : ι → ℝ) :
    l2VecNorm (v - w) = l2VecNorm (w - v) := by
  rw [l2VecNorm_def, l2VecNorm_def]
  simpa using norm_sub_rev (WithLp.toLp 2 v) (WithLp.toLp 2 w)

/-- Extracts the diagonal entries of a square matrix $M$ as a vector $\mathrm{diagv}(M)$. -/
def diagVec (M : Matrix ι ι ℝ) : ι → ℝ :=
  Matrix.diag M

theorem diagVec_def (M : Matrix ι ι ℝ) : diagVec M = Matrix.diag M := by rfl

@[simp]
theorem diagVec_apply (M : Matrix ι ι ℝ) (i : ι) : diagVec M i = M i i := by rfl

/-- Outer product $\mathrm{diagv}(I)\,\mathbf{1}^\top$ appearing in the off-diagonal recourse mask
$I - \mathrm{diagv}(I)\mathbf{1}^\top$ of the identity query constraint set. -/
def diagOnesOuter (I : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i _ ↦ diagVec I i

theorem diagOnesOuter_def (I : Matrix ι ι ℝ) :
    diagOnesOuter I = Matrix.of fun i _ ↦ diagVec I i := by rfl

@[simp]
theorem diagOnesOuter_apply (I : Matrix ι ι ℝ) (i j : ι) :
    diagOnesOuter I i j = I i i := by rfl

end NormsAndHelpers

/-! ### 2. Parametric constrained convex optimization and $\alpha$-indistinguishability -/

section BaseOptimizationAndPrivacy

/-- Parametric constrained optimization problem $\min_{z \ge 0} c(z)$ subject to
$A z \le b$ and $G z = d$, where $(c, A, b, G)$ are public parameters and $d \in \mathbb{R}^\ell$
is the private demand/right-hand-side vector. -/
@[ext]
structure BaseProblem (m ell n : ℕ) where
  /-- Convex objective cost function $c : (\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{R}$. -/
  cost : (Fin n → ℝ) → ℝ
  /-- Public inequality constraint matrix $A \in \mathbb{R}^{m \times n}$. -/
  ineqMat : Matrix (Fin m) (Fin n) ℝ
  /-- Public inequality right-hand side vector $b \in \mathbb{R}^m$. -/
  ineqRhs : Fin m → ℝ
  /-- Public equality constraint matrix $G \in \mathbb{R}^{\ell \times n}$. -/
  eqMat : Matrix (Fin ell) (Fin n) ℝ
  /-- Convexity of the cost function $c$ on $\mathbb{R}^n$. -/
  convex_cost : ConvexOn ℝ Set.univ cost

namespace BaseProblem

variable {m ell n : ℕ} (P : BaseProblem m ell n)

/-- Pointwise feasibility of $z \in \mathbb{R}^n$ for the affine constraints $A z \le b$ and
$G z = d$ on the nonnegative orthant $z \ge 0$. -/
def IsFeasible (d : Fin ell → ℝ) (z : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, 0 ≤ z j) ∧ P.ineqMat *ᵥ z ≤ P.ineqRhs ∧ P.eqMat *ᵥ z = d

theorem isFeasible_def (d : Fin ell → ℝ) (z : Fin n → ℝ) :
    P.IsFeasible d z =
      ((∀ j : Fin n, 0 ≤ z j) ∧ P.ineqMat *ᵥ z ≤ P.ineqRhs ∧ P.eqMat *ᵥ z = d) := by rfl

@[simp]
theorem isFeasible_iff {d : Fin ell → ℝ} {z : Fin n → ℝ} :
    P.IsFeasible d z ↔
      (∀ j : Fin n, 0 ≤ z j) ∧ P.ineqMat *ᵥ z ≤ P.ineqRhs ∧ P.eqMat *ᵥ z = d := by rfl

/-- Affine-constraint feasibility $A z \le b \wedge G z = d$ (used when sign bounds $z \ge 0$
are already encoded as rows of $A z \le b$). -/
def IsAffineFeasible (d : Fin ell → ℝ) (z : Fin n → ℝ) : Prop :=
  P.ineqMat *ᵥ z ≤ P.ineqRhs ∧ P.eqMat *ᵥ z = d

theorem isAffineFeasible_def (d : Fin ell → ℝ) (z : Fin n → ℝ) :
    P.IsAffineFeasible d z = (P.ineqMat *ᵥ z ≤ P.ineqRhs ∧ P.eqMat *ᵥ z = d) := by rfl

@[simp]
theorem isAffineFeasible_iff {d : Fin ell → ℝ} {z : Fin n → ℝ} :
    P.IsAffineFeasible d z ↔ P.ineqMat *ᵥ z ≤ P.ineqRhs ∧ P.eqMat *ᵥ z = d := by rfl

/-- The feasible polytope $\mathcal{Z}(d) = \{z \ge 0 \mid A z \le b,\; G z = d\}$. -/
def feasibleSet (d : Fin ell → ℝ) : Set (Fin n → ℝ) :=
  {z | P.IsFeasible d z}

theorem feasibleSet_def (d : Fin ell → ℝ) :
    P.feasibleSet d = {z | P.IsFeasible d z} := by rfl

@[simp]
theorem mem_feasibleSet_iff {d : Fin ell → ℝ} {z : Fin n → ℝ} :
    z ∈ P.feasibleSet d ↔ P.IsFeasible d z := by rfl

/-- Convexity of the feasible region $\mathcal{Z}(d)$ for every dataset $d$. -/
theorem convex_feasibleSet (d : Fin ell → ℝ) : Convex ℝ (P.feasibleSet d) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_feasibleSet_iff, isFeasible_iff] at hz₁ hz₂ ⊢
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hz₁.1 j)) (mul_nonneg hb (hz₂.1 j)), ?_, ?_⟩
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_add, mulVec_smul]
    calc a * (P.ineqMat *ᵥ z₁) i + b * (P.ineqMat *ᵥ z₂) i
        ≤ a * P.ineqRhs i + b * P.ineqRhs i :=
          add_le_add (mul_le_mul_of_nonneg_left (hz₁.2.1 i) ha)
            (mul_le_mul_of_nonneg_left (hz₂.2.1 i) hb)
      _ = (a + b) * P.ineqRhs i := by ring
      _ = P.ineqRhs i := by rw [hab, one_mul]
  · rw [mulVec_add, mulVec_smul, mulVec_smul, hz₁.2.2, hz₂.2.2, ← add_smul, hab, one_smul]

/-- Global optimality of $z^\star$ for `P` on dataset $d$. -/
def IsOptimal (d : Fin ell → ℝ) (zStar : Fin n → ℝ) : Prop :=
  P.IsFeasible d zStar ∧ ∀ z, P.IsFeasible d z → P.cost zStar ≤ P.cost z

theorem isOptimal_def (d : Fin ell → ℝ) (zStar : Fin n → ℝ) :
    P.IsOptimal d zStar =
      (P.IsFeasible d zStar ∧ ∀ z, P.IsFeasible d z → P.cost zStar ≤ P.cost z) := by rfl

@[simp]
theorem isOptimal_iff {d : Fin ell → ℝ} {zStar : Fin n → ℝ} :
    P.IsOptimal d zStar ↔
      P.IsFeasible d zStar ∧ ∀ z, P.IsFeasible d z → P.cost zStar ≤ P.cost z := by rfl

end BaseProblem

/-- Metric $\alpha$-indistinguishability relation $d \sim_\alpha d'$ (Chatzikokolakis et al., 2013):
two input vectors $d, d' : \iota \to \mathbb{R}$ are $\alpha$-neighboring if they agree in all
coordinates except possibly one coordinate $i$, where $|d_i - d'_i| \le \alpha$. -/
def AlphaIndistinguishable {ι : Type*} (α : ℝ) (d d' : ι → ℝ) : Prop :=
  ∃ i : ι, |d i - d' i| ≤ α ∧ ∀ j : ι, j ≠ i → d j = d' j

theorem alphaIndistinguishable_def {ι : Type*} (α : ℝ) (d d' : ι → ℝ) :
    AlphaIndistinguishable α d d' =
      (∃ i : ι, |d i - d' i| ≤ α ∧ ∀ j : ι, j ≠ i → d j = d' j) := by rfl

@[simp]
theorem alphaIndistinguishable_iff {ι : Type*} {α : ℝ} {d d' : ι → ℝ} :
    AlphaIndistinguishable α d d' ↔
      ∃ i : ι, |d i - d' i| ≤ α ∧ ∀ j : ι, j ≠ i → d j = d' j := by rfl

/-- Symmetry of $\alpha$-indistinguishability. -/
theorem AlphaIndistinguishable.symm {ι : Type*} {α : ℝ} {d d' : ι → ℝ}
    (h : AlphaIndistinguishable α d d') : AlphaIndistinguishable α d' d := by
  rcases h with ⟨i, hi, hj⟩
  exact ⟨i, by rwa [abs_sub_comm], fun j hji ↦ (hj j hji).symm⟩

/-- Reflexivity of $\alpha$-indistinguishability on a nonempty index set when $0 \le \alpha$. -/
theorem alphaIndistinguishable_refl {ι : Type*} [Nonempty ι] {α : ℝ} (hα : 0 ≤ α)
    (d : ι → ℝ) : AlphaIndistinguishable α d d := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨i₀, by simp [hα], fun _ _ ↦ rfl⟩

/-- Any $\alpha$-indistinguishable pair satisfies `InformationTheory.AdjacentDatasets`. -/
theorem AlphaIndistinguishable.adjacentDatasets {ell : ℕ} {α : ℝ} {d d' : Fin ell → ℝ}
    (h : AlphaIndistinguishable α d d') : InformationTheory.AdjacentDatasets d d' := by
  rcases h with ⟨i, _, hj⟩
  exact InformationTheory.adjacentDatasets_iff _ _ |>.mpr ⟨i, hj⟩

/-- Two $\alpha$-indistinguishable vectors satisfy $\|d - d'\|_1 \le \alpha$. -/
theorem AlphaIndistinguishable.l1VecNorm_sub_le {ι : Type*} [Fintype ι] {α : ℝ}
    {d d' : ι → ℝ} (h : AlphaIndistinguishable α d d') :
    l1VecNorm (d - d') ≤ α := by
  classical
  rcases h with ⟨i, hi, hj⟩
  have hsum : ∑ j : ι, |d j - d' j| = |d i - d' i| :=
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [hj j hji])
      (fun hi' ↦ absurd (Finset.mem_univ i) hi')
  simpa [l1VecNorm_def, hsum] using hi

/-- Global $\ell_1$-sensitivity bound $\Delta_\alpha$ of a deterministic mapping
$\mathcal{M} : (\iota \to \mathbb{R}) \to (\kappa \to \mathbb{R})$ on an admissible domain
$D \subseteq (\iota \to \mathbb{R})$ under $\alpha$-indistinguishability. -/
def HasL1Sensitivity {ι κ : Type*} [Fintype κ] (α : ℝ) (D : Set (ι → ℝ))
    (M : (ι → ℝ) → (κ → ℝ)) (Δ : ℝ) : Prop :=
  ∀ d ∈ D, ∀ d' ∈ D, AlphaIndistinguishable α d d' → l1VecNorm (M d - M d') ≤ Δ

theorem hasL1Sensitivity_def {ι κ : Type*} [Fintype κ] (α : ℝ) (D : Set (ι → ℝ))
    (M : (ι → ℝ) → (κ → ℝ)) (Δ : ℝ) :
    HasL1Sensitivity α D M Δ =
      (∀ d ∈ D, ∀ d' ∈ D, AlphaIndistinguishable α d d' → l1VecNorm (M d - M d') ≤ Δ) := by rfl

@[simp]
theorem hasL1Sensitivity_iff {ι κ : Type*} [Fintype κ] {α : ℝ} {D : Set (ι → ℝ)}
    {M : (ι → ℝ) → (κ → ℝ)} {Δ : ℝ} :
    HasL1Sensitivity α D M Δ ↔
      ∀ d ∈ D, ∀ d' ∈ D, AlphaIndistinguishable α d d' → l1VecNorm (M d - M d') ≤ Δ := by rfl

/-- Global $\ell_2$-sensitivity bound $\Delta_\alpha^{(2)}$ of a deterministic mapping
$\mathcal{M} : (\iota \to \mathbb{R}) \to (\kappa \to \mathbb{R})$ on $D$ under
$\alpha$-indistinguishability. -/
def HasL2Sensitivity {ι κ : Type*} [Fintype κ] (α : ℝ) (D : Set (ι → ℝ))
    (M : (ι → ℝ) → (κ → ℝ)) (Δ₂ : ℝ) : Prop :=
  ∀ d ∈ D, ∀ d' ∈ D, AlphaIndistinguishable α d d' → l2VecNorm (M d - M d') ≤ Δ₂

theorem hasL2Sensitivity_def {ι κ : Type*} [Fintype κ] (α : ℝ) (D : Set (ι → ℝ))
    (M : (ι → ℝ) → (κ → ℝ)) (Δ₂ : ℝ) :
    HasL2Sensitivity α D M Δ₂ =
      (∀ d ∈ D, ∀ d' ∈ D, AlphaIndistinguishable α d d' → l2VecNorm (M d - M d') ≤ Δ₂) := by rfl

@[simp]
theorem hasL2Sensitivity_iff {ι κ : Type*} [Fintype κ] {α : ℝ} {D : Set (ι → ℝ)}
    {M : (ι → ℝ) → (κ → ℝ)} {Δ₂ : ℝ} :
    HasL2Sensitivity α D M Δ₂ ↔
      ∀ d ∈ D, ∀ d' ∈ D,
        AlphaIndistinguishable α d d' → l2VecNorm (M d - M d') ≤ Δ₂ := by rfl

/-- Measure-theoretic $(\varepsilon, \delta)$-differential privacy on an admissible dataset domain
$D \subseteq (\iota \to \mathbb{R})$ under $\alpha$-indistinguishability, defined directly via
`InformationTheory.IsApproxIndistinguishable`. -/
def IsAlphaDPOn {ι Y : Type*} [MeasurableSpace Y] (α : ℝ) (D : Set (ι → ℝ))
    (M : (ι → ℝ) → Measure Y) (ε δ : ℝ) : Prop :=
  ∀ d ∈ D, ∀ d' ∈ D, AlphaIndistinguishable α d d' →
    InformationTheory.IsApproxIndistinguishable ε δ (M d) (M d')

theorem isAlphaDPOn_def {ι Y : Type*} [MeasurableSpace Y] (α : ℝ) (D : Set (ι → ℝ))
    (M : (ι → ℝ) → Measure Y) (ε δ : ℝ) :
    IsAlphaDPOn α D M ε δ =
      (∀ d ∈ D, ∀ d' ∈ D, AlphaIndistinguishable α d d' →
        InformationTheory.IsApproxIndistinguishable ε δ (M d) (M d')) := by rfl

@[simp]
theorem isAlphaDPOn_iff {ι Y : Type*} [MeasurableSpace Y] {α : ℝ} {D : Set (ι → ℝ)}
    {M : (ι → ℝ) → Measure Y} {ε δ : ℝ} :
    IsAlphaDPOn α D M ε δ ↔
      ∀ d ∈ D, ∀ d' ∈ D, AlphaIndistinguishable α d d' →
        InformationTheory.IsApproxIndistinguishable ε δ (M d) (M d') := by rfl

/-- Pure $\varepsilon$-differential privacy ($\delta = 0$) on $D$ under
$\alpha$-indistinguishability. -/
def IsPureAlphaDPOn {ι Y : Type*} [MeasurableSpace Y] (α : ℝ) (D : Set (ι → ℝ))
    (M : (ι → ℝ) → Measure Y) (ε : ℝ) : Prop :=
  IsAlphaDPOn α D M ε 0

theorem isPureAlphaDPOn_def {ι Y : Type*} [MeasurableSpace Y] (α : ℝ) (D : Set (ι → ℝ))
    (M : (ι → ℝ) → Measure Y) (ε : ℝ) :
    IsPureAlphaDPOn α D M ε = IsAlphaDPOn α D M ε 0 := by rfl

@[simp]
theorem isPureAlphaDPOn_iff {ι Y : Type*} [MeasurableSpace Y] {α : ℝ} {D : Set (ι → ℝ)}
    {M : (ι → ℝ) → Measure Y} {ε : ℝ} :
    IsPureAlphaDPOn α D M ε ↔ IsAlphaDPOn α D M ε 0 := by rfl

end BaseOptimizationAndPrivacy

/-! ### 3. Linear functional recourse, identity queries, and sum queries -/

section RecourseAndQueries

variable {n p : ℕ}

/-- Linear decision-rule recourse $z(\xi) = \tilde{z} + Z \xi$ mapping realization
$\xi \in \mathbb{R}^p$ to $\mathbb{R}^n$. -/
def affineRecourse (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ)
    (ξ : Fin p → ℝ) : Fin n → ℝ :=
  zTilde + Z *ᵥ ξ

theorem affineRecourse_def (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    affineRecourse zTilde Z = fun ξ ↦ zTilde + Z *ᵥ ξ := by rfl

@[simp]
theorem affineRecourse_apply (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ)
    (ξ : Fin p → ℝ) :
    affineRecourse zTilde Z ξ = zTilde + Z *ᵥ ξ := by rfl

/-- At zero noise realization $\xi = 0$, the affine recourse recovers $\tilde{z}$. -/
theorem affineRecourse_zero (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    affineRecourse zTilde Z 0 = zTilde := by
  simp

/-- Predicate characterizing an identity-query selector matrix $I \in \{0, 1\}^{n \times n}$:
$I$ is diagonal ($I_{ij} = 0$ for $i \ne j$) and each diagonal entry $I_{ii}$ belongs to
$\{0, 1\}$. -/
def IsDiagSelector (I : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, i ≠ j → I i j = 0) ∧ ∀ i : Fin n, I i i = 1 ∨ I i i = 0

theorem isDiagSelector_def (I : Matrix (Fin n) (Fin n) ℝ) :
    IsDiagSelector I =
      ((∀ i j : Fin n, i ≠ j → I i j = 0) ∧ ∀ i : Fin n, I i i = 1 ∨ I i i = 0) := by rfl

@[simp]
theorem isDiagSelector_iff {I : Matrix (Fin n) (Fin n) ℝ} :
    IsDiagSelector I ↔
      (∀ i j : Fin n, i ≠ j → I i j = 0) ∧ ∀ i : Fin n, I i i = 1 ∨ I i i = 0 := by rfl

/-- Canonical diagonal selector matrix `selectorMatrix rel` built from a Boolean release mask
`rel : Fin n → Bool`. -/
def selectorMatrix (rel : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ if rel i then 1 else 0

theorem selectorMatrix_def (rel : Fin n → Bool) :
    selectorMatrix rel = Matrix.diagonal fun i ↦ if rel i then 1 else 0 := by rfl

@[simp]
theorem selectorMatrix_apply (rel : Fin n → Bool) (i j : Fin n) :
    selectorMatrix rel i j = if i = j then (if rel i then 1 else 0) else 0 := by
  simp [selectorMatrix_def, Matrix.diagonal_apply]

/-- Every Boolean release mask induces a valid `IsDiagSelector` matrix. -/
theorem isDiagSelector_selectorMatrix (rel : Fin n → Bool) :
    IsDiagSelector (selectorMatrix rel) := by
  rw [isDiagSelector_iff]
  refine ⟨fun i j hij ↦ by simp [hij], fun i ↦ ?_⟩
  cases rel i <;> simp

/-- Identity-query recourse constraint set
$\mathcal{Q}(I) = \{Z \in \mathbb{R}^{n \times n} \mid Z \circ I = I \wedge
Z \circ (I - \mathrm{diagv}(I)\mathbf{1}_n^\top) = 0\}$, written with Mathlib's Hadamard
product `⊙`. -/
def IdentityRecourseSet (I : Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Z | Z ⊙ I = I ∧ Z ⊙ (I - diagOnesOuter I) = 0}

theorem identityRecourseSet_def (I : Matrix (Fin n) (Fin n) ℝ) :
    IdentityRecourseSet I = {Z | Z ⊙ I = I ∧ Z ⊙ (I - diagOnesOuter I) = 0} := by rfl

@[simp]
theorem mem_identityRecourseSet_iff {I Z : Matrix (Fin n) (Fin n) ℝ} :
    Z ∈ IdentityRecourseSet I ↔ Z ⊙ I = I ∧ Z ⊙ (I - diagOnesOuter I) = 0 := by rfl

/-- Predicate characterizing a sum-query matrix $S \in \{0, 1\}^{p \times n}$ over pairwise
non-intersecting subsets of coordinates: every entry lies in $\{0, 1\}$ and each variable column
$j$ participates in at most one sum row $i$. -/
def IsDisjointSumMatrix (S : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  (∀ i : Fin p, ∀ j : Fin n, S i j = 1 ∨ S i j = 0) ∧
    ∀ j : Fin n, ∀ i₁ i₂ : Fin p, S i₁ j = 1 → S i₂ j = 1 → i₁ = i₂

theorem isDisjointSumMatrix_def (S : Matrix (Fin p) (Fin n) ℝ) :
    IsDisjointSumMatrix S =
      ((∀ i : Fin p, ∀ j : Fin n, S i j = 1 ∨ S i j = 0) ∧
        ∀ j : Fin n, ∀ i₁ i₂ : Fin p, S i₁ j = 1 → S i₂ j = 1 → i₁ = i₂) := by rfl

@[simp]
theorem isDisjointSumMatrix_iff {S : Matrix (Fin p) (Fin n) ℝ} :
    IsDisjointSumMatrix S ↔
      (∀ i : Fin p, ∀ j : Fin n, S i j = 1 ∨ S i j = 0) ∧
        ∀ j : Fin n, ∀ i₁ i₂ : Fin p, S i₁ j = 1 → S i₂ j = 1 → i₁ = i₂ := by rfl

/-- Sum-query recourse constraint set
$\mathcal{Q}(S) = \{Z \in \mathbb{R}^{n \times p} \mid S Z = I_p\}$. -/
def SumRecourseSet (S : Matrix (Fin p) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {Z | S * Z = (1 : Matrix (Fin p) (Fin p) ℝ)}

theorem sumRecourseSet_def (S : Matrix (Fin p) (Fin n) ℝ) :
    SumRecourseSet S = {Z : Matrix (Fin n) (Fin p) ℝ |
      S * Z = (1 : Matrix (Fin p) (Fin p) ℝ)} := by rfl

@[simp]
theorem mem_sumRecourseSet_iff {S : Matrix (Fin p) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin p) ℝ} :
    Z ∈ SumRecourseSet S ↔ S * Z = (1 : Matrix (Fin p) (Fin p) ℝ) := by rfl

/-- A recourse constraint set $\mathcal{Q} \subseteq \mathbb{R}^{n \times p}$ is implementable
with respect to equality constraint matrix $G \in \mathbb{R}^{\ell \times n}$ if there exists
$Z \in \mathcal{Q}$ such that $G Z = 0$. -/
def IsImplementableQuery {ell : ℕ} (G : Matrix (Fin ell) (Fin n) ℝ)
    (Q : Set (Matrix (Fin n) (Fin p) ℝ)) : Prop :=
  ∃ Z ∈ Q, G * Z = 0

theorem isImplementableQuery_def {ell : ℕ} (G : Matrix (Fin ell) (Fin n) ℝ)
    (Q : Set (Matrix (Fin n) (Fin p) ℝ)) :
    IsImplementableQuery G Q = (∃ Z ∈ Q, G * Z = 0) := by rfl

@[simp]
theorem isImplementableQuery_iff {ell : ℕ} {G : Matrix (Fin ell) (Fin n) ℝ}
    {Q : Set (Matrix (Fin n) (Fin p) ℝ)} :
    IsImplementableQuery G Q ↔ ∃ Z ∈ Q, G * Z = 0 := by rfl

end RecourseAndQueries

/-! ### 4. Stochastic chance-constrained program and deterministic balance equations -/

section ChanceConstrainedProgram

variable {m ell n p : ℕ}

/-- Constraint map $g_i((\tilde{z}, Z), \xi) = (A(\tilde{z} + Z \xi))_i - b_i$ bridging the
affine-recourse inequality system $A(\tilde{z} + Z \xi) \le b$ to
`ChanceConstrained.IsMeasureJCCFeasible`. -/
def affineInequalityConstraint (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ) (ξ : Fin p → ℝ) : ℝ :=
  (A *ᵥ affineRecourse x.1 x.2 ξ) i - b i

theorem affineInequalityConstraint_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ) (ξ : Fin p → ℝ) :
    affineInequalityConstraint A b i x ξ = (A *ᵥ affineRecourse x.1 x.2 ξ) i - b i := by rfl

@[simp]
theorem affineInequalityConstraint_apply (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : (Fin n → ℝ) × Matrix (Fin n) (Fin p) ℝ) (ξ : Fin p → ℝ) :
    affineInequalityConstraint A b i x ξ = (A *ᵥ (x.1 + x.2 *ᵥ ξ)) i - b i := by rfl

/-- Pointwise equivalence between `ChanceConstrained.JointSatisfied` for
`affineInequalityConstraint A b` and $A(\tilde{z} + Z \xi) \le b$. -/
theorem jointSatisfied_affineInequalityConstraint_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) (ξ : Fin p → ℝ) :
    ChanceConstrained.JointSatisfied (affineInequalityConstraint A b) (zTilde, Z) ξ ↔
      A *ᵥ affineRecourse zTilde Z ξ ≤ b := by
  simp only [ChanceConstrained.jointSatisfied_iff, affineInequalityConstraint_apply,
    affineRecourse_apply, Pi.le_def, sub_nonpos]

/-- Feasibility of $(\tilde{z}, Z)$ for the stochastic chance-constrained program `(3b)`–`(3c)`:
$Z \in \mathcal{Q}$, $\mathbb{P}_\xi(A(\tilde{z} + Z \xi) \le b) \ge 1 - \eta$, and
$G(\tilde{z} + Z \xi) = d$ $\mathbb{P}_\xi$-almost surely. -/
def IsChanceConstrainedFeasible (P : BaseProblem m ell n) (d : Fin ell → ℝ)
    (Q : Set (Matrix (Fin n) (Fin p) ℝ)) (Pξ : Measure (Fin p → ℝ)) (η : ℝ)
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  Z ∈ Q ∧
    ChanceConstrained.IsMeasureJCCFeasible Pξ
      (affineInequalityConstraint P.ineqMat P.ineqRhs) η (zTilde, Z) ∧
    ∀ᵐ ξ ∂Pξ, P.eqMat *ᵥ affineRecourse zTilde Z ξ = d

theorem isChanceConstrainedFeasible_def (P : BaseProblem m ell n) (d : Fin ell → ℝ)
    (Q : Set (Matrix (Fin n) (Fin p) ℝ)) (Pξ : Measure (Fin p → ℝ)) (η : ℝ)
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    IsChanceConstrainedFeasible P d Q Pξ η zTilde Z =
      (Z ∈ Q ∧
        ChanceConstrained.IsMeasureJCCFeasible Pξ
          (affineInequalityConstraint P.ineqMat P.ineqRhs) η (zTilde, Z) ∧
        ∀ᵐ ξ ∂Pξ, P.eqMat *ᵥ affineRecourse zTilde Z ξ = d) := by rfl

@[simp]
theorem isChanceConstrainedFeasible_iff {P : BaseProblem m ell n} {d : Fin ell → ℝ}
    {Q : Set (Matrix (Fin n) (Fin p) ℝ)} {Pξ : Measure (Fin p → ℝ)} {η : ℝ}
    {zTilde : Fin n → ℝ} {Z : Matrix (Fin n) (Fin p) ℝ} :
    IsChanceConstrainedFeasible P d Q Pξ η zTilde Z ↔
      Z ∈ Q ∧
        ChanceConstrained.IsMeasureJCCFeasible Pξ
          (affineInequalityConstraint P.ineqMat P.ineqRhs) η (zTilde, Z) ∧
        ∀ᵐ ξ ∂Pξ, P.eqMat *ᵥ affineRecourse zTilde Z ξ = d := by rfl

/-- Deterministic equality-balance system $G \tilde{z} = d$ and $G Z = 0$ (Equation `(4)`). -/
def SatisfiesBalanceEquations (G : Matrix (Fin ell) (Fin n) ℝ) (d : Fin ell → ℝ)
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  G *ᵥ zTilde = d ∧ G * Z = 0

theorem satisfiesBalanceEquations_def (G : Matrix (Fin ell) (Fin n) ℝ) (d : Fin ell → ℝ)
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    SatisfiesBalanceEquations G d zTilde Z = (G *ᵥ zTilde = d ∧ G * Z = 0) := by rfl

@[simp]
theorem satisfiesBalanceEquations_iff {G : Matrix (Fin ell) (Fin n) ℝ} {d : Fin ell → ℝ}
    {zTilde : Fin n → ℝ} {Z : Matrix (Fin n) (Fin p) ℝ} :
    SatisfiesBalanceEquations G d zTilde Z ↔ G *ᵥ zTilde = d ∧ G * Z = 0 := by rfl

/-- Expected cost $\mathbb{E}^{\mathbb{P}_\xi}[c(\tilde{z} + Z \xi)]$ of the affine decision rule
under noise law $\mathbb{P}_\xi$. -/
noncomputable def expectedCost (c : (Fin n → ℝ) → ℝ) (Pξ : Measure (Fin p → ℝ))
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ ξ, c (affineRecourse zTilde Z ξ) ∂Pξ

theorem expectedCost_def (c : (Fin n → ℝ) → ℝ) (Pξ : Measure (Fin p → ℝ))
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    expectedCost c Pξ zTilde Z = ∫ ξ, c (affineRecourse zTilde Z ξ) ∂Pξ := by rfl

/-- Realized optimality loss $c(\tilde{z} + Z \xi) - c(z^\star)$ at realization $\xi$. -/
def optimalityLoss (c : (Fin n → ℝ) → ℝ) (zStar zTilde : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (ξ : Fin p → ℝ) : ℝ :=
  c (affineRecourse zTilde Z ξ) - c zStar

theorem optimalityLoss_def (c : (Fin n → ℝ) → ℝ) (zStar zTilde : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (ξ : Fin p → ℝ) :
    optimalityLoss c zStar zTilde Z ξ = c (affineRecourse zTilde Z ξ) - c zStar := by rfl

@[simp]
theorem optimalityLoss_apply (c : (Fin n → ℝ) → ℝ) (zStar zTilde : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (ξ : Fin p → ℝ) :
    optimalityLoss c zStar zTilde Z ξ = c (zTilde + Z *ᵥ ξ) - c zStar := by rfl

/-- Expected optimality loss
$\Delta c = \mathbb{E}^{\mathbb{P}_\xi}[c(\tilde{z} + Z \xi) - c(z^\star)]$. -/
noncomputable def expectedOptimalityLoss (c : (Fin n → ℝ) → ℝ) (Pξ : Measure (Fin p → ℝ))
    (zStar zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∫ ξ, optimalityLoss c zStar zTilde Z ξ ∂Pξ

theorem expectedOptimalityLoss_def (c : (Fin n → ℝ) → ℝ) (Pξ : Measure (Fin p → ℝ))
    (zStar zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    expectedOptimalityLoss c Pξ zStar zTilde Z =
      ∫ ξ, optimalityLoss c zStar zTilde Z ξ ∂Pξ := by rfl

end ChanceConstrainedProgram

/-! ### 5. PIQ, PSQ, Gaussian, and iterative composition mechanisms -/

section AlgorithmsAndComposition

variable {ell n p : ℕ}

/-- Coordinatewise noise law $\xi \in \mathbb{R}^n$ of Definition 1: independent
$\mathrm{Lap}(0, b)$ on released coordinates ($I_{ii} = 1$) and deterministic point mass $\delta_0$
on unreleased coordinates ($I_{ii} \ne 1$). -/
noncomputable def piqMaskedLaplaceNoise (I : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n ↦
    if I i i = 1 then TauCeti.Probability.laplaceMeasure 0 b else Measure.dirac 0

theorem piqMaskedLaplaceNoise_def (I : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) :
    piqMaskedLaplaceNoise I b =
      Measure.pi fun i : Fin n ↦
        if I i i = 1 then TauCeti.Probability.laplaceMeasure 0 b else Measure.dirac 0 := by rfl

/-- Full $n$-dimensional i.i.d. Laplace noise law $\mathrm{Lap}(0, b)^n$ sampled in line 2 of
Algorithm 1 (`InformationTheory.laplacePiMeasure 0 b`). -/
noncomputable def piqLaplaceNoise (n : ℕ) (b : ℝ) : Measure (Fin n → ℝ) :=
  InformationTheory.laplacePiMeasure (0 : Fin n → ℝ) b

theorem piqLaplaceNoise_def (n : ℕ) (b : ℝ) :
    piqLaplaceNoise n b = InformationTheory.laplacePiMeasure (0 : Fin n → ℝ) b := by rfl

/-- Output distribution of the Private Identity Query (PIQ, Algorithm 1) releasing
$I(\tilde{z}(d) + Z(d)\xi)$ under noise law `Pξ` (either `piqLaplaceNoise n (Δ / ε)` as in
Algorithm 1 or `piqMaskedLaplaceNoise I (Δ / ε)` as in Definition 1). -/
noncomputable def piqReleaseMeasure (I : Matrix (Fin n) (Fin n) ℝ)
    (zTilde : (Fin ell → ℝ) → (Fin n → ℝ))
    (Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Pξ : Measure (Fin n → ℝ)) (d : Fin ell → ℝ) : Measure (Fin n → ℝ) :=
  Pξ.map fun ξ ↦ I *ᵥ affineRecourse (zTilde d) (Z d) ξ

theorem piqReleaseMeasure_def (I : Matrix (Fin n) (Fin n) ℝ)
    (zTilde : (Fin ell → ℝ) → (Fin n → ℝ))
    (Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (Pξ : Measure (Fin n → ℝ)) (d : Fin ell → ℝ) :
    piqReleaseMeasure I zTilde Z Pξ d =
      Pξ.map fun ξ ↦ I *ᵥ affineRecourse (zTilde d) (Z d) ξ := by rfl

/-- Output distribution of the Private Sum Query (PSQ, Algorithm 2) releasing
$S(\tilde{z}(d) + Z(d)\xi)$ under noise law `Pξ` on $\mathbb{R}^p$. -/
noncomputable def psqReleaseMeasure (S : Matrix (Fin p) (Fin n) ℝ)
    (zTilde : (Fin ell → ℝ) → (Fin n → ℝ))
    (Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    (Pξ : Measure (Fin p → ℝ)) (d : Fin ell → ℝ) : Measure (Fin p → ℝ) :=
  Pξ.map fun ξ ↦ S *ᵥ affineRecourse (zTilde d) (Z d) ξ

theorem psqReleaseMeasure_def (S : Matrix (Fin p) (Fin n) ℝ)
    (zTilde : (Fin ell → ℝ) → (Fin n → ℝ))
    (Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    (Pξ : Measure (Fin p → ℝ)) (d : Fin ell → ℝ) :
    psqReleaseMeasure S zTilde Z Pξ d =
      Pξ.map fun ξ ↦ S *ᵥ affineRecourse (zTilde d) (Z d) ξ := by rfl

/-- Isotropic zero-mean Gaussian noise law $\mathcal{N}(0, \sigma^2 I_q)$ on $\mathbb{R}^q$. -/
noncomputable def isotropicGaussianNoise (q : ℕ) (σ : ℝ) : Measure (Fin q → ℝ) :=
  Measure.pi fun _ : Fin q ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

theorem isotropicGaussianNoise_def (q : ℕ) (σ : ℝ) :
    isotropicGaussianNoise q σ =
      Measure.pi fun _ : Fin q ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by rfl

/-- Gaussian PIQ output distribution (Theorem 4 for Algorithm 1). -/
noncomputable def piqGaussianMeasure (I : Matrix (Fin n) (Fin n) ℝ)
    (zTilde : (Fin ell → ℝ) → (Fin n → ℝ))
    (Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (d : Fin ell → ℝ) : Measure (Fin n → ℝ) :=
  piqReleaseMeasure I zTilde Z (isotropicGaussianNoise n σ) d

theorem piqGaussianMeasure_def (I : Matrix (Fin n) (Fin n) ℝ)
    (zTilde : (Fin ell → ℝ) → (Fin n → ℝ))
    (Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (d : Fin ell → ℝ) :
    piqGaussianMeasure I zTilde Z σ d =
      piqReleaseMeasure I zTilde Z (isotropicGaussianNoise n σ) d := by rfl

/-- Gaussian PSQ output distribution (Theorem 4 for Algorithm 2). -/
noncomputable def psqGaussianMeasure (S : Matrix (Fin p) (Fin n) ℝ)
    (zTilde : (Fin ell → ℝ) → (Fin n → ℝ))
    (Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    (σ : ℝ) (d : Fin ell → ℝ) : Measure (Fin p → ℝ) :=
  psqReleaseMeasure S zTilde Z (isotropicGaussianNoise p σ) d

theorem psqGaussianMeasure_def (S : Matrix (Fin p) (Fin n) ℝ)
    (zTilde : (Fin ell → ℝ) → (Fin n → ℝ))
    (Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin p) ℝ)
    (σ : ℝ) (d : Fin ell → ℝ) :
    psqGaussianMeasure S zTilde Z σ d =
      psqReleaseMeasure S zTilde Z (isotropicGaussianNoise p σ) d := by rfl

/-- Target step count $T = \lceil \log(\mu) / \log(\eta) \rceil_+$ for the iterative feasibility
composition algorithms (Theorem 5 and Algorithms 3–4). -/
noncomputable def iterStepBound (η μ : ℝ) : ℕ :=
  ⌈Real.log μ / Real.log η⌉₊

theorem iterStepBound_def (η μ : ℝ) :
    iterStepBound η μ = ⌈Real.log μ / Real.log η⌉₊ := by rfl

/-- Sequential acceptance operator over $T + 1$ independent candidate draws
$\omega : \mathrm{Fin}\,(T + 1) \to Y$: returns the first draw satisfying the public predicate
`accept`, or the final draw $\omega(\mathrm{last}\,T)$ if none of the first $T$ draws satisfy
`accept` (modeling the loop `if A ẑ ≤ b ∨ i = T then release` of Algorithms 3–4). -/
noncomputable def sequentialAcceptSelect {Y : Type*} (accept : Y → Prop) :
    ∀ {T : ℕ}, (Fin (T + 1) → Y) → Y
  | 0, ω => ω 0
  | _ + 1, ω => by
      classical
      exact if accept (ω 0) then ω 0 else sequentialAcceptSelect accept (Fin.tail ω)

theorem sequentialAcceptSelect_zero {Y : Type*} (accept : Y → Prop) (ω : Fin 1 → Y) :
    sequentialAcceptSelect accept ω = ω 0 := by rfl

theorem sequentialAcceptSelect_succ {Y : Type*} (accept : Y → Prop) {T : ℕ}
    (ω : Fin (T + 2) → Y) :
    sequentialAcceptSelect accept ω = by
      classical
      exact if accept (ω 0) then ω 0 else sequentialAcceptSelect accept (Fin.tail ω) := by rfl

end AlgorithmsAndComposition

/-! ### 6. Quadratic/affine reformulations and variance-control objectives -/

section ReformulationsAndVarianceDefs

variable {m n p : ℕ}

/-- Separable quadratic cost $c(z) = c_1^\top z + z^\top \mathrm{diag}(c_2)\, z$ of Section 4. -/
def quadraticCost (c₁ c₂ z : Fin n → ℝ) : ℝ :=
  c₁ ⬝ᵥ z + z ⬝ᵥ (Matrix.diagonal c₂ *ᵥ z)

theorem quadraticCost_def (c₁ c₂ z : Fin n → ℝ) :
    quadraticCost c₁ c₂ z = c₁ ⬝ᵥ z + z ⬝ᵥ (Matrix.diagonal c₂ *ᵥ z) := by rfl

@[simp]
theorem quadraticCost_apply (c₁ c₂ z : Fin n → ℝ) :
    quadraticCost c₁ c₂ z = c₁ ⬝ᵥ z + z ⬝ᵥ (Matrix.diagonal c₂ *ᵥ z) := by rfl

/-- Analytic reformulation $c_1^\top z + z^\top \mathrm{diag}(c_2)\,z +
\mathrm{Tr}(Z^\top \mathrm{diag}(c_2) Z \Sigma)$ of the expected quadratic cost. -/
def analyticQuadraticExpectedCost (c₁ c₂ : Fin n → ℝ) (covMat : Matrix (Fin p) (Fin p) ℝ)
    (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  c₁ ⬝ᵥ z + z ⬝ᵥ (Matrix.diagonal c₂ *ᵥ z) +
    (Zᵀ * Matrix.diagonal c₂ * Z * covMat).trace

theorem analyticQuadraticExpectedCost_def (c₁ c₂ : Fin n → ℝ)
    (covMat : Matrix (Fin p) (Fin p) ℝ) (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    analyticQuadraticExpectedCost c₁ c₂ covMat z Z =
      c₁ ⬝ᵥ z + z ⬝ᵥ (Matrix.diagonal c₂ *ᵥ z) +
        (Zᵀ * Matrix.diagonal c₂ * Z * covMat).trace := by rfl

/-- Second-order cone individual chance-constraint inequality `(7)` (`\label{analytic_ref}`):
$A_i z \le b_i - \kappa_i \|(\Sigma^{1/2})^\top Z^\top A_i^\top\|_2$ for each row
$i : \mathrm{Fin}\,m$. -/
def SatisfiesAnalyticSOCP (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (covSqrt : Matrix (Fin p) (Fin p) ℝ) (safety : Fin m → ℝ)
    (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ i : Fin m,
    (A *ᵥ z) i ≤ b i - safety i * l2VecNorm (fun k : Fin p ↦ ((A * Z * covSqrt) i k))

theorem satisfiesAnalyticSOCP_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (covSqrt : Matrix (Fin p) (Fin p) ℝ) (safety : Fin m → ℝ)
    (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    SatisfiesAnalyticSOCP A b covSqrt safety z Z =
      (∀ i : Fin m,
        (A *ᵥ z) i ≤ b i - safety i * l2VecNorm (fun k : Fin p ↦ ((A * Z * covSqrt) i k))) := by
  rfl

@[simp]
theorem satisfiesAnalyticSOCP_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {covSqrt : Matrix (Fin p) (Fin p) ℝ} {safety : Fin m → ℝ}
    {z : Fin n → ℝ} {Z : Matrix (Fin n) (Fin p) ℝ} :
    SatisfiesAnalyticSOCP A b covSqrt safety z Z ↔
      ∀ i : Fin m,
        (A *ᵥ z) i ≤ b i - safety i * l2VecNorm (fun k : Fin p ↦ ((A * Z * covSqrt) i k)) := by
  rfl

/-- Variance-aware mean–standard-deviation objective `(8)` (`\label{var_problem_loss}`) for linear
cost $c_1^\top(z + Z \xi)$: $(1 - \varphi) c_1^\top z + \varphi \|\Sigma^{1/2} Z^\top c_1\|_2$. -/
noncomputable def lossVarianceTradeoffObj (φ : ℝ) (c₁ : Fin n → ℝ)
    (covSqrt : Matrix (Fin p) (Fin p) ℝ) (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (1 - φ) * (c₁ ⬝ᵥ z) + φ * l2VecNorm (covSqrt *ᵥ (Zᵀ *ᵥ c₁))

theorem lossVarianceTradeoffObj_def (φ : ℝ) (c₁ : Fin n → ℝ)
    (covSqrt : Matrix (Fin p) (Fin p) ℝ) (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    lossVarianceTradeoffObj φ c₁ covSqrt z Z =
      (1 - φ) * (c₁ ⬝ᵥ z) + φ * l2VecNorm (covSqrt *ᵥ (Zᵀ *ᵥ c₁)) := by rfl

/-- Total solution variance $\mathrm{Var}[z(\xi)] = \sum_{i=1}^n \mathrm{Var}[(z + Z\xi)_i]$ under
noise law `Pξ`. -/
noncomputable def totalSolutionVariance (Pξ : Measure (Fin p → ℝ))
    (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin n, ProbabilityTheory.variance (fun ξ ↦ affineRecourse z Z ξ i) Pξ

theorem totalSolutionVariance_def (Pξ : Measure (Fin p → ℝ))
    (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    totalSolutionVariance Pξ z Z =
      ∑ i : Fin n, ProbabilityTheory.variance (fun ξ ↦ affineRecourse z Z ξ i) Pξ := by rfl

/-- Frobenius norm $\sqrt{\mathrm{Tr}(Z^\top Z \Sigma)} = \|Z \Sigma^{1/2}\|_F$ controlling the
square root of the total solution variance $\mathrm{Var}[z(\xi)]$, contrasted with the literal
vector expression $\|Z \Sigma^{1/2} \mathbf{1}\|_2$ in Equation `(9)`. -/
noncomputable def solutionStdDevFrobenius (covSqrt : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ k : Fin p, (Z * covSqrt) i k ^ 2)

theorem solutionStdDevFrobenius_def (covSqrt : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) :
    solutionStdDevFrobenius covSqrt Z =
      Real.sqrt (∑ i : Fin n, ∑ k : Fin p, (Z * covSqrt) i k ^ 2) := by rfl

/-- Corrected variance-aware objective `(9)` trading off expected cost and the Frobenius standard
deviation $\sqrt{\mathrm{Var}[z(\xi)]} = \|Z \Sigma^{1/2}\|_F$. -/
noncomputable def variableVarianceTradeoffObj (φ : ℝ) (c : (Fin n → ℝ) → ℝ)
    (Pξ : Measure (Fin p → ℝ)) (covSqrt : Matrix (Fin p) (Fin p) ℝ)
    (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (1 - φ) * expectedCost c Pξ z Z + φ * solutionStdDevFrobenius covSqrt Z

theorem variableVarianceTradeoffObj_def (φ : ℝ) (c : (Fin n → ℝ) → ℝ)
    (Pξ : Measure (Fin p → ℝ)) (covSqrt : Matrix (Fin p) (Fin p) ℝ)
    (z : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    variableVarianceTradeoffObj φ c Pξ covSqrt z Z =
      (1 - φ) * expectedCost c Pξ z Z + φ * solutionStdDevFrobenius covSqrt Z := by rfl

end ReformulationsAndVarianceDefs

/-! ### 7. Energy resource allocation (DC-OPF) model (Section 6) -/

section EnergyNetworkModel

/-- Network resource allocation model (Equations `(10a)`–`(10d)` in Section 6), built on
`ElectricalNetwork.busSusceptanceMatrix` and `ElectricalNetwork.lineSusceptanceMatrix`. -/
@[ext]
structure EnergyNetwork (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] where
  /-- Sending node $\mathrm{s}(\ell)$ of each oriented edge $\ell \in E$. -/
  sendNode : E → V
  /-- Receiving node $\mathrm{r}(\ell)$ of each oriented edge $\ell \in E$. -/
  recvNode : E → V
  /-- Nonnegative edge susceptance/weight $\beta_\ell \ge 0$. -/
  edgeWeight : E → ℝ
  /-- Nonnegativity of edge weights $\beta_\ell \ge 0$. -/
  edgeWeight_nonneg : ∀ e : E, 0 ≤ edgeWeight e
  /-- Minimum nodal supply $\underline{p} \in \mathbb{R}^V$. -/
  pMin : V → ℝ
  /-- Maximum nodal supply $\overline{p} \in \mathbb{R}^V$. -/
  pMax : V → ℝ
  /-- Minimum edge flow $\underline{f} \in \mathbb{R}^E$. -/
  fMin : E → ℝ
  /-- Maximum edge flow $\overline{f} \in \mathbb{R}^E$. -/
  fMax : E → ℝ
  /-- Convex nodal generation cost $c : (V \to \mathbb{R}) \to \mathbb{R}$. -/
  supplyCost : (V → ℝ) → ℝ
  /-- Convexity of `supplyCost`. -/
  convex_supplyCost : ConvexOn ℝ Set.univ supplyCost

namespace EnergyNetwork

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (N : EnergyNetwork V E)

/-- Edge flow $f_\ell(\theta) = \beta_\ell (\theta_{\mathrm{s}(\ell)} - \theta_{\mathrm{r}(\ell)})$
matching `ElectricalNetwork.lineSusceptanceMatrix`. -/
def edgeFlow (θ : V → ℝ) : E → ℝ :=
  ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight *ᵥ θ

theorem edgeFlow_def (θ : V → ℝ) :
    N.edgeFlow θ =
      ElectricalNetwork.lineSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight *ᵥ θ := by rfl

@[simp]
theorem edgeFlow_apply (θ : V → ℝ) (e : E) :
    N.edgeFlow θ e = N.edgeWeight e * (θ (N.sendNode e) - θ (N.recvNode e)) := by
  rw [edgeFlow_def]
  exact ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply
    N.sendNode N.recvNode N.edgeWeight θ e

/-- Weighted bus Laplacian matrix $B \in \mathbb{R}^{V \times V}$ matching
`ElectricalNetwork.busSusceptanceMatrix`. -/
def laplacian : Matrix V V ℝ :=
  ElectricalNetwork.busSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight

theorem laplacian_def :
    N.laplacian =
      ElectricalNetwork.busSusceptanceMatrix N.sendNode N.recvNode N.edgeWeight := by rfl

/-- Feasibility of $(p, \theta)$ for the deterministic energy allocation problem `(10b)`–`(10d)`:
$B \theta = p - d$, $\underline{p} \le p \le \overline{p}$, and
$\underline{f} \le f(\theta) \le \overline{f}$. -/
def IsFeasibleAllocation (d p θ : V → ℝ) : Prop :=
  N.laplacian *ᵥ θ = p - d ∧
    (∀ i : V, N.pMin i ≤ p i ∧ p i ≤ N.pMax i) ∧
    ∀ e : E, N.fMin e ≤ N.edgeFlow θ e ∧ N.edgeFlow θ e ≤ N.fMax e

theorem isFeasibleAllocation_def (d p θ : V → ℝ) :
    N.IsFeasibleAllocation d p θ =
      (N.laplacian *ᵥ θ = p - d ∧
        (∀ i : V, N.pMin i ≤ p i ∧ p i ≤ N.pMax i) ∧
        ∀ e : E, N.fMin e ≤ N.edgeFlow θ e ∧ N.edgeFlow θ e ≤ N.fMax e) := by rfl

@[simp]
theorem isFeasibleAllocation_iff {d p θ : V → ℝ} :
    N.IsFeasibleAllocation d p θ ↔
      N.laplacian *ᵥ θ = p - d ∧
        (∀ i : V, N.pMin i ≤ p i ∧ p i ≤ N.pMax i) ∧
        ∀ e : E, N.fMin e ≤ N.edgeFlow θ e ∧ N.edgeFlow θ e ≤ N.fMax e := by rfl

/-- Global optimality of $(p^\star, \theta^\star)$ for the energy allocation problem `(10a)`–`(10d)`
at nodal demand $d$. -/
def IsOptimalAllocation (d pStar θStar : V → ℝ) : Prop :=
  N.IsFeasibleAllocation d pStar θStar ∧
    ∀ p θ : V → ℝ, N.IsFeasibleAllocation d p θ → N.supplyCost pStar ≤ N.supplyCost p

theorem isOptimalAllocation_def (d pStar θStar : V → ℝ) :
    N.IsOptimalAllocation d pStar θStar =
      (N.IsFeasibleAllocation d pStar θStar ∧
        ∀ p θ : V → ℝ, N.IsFeasibleAllocation d p θ → N.supplyCost pStar ≤ N.supplyCost p) := by
  rfl

@[simp]
theorem isOptimalAllocation_iff {d pStar θStar : V → ℝ} :
    N.IsOptimalAllocation d pStar θStar ↔
      N.IsFeasibleAllocation d pStar θStar ∧
        ∀ p θ : V → ℝ, N.IsFeasibleAllocation d p θ → N.supplyCost pStar ≤ N.supplyCost p := by
  rfl

end EnergyNetwork

end EnergyNetworkModel

end Papers.arxiv_2006_12338
