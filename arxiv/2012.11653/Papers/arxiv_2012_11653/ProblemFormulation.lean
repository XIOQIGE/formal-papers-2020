module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Banholzer, Tim Keil, Luca Mechelli,
   Mario Ohlberger, Felix Schindler, Stefan Volkwein, "An adaptive projected Newton
   non-conforming dual approach for trust-region reduced basis approximation of PDE-constrained
   parameter optimization", arXiv:2012.11653v1, https://arxiv.org/abs/2012.11653. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2012_11653.TrustRegionDefs
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# PDE-Constrained Parameter Optimization: Problem Formulation and Solution Sensitivities

Formalization of Section 1.1 and the primal/dual solution and sensitivity theory of Section 1.2
of Banholzer, Keil, Mechelli, Ohlberger, Schindler, and Volkwein
(`arXiv:2012.11653v1`), covering the quadratic cost functional, coercive state and adjoint
variational equations, primal and dual residuals, Lagrangian functional (Remark 1.1),
parameter-separability (Assumption I) and smoothness bridge (Assumption II), existence of global
optimal solutions, and Fréchet differentiability of the primal and dual solution maps
(Propositions 1.2 and 1.4), under standard Lean axioms.

## Main declarations

- **Quadratic objective, residuals, and Lagrangian**: `quadCost`, `quadCost_def`, `quadCost_apply`,
  `partialUCost`, `partialUCost_def`, `partialUCost_apply`, `partialUCost_apply_of_symm`,
  `hasFDerivAt_quadCost_u`, `primalResidual`, `primalResidual_def`, `primalResidual_apply`,
  `dualResidual`, `dualResidual_def`, `dualResidual_apply`, `lagrangian`, `lagrangian_def`,
  `lagrangian_apply`, `lagrangian_eq_quadCost_of_state_eq`.
- **Parameter separability (Assumption I) and smoothness bridge (Assumption II)**:
  `IsParamSeparableBilin`, `isParamSeparableBilin_iff`, `IsParamSeparableLinear`,
  `isParamSeparableLinear_iff`, `contDiff_of_isParamSeparableBilin`,
  `contDiff_of_isParamSeparableLinear`, `primalResidual_paramSeparable`.
- **Coercive primal/dual solution operators, existence, and sensitivities**:
  `isCoercive_flip`, `exists_coercive_ball`, `primalSol`,
  `primalSol_eq_solutionOfFunctional`, `primalSol_state_eq`, `primalResidual_primalSol`,
  `eq_primalSol_of_state_eq`, `continuousOn_primalSol`, `reducedCost`, `reducedCost_def`,
  `reducedCost_apply`, `exists_globalMin_reducedCost`, `exists_globalMin_stateConstrained`,
  `primalSens`, `primalSens_eq_solutionOfFunctional`, `primalSens_eq`, `eq_primalSens_of_eq`,
  `hasFDerivAt_primalSol` (Proposition 1.2), `dualSol`, `dualSol_def`, `dualSol_adjoint_eq`,
  `dualResidual_dualSol`, `eq_dualSol_of_adjoint_eq`, `dualSens`,
  `dualSens_eq_solutionOfFunctional`, `dualSens_eq`, `eq_dualSens_of_eq`,
  `hasFDerivAt_dualSol` (Proposition 1.4).
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff InnerProductSpace Real

namespace Papers.arxiv_2012_11653

/-! ### Quadratic Cost Functional, Residuals, and Lagrangian -/

section ObjectiveAndResiduals

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Quadratic objective functional `J(u, μ) := Θ(μ) + j_μ(u) + k_μ(u, u)` from `(P.a)`. -/
def quadCost {P : ℕ} (Θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (u : V) (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  Θ μ + j μ u + k μ u u

/-- Definitional unfolding of `quadCost`. -/
theorem quadCost_def {P : ℕ} (Θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ) :
    quadCost Θ j k = fun u μ ↦ Θ μ + j μ u + k μ u u := by rfl

/-- Pointwise evaluation of `quadCost`. -/
@[simp, grind =]
theorem quadCost_apply {P : ℕ} (Θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (u : V) (μ : EuclideanSpace ℝ (Fin P)) :
    quadCost Θ j k u μ = Θ μ + j μ u + k μ u u := by rfl

/-- Partial Fréchet derivative `∂_u J(u, μ) ∈ V'` of `quadCost` with respect to the state `u`. -/
noncomputable def partialUCost {P : ℕ} (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (u : V) (μ : EuclideanSpace ℝ (Fin P)) : StrongDual ℝ V :=
  j μ + (k μ u + (k μ).flip u)

/-- Definitional unfolding of `partialUCost`. -/
theorem partialUCost_def {P : ℕ} (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (u : V) (μ : EuclideanSpace ℝ (Fin P)) :
    partialUCost j k u μ = j μ + (k μ u + (k μ).flip u) := by rfl

/-- Evaluation of `partialUCost` on a test direction `q : V`. -/
@[simp, grind =]
theorem partialUCost_apply {P : ℕ} (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (u : V) (μ : EuclideanSpace ℝ (Fin P)) (q : V) :
    partialUCost j k u μ q = j μ q + (k μ u q + k μ q u) := by
  change j μ q + (k μ u q + (k μ).flip u q) = j μ q + (k μ u q + k μ q u)
  rfl

/-- Under symmetry of `k μ`, `∂_u J(u, μ)[q] = j_μ(q) + 2 * k_μ(q, u)` as in Equation (1.4). -/
theorem partialUCost_apply_of_symm {P : ℕ} (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    {k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {μ : EuclideanSpace ℝ (Fin P)} (hk : ∀ v w : V, k μ v w = k μ w v) (u q : V) :
    partialUCost j k u μ q = j μ q + 2 * k μ q u := by
  rw [partialUCost_apply, hk u q]
  ring

/-- Fréchet differentiability of `u ↦ quadCost Θ j k u μ` with derivative `partialUCost j k u μ`. -/
theorem hasFDerivAt_quadCost_u {P : ℕ} (Θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (u : V) (μ : EuclideanSpace ℝ (Fin P)) :
    HasFDerivAt (fun w ↦ quadCost Θ j k w μ) (partialUCost j k u μ) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hId : ∀ h : V,
      quadCost Θ j k (u + h) μ - quadCost Θ j k u μ - partialUCost j k u μ h = k μ h h :=
    fun h ↦ by
      simp only [quadCost_apply, partialUCost_apply, map_add, add_apply]
      ring
  simp_rw [hId]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  by_cases hk0 : ‖k μ‖ = 0
  · filter_upwards with h
    have hle := (k μ).le_opNorm₂ h h
    rw [hk0, zero_mul, zero_mul] at hle
    exact hle.trans (mul_nonneg hε.le (norm_nonneg h))
  · have hkpos : 0 < ‖k μ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hk0)
    filter_upwards [Metric.ball_mem_nhds (0 : V) (div_pos hε hkpos)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    calc ‖k μ h h‖ ≤ ‖k μ‖ * ‖h‖ * ‖h‖ := (k μ).le_opNorm₂ h h
      _ ≤ (‖k μ‖ * (ε / ‖k μ‖)) * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hh.le (norm_nonneg _)) (norm_nonneg _)
      _ = ε * ‖h‖ := by rw [mul_div_cancel₀ ε hkpos.ne']

/-- Primal residual `r_μ^pr(u) ∈ V'` associated with `(P.b)` (Equation 1.1):
`r_μ^pr(u)[v] = l_μ(v) - a_μ(u, v)`. -/
def primalResidual {P : ℕ} (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (μ : EuclideanSpace ℝ (Fin P)) (u : V) : StrongDual ℝ V :=
  l μ - a μ u

/-- Definitional unfolding of `primalResidual`. -/
theorem primalResidual_def {P : ℕ} (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (μ : EuclideanSpace ℝ (Fin P)) (u : V) :
    primalResidual a l μ u = l μ - a μ u := by rfl

/-- Evaluation of `primalResidual` on `v : V`. -/
@[simp, grind =]
theorem primalResidual_apply {P : ℕ} (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (μ : EuclideanSpace ℝ (Fin P)) (u v : V) :
    primalResidual a l μ u v = l μ v - a μ u v := by rfl

/-- Dual residual `r_μ^du(u, p) ∈ V'` associated with the adjoint equation (Equation 1.5):
`r_μ^du(u, p)[q] = j_μ(q) + 2 k_μ(q, u) - a_μ(q, p)`. -/
noncomputable def dualResidual {P : ℕ} (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (μ : EuclideanSpace ℝ (Fin P)) (u p : V) : StrongDual ℝ V :=
  j μ + (2 : ℝ) • (k μ).flip u - (a μ).flip p

/-- Definitional unfolding of `dualResidual`. -/
theorem dualResidual_def {P : ℕ} (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (μ : EuclideanSpace ℝ (Fin P)) (u p : V) :
    dualResidual a j k μ u p = j μ + (2 : ℝ) • (k μ).flip u - (a μ).flip p := by rfl

/-- Evaluation of `dualResidual` on `q : V`. -/
@[simp, grind =]
theorem dualResidual_apply {P : ℕ} (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (μ : EuclideanSpace ℝ (Fin P)) (u p q : V) :
    dualResidual a j k μ u p q = j μ q + 2 * k μ q u - a μ q p := by
  change (j μ q + (2 : ℝ) * (k μ).flip u q) - (a μ).flip p q = j μ q + 2 * k μ q u - a μ q p
  rfl

/-- Lagrange functional `L(u, μ, p) := J(u, μ) + r_μ^pr(u)[p]` (Remark 1.1). -/
def lagrangian {P : ℕ} (Θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (u : V) (μ : EuclideanSpace ℝ (Fin P)) (p : V) : ℝ :=
  quadCost Θ j k u μ + primalResidual a l μ u p

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def {P : ℕ} (Θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V) :
    lagrangian Θ j k a l = fun u μ p ↦ quadCost Θ j k u μ + primalResidual a l μ u p := by rfl

/-- Pointwise evaluation of `lagrangian`. -/
@[simp, grind =]
theorem lagrangian_apply {P : ℕ} (Θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (u : V) (μ : EuclideanSpace ℝ (Fin P)) (p : V) :
    lagrangian Θ j k a l u μ p = quadCost Θ j k u μ + (l μ p - a μ u p) := by
  rw [lagrangian, primalResidual_apply]

/-- Remark 1.1 identity: whenever `u` satisfies the primal state equation at `μ`,
`L(u, μ, p) = J(u, μ)` for every multiplier `p : V`. -/
theorem lagrangian_eq_quadCost_of_state_eq {P : ℕ} (Θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    {u : V} {μ : EuclideanSpace ℝ (Fin P)} (hu : ∀ v : V, a μ u v = l μ v) (p : V) :
    lagrangian Θ j k a l u μ p = quadCost Θ j k u μ := by
  rw [lagrangian_apply, hu p, sub_self, add_zero]

/-! ### Assumption I (Parameter-Separability) and Assumption II Bridge -/

/-- Parameter-separability of a parametric bilinear form `b_μ = ∑ i, θ_i(μ) • b_i`
(Assumption I). -/
def IsParamSeparableBilin {P Ξ : ℕ}
    (b : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ)
    (comp : Fin Ξ → V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ μ, b μ = ∑ i : Fin Ξ, θ i μ • comp i

/-- Characterization of `IsParamSeparableBilin`. -/
@[simp, grind =]
theorem isParamSeparableBilin_iff {P Ξ : ℕ}
    {b : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {comp : Fin Ξ → V →L[ℝ] V →L[ℝ] ℝ} :
    IsParamSeparableBilin b θ comp ↔ ∀ μ, b μ = ∑ i : Fin Ξ, θ i μ • comp i := by rfl

/-- Parameter-separability of a parametric linear functional `f_μ = ∑ i, θ_i(μ) • f_i`
(Assumption I). -/
def IsParamSeparableLinear {P Ξ : ℕ}
    (f : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ)
    (comp : Fin Ξ → StrongDual ℝ V) : Prop :=
  ∀ μ, f μ = ∑ i : Fin Ξ, θ i μ • comp i

/-- Characterization of `IsParamSeparableLinear`. -/
@[simp, grind =]
theorem isParamSeparableLinear_iff {P Ξ : ℕ}
    {f : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {comp : Fin Ξ → StrongDual ℝ V} :
    IsParamSeparableLinear f θ comp ↔ ∀ μ, f μ = ∑ i : Fin Ξ, θ i μ • comp i := by rfl

/-- Assumption I to Assumption II smoothness bridge: if each scalar coefficient `θ i` is `C^n`,
then the parameter-separable bilinear form `b` is `C^n` in `μ`. -/
theorem contDiff_of_isParamSeparableBilin {P Ξ : ℕ} {n : WithTop ℕ∞}
    {b : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {comp : Fin Ξ → V →L[ℝ] V →L[ℝ] ℝ}
    (hSep : IsParamSeparableBilin b θ comp) (hθ : ∀ i, ContDiff ℝ n (θ i)) :
    ContDiff ℝ n b := by
  have hEq : b = fun μ ↦ ∑ i : Fin Ξ, θ i μ • comp i := funext (isParamSeparableBilin_iff.mp hSep)
  rw [hEq]
  exact ContDiff.sum fun i _ ↦ (hθ i).smul contDiff_const

/-- Assumption I to Assumption II smoothness bridge: if each scalar coefficient `θ i` is `C^n`,
then the parameter-separable linear functional `f` is `C^n` in `μ`. -/
theorem contDiff_of_isParamSeparableLinear {P Ξ : ℕ} {n : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {θ : Fin Ξ → EuclideanSpace ℝ (Fin P) → ℝ}
    {comp : Fin Ξ → StrongDual ℝ V}
    (hSep : IsParamSeparableLinear f θ comp) (hθ : ∀ i, ContDiff ℝ n (θ i)) :
    ContDiff ℝ n f := by
  have hEq : f = fun μ ↦ ∑ i : Fin Ξ, θ i μ • comp i := funext (isParamSeparableLinear_iff.mp hSep)
  rw [hEq]
  exact ContDiff.sum fun i _ ↦ (hθ i).smul contDiff_const

/-- Parameter-separability of `primalResidual` for any fixed `u : V` (line 287 of `paper_2.tex`).
-/
theorem primalResidual_paramSeparable {P Ξa Ξl : ℕ}
    {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {θa : Fin Ξa → EuclideanSpace ℝ (Fin P) → ℝ} {compA : Fin Ξa → V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {θl : Fin Ξl → EuclideanSpace ℝ (Fin P) → ℝ} {compL : Fin Ξl → StrongDual ℝ V}
    (ha : IsParamSeparableBilin a θa compA) (hl : IsParamSeparableLinear l θl compL)
    (u : V) (μ : EuclideanSpace ℝ (Fin P)) :
    primalResidual a l μ u =
      (∑ i : Fin Ξl, θl i μ • compL i) - ∑ i : Fin Ξa, θa i μ • (compA i u) := by
  rw [primalResidual_def, isParamSeparableLinear_iff.mp hl μ, isParamSeparableBilin_iff.mp ha μ]
  congr 1
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]

end ObjectiveAndResiduals

/-! ### Solution Maps, Sensitivities (Propositions 1.2 & 1.4), and Global Existence -/

section SolutionMapsAndSensitivities

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- Coercivity is preserved under flipping arguments (`(B.flip) u v = B v u`). -/
theorem isCoercive_flip {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    IsCoercive B.flip := by
  rcases hB with ⟨c, hc, hbound⟩
  exact ⟨c, hc, fun v ↦ hbound v⟩

omit [CompleteSpace V] in
/-- Quantitative stability of coercivity: if `B₀` has coercivity constant `c > 0`, every `B`
within operator-norm distance `c / 2` of `B₀` is coercive with constant `c / 2`. -/
theorem exists_coercive_ball {B₀ : V →L[ℝ] V →L[ℝ] ℝ} (hB₀ : IsCoercive B₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : V →L[ℝ] V →L[ℝ] ℝ, ‖B - B₀‖ ≤ c / 2 →
      (∀ v : V, (c / 2) * ‖v‖ * ‖v‖ ≤ B v v) ∧ IsCoercive B := by
  rcases hB₀ with ⟨c, hc, hbound⟩
  refine ⟨c, hc, fun B hdist ↦ ?_⟩
  have hcoerc : ∀ v : V, (c / 2) * ‖v‖ * ‖v‖ ≤ B v v := fun v ↦ by
    have hdiff : |B v v - B₀ v v| ≤ (c / 2) * ‖v‖ * ‖v‖ := by
      have hop := (B - B₀).le_opNorm₂ v v
      rw [sub_apply, sub_apply, Real.norm_eq_abs] at hop
      exact hop.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdist (norm_nonneg v)) (norm_nonneg v))
    have hlo := (abs_le.mp hdiff).1
    have h0 := hbound v
    linarith
  exact ⟨hcoerc, ⟨c / 2, half_pos hc, hcoerc⟩⟩

private lemma norm_solutionOfFunctional_le_of_coerc {B : V →L[ℝ] V →L[ℝ] ℝ}
    {γ : ℝ} (hγ : 0 < γ) (hcoerc : ∀ v : V, γ * ‖v‖ * ‖v‖ ≤ B v v)
    (hB : IsCoercive B) (ℓ : StrongDual ℝ V) :
    ‖hB.solutionOfFunctional ℓ‖ ≤ ‖ℓ‖ / γ := by
  let u := hB.solutionOfFunctional ℓ
  by_cases hu : ‖u‖ = 0
  · rw [hu]; exact div_nonneg (norm_nonneg ℓ) hγ.le
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have h1 : γ * ‖u‖ * ‖u‖ ≤ ‖ℓ‖ * ‖u‖ := by
      calc γ * ‖u‖ * ‖u‖ ≤ B u u := hcoerc u
        _ = ℓ u := hB.apply_solutionOfFunctional_eq ℓ u
        _ ≤ |ℓ u| := le_abs_self _
        _ = ‖ℓ u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ℓ‖ * ‖u‖ := ℓ.le_opNorm u
    have h2 : γ * ‖u‖ ≤ ‖ℓ‖ := le_of_mul_le_mul_right (by simpa only [mul_assoc] using h1) hupos
    rwa [le_div_iff₀ hγ, mul_comm]

/-- Primal state solution map `S(μ) := u_μ ∈ V` solving `a_μ(u_μ, v) = l_μ(v)` via Lax–Milgram
when `IsCoercive (a μ)` holds (and `0` otherwise). -/
noncomputable def primalSol {P : ℕ} (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (μ : EuclideanSpace ℝ (Fin P)) : V := by
  classical
  exact if h : IsCoercive (a μ) then h.solutionOfFunctional (l μ) else 0

/-- Identification of `primalSol a l μ` with Lax–Milgram `solutionOfFunctional` under coercivity.
-/
theorem primalSol_eq_solutionOfFunctional {P : ℕ}
    {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ)) :
    primalSol a l μ = h.solutionOfFunctional (l μ) := by
  unfold primalSol
  classical
  exact dite_eq_left h

/-- Variational state equation `(P.b)`: `a_μ(u_μ, v) = l_μ(v)` for all `v : V`. -/
theorem primalSol_state_eq {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ)) (v : V) :
    a μ (primalSol a l μ) v = l μ v := by
  rw [primalSol_eq_solutionOfFunctional l h]
  exact h.apply_solutionOfFunctional_eq (l μ) v

/-- Vanishing of the primal residual at `primalSol a l μ`. -/
@[simp]
theorem primalResidual_primalSol {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ)) :
    primalResidual a l μ (primalSol a l μ) = 0 := by
  ext v
  rw [primalResidual_apply, zero_apply, primalSol_state_eq l h v, sub_self]

/-- Uniqueness of the primal state solution: any `u : V` solving `∀ v, a_μ(u, v) = l_μ(v)`
equals `primalSol a l μ`. -/
theorem eq_primalSol_of_state_eq {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ))
    {u : V} (hu : ∀ v : V, a μ u v = l μ v) :
    u = primalSol a l μ := by
  rw [primalSol_eq_solutionOfFunctional l h]
  exact h.eq_solutionOfFunctional hu

/-- Continuity of `primalSol a l` on any parameter set `S` on which `a` and `l` are continuous and
`a μ` is coercive. -/
theorem continuousOn_primalSol {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V} {S : Set (EuclideanSpace ℝ (Fin P))}
    (ha : ContinuousOn a S) (hl : ContinuousOn l S) (hCoerc : ∀ μ ∈ S, IsCoercive (a μ)) :
    ContinuousOn (primalSol a l) S := by
  rw [Metric.continuousOn_iff]
  intro μ₀ hμ₀ ε hε
  obtain ⟨c, hc, hBall⟩ := exists_coercive_ball (hCoerc μ₀ hμ₀)
  let u₀ := primalSol a l μ₀
  let M : ℝ := ‖u₀‖ + 1
  have hM : 0 < M := by positivity
  have hrad_a : 0 < min (c / 2) ((c / 4) * ε / M) :=
    lt_min (half_pos hc) (div_pos (mul_pos (by positivity) hε) hM)
  have hrad_l : 0 < (c / 4) * ε := mul_pos (by positivity) hε
  obtain ⟨δ₁, hδ₁, ha_close⟩ := Metric.continuousOn_iff.mp ha μ₀ hμ₀ _ hrad_a
  obtain ⟨δ₂, hδ₂, hl_close⟩ := Metric.continuousOn_iff.mp hl μ₀ hμ₀ _ hrad_l
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ hdist ↦ ?_⟩
  have hda : ‖a μ - a μ₀‖ < min (c / 2) ((c / 4) * ε / M) := by
    simpa only [dist_eq_norm] using ha_close μ hμ (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdl : ‖l μ - l μ₀‖ < (c / 4) * ε := by
    simpa only [dist_eq_norm] using hl_close μ hμ (lt_of_lt_of_le hdist (min_le_right _ _))
  obtain ⟨hUnif, hCμ⟩ := hBall (a μ) (hda.le.trans (min_le_left _ _))
  have hDiffEq : ∀ v : V, a μ (primalSol a l μ - u₀) v =
      (l μ - l μ₀ - (a μ - a μ₀) u₀) v := fun v ↦ by
    simp only [map_sub, sub_apply]
    rw [primalSol_state_eq l hCμ v, primalSol_state_eq l (hCoerc μ₀ hμ₀) v]
    ring
  have hSolEq : primalSol a l μ - u₀ =
      hCμ.solutionOfFunctional (l μ - l μ₀ - (a μ - a μ₀) u₀) :=
    hCμ.eq_solutionOfFunctional hDiffEq
  have hNormLe : ‖primalSol a l μ - u₀‖ ≤
      ‖l μ - l μ₀ - (a μ - a μ₀) u₀‖ / (c / 2) := by
    rw [hSolEq]
    exact norm_solutionOfFunctional_le_of_coerc (half_pos hc) hUnif hCμ _
  have hRhs : ‖l μ - l μ₀ - (a μ - a μ₀) u₀‖ < (c / 2) * ε := by
    have ha_u : ‖(a μ - a μ₀) u₀‖ < (c / 4) * ε := by
      calc ‖(a μ - a μ₀) u₀‖ ≤ ‖a μ - a μ₀‖ * ‖u₀‖ := (a μ - a μ₀).le_opNorm u₀
        _ ≤ ‖a μ - a μ₀‖ * M :=
            mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (norm_nonneg _)
        _ < ((c / 4) * ε / M) * M :=
            mul_lt_mul_of_pos_right (lt_of_lt_of_le hda (min_le_right _ _)) hM
        _ = (c / 4) * ε := div_mul_cancel₀ _ hM.ne'
    calc ‖l μ - l μ₀ - (a μ - a μ₀) u₀‖
        ≤ ‖l μ - l μ₀‖ + ‖(a μ - a μ₀) u₀‖ := norm_sub_le _ _
      _ < (c / 4) * ε + (c / 4) * ε := add_lt_add hdl ha_u
      _ = (c / 2) * ε := by ring
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hNormLe ((div_lt_iff₀ (half_pos hc)).mpr (by linarith))

/-- Reduced objective functional `Ĵ(μ) := J(u_μ, μ)` from `(P̂)`. -/
noncomputable def reducedCost {P : ℕ} (Θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (μ : EuclideanSpace ℝ (Fin P)) : ℝ :=
  quadCost Θ j k (primalSol a l μ) μ

/-- Definitional unfolding of `reducedCost`. -/
theorem reducedCost_def {P : ℕ} (Θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V) :
    reducedCost Θ j k a l = fun μ ↦ quadCost Θ j k (primalSol a l μ) μ := by rfl

/-- Evaluation of `reducedCost`. -/
@[simp, grind =]
theorem reducedCost_apply {P : ℕ} (Θ : EuclideanSpace ℝ (Fin P) → ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (μ : EuclideanSpace ℝ (Fin P)) :
    reducedCost Θ j k a l μ =
      Θ μ + j μ (primalSol a l μ) + k μ (primalSol a l μ) (primalSol a l μ) := by
  rfl

/-- Existence of a global optimal parameter `μBar ∈ trBox μa μb` for the reduced problem `(P̂)`
(Section 1.2, line 340, `\cite[Theorem 1.45]{HPUU2009}`). -/
theorem exists_globalMin_reducedCost {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i)
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ}
    {j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    (hΘ : ContinuousOn Θ (trBox μa μb))
    (hj : ContinuousOn j (trBox μa μb))
    (hk : ContinuousOn k (trBox μa μb))
    (ha : ContinuousOn a (trBox μa μb))
    (hl : ContinuousOn l (trBox μa μb))
    (hCoerc : ∀ μ ∈ trBox μa μb, IsCoercive (a μ)) :
    ∃ μBar ∈ trBox μa μb, IsMinOn (reducedCost Θ j k a l) (trBox μa μb) μBar := by
  have hu : ContinuousOn (primalSol a l) (trBox μa μb) :=
    continuousOn_primalSol ha hl hCoerc
  have hj_eval : ContinuousOn (fun μ ↦ j μ (primalSol a l μ)) (trBox μa μb) :=
    hj.clm_apply hu
  have hk_step : ContinuousOn (fun μ ↦ (k μ) (primalSol a l μ)) (trBox μa μb) :=
    hk.clm_apply hu
  have hk_eval : ContinuousOn (fun μ ↦ k μ (primalSol a l μ) (primalSol a l μ)) (trBox μa μb) :=
    hk_step.clm_apply hu
  have hCont : ContinuousOn (reducedCost Θ j k a l) (trBox μa μb) := by
    rw [reducedCost_def]
    exact (hΘ.add hj_eval).add hk_eval
  exact (isCompact_trBox μa μb).exists_isMinOn (nonempty_trBox_iff.mpr hBox) hCont

/-- Equivalence with the state-constrained problem `(P)` and existence of a global optimal
state-parameter pair `(uBar, μBar)` on `{(u, μ) | μ ∈ trBox μa μb ∧ ∀ v, a μ u v = l μ v}`. -/
theorem exists_globalMin_stateConstrained {P : ℕ} {μa μb : EuclideanSpace ℝ (Fin P)}
    (hBox : ∀ i, μa i ≤ μb i)
    {Θ : EuclideanSpace ℝ (Fin P) → ℝ}
    {j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    (hΘ : ContinuousOn Θ (trBox μa μb))
    (hj : ContinuousOn j (trBox μa μb))
    (hk : ContinuousOn k (trBox μa μb))
    (ha : ContinuousOn a (trBox μa μb))
    (hl : ContinuousOn l (trBox μa μb))
    (hCoerc : ∀ μ ∈ trBox μa μb, IsCoercive (a μ)) :
    ∃ (uBar : V) (μBar : EuclideanSpace ℝ (Fin P)),
      μBar ∈ trBox μa μb ∧
      (∀ v : V, a μBar uBar v = l μBar v) ∧
      ∀ (u : V) (μ : EuclideanSpace ℝ (Fin P)),
        μ ∈ trBox μa μb → (∀ v : V, a μ u v = l μ v) →
          quadCost Θ j k uBar μBar ≤ quadCost Θ j k u μ := by
  obtain ⟨μBar, hμBar, hMin⟩ := exists_globalMin_reducedCost hBox hΘ hj hk ha hl hCoerc
  refine ⟨primalSol a l μBar, μBar, hμBar, primalSol_state_eq l (hCoerc μBar hμBar),
    fun u μ hμ hu ↦ ?_⟩
  rw [eq_primalSol_of_state_eq (hCoerc μ hμ) hu]
  exact hMin hμ

/-- Linearized primal sensitivity operator `d u_μ : ℝ^P →L[ℝ] V` solving Equation (1.2):
`a_μ(d_ν u_μ, v) = dl(ν)[v] - da(ν)(u_μ, v) = ∂_μ r_μ^pr(u_μ)[v] · ν`. -/
noncomputable def primalSens {P : ℕ} (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (μ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) →L[ℝ] V := by
  classical
  exact if h : IsCoercive (a μ) then
    h.solutionOfFunctional.comp (dl - da.flip (primalSol a l μ))
  else 0

/-- Identification of `primalSens` with Lax–Milgram `solutionOfFunctional` under coercivity. -/
theorem primalSens_eq_solutionOfFunctional {P : ℕ}
    {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ)) :
    primalSens a l da dl μ =
      h.solutionOfFunctional.comp (dl - da.flip (primalSol a l μ)) := by
  unfold primalSens
  classical
  exact dite_eq_left h

/-- Variational characterization (Equation 1.2) of `primalSens`:
`a_μ(d_ν u_μ, v) = dl(ν)[v] - da(ν)(u_μ, v)` for all `v : V`. -/
theorem primalSens_eq {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ))
    (ν : EuclideanSpace ℝ (Fin P)) (v : V) :
    a μ (primalSens a l da dl μ ν) v = dl ν v - da ν (primalSol a l μ) v := by
  rw [primalSens_eq_solutionOfFunctional l da dl h, ContinuousLinearMap.comp_apply]
  exact h.apply_solutionOfFunctional_eq _ v

/-- Uniqueness of the primal sensitivity solving Equation (1.2). -/
theorem eq_primalSens_of_eq {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ))
    {ν : EuclideanSpace ℝ (Fin P)} {w : V}
    (hw : ∀ v : V, a μ w v = dl ν v - da ν (primalSol a l μ) v) :
    w = primalSens a l da dl μ ν := by
  rw [primalSens_eq_solutionOfFunctional l da dl h, ContinuousLinearMap.comp_apply]
  exact h.eq_solutionOfFunctional hw

/-- Proposition 1.2: Fréchet differentiability of the primal
solution map `S(μ) = primalSol a l μ`, with Fréchet derivative `primalSens a l da dl μ` uniquely
characterized by Equation (1.2). -/
theorem hasFDerivAt_primalSol {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {da : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {μ : EuclideanSpace ℝ (Fin P)} (hCoerc : IsCoercive (a μ))
    (ha : HasFDerivAt a da μ) (hl : HasFDerivAt l dl μ) :
    HasFDerivAt (primalSol a l) (primalSens a l da dl μ) μ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  obtain ⟨c, hc, hBall⟩ := exists_coercive_ball hCoerc
  let u₀ := primalSol a l μ
  let du := primalSens a l da dl μ
  have ha_cont : ContinuousAt a μ := ha.continuousAt
  have ha_ball : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin P)), ‖a (μ + h) - a μ‖ ≤ c / 2 := by
    obtain ⟨δ, hδ, ha_δ⟩ := Metric.continuousAt_iff.mp ha_cont (c / 2) (half_pos hc)
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin P)) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hd := ha_δ (x := μ + h) (by rwa [dist_eq_norm, add_sub_cancel_left])
    rw [dist_eq_norm] at hd
    exact hd.le
  -- Step 1: local Lipschitz bound `‖u(μ + h) - u₀‖ ≤ K * ‖h‖` near `0`.
  have ha_O : (fun h ↦ a (μ + h) - a μ) =O[𝓝 0] id :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp ha).isBigO.add (da.isBigO_id (𝓝 0)) |>.congr'
      (Eventually.of_forall fun h ↦ by simp) EventuallyEq.rfl
  have hl_O : (fun h ↦ l (μ + h) - l μ) =O[𝓝 0] id :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hl).isBigO.add (dl.isBigO_id (𝓝 0)) |>.congr'
      (Eventually.of_forall fun h ↦ by simp) EventuallyEq.rfl
  obtain ⟨Ka, hKa_pos, hKa⟩ := ha_O.exists_pos
  obtain ⟨Kl, hKl_pos, hKl⟩ := hl_O.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hKa hKl
  simp only [id_eq] at hKa hKl
  have hu_O : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin P)),
      ‖primalSol a l (μ + h) - u₀‖ ≤ ((Kl + Ka * ‖u₀‖) / (c / 2)) * ‖h‖ := by
    filter_upwards [ha_ball, hKa, hKl] with h hba hka hkl
    obtain ⟨hUnif, hCh⟩ := hBall (a (μ + h)) hba
    have hEq : primalSol a l (μ + h) - u₀ =
        hCh.solutionOfFunctional (l (μ + h) - l μ - (a (μ + h) - a μ) u₀) :=
      hCh.eq_solutionOfFunctional fun v ↦ by
        simp only [map_sub, sub_apply]
        rw [primalSol_state_eq l hCh v, primalSol_state_eq l hCoerc v]
        ring
    rw [hEq]
    calc ‖hCh.solutionOfFunctional (l (μ + h) - l μ - (a (μ + h) - a μ) u₀)‖
        ≤ ‖l (μ + h) - l μ - (a (μ + h) - a μ) u₀‖ / (c / 2) :=
          norm_solutionOfFunctional_le_of_coerc (half_pos hc) hUnif hCh _
      _ ≤ (Kl * ‖h‖ + Ka * ‖h‖ * ‖u₀‖) / (c / 2) := by
          refine div_le_div_of_nonneg_right ?_ (half_pos hc).le
          calc ‖l (μ + h) - l μ - (a (μ + h) - a μ) u₀‖
              ≤ ‖l (μ + h) - l μ‖ + ‖(a (μ + h) - a μ) u₀‖ := norm_sub_le _ _
            _ ≤ Kl * ‖h‖ + ‖a (μ + h) - a μ‖ * ‖u₀‖ :=
                add_le_add hkl ((a (μ + h) - a μ).le_opNorm u₀)
            _ ≤ Kl * ‖h‖ + Ka * ‖h‖ * ‖u₀‖ :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hka (norm_nonneg u₀))
      _ = ((Kl + Ka * ‖u₀‖) / (c / 2)) * ‖h‖ := by ring
  -- Step 2: little-o bound on `δu(h) := u(μ + h) - u₀ - du h` using `a μ`.
  have hCoercCopy := hCoerc
  rcases hCoercCopy with ⟨c₀, hc₀, hc₀_bound⟩
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let K : ℝ := (Kl + Ka * ‖u₀‖) / (c / 2)
  have hK_nonneg : 0 ≤ K := div_nonneg (by positivity) (half_pos hc).le
  have hε1 : 0 < c₀ * ε / 3 := by positivity
  have hε2 : 0 < c₀ * ε / (3 * (‖u₀‖ + 1)) := div_pos (by positivity) (by positivity)
  have hε3 : 0 < c₀ * ε / (3 * (Ka * K + 1)) :=
    div_pos (by positivity) (mul_pos (by positivity)
      (add_pos_of_nonneg_of_pos (mul_nonneg hKa_pos.le hK_nonneg) one_pos))
  have ho_l := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hl) hε1
  have ho_a := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp ha) hε2
  filter_upwards [ha_ball, hKa, hu_O, ho_l, ho_a,
    Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin P)) hε3] with h hba hka huo hol hoa hh_small
  rw [Metric.mem_ball, dist_zero_right] at hh_small
  obtain ⟨_, hCh⟩ := hBall (a (μ + h)) hba
  let δu : V := primalSol a l (μ + h) - u₀ - du h
  let rem : StrongDual ℝ V :=
    (l (μ + h) - l μ - dl h) - (a (μ + h) - a μ - da h) u₀ -
      (a (μ + h) - a μ) (primalSol a l (μ + h) - u₀)
  have hδu_eq : δu = hCoerc.solutionOfFunctional rem :=
    hCoerc.eq_solutionOfFunctional fun v ↦ by
      simp only [δu, rem, map_sub, sub_apply]
      rw [primalSens_eq l da dl hCoerc h v]
      have h1 := primalSol_state_eq l hCh v
      have h2 := primalSol_state_eq l hCoerc v
      dsimp only [u₀]
      linarith
  have hδu_norm : ‖δu‖ ≤ ‖rem‖ / c₀ := by
    rw [hδu_eq]
    exact norm_solutionOfFunctional_le_of_coerc hc₀ hc₀_bound hCoerc rem
  have hrem1 : ‖l (μ + h) - l μ - dl h‖ ≤ (c₀ * ε / 3) * ‖h‖ := hol
  have hrem2 : ‖(a (μ + h) - a μ - da h) u₀‖ ≤ (c₀ * ε / 3) * ‖h‖ := by
    calc ‖(a (μ + h) - a μ - da h) u₀‖
        ≤ ‖a (μ + h) - a μ - da h‖ * ‖u₀‖ := (a (μ + h) - a μ - da h).le_opNorm u₀
      _ ≤ ((c₀ * ε / (3 * (‖u₀‖ + 1))) * ‖h‖) * (‖u₀‖ + 1) := by
          refine mul_le_mul hoa ?_ (norm_nonneg u₀) (mul_nonneg (by positivity) (norm_nonneg h))
          linarith
      _ = (c₀ * ε / 3) * ‖h‖ := by
          have hne : ‖u₀‖ + 1 ≠ 0 := by positivity
          field_simp [hne]
  have hrem3 : ‖(a (μ + h) - a μ) (primalSol a l (μ + h) - u₀)‖ ≤ (c₀ * ε / 3) * ‖h‖ := by
    calc ‖(a (μ + h) - a μ) (primalSol a l (μ + h) - u₀)‖
        ≤ ‖a (μ + h) - a μ‖ * ‖primalSol a l (μ + h) - u₀‖ :=
          (a (μ + h) - a μ).le_opNorm _
      _ ≤ (Ka * ‖h‖) * (K * ‖h‖) :=
          mul_le_mul hka huo (norm_nonneg _) (mul_nonneg hKa_pos.le (norm_nonneg h))
      _ = (Ka * K * ‖h‖) * ‖h‖ := by ring
      _ ≤ ((Ka * K + 1) * (c₀ * ε / (3 * (Ka * K + 1)))) * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
          have h1 : Ka * K * ‖h‖ ≤ (Ka * K + 1) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
          exact h1.trans (mul_le_mul_of_nonneg_left hh_small.le
            (add_nonneg (mul_nonneg hKa_pos.le hK_nonneg) zero_le_one))
      _ = (c₀ * ε / 3) * ‖h‖ := by
          have hne : Ka * K + 1 ≠ 0 :=
            (add_pos_of_nonneg_of_pos (mul_nonneg hKa_pos.le hK_nonneg) one_pos).ne'
          field_simp [hne]
  have hrem_tot : ‖rem‖ ≤ c₀ * ε * ‖h‖ := by
    calc ‖rem‖
        ≤ ‖l (μ + h) - l μ - dl h - (a (μ + h) - a μ - da h) u₀‖ +
            ‖(a (μ + h) - a μ) (primalSol a l (μ + h) - u₀)‖ := norm_sub_le _ _
      _ ≤ ‖l (μ + h) - l μ - dl h‖ + ‖(a (μ + h) - a μ - da h) u₀‖ +
            ‖(a (μ + h) - a μ) (primalSol a l (μ + h) - u₀)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (c₀ * ε / 3) * ‖h‖ + (c₀ * ε / 3) * ‖h‖ + (c₀ * ε / 3) * ‖h‖ :=
          add_le_add (add_le_add hrem1 hrem2) hrem3
      _ = c₀ * ε * ‖h‖ := by ring
  calc ‖δu‖ ≤ ‖rem‖ / c₀ := hδu_norm
    _ ≤ (c₀ * ε * ‖h‖) / c₀ := div_le_div_of_nonneg_right hrem_tot hc₀.le
    _ = ε * ‖h‖ := by rw [mul_assoc, mul_div_cancel_left₀ _ hc₀.ne']

/-- Dual/adjoint solution map `A(μ) := p_μ ∈ V` solving Equation (1.4):
`a_μ(q, p_μ) = j_μ(q) + 2 k_μ(q, u_μ)` for all `q : V`. -/
noncomputable def dualSol {P : ℕ} (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (μ : EuclideanSpace ℝ (Fin P)) : V :=
  primalSol (fun ν ↦ (a ν).flip) (fun ν ↦ j ν + (2 : ℝ) • (k ν).flip (primalSol a l ν)) μ

/-- Definitional unfolding of `dualSol`. -/
theorem dualSol_def {P : ℕ} (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (μ : EuclideanSpace ℝ (Fin P)) :
    dualSol a j k l μ =
      primalSol (fun ν ↦ (a ν).flip)
        (fun ν ↦ j ν + (2 : ℝ) • (k ν).flip (primalSol a l ν)) μ := by rfl

/-- Adjoint state equation (Equation 1.4):
`a_μ(q, p_μ) = j_μ(q) + 2 k_μ(q, u_μ)` for all `q : V`. -/
theorem dualSol_adjoint_eq {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ)) (q : V) :
    a μ q (dualSol a j k l μ) = j μ q + 2 * k μ q (primalSol a l μ) := by
  rw [dualSol_def]
  have h1 := primalSol_state_eq (a := fun ν ↦ (a ν).flip)
    (fun ν ↦ j ν + (2 : ℝ) • (k ν).flip (primalSol a l ν)) (isCoercive_flip h) q
  simpa only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul] using h1

/-- Vanishing of the dual residual at `(u_μ, p_μ)`. -/
@[simp]
theorem dualResidual_dualSol {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ)) :
    dualResidual a j k μ (primalSol a l μ) (dualSol a j k l μ) = 0 := by
  ext q
  rw [dualResidual_apply, zero_apply, dualSol_adjoint_eq j k l h q, sub_self]

/-- Uniqueness of the adjoint state solution: any `p : V` solving
`∀ q, a_μ(q, p) = j_μ(q) + 2 k_μ(q, u_μ)` equals `dualSol a j k l μ`. -/
theorem eq_dualSol_of_adjoint_eq {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ))
    {p : V} (hp : ∀ q : V, a μ q p = j μ q + 2 * k μ q (primalSol a l μ)) :
    p = dualSol a j k l μ := by
  rw [dualSol_def]
  refine eq_primalSol_of_state_eq (a := fun ν ↦ (a ν).flip)
    (l := fun ν ↦ j ν + (2 : ℝ) • (k ν).flip (primalSol a l ν)) (isCoercive_flip h) fun q ↦ ?_
  simpa only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul] using hp q

omit [CompleteSpace V] in
/-- Continuous linear operator flipping arguments of a bounded bilinear form `B ↦ B.flip`. -/
noncomputable def flipBilinCLM : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ B.flip
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun B ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg v))
        fun w ↦ ?_
      change ‖B w v‖ ≤ ‖B‖ * ‖v‖ * ‖w‖
      simpa only [mul_right_comm] using B.le_opNorm₂ w v)

omit [CompleteSpace V] in
/-- Pointwise evaluation of `flipBilinCLM`. -/
@[simp]
theorem flipBilinCLM_apply (B : V →L[ℝ] V →L[ℝ] ℝ) : flipBilinCLM B = B.flip := by rfl

/-- Linearized dual sensitivity operator `d p_μ : ℝ^P →L[ℝ] V` solving Equation (1.6):
`a_μ(q, d_ν p_μ) = dj(ν)[q] + 2 dk(ν)(q, u_μ) - da(ν)(q, p_μ) + 2 k_μ(q, d_ν u_μ)`. -/
noncomputable def dualSens {P : ℕ} (a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (da dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    (μ : EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) →L[ℝ] V := by
  classical
  exact if h : IsCoercive (a μ) then
    let u₀ := primalSol a l μ
    let du := primalSens a l da dl μ
    let dl_adj : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V :=
      dj + (2 : ℝ) • ((flipBilinCLM.comp dk).flip u₀ + (k μ).flip.comp du)
    (isCoercive_flip h).solutionOfFunctional.comp
      (dl_adj - (flipBilinCLM.comp da).flip (dualSol a j k l μ))
  else 0

/-- Identification of `dualSens` with Lax–Milgram `solutionOfFunctional` under coercivity. -/
theorem dualSens_eq_solutionOfFunctional {P : ℕ}
    {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (da dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ)) :
    dualSens a j k l da dk dj dl μ =
      (isCoercive_flip h).solutionOfFunctional.comp
        ((dj + (2 : ℝ) • ((flipBilinCLM.comp dk).flip (primalSol a l μ) +
            (k μ).flip.comp (primalSens a l da dl μ))) -
          (flipBilinCLM.comp da).flip (dualSol a j k l μ)) := by
  unfold dualSens
  classical
  exact dite_eq_left h

/-- Variational characterization (Equation 1.6) of `dualSens`:
`a_μ(q, d_ν p_μ) = (dj(ν)[q] + 2 dk(ν)(q, u_μ) - da(ν)(q, p_μ)) + 2 k_μ(q, d_ν u_μ)`
`= ∂_μ r_μ^du(u_μ, p_μ)[q] · ν + 2 k_μ(q, d_ν u_μ)`. -/
theorem dualSens_eq {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    (j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ)
    (l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V)
    (da dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ))
    (dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V)
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ))
    (ν : EuclideanSpace ℝ (Fin P)) (q : V) :
    a μ q (dualSens a j k l da dk dj dl μ ν) =
      (dj ν q + 2 * dk ν q (primalSol a l μ) - da ν q (dualSol a j k l μ)) +
        2 * k μ q (primalSens a l da dl μ ν) := by
  rw [dualSens_eq_solutionOfFunctional j k l da dk dj dl h, ContinuousLinearMap.comp_apply]
  have hsol := (isCoercive_flip h).apply_solutionOfFunctional_eq
    ((dj + (2 : ℝ) • ((flipBilinCLM.comp dk).flip (primalSol a l μ) +
      (k μ).flip.comp (primalSens a l da dl μ)) -
      (flipBilinCLM.comp da).flip (dualSol a j k l μ)) ν) q
  change a μ q _ = _ at hsol
  rw [hsol]
  change (dj ν q + 2 * (dk ν q (primalSol a l μ) + k μ q (primalSens a l da dl μ ν))) -
    da ν q (dualSol a j k l μ) = _
  ring

/-- Uniqueness of the dual sensitivity solving Equation (1.6). -/
theorem eq_dualSens_of_eq {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {da dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {μ : EuclideanSpace ℝ (Fin P)} (h : IsCoercive (a μ))
    {ν : EuclideanSpace ℝ (Fin P)} {w : V}
    (hw : ∀ q : V, a μ q w =
      (dj ν q + 2 * dk ν q (primalSol a l μ) - da ν q (dualSol a j k l μ)) +
        2 * k μ q (primalSens a l da dl μ ν)) :
    w = dualSens a j k l da dk dj dl μ ν := by
  rw [dualSens_eq_solutionOfFunctional j k l da dk dj dl h, ContinuousLinearMap.comp_apply]
  refine (isCoercive_flip h).eq_solutionOfFunctional fun q ↦ ?_
  change a μ q w = (dj ν q + 2 * (dk ν q (primalSol a l μ) + k μ q (primalSens a l da dl μ ν))) -
    da ν q (dualSol a j k l μ)
  linarith [hw q]

/-- Proposition 1.4: Fréchet differentiability of the dual
solution map `A(μ) = dualSol a j k l μ`, with Fréchet derivative `dualSens a j k l da dk dj dl μ`
uniquely solving Equation (1.6). -/
theorem hasFDerivAt_dualSol {P : ℕ} {a : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {j : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {k : EuclideanSpace ℝ (Fin P) → V →L[ℝ] V →L[ℝ] ℝ}
    {l : EuclideanSpace ℝ (Fin P) → StrongDual ℝ V}
    {da dk : EuclideanSpace ℝ (Fin P) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ)}
    {dj dl : EuclideanSpace ℝ (Fin P) →L[ℝ] StrongDual ℝ V}
    {μ : EuclideanSpace ℝ (Fin P)} (hCoerc : IsCoercive (a μ))
    (ha : HasFDerivAt a da μ) (hj : HasFDerivAt j dj μ)
    (hk : HasFDerivAt k dk μ) (hl : HasFDerivAt l dl μ) :
    HasFDerivAt (dualSol a j k l) (dualSens a j k l da dk dj dl μ) μ := by
  have hu : HasFDerivAt (primalSol a l) (primalSens a l da dl μ) μ :=
    hasFDerivAt_primalSol hCoerc ha hl
  have ha_flip : HasFDerivAt (fun ν ↦ (a ν).flip) (flipBilinCLM.comp da) μ :=
    flipBilinCLM.hasFDerivAt.comp μ ha
  have hk_flip : HasFDerivAt (fun ν ↦ (k ν).flip) (flipBilinCLM.comp dk) μ :=
    flipBilinCLM.hasFDerivAt.comp μ hk
  have hku : HasFDerivAt (fun ν ↦ (k ν).flip (primalSol a l ν))
      ((flipBilinCLM.comp dk).flip (primalSol a l μ) +
        (k μ).flip.comp (primalSens a l da dl μ)) μ :=
    (hk_flip.clm_apply hu).congr_fderiv (add_comm _ _)
  have hl_adj : HasFDerivAt (fun ν ↦ j ν + (2 : ℝ) • (k ν).flip (primalSol a l ν))
      (dj + (2 : ℝ) • ((flipBilinCLM.comp dk).flip (primalSol a l μ) +
        (k μ).flip.comp (primalSens a l da dl μ))) μ :=
    hj.add (hku.const_smul (2 : ℝ))
  have hMain := hasFDerivAt_primalSol (a := fun ν ↦ (a ν).flip)
    (isCoercive_flip hCoerc) ha_flip hl_adj
  refine hMain.congr_fderiv ?_
  ext ν
  refine eq_dualSens_of_eq hCoerc fun q ↦ ?_
  have hEq := primalSens_eq (a := fun ν ↦ (a ν).flip)
    (fun ν ↦ j ν + (2 : ℝ) • (k ν).flip (primalSol a l ν))
    (flipBilinCLM.comp da)
    (dj + (2 : ℝ) • ((flipBilinCLM.comp dk).flip (primalSol a l μ) +
      (k μ).flip.comp (primalSens a l da dl μ)))
    (isCoercive_flip hCoerc) ν q
  change a μ q _ = (dj ν q + 2 * (dk ν q (primalSol a l μ) +
    k μ q (primalSens a l da dl μ ν))) - da ν q (dualSol a j k l μ) at hEq
  linarith

end SolutionMapsAndSensitivities

end Papers.arxiv_2012_11653
