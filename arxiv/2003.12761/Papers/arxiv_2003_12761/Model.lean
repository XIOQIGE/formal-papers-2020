module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Stephen Coombes, Pedro
   M. Lima, "Numerical investigation of a neural field model including dendritic processing",
   arXiv:2003.12761, https://arxiv.org/abs/2003.12761. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-!
# Neural Field Model with Dendritic Processing and IMEX Discretization

This module formalizes the continuous integro-differential neural field model with dendritic
processing, the cylindrical somato-dendritic initial-boundary value problem, the uniform
spatiotemporal collocation and composite trapezoidal quadrature grid, the ghost-point Neumann
finite-difference Laplacian, the implicit-explicit (IMEX) matrix scheme, the column-major
vectorization and Kronecker block-diagonal operator equivalence between the vector and matrix ODE
formulations, and the uniform boundedness hypothesis.

## Main declarations

* `Papers.arxiv_2003_12761.axoDendriticKernel`, `Papers.arxiv_2003_12761.nonlocalOp`,
  `Papers.arxiv_2003_12761.IsPeriodicInSpace`, `Papers.arxiv_2003_12761.HasNeumannBC`,
  `Papers.arxiv_2003_12761.IsNeuralFieldSolution`: continuous neural field integro-differential
  equation and cylindrical somato-dendritic initial-boundary value problem.
* `Papers.arxiv_2003_12761.stepX`, `Papers.arxiv_2003_12761.stepXi`,
  `Papers.arxiv_2003_12761.stepT`, `Papers.arxiv_2003_12761.gridX`,
  `Papers.arxiv_2003_12761.gridXi`, `Papers.arxiv_2003_12761.gridT`,
  `Papers.arxiv_2003_12761.weightX`, `Papers.arxiv_2003_12761.weightXi`,
  `Papers.arxiv_2003_12761.sum_weightX_mul_eq_compositeTrapezoidal`,
  `Papers.arxiv_2003_12761.sum_weightXi_mul_eq_compositeTrapezoidal`: uniform grid, composite
  trapezoidal weights, and exact bridge to `intervalIntegral.compositeTrapezoidal`.
* `Papers.arxiv_2003_12761.neumannGhostDelta`,
  `Papers.arxiv_2003_12761.neumannGhostDelta_mulVec_zero`,
  `Papers.arxiv_2003_12761.neumannGhostDelta_mulVec_last`,
  `Papers.arxiv_2003_12761.neumannGhostDelta_mulVec_interior`,
  `Papers.arxiv_2003_12761.diffXiXi`, `Papers.arxiv_2003_12761.imexMatrix`,
  `Papers.arxiv_2003_12761.quadOp`, `Papers.arxiv_2003_12761.IsIMEXSequence`: ghost-point
  Neumann Laplacian, IMEX system matrix, quadrature operator, and IMEX time-stepping recurrence.
* `Papers.arxiv_2003_12761.paperSwappedIndex`, `Papers.arxiv_2003_12761.colMajorFinEquiv`,
  `Papers.arxiv_2003_12761.vecCols`, `Papers.arxiv_2003_12761.unvecCols`,
  `Papers.arxiv_2003_12761.vecColsLinearEquiv`, `Papers.arxiv_2003_12761.kroneckerLinOp`,
  `Papers.arxiv_2003_12761.kroneckerLinOp_mulVec_vecCols`,
  `Papers.arxiv_2003_12761.vectorODE_iff_matrixODE`: column-major vectorization, Kronecker
  block-diagonal operator, and equivalence of the vector and matrix ODE systems.
* `Papers.arxiv_2003_12761.IsBoundedNeuralFieldData`: uniform boundedness predicate on `W`, `S`,
  and `G` (Hypothesis 2.1).

## Source correspondence

From `manuscript.tex` (`arXiv:2003.12761v1`):

* Section 1, Eqs. (1.1)–(1.2): `axoDendriticKernel`, `nonlocalOp`.
* Section 2, Eq. (2.1): `IsPeriodicInSpace`, `HasNeumannBC`,
  `IsNeuralFieldSolution`.
* Section 2, Eqs. (2.3)–(2.4): `paperSwappedIndex`,
  `colMajorFinEquiv`, `vecCols`, `unvecCols`, `vecColsLinearEquiv`.
* Section 2.1 (unnumbered linear-operator equation): `kroneckerLinOp`,
  `kroneckerLinOp_mulVec_vecCols`.
* Section 2.3, Eqs. (2.5)–(2.6): `vectorODE_iff_matrixODE`.
* Section 2.4, Eqs. (2.7)–(2.10): `neumannGhostDelta`, `diffXiXi`,
  `imexMatrix`, `quadOp`, `IsIMEXSequence`.
* Section 2.5, Hypothesis 2.1: `IsBoundedNeuralFieldData`.

## Formalization notes

* In Section 2, Eq. (2.4), the lexicographic index map is written as
  `k(i, j) = n_ξ (i - 1) + j` for `(i, j) ∈ ℕ_{n_ξ} × ℕ_{n_x}`. Whenever `n_x ≠ n_ξ`, this map
  is not a bijection onto `ℕ_{n_x n_ξ}` (see `paperSwappedIndex_not_injective_fin2_fin3` and
  `paperSwappedIndex_out_of_bounds_fin3_fin2`), and for `n_x = n_ξ ≥ 2` it corresponds to
  row-major ordering rather than the column-major ordering `k(i, j) = n_ξ (j - 1) + i` required
  for `(I_{n_x} ⊗ D_{ξξ}) U = vec(D_{ξξ} V)`. We formalize the repaired column-major bijection
  `colMajorFinEquiv` and prove `kroneckerLinOp_mulVec_vecCols` and `vectorODE_iff_matrixODE`.
-/

@[expose] public section

namespace Papers.arxiv_2003_12761

open scoped BigOperators Kronecker Matrix

/-! ### 1. Continuous Neural Field Model and Cylindrical IBVP -/

section ContinuousModel

/-- Axo-dendritic connectivity kernel `W(x, ξ, y, η) = w(|x - y|) δ_ε(ξ - ξ₀) δ_ε(η)`
factoring somatic distance interaction from localized dendritic contact profiles. -/
def axoDendriticKernel (w δ_ε : ℝ → ℝ) (ξ₀ : ℝ) (x ξ y η : ℝ) : ℝ :=
  w |x - y| * δ_ε (ξ - ξ₀) * δ_ε η

/-- Definitional unfolding of `axoDendriticKernel`. -/
theorem axoDendriticKernel_def (w δ_ε : ℝ → ℝ) (ξ₀ x ξ y η : ℝ) :
    axoDendriticKernel w δ_ε ξ₀ x ξ y η = w |x - y| * δ_ε (ξ - ξ₀) * δ_ε η := rfl

/-- Pointwise evaluation of `axoDendriticKernel`. -/
@[simp, grind =]
theorem axoDendriticKernel_apply (w δ_ε : ℝ → ℝ) (ξ₀ x ξ y η : ℝ) :
    axoDendriticKernel w δ_ε ξ₀ x ξ y η = w |x - y| * δ_ε (ξ - ξ₀) * δ_ε η := rfl

/-- Nonlocal integral operator `(K(V))(x, ξ, t) = ∫_{-L_x}^{L_x} ∫_{-L_ξ}^{L_ξ}
W(x, ξ, y, η) S(V(y, η, t)) dη dy` on the cylindrical domain `Ω = ℝ/2L_xℤ × (-L_ξ, L_ξ)`. -/
noncomputable def nonlocalOp (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ) (L_x L_ξ : ℝ)
    (V : ℝ → ℝ → ℝ → ℝ) (x ξ t : ℝ) : ℝ :=
  ∫ y in (-L_x)..L_x, ∫ η in (-L_ξ)..L_ξ, W x ξ y η * S (V y η t)

/-- Definitional unfolding of `nonlocalOp`. -/
theorem nonlocalOp_def (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ) (L_x L_ξ : ℝ)
    (V : ℝ → ℝ → ℝ → ℝ) (x ξ t : ℝ) :
    nonlocalOp W S L_x L_ξ V x ξ t =
      ∫ y in (-L_x)..L_x, ∫ η in (-L_ξ)..L_ξ, W x ξ y η * S (V y η t) := rfl

/-- Spatial `2 L_x`-periodicity in the somatic coordinate `x`. -/
def IsPeriodicInSpace (L_x : ℝ) (V : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x ξ t : ℝ, V (x + 2 * L_x) ξ t = V x ξ t

/-- Definitional characterization of `IsPeriodicInSpace`. -/
theorem isPeriodicInSpace_def (L_x : ℝ) (V : ℝ → ℝ → ℝ → ℝ) :
    IsPeriodicInSpace L_x V ↔ ∀ x ξ t : ℝ, V (x + 2 * L_x) ξ t = V x ξ t := Iff.rfl

@[simp, grind =]
theorem isPeriodicInSpace_iff {L_x : ℝ} {V : ℝ → ℝ → ℝ → ℝ} :
    IsPeriodicInSpace L_x V ↔ ∀ x ξ t : ℝ, V (x + 2 * L_x) ξ t = V x ξ t := Iff.rfl

/-- Homogeneous Neumann boundary conditions `∂_ξ V(x, ±L_ξ, t) = 0` at the dendritic cable
endpoints `ξ = ±L_ξ` for `t ∈ [0, T]`, together with dendritic differentiability at `±L_ξ`. -/
def HasNeumannBC (L_ξ T : ℝ) (V : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, t ∈ Set.Icc 0 T →
    DifferentiableAt ℝ (fun ξ ↦ V x ξ t) (-L_ξ) ∧
    DifferentiableAt ℝ (fun ξ ↦ V x ξ t) L_ξ ∧
    deriv (fun ξ ↦ V x ξ t) (-L_ξ) = 0 ∧
    deriv (fun ξ ↦ V x ξ t) L_ξ = 0

/-- Definitional characterization of `HasNeumannBC`. -/
theorem hasNeumannBC_def (L_ξ T : ℝ) (V : ℝ → ℝ → ℝ → ℝ) :
    HasNeumannBC L_ξ T V ↔
      ∀ x t : ℝ, t ∈ Set.Icc 0 T →
        DifferentiableAt ℝ (fun ξ ↦ V x ξ t) (-L_ξ) ∧
        DifferentiableAt ℝ (fun ξ ↦ V x ξ t) L_ξ ∧
        deriv (fun ξ ↦ V x ξ t) (-L_ξ) = 0 ∧
        deriv (fun ξ ↦ V x ξ t) L_ξ = 0 := Iff.rfl

@[simp, grind =]
theorem hasNeumannBC_iff {L_ξ T : ℝ} {V : ℝ → ℝ → ℝ → ℝ} :
    HasNeumannBC L_ξ T V ↔
      ∀ x t : ℝ, t ∈ Set.Icc 0 T →
        DifferentiableAt ℝ (fun ξ ↦ V x ξ t) (-L_ξ) ∧
        DifferentiableAt ℝ (fun ξ ↦ V x ξ t) L_ξ ∧
        deriv (fun ξ ↦ V x ξ t) (-L_ξ) = 0 ∧
        deriv (fun ξ ↦ V x ξ t) L_ξ = 0 := Iff.rfl

/-- Classical solution predicate for the continuous cylindrical somato-dendritic IBVP:
`∂_t V = (-γ + ν ∂_{ξξ}) V + K(V) + G` on `Ω × (0, T]`, `V(·, ·, 0) = V₀`, `2 L_x`-periodicity
in `x`, and homogeneous Neumann boundary conditions `∂_ξ V(·, ±L_ξ, ·) = 0`. -/
def IsNeuralFieldSolution (γ ν L_x L_ξ T : ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (G : ℝ → ℝ → ℝ → ℝ) (V₀ : ℝ → ℝ → ℝ) (V : ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsPeriodicInSpace L_x V ∧
    HasNeumannBC L_ξ T V ∧
    (∀ x ξ : ℝ, V x ξ 0 = V₀ x ξ) ∧
    (∀ x ξ t : ℝ, t ∈ Set.Ioc 0 T →
      DifferentiableAt ℝ (fun s ↦ V x ξ s) t ∧
      DifferentiableAt ℝ (fun η ↦ V x η t) ξ ∧
      DifferentiableAt ℝ (fun η ↦ deriv (fun ζ ↦ V x ζ t) η) ξ ∧
      deriv (fun s ↦ V x ξ s) t =
        (-γ) * V x ξ t + ν * deriv (deriv (fun η ↦ V x η t)) ξ +
          nonlocalOp W S L_x L_ξ V x ξ t + G x ξ t)

/-- Definitional characterization of `IsNeuralFieldSolution`. -/
theorem isNeuralFieldSolution_def (γ ν L_x L_ξ T : ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (G : ℝ → ℝ → ℝ → ℝ) (V₀ : ℝ → ℝ → ℝ) (V : ℝ → ℝ → ℝ → ℝ) :
    IsNeuralFieldSolution γ ν L_x L_ξ T W S G V₀ V ↔
      IsPeriodicInSpace L_x V ∧
        HasNeumannBC L_ξ T V ∧
        (∀ x ξ : ℝ, V x ξ 0 = V₀ x ξ) ∧
        (∀ x ξ t : ℝ, t ∈ Set.Ioc 0 T →
          DifferentiableAt ℝ (fun s ↦ V x ξ s) t ∧
          DifferentiableAt ℝ (fun η ↦ V x η t) ξ ∧
          DifferentiableAt ℝ (fun η ↦ deriv (fun ζ ↦ V x ζ t) η) ξ ∧
          deriv (fun s ↦ V x ξ s) t =
            (-γ) * V x ξ t + ν * deriv (deriv (fun η ↦ V x η t)) ξ +
              nonlocalOp W S L_x L_ξ V x ξ t + G x ξ t) := Iff.rfl

end ContinuousModel

/-! ### 2. Uniform Spatiotemporal Grid and Composite Trapezoidal Weights -/

section GridAndQuadrature

/-- Uniform somatic spatial step size `h_x = 2 L_x / n_x`. -/
noncomputable def stepX (L_x : ℝ) (n_x : ℕ) : ℝ :=
  2 * L_x / (n_x : ℝ)

/-- Definitional unfolding of `stepX`. -/
theorem stepX_def (L_x : ℝ) (n_x : ℕ) : stepX L_x n_x = 2 * L_x / (n_x : ℝ) := rfl

/-- Positivity of `stepX` when `0 < L_x` and `0 < n_x`. -/
theorem stepX_pos {L_x : ℝ} {n_x : ℕ} (hLx : 0 < L_x) (hnx : 0 < n_x) :
    0 < stepX L_x n_x := by
  rw [stepX_def]
  positivity

/-- Uniform dendritic spatial step size `h_ξ = 2 L_ξ / (n_ξ - 1)`. -/
noncomputable def stepXi (L_ξ : ℝ) (n_ξ : ℕ) : ℝ :=
  2 * L_ξ / ((n_ξ - 1 : ℕ) : ℝ)

/-- Definitional unfolding of `stepXi`. -/
theorem stepXi_def (L_ξ : ℝ) (n_ξ : ℕ) :
    stepXi L_ξ n_ξ = 2 * L_ξ / ((n_ξ - 1 : ℕ) : ℝ) := rfl

/-- Positivity of `stepXi` when `0 < L_ξ` and `2 ≤ n_ξ`. -/
theorem stepXi_pos {L_ξ : ℝ} {n_ξ : ℕ} (hLξ : 0 < L_ξ) (hnξ : 2 ≤ n_ξ) :
    0 < stepXi L_ξ n_ξ := by
  have hm : 0 < n_ξ - 1 := by omega
  rw [stepXi_def]
  positivity

/-- Uniform temporal step size `τ = T / n_t`. -/
noncomputable def stepT (T : ℝ) (n_t : ℕ) : ℝ :=
  T / (n_t : ℝ)

/-- Definitional unfolding of `stepT`. -/
theorem stepT_def (T : ℝ) (n_t : ℕ) : stepT T n_t = T / (n_t : ℝ) := rfl

/-- Positivity of `stepT` when `0 < T` and `0 < n_t`. -/
theorem stepT_pos {T : ℝ} {n_t : ℕ} (hT : 0 < T) (hnt : 0 < n_t) :
    0 < stepT T n_t := by
  rw [stepT_def]
  positivity

/-- Somatic collocation node `x_j = -L_x + (j + 1) h_x` (`j : Fin n_x`, matching 1-indexed
`x_j = -L_x + j h_x` for `j ∈ {1, ..., n_x}`). -/
noncomputable def gridX (L_x : ℝ) (n_x : ℕ) (j : Fin n_x) : ℝ :=
  -L_x + ((j.1 + 1 : ℕ) : ℝ) * stepX L_x n_x

/-- Definitional unfolding of `gridX`. -/
theorem gridX_def (L_x : ℝ) (n_x : ℕ) (j : Fin n_x) :
    gridX L_x n_x j = -L_x + ((j.1 + 1 : ℕ) : ℝ) * stepX L_x n_x := rfl

/-- Dendritic collocation node `ξ_i = -L_ξ + i h_ξ` (`i : Fin n_ξ`, matching 1-indexed
`ξ_i = -L_ξ + (i - 1) h_ξ` for `i ∈ {1, ..., n_ξ}`). -/
noncomputable def gridXi (L_ξ : ℝ) (n_ξ : ℕ) (i : Fin n_ξ) : ℝ :=
  -L_ξ + (i.1 : ℝ) * stepXi L_ξ n_ξ

/-- Definitional unfolding of `gridXi`. -/
theorem gridXi_def (L_ξ : ℝ) (n_ξ : ℕ) (i : Fin n_ξ) :
    gridXi L_ξ n_ξ i = -L_ξ + (i.1 : ℝ) * stepXi L_ξ n_ξ := rfl

/-- Temporal grid point `t_n = n τ`. -/
noncomputable def gridT (T : ℝ) (n_t : ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) * stepT T n_t

/-- Definitional unfolding of `gridT`. -/
theorem gridT_def (T : ℝ) (n_t : ℕ) (n : ℕ) :
    gridT T n_t n = (n : ℝ) * stepT T n_t := rfl

/-- Every somatic grid node lies in `[-L_x, L_x]` when `0 < L_x`. -/
theorem gridX_mem_Icc {L_x : ℝ} (hLx : 0 < L_x) {n_x : ℕ} (j : Fin n_x) :
    gridX L_x n_x j ∈ Set.Icc (-L_x) L_x := by
  have hnx : 0 < n_x := Nat.zero_lt_of_lt j.isLt
  have hnx_pos : (0 : ℝ) < (n_x : ℝ) := Nat.cast_pos.mpr hnx
  have hhx : 0 < stepX L_x n_x := stepX_pos hLx hnx
  rw [gridX_def, Set.mem_Icc]
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (j.1 + 1)], ?_⟩
  have hj_le : ((j.1 + 1 : ℕ) : ℝ) ≤ (n_x : ℝ) := Nat.cast_le.mpr j.isLt
  have hmul : ((j.1 + 1 : ℕ) : ℝ) * stepX L_x n_x ≤ (n_x : ℝ) * stepX L_x n_x :=
    mul_le_mul_of_nonneg_right hj_le hhx.le
  have hend : (n_x : ℝ) * stepX L_x n_x = 2 * L_x := by
    rw [stepX_def]
    field_simp [hnx_pos.ne']
  linarith

/-- The left dendritic endpoint node `gridXi L_ξ n_ξ 0` equals `-L_ξ`. -/
@[simp, grind =]
theorem gridXi_zero (L_ξ : ℝ) (n_ξ : ℕ) [NeZero n_ξ] :
    gridXi L_ξ n_ξ 0 = -L_ξ := by
  simp [gridXi_def]

/-- The right dendritic endpoint node `gridXi L_ξ n_ξ ⟨n_ξ - 1, _⟩` equals `L_ξ` when `2 ≤ n_ξ`. -/
theorem gridXi_last (L_ξ : ℝ) {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) :
    gridXi L_ξ n_ξ ⟨n_ξ - 1, by omega⟩ = L_ξ := by
  have hm : (0 : ℝ) < ((n_ξ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [gridXi_def, stepXi_def]
  field_simp [hm.ne']
  ring

/-- Every dendritic grid node lies in `[-L_ξ, L_ξ]` when `0 < L_ξ` and `2 ≤ n_ξ`. -/
theorem gridXi_mem_Icc {L_ξ : ℝ} (hLξ : 0 < L_ξ) {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) (i : Fin n_ξ) :
    gridXi L_ξ n_ξ i ∈ Set.Icc (-L_ξ) L_ξ := by
  have hm_pos : (0 : ℝ) < ((n_ξ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhξ : 0 < stepXi L_ξ n_ξ := stepXi_pos hLξ hnξ
  rw [gridXi_def, Set.mem_Icc]
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i.1], ?_⟩
  have hi_le : (i.1 : ℝ) ≤ ((n_ξ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hmul : (i.1 : ℝ) * stepXi L_ξ n_ξ ≤ ((n_ξ - 1 : ℕ) : ℝ) * stepXi L_ξ n_ξ :=
    mul_le_mul_of_nonneg_right hi_le hhξ.le
  have hend : ((n_ξ - 1 : ℕ) : ℝ) * stepXi L_ξ n_ξ = 2 * L_ξ := by
    rw [stepXi_def]
    field_simp [hm_pos.ne']
  linarith

/-- Identification of `gridXi L_ξ n_ξ i` with `intervalIntegral.trapezoidalNode`. -/
theorem gridXi_eq_trapezoidalNode (L_ξ : ℝ) (n_ξ : ℕ) (i : Fin n_ξ) :
    gridXi L_ξ n_ξ i = intervalIntegral.trapezoidalNode (-L_ξ) L_ξ (n_ξ - 1) i.1 := by
  rw [gridXi_def, stepXi_def, intervalIntegral.trapezoidalNode_def,
    intervalIntegral.trapezoidalStep_def]
  ring_nf

/-- Periodic composite trapezoidal weights `ρ_j = h_x` in the somatic coordinate. -/
noncomputable def weightX (L_x : ℝ) (n_x : ℕ) (_j : Fin n_x) : ℝ :=
  stepX L_x n_x

/-- Definitional unfolding of `weightX`. -/
theorem weightX_def (L_x : ℝ) (n_x : ℕ) (j : Fin n_x) :
    weightX L_x n_x j = stepX L_x n_x := rfl

/-- Positivity of `weightX` when `0 < L_x` and `0 < n_x`. -/
theorem weightX_pos {L_x : ℝ} {n_x : ℕ} (hLx : 0 < L_x) (hnx : 0 < n_x) (j : Fin n_x) :
    0 < weightX L_x n_x j :=
  stepX_pos hLx hnx

/-- Composite trapezoidal weights `σ_i` on `[-L_ξ, L_ξ]`: `h_ξ / 2` at endpoints and `h_ξ`
at interior nodes. -/
noncomputable def weightXi (L_ξ : ℝ) (n_ξ : ℕ) (i : Fin n_ξ) : ℝ :=
  if i.1 = 0 ∨ i.1 + 1 = n_ξ then stepXi L_ξ n_ξ / 2 else stepXi L_ξ n_ξ

/-- Definitional unfolding of `weightXi`. -/
theorem weightXi_def (L_ξ : ℝ) (n_ξ : ℕ) (i : Fin n_ξ) :
    weightXi L_ξ n_ξ i =
      if i.1 = 0 ∨ i.1 + 1 = n_ξ then stepXi L_ξ n_ξ / 2 else stepXi L_ξ n_ξ := rfl

/-- Positivity of `weightXi` when `0 < L_ξ` and `2 ≤ n_ξ`. -/
theorem weightXi_pos {L_ξ : ℝ} {n_ξ : ℕ} (hLξ : 0 < L_ξ) (hnξ : 2 ≤ n_ξ) (i : Fin n_ξ) :
    0 < weightXi L_ξ n_ξ i := by
  have hhξ : 0 < stepXi L_ξ n_ξ := stepXi_pos hLξ hnξ
  rw [weightXi_def]
  split_ifs <;> linarith

/-- Sum of somatic trapezoidal weights equals `2 L_x` for `0 < n_x`. -/
theorem sum_weightX_eq (L_x : ℝ) {n_x : ℕ} (hnx : 0 < n_x) :
    (∑ j : Fin n_x, weightX L_x n_x j) = 2 * L_x := by
  have hnx_ne : (n_x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnx.ne'
  simp only [weightX_def, stepX_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hnx_ne]

/-- Sum of dendritic trapezoidal weights equals `2 L_ξ` for `2 ≤ n_ξ`. -/
theorem sum_weightXi_eq (L_ξ : ℝ) {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) :
    (∑ i : Fin n_ξ, weightXi L_ξ n_ξ i) = 2 * L_ξ := by
  obtain ⟨m, rfl⟩ : ∃ m, n_ξ = m + 2 := ⟨n_ξ - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [weightXi_def, Fin.val_zero, true_or, ↓reduceIte, Fin.val_succ,
    Fin.val_castSucc, Fin.val_last, or_true]
  have hinter : ∀ k : Fin m, (k.1 + 1 = 0 ∨ k.1 + 1 + 1 = m + 2) ↔ False := fun k ↦ by
    have hk := k.isLt; simp only [iff_false]; omega
  simp only [hinter, ↓reduceIte]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, stepXi_def]
  have hm : ((m + 2 - 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    rw [show m + 2 - 1 = m + 1 by omega]; push_cast; ring
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hm]
  field_simp [hm_ne]
  ring

/-- Product sum of 2D trapezoidal weights equals the domain area `μ(Ω̄) = 4 L_x L_ξ`. -/
theorem sum_weights_eq_measure (L_x L_ξ : ℝ) {n_x n_ξ : ℕ} (hnx : 0 < n_x) (hnξ : 2 ≤ n_ξ) :
    (∑ j : Fin n_x, ∑ i : Fin n_ξ, weightX L_x n_x j * weightXi L_ξ n_ξ i) =
      4 * L_x * L_ξ := by
  simp_rw [← Finset.mul_sum, sum_weightXi_eq L_ξ hnξ, ← Finset.sum_mul, sum_weightX_eq L_x hnx]
  ring

/-- Bridge equating the periodic somatic trapezoidal sum on `gridX` with
`intervalIntegral.compositeTrapezoidal` on `[-L_x, L_x]` for `2 L_x`-periodic functions. -/
theorem sum_weightX_mul_eq_compositeTrapezoidal (f : ℝ → ℝ) (L_x : ℝ) {n_x : ℕ}
    (hnx : 0 < n_x) (hper : f (-L_x + 2 * L_x) = f (-L_x)) :
    (∑ j : Fin n_x, weightX L_x n_x j * f (gridX L_x n_x j)) =
      intervalIntegral.compositeTrapezoidal f (-L_x) L_x n_x := by
  obtain ⟨m, rfl⟩ : ∃ m, n_x = m + 1 := ⟨n_x - 1, by omega⟩
  rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f (-L_x) L_x (Nat.succ_ne_zero m)]
  have hstep : intervalIntegral.trapezoidalStep (-L_x) L_x (m + 1) = stepX L_x (m + 1) := by
    rw [intervalIntegral.trapezoidalStep_def, stepX_def]; ring
  rw [hstep]
  simp only [weightX_def, ← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hlast_node : gridX L_x (m + 1) (Fin.last m) = -L_x + 2 * L_x := by
    rw [gridX_def, Fin.val_last, stepX_def]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm_ne]
  have hend_avg : (f (-L_x) + f L_x) / 2 = f (gridX L_x (m + 1) (Fin.last m)) := by
    have hLx : f L_x = f (-L_x) := by
      calc f L_x = f (-L_x + 2 * L_x) := by ring_nf
        _ = f (-L_x) := hper
    rw [hlast_node, hper, hLx]
    ring
  rw [hend_avg, add_comm]
  congr 1
  refine Finset.sum_bij (fun (k : Fin m) _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le k.1), Nat.succ_lt_succ k.isLt⟩
  · intro k₁ _ k₂ _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkm⟩
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro k _
    rw [gridX_def, intervalIntegral.trapezoidalNode_def, hstep]
    simp

/-- Bridge equating the dendritic trapezoidal sum on `gridXi` with
`intervalIntegral.compositeTrapezoidal` on `[-L_ξ, L_ξ]` for `2 ≤ n_ξ`. -/
theorem sum_weightXi_mul_eq_compositeTrapezoidal (g : ℝ → ℝ) (L_ξ : ℝ) {n_ξ : ℕ}
    (hnξ : 2 ≤ n_ξ) :
    (∑ i : Fin n_ξ, weightXi L_ξ n_ξ i * g (gridXi L_ξ n_ξ i)) =
      intervalIntegral.compositeTrapezoidal g (-L_ξ) L_ξ (n_ξ - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n_ξ = m + 2 := ⟨n_ξ - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico g (-L_ξ) L_ξ (Nat.succ_ne_zero m)]
  have hstep : intervalIntegral.trapezoidalStep (-L_ξ) L_ξ (m + 1) = stepXi L_ξ (m + 2) := by
    rw [intervalIntegral.trapezoidalStep_def, stepXi_def, show m + 2 - 1 = m + 1 by omega]
    ring
  rw [hstep, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [weightXi_def, Fin.val_zero, true_or, ↓reduceIte, Fin.val_succ,
    Fin.val_castSucc, Fin.val_last, or_true]
  have hinter : ∀ k : Fin m, (k.1 + 1 = 0 ∨ k.1 + 1 + 1 = m + 2) ↔ False := fun k ↦ by
    have hk := k.isLt; simp only [iff_false]; omega
  simp only [hinter, ↓reduceIte]
  have hx0 : gridXi L_ξ (m + 2) 0 = -L_ξ := gridXi_zero L_ξ (m + 2)
  have hxn : gridXi L_ξ (m + 2) (Fin.last m).succ = L_ξ := by
    rw [Fin.succ_last]
    exact gridXi_last L_ξ (by omega)
  rw [hx0, hxn, mul_add, ← Finset.mul_sum]
  have hmid :
      (∑ k : Fin m, g (gridXi L_ξ (m + 2) k.castSucc.succ)) =
        ∑ k ∈ Finset.Ico 1 (m + 1), g (intervalIntegral.trapezoidalNode (-L_ξ) L_ξ (m + 1) k) := by
    refine Finset.sum_bij (fun (k : Fin m) _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le k.1), Nat.succ_lt_succ k.isLt⟩
    · intro k₁ _ k₂ _ h
      exact Fin.ext (Nat.succ.inj h)
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkm⟩
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro k _
      rw [gridXi_eq_trapezoidalNode, show m + 2 - 1 = m + 1 by omega]
      rfl
  rw [hmid]
  ring

end GridAndQuadrature

/-! ### 3. Ghost-Point Neumann Laplacian, IMEX Matrix, and Quadrature Operator -/

section DiscreteOperators

/-- Unscaled ghost-point Neumann finite-difference Laplacian matrix `Δ ∈ ℝ^{n_ξ × n_ξ}`
with boundary rows `[-2, 2, 0, ...]` and `[..., 0, 2, -2]` and interior stencil `[1, -2, 1]`. -/
def neumannGhostDelta (n_ξ : ℕ) : Matrix (Fin n_ξ) (Fin n_ξ) ℝ :=
  Matrix.of fun i j ↦
    if n_ξ ≤ 1 then 0
    else if i = j then -2
    else if i.1 = 0 ∧ j.1 = 1 then 2
    else if i.1 + 1 = n_ξ ∧ j.1 + 2 = n_ξ then 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
    else 0

/-- Definitional unfolding of `neumannGhostDelta`. -/
theorem neumannGhostDelta_def (n_ξ : ℕ) :
    neumannGhostDelta n_ξ =
      Matrix.of fun i j ↦
        if n_ξ ≤ 1 then 0
        else if i = j then -2
        else if i.1 = 0 ∧ j.1 = 1 then 2
        else if i.1 + 1 = n_ξ ∧ j.1 + 2 = n_ξ then 2
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
        else 0 := rfl

/-- Entry formula for `neumannGhostDelta`. -/
@[simp, grind =]
theorem neumannGhostDelta_apply (n_ξ : ℕ) (i j : Fin n_ξ) :
    neumannGhostDelta n_ξ i j =
      if n_ξ ≤ 1 then 0
      else if i = j then -2
      else if i.1 = 0 ∧ j.1 = 1 then 2
      else if i.1 + 1 = n_ξ ∧ j.1 + 2 = n_ξ then 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
      else 0 := rfl

/-- Left-boundary (`i = 0`) row action of `neumannGhostDelta` for `2 ≤ n_ξ`:
`(Δ *ᵥ v) i = -2 v₀ + 2 v₁`. -/
theorem neumannGhostDelta_mulVec_zero {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) (v : Fin n_ξ → ℝ)
    {i : Fin n_ξ} (hi0 : i.1 = 0) :
    (neumannGhostDelta n_ξ *ᵥ v) i = -2 * v i + 2 * v ⟨1, by omega⟩ := by
  have hn : ¬ n_ξ ≤ 1 := by omega
  simp only [Matrix.mulVec, dotProduct]
  have hpt : ∀ j : Fin n_ξ,
      neumannGhostDelta n_ξ i j * v j =
        (if j = i then -2 * v j else 0) + (if j = ⟨1, by omega⟩ then 2 * v j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      have hne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [neumannGhostDelta_apply, ite_eq_right hn, ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right hne1]
      ring
    · have hij : i ≠ j := Ne.symm hji
      by_cases hj1 : j = ⟨1, by omega⟩
      · subst hj1
        have hjv1 : (⟨1, by omega⟩ : Fin n_ξ).1 = 1 := rfl
        rw [neumannGhostDelta_apply, ite_eq_right hn, ite_eq_right hij,
          ite_eq_left ⟨hi0, hjv1⟩, ite_eq_right hji, ite_eq_left rfl]
        ring
      · have hjv1 : ¬ (i.1 = 0 ∧ j.1 = 1) := fun h ↦ hj1 (Fin.ext h.2)
        have hlast : ¬ (i.1 + 1 = n_ξ ∧ j.1 + 2 = n_ξ) := fun h ↦ by omega
        have hadj : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
          intro h
          rcases h with h1 | h2
          · exact hj1 (Fin.ext (by dsimp; omega))
          · omega
        rw [neumannGhostDelta_apply, ite_eq_right hn, ite_eq_right hij, ite_eq_right hjv1,
          ite_eq_right hlast, ite_eq_right hadj, ite_eq_right hji, ite_eq_right hj1]
        ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Right-boundary (`i = n_ξ - 1`) row action of `neumannGhostDelta` for `2 ≤ n_ξ`:
`(Δ *ᵥ v) i = 2 v_{n_ξ - 2} - 2 v_{n_ξ - 1}`. -/
theorem neumannGhostDelta_mulVec_last {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) (v : Fin n_ξ → ℝ)
    {i : Fin n_ξ} (hilast : i.1 + 1 = n_ξ) :
    (neumannGhostDelta n_ξ *ᵥ v) i = 2 * v ⟨n_ξ - 2, by omega⟩ - 2 * v i := by
  have hn : ¬ n_ξ ≤ 1 := by omega
  have hi0 : ¬ (i.1 = 0) := by omega
  simp only [Matrix.mulVec, dotProduct]
  have hpt : ∀ j : Fin n_ξ,
      neumannGhostDelta n_ξ i j * v j =
        (if j = ⟨n_ξ - 2, by omega⟩ then 2 * v j else 0) +
          (if j = i then -2 * v j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      have hnep : j ≠ ⟨n_ξ - 2, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [neumannGhostDelta_apply, ite_eq_right hn, ite_eq_left rfl, ite_eq_right hnep,
        ite_eq_left rfl]
      ring
    · have hij : i ≠ j := Ne.symm hji
      have hzero : ¬ (i.1 = 0 ∧ j.1 = 1) := fun h ↦ hi0 h.1
      by_cases hjp : j = ⟨n_ξ - 2, by omega⟩
      · subst hjp
        have hlast_pair : i.1 + 1 = n_ξ ∧ (⟨n_ξ - 2, by omega⟩ : Fin n_ξ).1 + 2 = n_ξ :=
          ⟨hilast, by dsimp; omega⟩
        rw [neumannGhostDelta_apply, ite_eq_right hn, ite_eq_right hij, ite_eq_right hzero,
          ite_eq_left hlast_pair, ite_eq_left rfl, ite_eq_right hji]
        ring
      · have hlast_pair : ¬ (i.1 + 1 = n_ξ ∧ j.1 + 2 = n_ξ) :=
          fun h ↦ hjp (Fin.ext (by dsimp; omega))
        have hadj : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
          intro h
          rcases h with h1 | h2
          · have := j.isLt; omega
          · exact hjp (Fin.ext (by dsimp; omega))
        rw [neumannGhostDelta_apply, ite_eq_right hn, ite_eq_right hij, ite_eq_right hzero,
          ite_eq_right hlast_pair, ite_eq_right hadj, ite_eq_right hjp, ite_eq_right hji]
        ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Interior (`0 < i < n_ξ - 1`) row action of `neumannGhostDelta` for `2 ≤ n_ξ`:
`(Δ *ᵥ v) i = v_{i - 1} - 2 v_i + v_{i + 1}`. -/
theorem neumannGhostDelta_mulVec_interior {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) (v : Fin n_ξ → ℝ)
    {i : Fin n_ξ} (hi0 : 0 < i.1) (hilast : i.1 + 1 < n_ξ) :
    (neumannGhostDelta n_ξ *ᵥ v) i =
      v ⟨i.1 - 1, by omega⟩ - 2 * v i + v ⟨i.1 + 1, by omega⟩ := by
  have hn : ¬ n_ξ ≤ 1 := by omega
  simp only [Matrix.mulVec, dotProduct]
  have hpt : ∀ j : Fin n_ξ,
      neumannGhostDelta n_ξ i j * v j =
        (if j = ⟨i.1 - 1, by omega⟩ then v j else 0) +
          (if j = i then -2 * v j else 0) +
          (if j = ⟨i.1 + 1, by omega⟩ then v j else 0) := by
    intro j
    have hz : ¬ (i.1 = 0 ∧ j.1 = 1) := fun h ↦ by omega
    have hl : ¬ (i.1 + 1 = n_ξ ∧ j.1 + 2 = n_ξ) := fun h ↦ by omega
    by_cases hji : j = i
    · subst hji
      have hnem : j ≠ ⟨j.1 - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hnep : j ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [neumannGhostDelta_apply, ite_eq_right hn, ite_eq_left rfl, ite_eq_right hnem,
        ite_eq_left rfl, ite_eq_right hnep]
      ring
    · have hij : i ≠ j := Ne.symm hji
      by_cases hjm : j = ⟨i.1 - 1, by omega⟩
      · subst hjm
        have hnep : (⟨i.1 - 1, by omega⟩ : Fin n_ξ) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hadj : i.1 + 1 = (⟨i.1 - 1, by omega⟩ : Fin n_ξ).1 ∨
            (⟨i.1 - 1, by omega⟩ : Fin n_ξ).1 + 1 = i.1 := Or.inr (by dsimp; omega)
        rw [neumannGhostDelta_apply, ite_eq_right hn, ite_eq_right hij, ite_eq_right hz,
          ite_eq_right hl, ite_eq_left hadj, ite_eq_left rfl, ite_eq_right hji,
          ite_eq_right hnep]
        ring
      · by_cases hjp : j = ⟨i.1 + 1, by omega⟩
        · subst hjp
          have hadj : i.1 + 1 = (⟨i.1 + 1, by omega⟩ : Fin n_ξ).1 ∨
              (⟨i.1 + 1, by omega⟩ : Fin n_ξ).1 + 1 = i.1 := Or.inl rfl
          rw [neumannGhostDelta_apply, ite_eq_right hn, ite_eq_right hij, ite_eq_right hz,
            ite_eq_right hl, ite_eq_left hadj, ite_eq_right hjm, ite_eq_right hji,
            ite_eq_left rfl]
          ring
        · have hadj : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
            intro h
            rcases h with h1 | h2
            · exact hjp (Fin.ext h1.symm)
            · exact hjm (Fin.ext (by dsimp; omega))
          rw [neumannGhostDelta_apply, ite_eq_right hn, ite_eq_right hij, ite_eq_right hz,
            ite_eq_right hl, ite_eq_right hadj, ite_eq_right hjm, ite_eq_right hji,
            ite_eq_right hjp]
          ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Scaled second-order centered finite-difference Neumann Laplacian `D_{ξξ} = Δ / h_ξ^2`. -/
noncomputable def diffXiXi (L_ξ : ℝ) (n_ξ : ℕ) : Matrix (Fin n_ξ) (Fin n_ξ) ℝ :=
  (stepXi L_ξ n_ξ ^ 2)⁻¹ • neumannGhostDelta n_ξ

/-- Definitional unfolding of `diffXiXi`. -/
theorem diffXiXi_def (L_ξ : ℝ) (n_ξ : ℕ) :
    diffXiXi L_ξ n_ξ = (stepXi L_ξ n_ξ ^ 2)⁻¹ • neumannGhostDelta n_ξ := rfl

/-- Entry formula for `diffXiXi`. -/
@[simp, grind =]
theorem diffXiXi_apply (L_ξ : ℝ) (n_ξ : ℕ) (i j : Fin n_ξ) :
    diffXiXi L_ξ n_ξ i j = (stepXi L_ξ n_ξ ^ 2)⁻¹ * neumannGhostDelta n_ξ i j := rfl

/-- Implicit-Explicit (IMEX) backward-Euler system matrix `A = (1 + γ τ) I - τ ν D_{ξξ}`. -/
noncomputable def imexMatrix (γ ν τ L_ξ : ℝ) (n_ξ : ℕ) : Matrix (Fin n_ξ) (Fin n_ξ) ℝ :=
  (1 + γ * τ) • (1 : Matrix (Fin n_ξ) (Fin n_ξ) ℝ) - (τ * ν) • diffXiXi L_ξ n_ξ

/-- Definitional unfolding of `imexMatrix`. -/
theorem imexMatrix_def (γ ν τ L_ξ : ℝ) (n_ξ : ℕ) :
    imexMatrix γ ν τ L_ξ n_ξ =
      (1 + γ * τ) • (1 : Matrix (Fin n_ξ) (Fin n_ξ) ℝ) - (τ * ν) • diffXiXi L_ξ n_ξ := rfl

/-- Entry formula for `imexMatrix`. -/
@[simp, grind =]
theorem imexMatrix_apply (γ ν τ L_ξ : ℝ) (n_ξ : ℕ) (i j : Fin n_ξ) :
    imexMatrix γ ν τ L_ξ n_ξ i j =
      (if i = j then 1 + γ * τ else 0) -
        τ * ν * (stepXi L_ξ n_ξ ^ 2)⁻¹ * neumannGhostDelta n_ξ i j := by
  simp only [imexMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    diffXiXi_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Every row of `neumannGhostDelta n_ξ` sums to zero (`Δ *ᵥ 1 = 0`). -/
theorem neumannGhostDelta_mulVec_one (n_ξ : ℕ) :
    neumannGhostDelta n_ξ *ᵥ (1 : Fin n_ξ → ℝ) = 0 := by
  ext i
  by_cases hn : n_ξ ≤ 1
  · simp [Matrix.mulVec, dotProduct, neumannGhostDelta_apply, hn]
  · have hn2 : 2 ≤ n_ξ := by omega
    by_cases hi0 : i.1 = 0
    · rw [neumannGhostDelta_mulVec_zero hn2 1 hi0]; simp
    · by_cases hilast : i.1 + 1 = n_ξ
      · rw [neumannGhostDelta_mulVec_last hn2 1 hilast]; simp
      · rw [neumannGhostDelta_mulVec_interior hn2 1 (by omega) (by omega)]; simp; ring

/-- Every row of `imexMatrix γ ν τ L_ξ n_ξ` sums to `1 + γ τ` (`A *ᵥ 1 = (1 + γ τ) • 1`). -/
theorem imexMatrix_mulVec_one (γ ν τ L_ξ : ℝ) (n_ξ : ℕ) :
    imexMatrix γ ν τ L_ξ n_ξ *ᵥ (1 : Fin n_ξ → ℝ) = (1 + γ * τ) • (1 : Fin n_ξ → ℝ) := by
  rw [imexMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    diffXiXi_def, Matrix.smul_mulVec, Matrix.smul_mulVec, neumannGhostDelta_mulVec_one,
    smul_zero, smul_zero, sub_zero]

/-- Composite trapezoidal quadrature discretization `N(V)` of the nonlocal integral operator on
the `n_ξ × n_x` somato-dendritic collocation grid. -/
noncomputable def quadOp (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ) (L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) : Matrix (Fin n_ξ) (Fin n_x) ℝ :=
  Matrix.of fun i j ↦
    ∑ j' : Fin n_x, ∑ i' : Fin n_ξ,
      W (gridX L_x n_x j) (gridXi L_ξ n_ξ i) (gridX L_x n_x j') (gridXi L_ξ n_ξ i') *
        S (V i' j') * weightX L_x n_x j' * weightXi L_ξ n_ξ i'

/-- Definitional unfolding of `quadOp`. -/
theorem quadOp_def (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ) (L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    quadOp W S L_x L_ξ n_ξ n_x V =
      Matrix.of fun i j ↦
        ∑ j' : Fin n_x, ∑ i' : Fin n_ξ,
          W (gridX L_x n_x j) (gridXi L_ξ n_ξ i) (gridX L_x n_x j') (gridXi L_ξ n_ξ i') *
            S (V i' j') * weightX L_x n_x j' * weightXi L_ξ n_ξ i' := rfl

/-- Entry formula for `quadOp`. -/
@[simp, grind =]
theorem quadOp_apply (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ) (L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) (i : Fin n_ξ) (j : Fin n_x) :
    quadOp W S L_x L_ξ n_ξ n_x V i j =
      ∑ j' : Fin n_x, ∑ i' : Fin n_ξ,
        W (gridX L_x n_x j) (gridXi L_ξ n_ξ i) (gridX L_x n_x j') (gridXi L_ξ n_ξ i') *
          S (V i' j') * weightX L_x n_x j' * weightXi L_ξ n_ξ i' := rfl

/-- IMEX time-stepping recurrence `V^0 = V₀`, `A V^{n+1} = V^n + τ N(V^n) + τ G^n`. -/
def IsIMEXSequence (γ ν τ L_x L_ξ : ℝ) (n_ξ n_x : ℕ) (W : ℝ → ℝ → ℝ → ℝ → ℝ)
    (S : ℝ → ℝ) (G : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ)
    (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) (V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ) : Prop :=
  V 0 = V₀ ∧
    ∀ n : ℕ, imexMatrix γ ν τ L_ξ n_ξ * V (n + 1) =
      V n + τ • quadOp W S L_x L_ξ n_ξ n_x (V n) + τ • G n

/-- Definitional characterization of `IsIMEXSequence`. -/
theorem isIMEXSequence_def (γ ν τ L_x L_ξ : ℝ) (n_ξ n_x : ℕ) (W : ℝ → ℝ → ℝ → ℝ → ℝ)
    (S : ℝ → ℝ) (G : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ)
    (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ) (V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    IsIMEXSequence γ ν τ L_x L_ξ n_ξ n_x W S G V₀ V ↔
      V 0 = V₀ ∧
        ∀ n : ℕ, imexMatrix γ ν τ L_ξ n_ξ * V (n + 1) =
          V n + τ • quadOp W S L_x L_ξ n_ξ n_x (V n) + τ • G n := Iff.rfl

@[simp, grind =]
theorem isIMEXSequence_iff {γ ν τ L_x L_ξ : ℝ} {n_ξ n_x : ℕ} {W : ℝ → ℝ → ℝ → ℝ → ℝ}
    {S : ℝ → ℝ} {G : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ}
    {V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ} {V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ} :
    IsIMEXSequence γ ν τ L_x L_ξ n_ξ n_x W S G V₀ V ↔
      V 0 = V₀ ∧
        ∀ n : ℕ, imexMatrix γ ν τ L_ξ n_ξ * V (n + 1) =
          V n + τ • quadOp W S L_x L_ξ n_ξ n_x (V n) + τ • G n := Iff.rfl

end DiscreteOperators

/-! ### 4. Lexicographic Vectorization and Vector/Matrix ODE Equivalence -/

section VectorizationAndODE

/-- The 0-indexed version `n_ξ * i + j` of the source paper's index map `k(i, j) = n_ξ (i - 1) + j`.
When `n_x ≠ n_ξ`, this map fails to be a bijection onto `Fin (n_x * n_ξ)`. -/
def paperSwappedIndex (n_ξ n_x : ℕ) (i : Fin n_ξ) (j : Fin n_x) : ℕ :=
  n_ξ * i.1 + j.1

/-- Counterexample for `(n_ξ, n_x) = (2, 3)`: `paperSwappedIndex 2 3` collides on `(0, 2)` and
`(1, 0)` (both map to `2`) and never attains `5 ∈ {0, ..., 5}`. -/
theorem paperSwappedIndex_not_injective_fin2_fin3 :
    paperSwappedIndex 2 3 ⟨0, by omega⟩ ⟨2, by omega⟩ =
      paperSwappedIndex 2 3 ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
      ¬ ∃ (i : Fin 2) (j : Fin 3), paperSwappedIndex 2 3 i j = 5 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨i, j, hij⟩
  fin_cases i <;> fin_cases j <;> simp [paperSwappedIndex] at hij

/-- Counterexample for `(n_ξ, n_x) = (3, 2)`: `paperSwappedIndex 3 2 ⟨2, _⟩ ⟨1, _⟩ = 7 ≥ 6 = 3 * 2`,
exceeding the vector dimension `n_x * n_ξ`. -/
theorem paperSwappedIndex_out_of_bounds_fin3_fin2 :
    paperSwappedIndex 3 2 ⟨2, by omega⟩ ⟨1, by omega⟩ = 7 ∧ 3 * 2 ≤ 7 := by
  decide

/-- Column-major bijection `Fin n_ξ × Fin n_x ≃ Fin (n_x * n_ξ)` sending `(i, j) ↦ j * n_ξ + i`
(1-indexed: `k(i, j) = n_ξ (j - 1) + i`). -/
def colMajorFinEquiv (n_ξ n_x : ℕ) : Fin n_ξ × Fin n_x ≃ Fin (n_x * n_ξ) where
  toFun p :=
    ⟨p.2.1 * n_ξ + p.1.1, by
      have hi := p.1.isLt
      have hj := p.2.isLt
      calc p.2.1 * n_ξ + p.1.1 < p.2.1 * n_ξ + n_ξ := Nat.add_lt_add_left hi _
        _ = (p.2.1 + 1) * n_ξ := by ring
        _ ≤ n_x * n_ξ := Nat.mul_le_mul_right n_ξ hj⟩
  invFun k :=
    if hpos : 0 < n_ξ then
      ⟨⟨k.1 % n_ξ, Nat.mod_lt k.1 hpos⟩,
       ⟨k.1 / n_ξ, (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.mul_comm] using k.isLt)⟩⟩
    else
      have h0 : n_ξ = 0 := by omega
      Fin.elim0 (k.cast (by simp [h0]))
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hpos : 0 < n_ξ := Nat.zero_lt_of_lt i.isLt
    simp only [hpos, ↓reduceDIte]
    ext
    · dsimp
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    · dsimp
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt i.isLt, add_zero]
  right_inv k := by
    have hpos : 0 < n_ξ := by
      by_contra h0
      have hz : n_ξ = 0 := by omega
      have hk : k.1 < n_x * 0 := hz ▸ k.2
      omega
    simp only [hpos, ↓reduceDIte]
    ext
    dsimp
    linarith [Nat.div_add_mod k.1 n_ξ, Nat.mul_comm (k.1 / n_ξ) n_ξ]

@[simp, grind =]
theorem colMajorFinEquiv_apply (n_ξ n_x : ℕ) (i : Fin n_ξ) (j : Fin n_x) :
    (colMajorFinEquiv n_ξ n_x (i, j)).1 = j.1 * n_ξ + i.1 := rfl

/-- Column-major vectorization `vecCols V : Fin (n_x * n_ξ) → ℝ` of
`V : Matrix (Fin n_ξ) (Fin n_x) ℝ`. -/
def vecCols {n_ξ n_x : ℕ} (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) : Fin (n_x * n_ξ) → ℝ :=
  fun k ↦ V ((colMajorFinEquiv n_ξ n_x).symm k).1 ((colMajorFinEquiv n_ξ n_x).symm k).2

/-- Definitional unfolding of `vecCols`. -/
theorem vecCols_def {n_ξ n_x : ℕ} (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    vecCols V = fun k ↦
      V ((colMajorFinEquiv n_ξ n_x).symm k).1 ((colMajorFinEquiv n_ξ n_x).symm k).2 := rfl

@[simp, grind =]
theorem vecCols_apply {n_ξ n_x : ℕ} (V : Matrix (Fin n_ξ) (Fin n_x) ℝ)
    (i : Fin n_ξ) (j : Fin n_x) :
    vecCols V (colMajorFinEquiv n_ξ n_x (i, j)) = V i j := by
  simp [vecCols]

/-- Inverse matricization `unvecCols U : Matrix (Fin n_ξ) (Fin n_x) ℝ` of
`U : Fin (n_x * n_ξ) → ℝ`. -/
def unvecCols {n_ξ n_x : ℕ} (U : Fin (n_x * n_ξ) → ℝ) : Matrix (Fin n_ξ) (Fin n_x) ℝ :=
  Matrix.of fun i j ↦ U (colMajorFinEquiv n_ξ n_x (i, j))

/-- Definitional unfolding of `unvecCols`. -/
theorem unvecCols_def {n_ξ n_x : ℕ} (U : Fin (n_x * n_ξ) → ℝ) :
    unvecCols U = Matrix.of fun i j ↦ U (colMajorFinEquiv n_ξ n_x (i, j)) := rfl

@[simp, grind =]
theorem unvecCols_apply {n_ξ n_x : ℕ} (U : Fin (n_x * n_ξ) → ℝ) (i : Fin n_ξ) (j : Fin n_x) :
    unvecCols U i j = U (colMajorFinEquiv n_ξ n_x (i, j)) := rfl

@[simp]
theorem unvecCols_vecCols {n_ξ n_x : ℕ} (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    unvecCols (vecCols V) = V := by
  ext i j
  simp

@[simp]
theorem vecCols_unvecCols {n_ξ n_x : ℕ} (U : Fin (n_x * n_ξ) → ℝ) :
    vecCols (unvecCols U) = U := by
  ext k
  simp [vecCols, unvecCols]

@[simp]
theorem vecCols_add {n_ξ n_x : ℕ} (A B : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    vecCols (A + B) = vecCols A + vecCols B := by
  ext k; rfl

theorem vecCols_injective {n_ξ n_x : ℕ} :
    Function.Injective (vecCols (n_ξ := n_ξ) (n_x := n_x)) := by
  intro A B h
  rw [← unvecCols_vecCols A, ← unvecCols_vecCols B, h]

/-- Linear isomorphism `Matrix (Fin n_ξ) (Fin n_x) ℝ ≃ₗ[ℝ] (Fin (n_x * n_ξ) → ℝ)` induced by
column-major vectorization. -/
def vecColsLinearEquiv (n_ξ n_x : ℕ) :
    Matrix (Fin n_ξ) (Fin n_x) ℝ ≃ₗ[ℝ] (Fin (n_x * n_ξ) → ℝ) where
  toFun := vecCols
  invFun := unvecCols
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  left_inv := unvecCols_vecCols
  right_inv := vecCols_unvecCols

/-- Kronecker block-diagonal operator `-γ I_{n_x n_ξ} + ν I_{n_x} ⊗ D_{ξξ}` acting on
column-major vectors `Fin (n_x * n_ξ) → ℝ`. -/
noncomputable def kroneckerLinOp (γ ν L_ξ : ℝ) (n_ξ n_x : ℕ) :
    Matrix (Fin (n_x * n_ξ)) (Fin (n_x * n_ξ)) ℝ :=
  Matrix.reindex
    ((Equiv.prodComm (Fin n_x) (Fin n_ξ)).trans (colMajorFinEquiv n_ξ n_x))
    ((Equiv.prodComm (Fin n_x) (Fin n_ξ)).trans (colMajorFinEquiv n_ξ n_x))
    ((1 : Matrix (Fin n_x) (Fin n_x) ℝ) ⊗ₖ
      ((-γ) • (1 : Matrix (Fin n_ξ) (Fin n_ξ) ℝ) + ν • diffXiXi L_ξ n_ξ))

/-- Definitional unfolding of `kroneckerLinOp`. -/
theorem kroneckerLinOp_def (γ ν L_ξ : ℝ) (n_ξ n_x : ℕ) :
    kroneckerLinOp γ ν L_ξ n_ξ n_x =
      Matrix.reindex
        ((Equiv.prodComm (Fin n_x) (Fin n_ξ)).trans (colMajorFinEquiv n_ξ n_x))
        ((Equiv.prodComm (Fin n_x) (Fin n_ξ)).trans (colMajorFinEquiv n_ξ n_x))
        ((1 : Matrix (Fin n_x) (Fin n_x) ℝ) ⊗ₖ
          ((-γ) • (1 : Matrix (Fin n_ξ) (Fin n_ξ) ℝ) + ν • diffXiXi L_ξ n_ξ)) := rfl

/-- Block-entry evaluation of `kroneckerLinOp` at column-major indices. -/
@[simp, grind =]
theorem kroneckerLinOp_apply (γ ν L_ξ : ℝ) (n_ξ n_x : ℕ) (i i' : Fin n_ξ) (j j' : Fin n_x) :
    kroneckerLinOp γ ν L_ξ n_ξ n_x
      (colMajorFinEquiv n_ξ n_x (i, j)) (colMajorFinEquiv n_ξ n_x (i', j')) =
      (if j = j' then 1 else 0) *
        (((-γ) • (1 : Matrix (Fin n_ξ) (Fin n_ξ) ℝ) + ν • diffXiXi L_ξ n_ξ) i i') := by
  simp [kroneckerLinOp_def, Matrix.reindex_apply, Matrix.one_apply]

/-- Exact Kronecker intertwining identity:
`(-γ I_{n_x n_ξ} + ν I_{n_x} ⊗ D_{ξξ}) vecCols(V) = vecCols((-γ I_{n_ξ} + ν D_{ξξ}) V)`. -/
theorem kroneckerLinOp_mulVec_vecCols (γ ν L_ξ : ℝ) (n_ξ n_x : ℕ)
    (V : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    kroneckerLinOp γ ν L_ξ n_ξ n_x *ᵥ vecCols V =
      vecCols (((-γ) • (1 : Matrix (Fin n_ξ) (Fin n_ξ) ℝ) + ν • diffXiXi L_ξ n_ξ) * V) := by
  let B : Matrix (Fin n_ξ) (Fin n_ξ) ℝ :=
    (-γ) • (1 : Matrix (Fin n_ξ) (Fin n_ξ) ℝ) + ν • diffXiXi L_ξ n_ξ
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (colMajorFinEquiv n_ξ n_x).surjective k
  rw [vecCols_apply, Matrix.mulVec, dotProduct]
  rw [← (colMajorFinEquiv n_ξ n_x).sum_comp]
  have hterm : ∀ p : Fin n_ξ × Fin n_x,
      kroneckerLinOp γ ν L_ξ n_ξ n_x (colMajorFinEquiv n_ξ n_x (i, j))
        (colMajorFinEquiv n_ξ n_x p) * vecCols V (colMajorFinEquiv n_ξ n_x p) =
        if p.2 = j then B i p.1 * V p.1 j else 0 := by
    rintro ⟨i', j'⟩
    rw [kroneckerLinOp_apply, vecCols_apply]
    change (if j = j' then (1 : ℝ) else 0) * B i i' * V i' j' = _
    by_cases hjj : j' = j
    · subst hjj; simp
    · have hne : j ≠ j' := Ne.symm hjj
      simp [hjj, hne]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hcol : ∀ i' : Fin n_ξ,
      (∑ j' : Fin n_x, if j' = j then B i i' * V i' j else 0) = B i i' * V i' j := fun i' ↦ by
    simp
  simp_rw [hcol]
  rw [Matrix.mul_apply]

/-- Equivalence between the vector ODE system
`U'(t) = (-γ I_{n_x n_ξ} + ν I_{n_x} ⊗ D_{ξξ}) U(t) + vecCols(N(V(t)) + G(t))`, `U(0) = vecCols(V₀)`
and the matrix ODE system
`V'(t) = (-γ I_{n_ξ} + ν D_{ξξ}) V(t) + N(V(t)) + G(t)`, `V(0) = V₀`
under `U(t) = vecCols(V(t))`. -/
theorem vectorODE_iff_matrixODE (γ ν L_x L_ξ : ℝ) (n_ξ n_x : ℕ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (G : ℝ → Matrix (Fin n_ξ) (Fin n_x) ℝ) (V₀ : Matrix (Fin n_ξ) (Fin n_x) ℝ)
    (V : ℝ → Matrix (Fin n_ξ) (Fin n_x) ℝ)
    (hdiff : ∀ t : ℝ, ∀ i : Fin n_ξ, ∀ j : Fin n_x, DifferentiableAt ℝ (fun s ↦ V s i j) t) :
    (vecCols (V 0) = vecCols V₀ ∧
      ∀ t : ℝ, deriv (fun s ↦ vecCols (V s)) t =
        kroneckerLinOp γ ν L_ξ n_ξ n_x *ᵥ vecCols (V t) +
          vecCols (quadOp W S L_x L_ξ n_ξ n_x (V t) + G t)) ↔
    (V 0 = V₀ ∧
      ∀ t : ℝ,
        Matrix.of (fun i j ↦ deriv (fun s ↦ V s i j) t) =
          ((-γ) • (1 : Matrix (Fin n_ξ) (Fin n_ξ) ℝ) + ν • diffXiXi L_ξ n_ξ) * V t +
            quadOp W S L_x L_ξ n_ξ n_x (V t) + G t) := by
  have hderiv : ∀ t : ℝ,
      deriv (fun s ↦ vecCols (V s)) t =
        vecCols (Matrix.of fun i j ↦ deriv (fun s ↦ V s i j) t) := by
    intro t
    have hhas : HasDerivAt (fun s ↦ vecCols (V s))
        (vecCols (Matrix.of fun i j ↦ deriv (fun s ↦ V s i j) t)) t := by
      refine hasDerivAt_pi.mpr fun k ↦ ?_
      obtain ⟨⟨i, j⟩, rfl⟩ := (colMajorFinEquiv n_ξ n_x).surjective k
      have hcoord : (fun s ↦ vecCols (V s) (colMajorFinEquiv n_ξ n_x (i, j))) =
          fun s ↦ V s i j := funext fun s ↦ vecCols_apply (V s) i j
      rw [hcoord, vecCols_apply, Matrix.of_apply]
      exact (hdiff t i j).hasDerivAt
    exact hhas.deriv
  constructor
  · rintro ⟨h0, hode⟩
    refine ⟨vecCols_injective h0, fun t ↦ ?_⟩
    have ht := hode t
    rw [hderiv t, kroneckerLinOp_mulVec_vecCols, ← vecCols_add] at ht
    simpa [add_assoc] using vecCols_injective ht
  · rintro ⟨h0, hode⟩
    refine ⟨congrArg vecCols h0, fun t ↦ ?_⟩
    rw [hderiv t, kroneckerLinOp_mulVec_vecCols, ← vecCols_add]
    congr 1
    simpa [add_assoc] using hode t

end VectorizationAndODE

/-! ### 5. Uniform Boundedness Hypothesis -/

section BoundednessHypothesis

/-- Uniform boundedness hypothesis (Hypothesis 2.1 of the paper): there exist positive constants
`C_W, C_S, C_G > 0` bounding `|W|` on `Ω̄ × Ω̄`, `|S|` on `ℝ`, and `|G|` on `Ω̄ × ℝ`. -/
def IsBoundedNeuralFieldData (L_x L_ξ : ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (G : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C_W C_S C_G : ℝ, 0 < C_W ∧ 0 < C_S ∧ 0 < C_G ∧
    (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W) ∧
    (∀ v : ℝ, |S v| ≤ C_S) ∧
    (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t : ℝ, |G x ξ t| ≤ C_G)

/-- Definitional unfolding of `IsBoundedNeuralFieldData`. -/
theorem isBoundedNeuralFieldData_def (L_x L_ξ : ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (G : ℝ → ℝ → ℝ → ℝ) :
    IsBoundedNeuralFieldData L_x L_ξ W S G ↔
      ∃ C_W C_S C_G : ℝ, 0 < C_W ∧ 0 < C_S ∧ 0 < C_G ∧
        (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
          ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W) ∧
        (∀ v : ℝ, |S v| ≤ C_S) ∧
        (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t : ℝ, |G x ξ t| ≤ C_G) :=
  Iff.rfl

/-- Characterization of `IsBoundedNeuralFieldData`. -/
@[simp, grind =]
theorem isBoundedNeuralFieldData_iff (L_x L_ξ : ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (G : ℝ → ℝ → ℝ → ℝ) :
    IsBoundedNeuralFieldData L_x L_ξ W S G ↔
      ∃ C_W C_S C_G : ℝ, 0 < C_W ∧ 0 < C_S ∧ 0 < C_G ∧
        (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
          ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W) ∧
        (∀ v : ℝ, |S v| ≤ C_S) ∧
        (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t : ℝ, |G x ξ t| ≤ C_G) :=
  Iff.rfl

end BoundednessHypothesis

end Papers.arxiv_2003_12761
