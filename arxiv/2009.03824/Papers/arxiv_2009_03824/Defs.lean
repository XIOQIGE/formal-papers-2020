/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn Tyloo, Robin Delabays, "System Size
   Identification from Sinusoidal Probing in Diffusive Complex Networks", arXiv:2009.03824 (v1),
   https://arxiv.org/abs/2009.03824, DOI: https://doi.org/10.1088/2632-072X/abebd3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Diffusive Coupled Networks, Sinusoidal Probing, and System Size Estimators

Core definitions and `@[simp]` / `_def` evaluation API for diffusively coupled dynamical
networks (Equation (1)), fixed points, linearized Jacobian weighted Laplacians (Equation (3)),
biorthogonal modal decompositions (Equation (5)), single-node sinusoidal probing (Equation (6)),
asymptotic Moore–Penrose pseudoinverse trajectories (Equations (10)–(12)), and system size
estimators (Equations (13)–(14)).

## Main declarations

- **Diffusive network dynamics (Equations (1), (3))**: `DiffusiveNetwork`, `IsSolution`,
  `IsFixedPoint`, `jacobianWeight`, `jacobianMatrix`, `unweightedDiagJacobian`,
  `ofWeightedGraph`.
- **Biorthogonal modal decomposition (Equation (5))**: `IsBiorthogonalEigenbasis`,
  `symmEigenvector`, `modalCoeff`, `linearModalResponse`.
- **Sinusoidal probing & asymptotic response (Equations (6)–(12), (15))**: `probingSignal`,
  `sinusoidalResponse`, `asymptoticResponse`, `responseAmplitude`, `responsePhase`,
  `responsePhaseGeneral`, `absoluteState`.
- **System size estimators & probing window (Equations (13)–(14), Section 3.2)**:
  `periodAverage`, `sizeEstimate`, `altSizeEstimate`, `FeasibleProbingWindow`.

## Source correspondence

Corresponds to `N_inference.tex` (`arXiv:2009.03824v1`): Section 2 (Equations (1)–(5)) and
Section 3 (Equations (6)–(15), Section 3.1 Remark, and Section 3.2 / Figure 1).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the three compiled formula notes
(`unweightedDiagJacobian`, non-balanced directed zero-mode weight, and single-argument
`responsePhase` sign when `J.pinv i j ≤ 0`) and the symmetric weighted-Laplacian regime.
-/

public section

open scoped Matrix BigOperators
open PaperLib

namespace Papers.arxiv_2009_03824

/-! ### 1. Diffusively Coupled Dynamical Systems (Equations (1), (3)) -/

/-- A system of diffusively coupled dynamical units on vertex set `V` (Equation (1)), carrying
natural driving terms `ω`, nonnegative off-diagonal interaction weights `adj`, and differentiable
coupling functions `coupling i j : ℝ → ℝ` vanishing at `0` with positive slope at `0`. -/
structure DiffusiveNetwork (V : Type*) where
  /-- Natural constant driving term `ω_i` at each unit `i`. -/
  natFreq : V → ℝ
  /-- Pairwise interaction weights `a_{ij}` (typically `1` on edges, `0` otherwise). -/
  adj : V → V → ℝ
  /-- Interaction weights are nonnegative. -/
  adj_nonneg : ∀ i j, 0 ≤ adj i j
  /-- No self-interactions (`a_{ii} = 0`). -/
  adj_self : ∀ i, adj i i = 0
  /-- Pairwise diffusive coupling function `f_{ij} : ℝ → ℝ`. -/
  coupling : V → V → ℝ → ℝ
  /-- Diffusive coupling vanishes at zero difference: `f_{ij}(0) = 0`. -/
  coupling_zero : ∀ i j, coupling i j 0 = 0
  /-- Each coupling function `f_{ij}` is differentiable everywhere on `ℝ`. -/
  coupling_differentiable : ∀ i j, Differentiable ℝ (coupling i j)
  /-- Positive linear stiffness at equilibrium difference zero: `f'_{ij}(0) > 0`. -/
  coupling_deriv_zero_pos : ∀ i j, 0 < deriv (coupling i j) 0

namespace DiffusiveNetwork

variable {V : Type*} (N : DiffusiveNetwork V)

/-- Nonlinear vector field of the diffusively coupled network at state `x : V → ℝ` and input
`u : V → ℝ`: `(field N u x) i = ω_i - ∑ j, a_{ij} f_{ij}(x_i - x_j) + u_i` (Equation (1)). -/
noncomputable def field [Fintype V] (u : V → ℝ) (x : V → ℝ) (i : V) : ℝ :=
  N.natFreq i - ∑ j : V, N.adj i j * N.coupling i j (x i - x j) + u i

/-- Definitional equation for `DiffusiveNetwork.field`. -/
theorem field_def [Fintype V] (u : V → ℝ) (x : V → ℝ) (i : V) :
    N.field u x i = N.natFreq i - ∑ j : V, N.adj i j * N.coupling i j (x i - x j) + u i := by
  unfold field; rfl

/-- Evaluation of `DiffusiveNetwork.field` at node `i`. -/
@[simp] theorem field_apply [Fintype V] (u : V → ℝ) (x : V → ℝ) (i : V) :
    N.field u x i = N.natFreq i - ∑ j : V, N.adj i j * N.coupling i j (x i - x j) + u i :=
  N.field_def u x i

/-- A time-dependent trajectory `x : V → ℝ → ℝ` is a solution of Equation (1) with time-varying
input `b : V → ℝ → ℝ` if `x_i` has derivative `(field N (fun j ↦ b j t) (fun j ↦ x j t)) i`
at every `t : ℝ`. -/
def IsSolution [Fintype V] (b : V → ℝ → ℝ) (x : V → ℝ → ℝ) : Prop :=
  ∀ (i : V) (t : ℝ), HasDerivAt (x i) (N.field (fun j ↦ b j t) (fun j ↦ x j t) i) t

/-- Definitional unfolding of `DiffusiveNetwork.IsSolution`. -/
theorem isSolution_def [Fintype V] (b : V → ℝ → ℝ) (x : V → ℝ → ℝ) :
    N.IsSolution b x ↔
      ∀ (i : V) (t : ℝ), HasDerivAt (x i) (N.field (fun j ↦ b j t) (fun j ↦ x j t) i) t :=
  Iff.rfl

/-- A state `xStar : V → ℝ` is a fixed point of the unforced (`b = 0`) diffusive network
(Section 2) if `N.field 0 xStar = 0`. -/
def IsFixedPoint [Fintype V] (xStar : V → ℝ) : Prop :=
  ∀ i : V, N.field 0 xStar i = 0

/-- Definitional unfolding of `DiffusiveNetwork.IsFixedPoint`. -/
theorem isFixedPoint_def [Fintype V] (xStar : V → ℝ) :
    N.IsFixedPoint xStar ↔ ∀ i : V, N.field 0 xStar i = 0 :=
  Iff.rfl

/-- Effective linearized edge weight `w_{ij}(x^*) = a_{ij} f'_{ij}(x^*_i - x^*_j)` for `i ≠ j`
and `0` on the diagonal (Equation (3)). -/
noncomputable def jacobianWeight [DecidableEq V] (xStar : V → ℝ) (i j : V) : ℝ :=
  if i = j then 0 else N.adj i j * deriv (N.coupling i j) (xStar i - xStar j)

/-- Definitional equation for `DiffusiveNetwork.jacobianWeight`. -/
theorem jacobianWeight_def [DecidableEq V] (xStar : V → ℝ) (i j : V) :
    N.jacobianWeight xStar i j =
      if i = j then 0 else N.adj i j * deriv (N.coupling i j) (xStar i - xStar j) := by
  unfold jacobianWeight; rfl

/-- Diagonal entries of `jacobianWeight` vanish. -/
@[simp] theorem jacobianWeight_self [DecidableEq V] (xStar : V → ℝ) (i : V) :
    N.jacobianWeight xStar i i = 0 := by
  simp [jacobianWeight_def]

/-- Off-diagonal evaluation of `jacobianWeight`. -/
@[simp] theorem jacobianWeight_of_ne [DecidableEq V] (xStar : V → ℝ) {i j : V} (hij : i ≠ j) :
    N.jacobianWeight xStar i j = N.adj i j * deriv (N.coupling i j) (xStar i - xStar j) := by
  simp [jacobianWeight_def, hij]

/-- The linearized Jacobian matrix `𝕁(x^*)` of Equation (1) around `x^*` (Equation (3)), defined
as the weighted directed out-Laplacian `(Matrix.of (N.jacobianWeight xStar)).outLaplacian`. -/
noncomputable def jacobianMatrix [Fintype V] [DecidableEq V] (xStar : V → ℝ) : Matrix V V ℝ :=
  (Matrix.of (N.jacobianWeight xStar)).outLaplacian

/-- Definitional equation for `DiffusiveNetwork.jacobianMatrix`. -/
theorem jacobianMatrix_def [Fintype V] [DecidableEq V] (xStar : V → ℝ) :
    N.jacobianMatrix xStar = (Matrix.of (N.jacobianWeight xStar)).outLaplacian := by
  unfold jacobianMatrix; rfl

/-- Off-diagonal entries of `jacobianMatrix`: `𝕁_{ij}(x^*) = -a_{ij} f'_{ij}(x^*_i - x^*_j)`. -/
@[simp] theorem jacobianMatrix_apply_of_ne [Fintype V] [DecidableEq V] (xStar : V → ℝ)
    {i j : V} (hij : i ≠ j) :
    N.jacobianMatrix xStar i j = -N.adj i j * deriv (N.coupling i j) (xStar i - xStar j) := by
  simp [jacobianMatrix_def, hij, neg_mul]

/-- Diagonal entries of `jacobianMatrix`:
`𝕁_{ii}(x^*) = ∑_{k ≠ i} a_{ik} f'_{ik}(x^*_i - x^*_k)`. -/
@[simp] theorem jacobianMatrix_diag [Fintype V] [DecidableEq V] (xStar : V → ℝ) (i : V) :
    N.jacobianMatrix xStar i i =
      ∑ k ∈ Finset.univ.erase i, N.adj i k * deriv (N.coupling i k) (xStar i - xStar k) := by
  simp only [jacobianMatrix_def, Matrix.outLaplacian_diag, Matrix.of_apply, jacobianWeight_self,
    sub_zero, Matrix.outWeight_def]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), jacobianWeight_self, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact N.jacobianWeight_of_ne xStar (Finset.ne_of_mem_erase hk).symm

/-- The un-weighted diagonal expression `∑_{k ≠ i} f'_{ik}(x^*_i - x^*_k)` printed in
Equation (3) (which omits the factor `a_{ik}` when `a_{ik} = 0`). -/
noncomputable def unweightedDiagJacobian [Fintype V] [DecidableEq V] (xStar : V → ℝ) (i : V) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, deriv (N.coupling i k) (xStar i - xStar k)

/-- Definitional equation for `DiffusiveNetwork.unweightedDiagJacobian`. -/
theorem unweightedDiagJacobian_def [Fintype V] [DecidableEq V] (xStar : V → ℝ) (i : V) :
    N.unweightedDiagJacobian xStar i =
      ∑ k ∈ Finset.univ.erase i, deriv (N.coupling i k) (xStar i - xStar k) := by
  unfold unweightedDiagJacobian; rfl

/-- Promote a `SimpleGraph.WeightedGraph V` with natural driving frequencies `ω` to a linear
diffusive network `f_{ij}(z) = z` with weights `X.weight`. -/
noncomputable def ofWeightedGraph (X : SimpleGraph.WeightedGraph V) (ω : V → ℝ) :
    DiffusiveNetwork V where
  natFreq := ω
  adj := X.weight
  adj_nonneg := X.weight_nonneg
  adj_self := X.weight_self
  coupling _ _ z := z
  coupling_zero _ _ := rfl
  coupling_differentiable _ _ := differentiable_id
  coupling_deriv_zero_pos _ _ := by simp

@[simp] theorem ofWeightedGraph_natFreq (X : SimpleGraph.WeightedGraph V) (ω : V → ℝ) :
    (ofWeightedGraph X ω).natFreq = ω := by
  unfold ofWeightedGraph; rfl

@[simp] theorem ofWeightedGraph_adj (X : SimpleGraph.WeightedGraph V) (ω : V → ℝ) :
    (ofWeightedGraph X ω).adj = X.weight := by
  unfold ofWeightedGraph; rfl

@[simp] theorem ofWeightedGraph_coupling (X : SimpleGraph.WeightedGraph V) (ω : V → ℝ)
    (i j : V) (z : ℝ) :
    (ofWeightedGraph X ω).coupling i j z = z := by
  unfold ofWeightedGraph; rfl

end DiffusiveNetwork

/-! ### 2. Biorthogonal Modal Decomposition (Equations (4)–(5)) -/

/-- A biorthogonal right/left eigenbasis `(u, v)` with eigenvalues `ev` for a square matrix
`J : Matrix V V ℝ` (Section 2): `J *ᵥ u α = ev α • u α`, `v α ᵥ* J = ev α • v α`,
biorthogonality `v α ⬝ᵥ u β = δ_{αβ}`, and completeness `∑ α, u α i * v α j = δ_{ij}`. -/
structure IsBiorthogonalEigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (ev : V → ℝ) (u v : V → V → ℝ) : Prop where
  /-- Right eigenvector equation `J *ᵥ u_α = λ_α • u_α`. -/
  right_eig : ∀ α : V, J *ᵥ u α = ev α • u α
  /-- Left eigenvector equation `v_α ᵥ* J = λ_α • v_α`. -/
  left_eig : ∀ α : V, v α ᵥ* J = ev α • v α
  /-- Biorthogonality `∑ i, v_{α,i} u_{β,i} = δ_{αβ}`. -/
  biorth : ∀ α β : V, (∑ i : V, v α i * u β i) = if α = β then 1 else 0
  /-- Spectral completeness `∑ α, u_{α,i} v_{α,j} = δ_{ij}`. -/
  complete : ∀ i j : V, (∑ α : V, u α i * v α j) = if i = j then 1 else 0

/-- For a real symmetric (`IsHermitian`) matrix `J : Matrix V V ℝ`, its canonical orthonormal
eigenbasis `hJ.eigenvectorBasis` with eigenvalues `hJ.eigenvalues` forms a biorthogonal
eigenbasis with `u = v`. -/
noncomputable def symmEigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsHermitian) (α i : V) : ℝ :=
  hJ.eigenvectorBasis α i

/-- Definitional equation for `symmEigenvector`. -/
theorem symmEigenvector_def {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsHermitian) (α i : V) :
    symmEigenvector hJ α i = hJ.eigenvectorBasis α i := by
  unfold symmEigenvector; rfl

/-- Modal coefficient `c_α(t) = e^{-λ_α t} ∫_0^t e^{λ_α s} (v_α · b(s)) ds` solving
`ċ_α(t) = -λ_α c_α(t) + v_α · b(t)` (Equations (4)–(5)). -/
noncomputable def modalCoeff {V : Type*} [Fintype V]
    (lam : ℝ) (v : V → ℝ) (b : V → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * ∑ k : V, v k * b k s

/-- Definitional equation for `modalCoeff`. -/
theorem modalCoeff_def {V : Type*} [Fintype V]
    (lam : ℝ) (v : V → ℝ) (b : V → ℝ → ℝ) (t : ℝ) :
    modalCoeff lam v b t =
      Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * ∑ k : V, v k * b k s := by
  unfold modalCoeff; rfl

/-- At `t = 0`, the modal coefficient `modalCoeff` vanishes. -/
@[simp] theorem modalCoeff_zero {V : Type*} [Fintype V]
    (lam : ℝ) (v : V → ℝ) (b : V → ℝ → ℝ) :
    modalCoeff lam v b 0 = 0 := by
  simp [modalCoeff_def]

/-- Recombined linear state deviation `δ_j(t) = ∑_α c_α(t) u_{α,j}` (Section 2). -/
noncomputable def linearModalResponse {V : Type*} [Fintype V]
    (ev : V → ℝ) (u v : V → V → ℝ) (b : V → ℝ → ℝ) (j : V) (t : ℝ) : ℝ :=
  ∑ α : V, modalCoeff (ev α) (v α) b t * u α j

/-- Definitional equation for `linearModalResponse`. -/
theorem linearModalResponse_def {V : Type*} [Fintype V]
    (ev : V → ℝ) (u v : V → V → ℝ) (b : V → ℝ → ℝ) (j : V) (t : ℝ) :
    linearModalResponse ev u v b j t = ∑ α : V, modalCoeff (ev α) (v α) b t * u α j := by
  unfold linearModalResponse; rfl

/-- At `t = 0`, `linearModalResponse` vanishes identically. -/
@[simp] theorem linearModalResponse_zero {V : Type*} [Fintype V]
    (ev : V → ℝ) (u v : V → V → ℝ) (b : V → ℝ → ℝ) (j : V) :
    linearModalResponse ev u v b j 0 = 0 := by
  simp [linearModalResponse_def]

/-! ### 3. Single-Node Sinusoidal Probing & Asymptotic Response (Equations (6)–(12), (15)) -/

/-- Single-node sinusoidal probing signal injected at node `i₀` with amplitude `b₀` and
angular frequency `ω₀`: `b_{i₀}(t) = b₀ sin(ω₀ t)` and `b_j(t) = 0` for `j ≠ i₀`
(Equation (6)). -/
noncomputable def probingSignal {V : Type*} [DecidableEq V]
    (i₀ : V) (b₀ ω₀ : ℝ) (j : V) (t : ℝ) : ℝ :=
  if j = i₀ then b₀ * Real.sin (ω₀ * t) else 0

/-- Definitional equation for `probingSignal`. -/
theorem probingSignal_def {V : Type*} [DecidableEq V]
    (i₀ : V) (b₀ ω₀ : ℝ) (j : V) (t : ℝ) :
    probingSignal i₀ b₀ ω₀ j t = if j = i₀ then b₀ * Real.sin (ω₀ * t) else 0 := by
  unfold probingSignal; rfl

/-- Evaluation of `probingSignal` at the probed node `i₀`. -/
@[simp] theorem probingSignal_self {V : Type*} [DecidableEq V]
    (i₀ : V) (b₀ ω₀ t : ℝ) :
    probingSignal i₀ b₀ ω₀ i₀ t = b₀ * Real.sin (ω₀ * t) := by
  simp [probingSignal_def]

/-- Evaluation of `probingSignal` at any unprobed node `j ≠ i₀`. -/
@[simp] theorem probingSignal_of_ne {V : Type*} [DecidableEq V]
    {i₀ j : V} (hji : j ≠ i₀) (b₀ ω₀ t : ℝ) :
    probingSignal i₀ b₀ ω₀ j t = 0 := by
  simp [probingSignal_def, hji]

/-- Closed-form linear response `δ_j^i(t)` at node `j` when probing node `i` (Equation (7)):
`∑_α (v_{α,i} u_{α,j} b₀ / (λ_α^2 + ω₀^2)) [λ_α sin(ω₀ t) + ω₀ e^{-λ_α t} - ω₀ cos(ω₀ t)]`. -/
noncomputable def sinusoidalResponse {V : Type*} [Fintype V]
    (ev : V → ℝ) (u v : V → V → ℝ) (b₀ ω₀ : ℝ) (i j : V) (t : ℝ) : ℝ :=
  ∑ α : V, (v α i * u α j * b₀) / (ev α ^ 2 + ω₀ ^ 2) *
    (ev α * Real.sin (ω₀ * t) + ω₀ * Real.exp (-ev α * t) - ω₀ * Real.cos (ω₀ * t))

/-- Definitional equation for `sinusoidalResponse`. -/
theorem sinusoidalResponse_def {V : Type*} [Fintype V]
    (ev : V → ℝ) (u v : V → V → ℝ) (b₀ ω₀ : ℝ) (i j : V) (t : ℝ) :
    sinusoidalResponse ev u v b₀ ω₀ i j t =
      ∑ α : V, (v α i * u α j * b₀) / (ev α ^ 2 + ω₀ ^ 2) *
        (ev α * Real.sin (ω₀ * t) + ω₀ * Real.exp (-ev α * t) - ω₀ * Real.cos (ω₀ * t)) := by
  unfold sinusoidalResponse; rfl

/-- Post-transient, small-frequency asymptotic response `δ̃_j^i(t)` (Equation (10)):
`(b₀ / (n ω₀)) [1 - cos(ω₀ t)] + J.pinv i j * b₀ sin(ω₀ t)`. -/
noncomputable def asymptoticResponse {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (b₀ ω₀ : ℝ) (i j : V) (t : ℝ) : ℝ :=
  b₀ / ((Fintype.card V : ℝ) * ω₀) * (1 - Real.cos (ω₀ * t)) +
    J.pinv i j * b₀ * Real.sin (ω₀ * t)

/-- Definitional equation for `asymptoticResponse`. -/
theorem asymptoticResponse_def {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (b₀ ω₀ : ℝ) (i j : V) (t : ℝ) :
    asymptoticResponse J b₀ ω₀ i j t =
      b₀ / ((Fintype.card V : ℝ) * ω₀) * (1 - Real.cos (ω₀ * t)) +
        J.pinv i j * b₀ * Real.sin (ω₀ * t) := by
  unfold asymptoticResponse; rfl

/-- Oscillation amplitude `C_{ij} = (b₀ / (n ω₀)) √((J^†_{ij} n ω₀)^2 + 1)` (Equation (11)). -/
noncomputable def responseAmplitude {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (b₀ ω₀ : ℝ) (i j : V) : ℝ :=
  b₀ / ((Fintype.card V : ℝ) * ω₀) *
    Real.sqrt ((J.pinv i j * (Fintype.card V : ℝ) * ω₀) ^ 2 + 1)

/-- Definitional equation for `responseAmplitude`. -/
theorem responseAmplitude_def {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (b₀ ω₀ : ℝ) (i j : V) :
    responseAmplitude J b₀ ω₀ i j =
      b₀ / ((Fintype.card V : ℝ) * ω₀) *
        Real.sqrt ((J.pinv i j * (Fintype.card V : ℝ) * ω₀) ^ 2 + 1) := by
  unfold responseAmplitude; rfl

/-- Paper phase formula `φ_{ij} = arctan((J^†_{ij} n ω₀)⁻¹)` (Equation (11)), valid when
`0 < J^†_{ij}` (such as for diagonal measurements `i = j`). -/
noncomputable def responsePhase {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ω₀ : ℝ) (i j : V) : ℝ :=
  Real.arctan ((J.pinv i j * (Fintype.card V : ℝ) * ω₀)⁻¹)

/-- Definitional equation for `responsePhase`. -/
theorem responsePhase_def {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ω₀ : ℝ) (i j : V) :
    responsePhase J ω₀ i j = Real.arctan ((J.pinv i j * (Fintype.card V : ℝ) * ω₀)⁻¹) := by
  unfold responsePhase; rfl

/-- Sign-unrestricted phase `φ^{gen}_{ij} = π / 2 - arctan(J^†_{ij} n ω₀)`, coinciding with
`responsePhase` when `0 < J^†_{ij} n ω₀` and remaining valid for all `J^†_{ij} ∈ ℝ`. -/
noncomputable def responsePhaseGeneral {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ω₀ : ℝ) (i j : V) : ℝ :=
  Real.pi / 2 - Real.arctan (J.pinv i j * (Fintype.card V : ℝ) * ω₀)

/-- Definitional equation for `responsePhaseGeneral`. -/
theorem responsePhaseGeneral_def {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ω₀ : ℝ) (i j : V) :
    responsePhaseGeneral J ω₀ i j =
      Real.pi / 2 - Real.arctan (J.pinv i j * (Fintype.card V : ℝ) * ω₀) := by
  unfold responsePhaseGeneral; rfl

/-- Absolute observed state `x_j(t) = δ_j(t) + x^*_j` (Equation (15)). -/
def absoluteState (delta xStar : ℝ) : ℝ :=
  delta + xStar

/-- Definitional equation for `absoluteState`. -/
theorem absoluteState_def (delta xStar : ℝ) :
    absoluteState delta xStar = delta + xStar := by
  unfold absoluteState; rfl

/-! ### 4. System Size Estimators & Probing Window (Equations (13)–(14), Section 3.2) -/

/-- Time average `(1 / T) ∫_{t₀}^{t₀ + T} g(t) dt` over a window `[t₀, t₀ + T]`
(Section 3.1). -/
noncomputable def periodAverage (g : ℝ → ℝ) (t₀ T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in t₀..(t₀ + T), g t

/-- Definitional equation for `periodAverage`. -/
theorem periodAverage_def (g : ℝ → ℝ) (t₀ T : ℝ) :
    periodAverage g t₀ T = T⁻¹ * ∫ t in t₀..(t₀ + T), g t := by
  unfold periodAverage; rfl

/-- Primary system size estimator `n̂ = b₀ / (ω₀ δ̂)` (Equation (13)). -/
noncomputable def sizeEstimate (b₀ ω₀ deltaHat : ℝ) : ℝ :=
  b₀ / (ω₀ * deltaHat)

/-- Definitional equation for `sizeEstimate`. -/
theorem sizeEstimate_def (b₀ ω₀ deltaHat : ℝ) :
    sizeEstimate b₀ ω₀ deltaHat = b₀ / (ω₀ * deltaHat) := by
  unfold sizeEstimate; rfl

/-- Alternative peak-to-peak amplitude system size estimator
`n̂_{alt} = 2 b₀ / (ω₀ (max_t δ - min_t δ))` (Equation (14), Section 3.1 Remark). -/
noncomputable def altSizeEstimate (b₀ ω₀ span : ℝ) : ℝ :=
  (2 * b₀) / (ω₀ * span)

/-- Definitional equation for `altSizeEstimate`. -/
theorem altSizeEstimate_def (b₀ ω₀ span : ℝ) :
    altSizeEstimate b₀ ω₀ span = (2 * b₀) / (ω₀ * span) := by
  unfold altSizeEstimate; rfl

/-- Feasible sinusoidal probing window `(B⁻, B⁺) × (Ω⁻, Ω⁺)` (Section 3.2, Figure 1):
probing amplitude `b₀` lies strictly above ambient noise `B⁻` and below basin stability limit
`B⁺`, while probing frequency `ω₀` lies strictly above technical/drift limit `Ω⁻` and below
the spectral gap upper bound `Ω⁺`. -/
structure FeasibleProbingWindow where
  /-- Lower bound on probing amplitude from ambient noise (`B⁻`). -/
  ampMin : ℝ
  /-- Upper bound on probing amplitude from basin stability (`B⁺`). -/
  ampMax : ℝ
  /-- Lower bound on probing frequency from technical/drift constraints (`Ω⁻`). -/
  freqMin : ℝ
  /-- Upper bound on probing frequency from slowest relaxation rate (`Ω⁺`). -/
  freqMax : ℝ

/-- A probing pair `(b₀, ω₀)` is feasible for `W : FeasibleProbingWindow` iff
`W.ampMin < b₀ ∧ b₀ < W.ampMax ∧ W.freqMin < ω₀ ∧ ω₀ < W.freqMax`. -/
def FeasibleProbingWindow.Contains (W : FeasibleProbingWindow) (b₀ ω₀ : ℝ) : Prop :=
  W.ampMin < b₀ ∧ b₀ < W.ampMax ∧ W.freqMin < ω₀ ∧ ω₀ < W.freqMax

/-- Definitional unfolding of `FeasibleProbingWindow.Contains`. -/
theorem FeasibleProbingWindow.contains_def (W : FeasibleProbingWindow) (b₀ ω₀ : ℝ) :
    W.Contains b₀ ω₀ ↔ W.ampMin < b₀ ∧ b₀ < W.ampMax ∧ W.freqMin < ω₀ ∧ ω₀ < W.freqMax :=
  Iff.rfl

end Papers.arxiv_2009_03824
