

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Delabays, Melvyn Tyloo, "Network
   Inference using Sinusoidal Probing", arXiv:2002.00490v2, https://arxiv.org/abs/2002.00490, DOI:
   https://doi.org/10.1016/j.ifacol.2021.06.131. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Nonlinear Diffusive Coupled Networks, Linearization, and Weighted Graph Laplacians

Formalization of the networked dynamical system framework from Section 2 (`Preliminaries`) and the
constant-shift invariance property from Section 6 (`Network inference`) of Delabays and Tyloo,
*Network Inference using Sinusoidal Probing* (`arXiv:2002.00490v2`).

## Main declarations

* `Papers.arxiv_2002_00490.adjacencyWeight`, `Papers.arxiv_2002_00490.diffusiveDrift`,
  `Papers.arxiv_2002_00490.IsDiffusiveSol`, `Papers.arxiv_2002_00490.IsEquilibrium`: adjacency
  indicator weights, nonlinear diffusive drift vector field, forced trajectory solutions, and
  equilibria.
* `Papers.arxiv_2002_00490.IsOddSymmetricCoupling`, `Papers.arxiv_2002_00490.IsLocallyAttractive`,
  `Papers.arxiv_2002_00490.IsAttractiveAt`, `Papers.arxiv_2002_00490.IsStableAt`:
  oddness/symmetry, local attractiveness around zero, pointwise edgewise attractiveness, and
  stability predicates.
* `Papers.arxiv_2002_00490.diffusiveDrift_add_const`,
  `Papers.arxiv_2002_00490.isDiffusiveSol_add_const`,
  `Papers.arxiv_2002_00490.isEquilibrium_add_const`: invariance under uniform constant shifts.
* `Papers.arxiv_2002_00490.couplingLaplacian`, `Papers.arxiv_2002_00490.couplingNetwork`,
  `Papers.arxiv_2002_00490.couplingNetwork_laplacianMatrix`,
  `Papers.arxiv_2002_00490.couplingNetwork_supportGraph_eq`,
  `Papers.arxiv_2002_00490.couplingNetwork_connected`,
  `Papers.arxiv_2002_00490.hasFDerivAt_diffusiveDrift`,
  `Papers.arxiv_2002_00490.fderiv_diffusiveDrift`,
  `Papers.arxiv_2002_00490.isHermitian_couplingLaplacian`,
  `Papers.arxiv_2002_00490.posSemidef_couplingLaplacian`: exact Fréchet derivative of the diffusive
  drift and induced weighted resistor network Laplacian.
* `Papers.arxiv_2002_00490.kuramotoCoupling`, `Papers.arxiv_2002_00490.k3UnequalWeight`,
  `Papers.arxiv_2002_00490.k3Unequal_kuramoto_witness`: Kuramoto coupling specialization and
  connected unequal-weight three-vertex witness.
* `Papers.arxiv_2002_00490.literalPrintedJacobian`,
  `Papers.arxiv_2002_00490.erratum_jac_discrepancy_k3`: statement-discrepancy witness comparing the
  literal off-diagonal Jacobian expression against the actual Fréchet derivative.

## Source correspondence

* `ntw_inf.tex` (`arXiv:2002.00490v2`), Section 2 (`Preliminaries`, lines 74–120):
  Eq. (1), odd/symmetric/locally-attractive coupling assumptions, linearization Eq. (2), and
  induced weighted Laplacian structure (Eq. (3)).
* Section 6 (`Network inference`, lines 232–233): constant-shift invariance of trajectories and
  equilibria.

## Implementation notes

* **Printed Jacobian formula (Section 2, Eq. (3), line 90)**: The display prints
  `J_{f,ij}(y*) = a_{ij} ∂_y f_{ij}(y_i* - y_j*)`, omitting the diagonal degree sum and reversing
  the off-diagonal sign relative to the negative Fréchet derivative of Eq. (1). On the complete
  three-vertex Kuramoto network with unit weights and zero state
  (`Papers.arxiv_2002_00490.erratum_jac_discrepancy_k3`), all standing assumptions hold, yet the
  literal printed matrix differs from `-fderiv ℝ (diffusiveDrift G ω f) yStar`, fails to annihilate
  the all-ones vector, and is not positive semidefinite.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2002_00490

section DiffusiveSystem

variable {V : Type*}

/-- Indicator weight `a_{ij} ∈ {0, 1}` of an undirected simple graph `G`. -/
def adjacencyWeight (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℝ :=
  if G.Adj i j then 1 else 0

theorem adjacencyWeight_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjacencyWeight G = fun i j ↦ if G.Adj i j then 1 else 0 := by rfl

@[simp, grind =]
theorem adjacencyWeight_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    adjacencyWeight G i j = if G.Adj i j then 1 else 0 := by rfl

/-- Diagonal adjacency weights of a simple graph vanish because simple graphs are loopless. -/
theorem adjacencyWeight_self (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    adjacencyWeight G i i = 0 := by
  simp [adjacencyWeight_apply]

/-- Adjacency weights of an undirected simple graph are symmetric. -/
theorem adjacencyWeight_symm (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    adjacencyWeight G i j = adjacencyWeight G j i := by
  simp only [adjacencyWeight_apply, G.adj_comm]

/-- Nonlinear diffusive drift `y ↦ (i ↦ ω i - ∑ j, a_{ij} f_{ij}(y_i - y_j))`. -/
def diffusiveDrift [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (f : V → V → ℝ → ℝ) (y : V → ℝ) : V → ℝ :=
  fun i ↦ ω i - ∑ j : V, adjacencyWeight G i j * f i j (y i - y j)

theorem diffusiveDrift_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (f : V → V → ℝ → ℝ) :
    diffusiveDrift G ω f =
      fun y i ↦ ω i - ∑ j : V, adjacencyWeight G i j * f i j (y i - y j) := by rfl

@[simp, grind =]
theorem diffusiveDrift_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (f : V → V → ℝ → ℝ) (y : V → ℝ) (i : V) :
    diffusiveDrift G ω f y i = ω i - ∑ j : V, adjacencyWeight G i j * f i j (y i - y j) := by rfl

/-- A trajectory `y : ℝ → V → ℝ` is a solution to the forced diffusive ODE with input `ξ` when
`y'(t) = diffusiveDrift G ω f (y t) + ξ t` everywhere. -/
@[expose] def IsDiffusiveSol [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (f : V → V → ℝ → ℝ) (ξ : ℝ → V → ℝ) (y : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt y (diffusiveDrift G ω f (y t) + ξ t) t

theorem isDiffusiveSol_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (f : V → V → ℝ → ℝ) (ξ : ℝ → V → ℝ) (y : ℝ → V → ℝ) :
    IsDiffusiveSol G ω f ξ y ↔ ∀ t : ℝ, HasDerivAt y (diffusiveDrift G ω f (y t) + ξ t) t :=
  Iff.rfl

@[simp, grind =]
theorem isDiffusiveSol_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (f : V → V → ℝ → ℝ) (ξ : ℝ → V → ℝ) (y : ℝ → V → ℝ) :
    IsDiffusiveSol G ω f ξ y ↔ ∀ t : ℝ, HasDerivAt y (diffusiveDrift G ω f (y t) + ξ t) t :=
  Iff.rfl

/-- An equilibrium (fixed point) `yStar` of the unforced diffusive system satisfies
`diffusiveDrift G ω f yStar = 0`. -/
@[expose] def IsEquilibrium [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (f : V → V → ℝ → ℝ) (yStar : V → ℝ) : Prop :=
  diffusiveDrift G ω f yStar = 0

theorem isEquilibrium_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (f : V → V → ℝ → ℝ) (yStar : V → ℝ) :
    IsEquilibrium G ω f yStar ↔ diffusiveDrift G ω f yStar = 0 := Iff.rfl

@[simp, grind =]
theorem isEquilibrium_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (f : V → V → ℝ → ℝ) (yStar : V → ℝ) :
    IsEquilibrium G ω f yStar ↔ diffusiveDrift G ω f yStar = 0 := Iff.rfl

/-- Coupling functions `f_{ij} : ℝ → ℝ` are odd, globally differentiable, and symmetric in
`i` and `j`. -/
@[expose] def IsOddSymmetricCoupling (f : V → V → ℝ → ℝ) : Prop :=
  (∀ i j y, f i j (-y) = -f i j y) ∧
    (∀ i j, Differentiable ℝ (f i j)) ∧
    (∀ i j, f i j = f j i)

theorem isOddSymmetricCoupling_def (f : V → V → ℝ → ℝ) :
    IsOddSymmetricCoupling f ↔
      (∀ i j y, f i j (-y) = -f i j y) ∧
        (∀ i j, Differentiable ℝ (f i j)) ∧
        (∀ i j, f i j = f j i) := Iff.rfl

@[simp, grind =]
theorem isOddSymmetricCoupling_iff (f : V → V → ℝ → ℝ) :
    IsOddSymmetricCoupling f ↔
      (∀ i j y, f i j (-y) = -f i j y) ∧
        (∀ i j, Differentiable ℝ (f i j)) ∧
        (∀ i j, f i j = f j i) := Iff.rfl

/-- Odd coupling functions vanish at `0`. -/
theorem IsOddSymmetricCoupling.apply_zero {f : V → V → ℝ → ℝ}
    (hf : IsOddSymmetricCoupling f) (i j : V) : f i j 0 = 0 := by
  have h0 : f i j (-0) = -f i j 0 := hf.1 i j 0
  rw [neg_zero] at h0
  linarith

/-- The derivative of an odd differentiable coupling function is even. -/
theorem IsOddSymmetricCoupling.deriv_neg {f : V → V → ℝ → ℝ}
    (hf : IsOddSymmetricCoupling f) (i j : V) (z : ℝ) :
    deriv (f i j) (-z) = deriv (f i j) z := by
  have h1 : HasDerivAt (fun x ↦ f i j (-x)) (deriv (f i j) (-z) * (-1)) z :=
    (hf.2.1 i j (-z)).hasDerivAt.comp z ((hasDerivAt_id z).neg)
  have hfun : (fun x ↦ f i j (-x)) = fun x ↦ -f i j x := funext (hf.1 i j)
  rw [hfun] at h1
  have h2 : HasDerivAt (fun x ↦ -f i j x) (-(deriv (f i j) z)) z :=
    (hf.2.1 i j z).hasDerivAt.neg
  have heq := h1.unique h2
  linarith

/-- For an odd symmetric coupling, `f_{ij}'(y_i - y_j) = f_{ji}'(y_j - y_i)`. -/
theorem IsOddSymmetricCoupling.deriv_sub_symm {f : V → V → ℝ → ℝ}
    (hf : IsOddSymmetricCoupling f) (y : V → ℝ) (i j : V) :
    deriv (f i j) (y i - y j) = deriv (f j i) (y j - y i) := by
  rw [← neg_sub (y j) (y i), hf.deriv_neg, hf.2.2 i j]

/-- Local attractiveness around zero: there exists `δ > 0` such that `f_{ij}'(z) > 0` whenever
`|z| < δ`. -/
@[expose] def IsLocallyAttractive (f : V → V → ℝ → ℝ) : Prop :=
  ∃ δ > 0, ∀ i j z, |z| < δ → 0 < deriv (f i j) z

theorem isLocallyAttractive_def (f : V → V → ℝ → ℝ) :
    IsLocallyAttractive f ↔ ∃ δ > 0, ∀ i j z, |z| < δ → 0 < deriv (f i j) z := Iff.rfl

/-- Strict edgewise attractiveness of coupling `f` on graph `G` at state `yStar`:
`f_{ij}'(y_i^* - y_j^*) > 0` for all adjacent pairs `(i, j)`. -/
@[expose] def IsAttractiveAt (G : SimpleGraph V) (f : V → V → ℝ → ℝ) (yStar : V → ℝ) : Prop :=
  ∀ i j, G.Adj i j → 0 < deriv (f i j) (yStar i - yStar j)

theorem isAttractiveAt_def (G : SimpleGraph V) (f : V → V → ℝ → ℝ) (yStar : V → ℝ) :
    IsAttractiveAt G f yStar ↔ ∀ i j, G.Adj i j → 0 < deriv (f i j) (yStar i - yStar j) :=
  Iff.rfl

@[simp, grind =]
theorem isAttractiveAt_iff (G : SimpleGraph V) (f : V → V → ℝ → ℝ) (yStar : V → ℝ) :
    IsAttractiveAt G f yStar ↔ ∀ i j, G.Adj i j → 0 < deriv (f i j) (yStar i - yStar j) :=
  Iff.rfl

/-- Nonnegative edgewise slope condition (stability) of coupling `f` on `G` at state `yStar`:
`f_{ij}'(y_i^* - y_j^*) ≥ 0` for all adjacent pairs `(i, j)`. -/
@[expose] def IsStableAt (G : SimpleGraph V) (f : V → V → ℝ → ℝ) (yStar : V → ℝ) : Prop :=
  ∀ i j, G.Adj i j → 0 ≤ deriv (f i j) (yStar i - yStar j)

theorem isStableAt_def (G : SimpleGraph V) (f : V → V → ℝ → ℝ) (yStar : V → ℝ) :
    IsStableAt G f yStar ↔ ∀ i j, G.Adj i j → 0 ≤ deriv (f i j) (yStar i - yStar j) :=
  Iff.rfl

@[simp, grind =]
theorem isStableAt_iff (G : SimpleGraph V) (f : V → V → ℝ → ℝ) (yStar : V → ℝ) :
    IsStableAt G f yStar ↔ ∀ i j, G.Adj i j → 0 ≤ deriv (f i j) (yStar i - yStar j) :=
  Iff.rfl

/-- Strict edgewise attractiveness implies nonnegative edgewise stability. -/
theorem IsAttractiveAt.isStableAt {G : SimpleGraph V} {f : V → V → ℝ → ℝ} {yStar : V → ℝ}
    (h : IsAttractiveAt G f yStar) : IsStableAt G f yStar :=
  fun i j hij ↦ (h i j hij).le

/-- Any locally attractive coupling is strictly attractive at every state whose adjacent pairwise
differences lie within the attractiveness radius `δ > 0`. -/
theorem IsLocallyAttractive.isAttractiveAt_of_abs_lt {f : V → V → ℝ → ℝ}
    (hf : IsLocallyAttractive f) :
    ∃ δ > 0, ∀ (G : SimpleGraph V) (yStar : V → ℝ),
      (∀ i j, G.Adj i j → |yStar i - yStar j| < δ) → IsAttractiveAt G f yStar := by
  obtain ⟨δ, hδ, hpos⟩ := hf
  exact ⟨δ, hδ, fun G yStar hlt i j hij ↦ hpos i j (yStar i - yStar j) (hlt i j hij)⟩

/-- With zero driving term `ω = 0` and odd coupling `f`, the zero state is an equilibrium. -/
theorem isEquilibrium_zero_of_odd [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : V → V → ℝ → ℝ} (hf : IsOddSymmetricCoupling f) :
    IsEquilibrium G 0 f 0 := by
  ext i
  simp only [diffusiveDrift_apply, Pi.zero_apply, sub_self, hf.apply_zero, mul_zero,
    Finset.sum_const_zero]

end DiffusiveSystem

section ConstantShift

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (ω : V → ℝ) (f : V → V → ℝ → ℝ)

/-- Adding a uniform constant `c` to every node variable leaves `diffusiveDrift` unchanged. -/
theorem diffusiveDrift_add_const (y : V → ℝ) (c : ℝ) :
    diffusiveDrift G ω f (fun i ↦ y i + c) = diffusiveDrift G ω f y := by
  ext i
  simp only [diffusiveDrift_apply, add_sub_add_right_eq_sub]

/-- Adding a uniform constant `c` to a forced diffusive trajectory produces another solution to
the same forced system. -/
theorem isDiffusiveSol_add_const {ξ : ℝ → V → ℝ} {y : ℝ → V → ℝ} (c : ℝ)
    (hy : IsDiffusiveSol G ω f ξ y) :
    IsDiffusiveSol G ω f ξ (fun t i ↦ y t i + c) := by
  intro t
  rw [hasDerivAt_pi]
  intro i
  have hi := (hasDerivAt_pi.mp (hy t) i).add_const c
  simpa only [Pi.add_apply, diffusiveDrift_add_const] using hi

/-- Constant shifts preserve equilibria of the unforced diffusive system. -/
theorem isEquilibrium_add_const {yStar : V → ℝ} (c : ℝ) (hy : IsEquilibrium G ω f yStar) :
    IsEquilibrium G ω f (fun i ↦ yStar i + c) := by
  simpa only [isEquilibrium_iff, diffusiveDrift_add_const] using hy

end ConstantShift

section Linearization

variable {V : Type*}

/-- Weighted coupling Laplacian matrix `J_f(y^*)` whose `(i, i)` entry is
`∑ k, a_{ik} f_{ik}'(y_i^* - y_k^*)` and off-diagonal `(i, j)` entry is
`-a_{ij} f_{ij}'(y_i^* - y_j^*)`. -/
noncomputable def couplingLaplacian [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → ℝ → ℝ) (yStar : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ k : V, adjacencyWeight G i k * deriv (f i k) (yStar i - yStar k)
    else -(adjacencyWeight G i j * deriv (f i j) (yStar i - yStar j))

theorem couplingLaplacian_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → ℝ → ℝ) (yStar : V → ℝ) :
    couplingLaplacian G f yStar =
      Matrix.of fun i j ↦
        if i = j then ∑ k : V, adjacencyWeight G i k * deriv (f i k) (yStar i - yStar k)
        else -(adjacencyWeight G i j * deriv (f i j) (yStar i - yStar j)) := by rfl

@[simp, grind =]
theorem couplingLaplacian_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → ℝ → ℝ) (yStar : V → ℝ) (i j : V) :
    couplingLaplacian G f yStar i j =
      if i = j then ∑ k : V, adjacencyWeight G i k * deriv (f i k) (yStar i - yStar k)
      else -(adjacencyWeight G i j * deriv (f i j) (yStar i - yStar j)) := by rfl

/-- Induced weighted undirected resistor network associated with an odd, symmetric, stable
linearization around `yStar`, with conductance `c(i, j) = a_{ij} f_{ij}'(y_i^* - y_j^*)`. -/
noncomputable def couplingNetwork (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ → ℝ) (yStar : V → ℝ)
    (hodd : IsOddSymmetricCoupling f) (hstab : IsStableAt G f yStar) :
    ElectricalNetwork.ResistorNetwork V where
  conductance i j := adjacencyWeight G i j * deriv (f i j) (yStar i - yStar j)
  conductance_nonneg i j := by
    by_cases hij : G.Adj i j
    · simp only [adjacencyWeight_apply, hij, ↓reduceIte, one_mul]
      exact hstab i j hij
    · simp only [adjacencyWeight_apply, hij, ↓reduceIte, zero_mul, le_refl]
  conductance_symm i j := by
    rw [adjacencyWeight_symm G i j, hodd.deriv_sub_symm yStar i j]
  conductance_self i := by
    rw [adjacencyWeight_self, zero_mul]

@[simp, grind =]
theorem couplingNetwork_conductance (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ → ℝ) (yStar : V → ℝ)
    (hodd : IsOddSymmetricCoupling f) (hstab : IsStableAt G f yStar) (i j : V) :
    (couplingNetwork G f yStar hodd hstab).conductance i j =
      adjacencyWeight G i j * deriv (f i j) (yStar i - yStar j) := by rfl

/-- The Laplacian matrix of `couplingNetwork` coincides with `couplingLaplacian`. -/
theorem couplingNetwork_laplacianMatrix [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → V → ℝ → ℝ} {yStar : V → ℝ}
    (hodd : IsOddSymmetricCoupling f) (hstab : IsStableAt G f yStar) :
    (couplingNetwork G f yStar hodd hstab).laplacianMatrix = couplingLaplacian G f yStar := by
  ext i j
  simp only [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply, couplingNetwork_conductance,
    couplingLaplacian_apply]

/-- When `f` is strictly attractive on every edge of `G` at `yStar`, the support graph of
`couplingNetwork` equals `G`. -/
theorem couplingNetwork_supportGraph_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → ℝ → ℝ} {yStar : V → ℝ}
    (hodd : IsOddSymmetricCoupling f) (hattr : IsAttractiveAt G f yStar) :
    (couplingNetwork G f yStar hodd hattr.isStableAt).supportGraph = G := by
  ext i j
  rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, couplingNetwork_conductance,
    adjacencyWeight_apply]
  by_cases hij : G.Adj i j
  · simp [hij, hattr i j hij]
  · simp [hij]

/-- If `G` is connected and `f` is strictly attractive at `yStar`, the induced `couplingNetwork`
is connected. -/
theorem couplingNetwork_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → V → ℝ → ℝ} {yStar : V → ℝ} (hconn : G.Connected)
    (hodd : IsOddSymmetricCoupling f) (hattr : IsAttractiveAt G f yStar) :
    (couplingNetwork G f yStar hodd hattr.isStableAt).Connected := by
  rw [ElectricalNetwork.ResistorNetwork.connected_iff, couplingNetwork_supportGraph_eq hodd hattr]
  exact hconn

/-- Exact Fréchet derivative of `diffusiveDrift G ω f` at `yStar`: when each `f_{ij}` is
differentiable, `fderiv ℝ (diffusiveDrift G ω f) yStar` equals `-(couplingLaplacian G f yStar)`. -/
theorem hasFDerivAt_diffusiveDrift [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : V → V → ℝ → ℝ} (hdiff : ∀ i j, Differentiable ℝ (f i j))
    (ω yStar : V → ℝ) :
    HasFDerivAt (diffusiveDrift G ω f)
      (-(couplingLaplacian G f yStar).mulVecLin.toContinuousLinearMap) yStar := by
  rw [hasFDerivAt_pi']
  intro i
  have hterm : ∀ j : V,
      HasFDerivAt (fun y : V → ℝ ↦ adjacencyWeight G i j * f i j (y i - y j))
        (adjacencyWeight G i j • (deriv (f i j) (yStar i - yStar j) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)))
        yStar := fun j ↦ by
    have hsub : HasFDerivAt (fun y : V → ℝ ↦ y i - y j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) yStar :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt
    have hcomp := (hdiff i j (yStar i - yStar j)).hasDerivAt.comp_hasFDerivAt yStar hsub
    exact hcomp.const_smul (adjacencyWeight G i j)
  have hsum : HasFDerivAt
      (fun y : V → ℝ ↦ ∑ j : V, adjacencyWeight G i j * f i j (y i - y j))
      (∑ j : V, adjacencyWeight G i j • (deriv (f i j) (yStar i - yStar j) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)))
      yStar :=
    HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hcoord : HasFDerivAt (fun y : V → ℝ ↦ diffusiveDrift G ω f y i)
      (0 - ∑ j : V, adjacencyWeight G i j • (deriv (f i j) (yStar i - yStar j) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)))
      yStar :=
    (hasFDerivAt_const (ω i) yStar).sub hsum
  convert hcoord using 1
  ext h
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    neg_apply, Pi.neg_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    zero_sub, sum_apply, smul_apply, smul_eq_mul, sub_apply]
  rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ j : V, couplingLaplacian G f yStar i j * h j =
      (if i = j then
          (∑ k : V, adjacencyWeight G i k * deriv (f i k) (yStar i - yStar k)) * h i
        else 0) -
        adjacencyWeight G i j * (deriv (f i j) (yStar i - yStar j) * h j) := fun j ↦ by
    by_cases hij : i = j
    · subst hij
      simp [couplingLaplacian_apply]
    · simp only [couplingLaplacian_apply, hij, ↓reduceIte, zero_sub, neg_mul]
      ring
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, ← neg_inj, neg_neg, neg_neg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Explicit `fderiv` identity for `diffusiveDrift G ω f` at `yStar`. -/
theorem fderiv_diffusiveDrift [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : V → V → ℝ → ℝ} (hdiff : ∀ i j, Differentiable ℝ (f i j))
    (ω yStar : V → ℝ) :
    fderiv ℝ (diffusiveDrift G ω f) yStar =
      -(couplingLaplacian G f yStar).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_diffusiveDrift G hdiff ω yStar).fderiv

/-- Under odd symmetric coupling, `couplingLaplacian G f yStar` is symmetric (Hermitian). -/
theorem isHermitian_couplingLaplacian [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : V → V → ℝ → ℝ} (yStar : V → ℝ)
    (hodd : IsOddSymmetricCoupling f) :
    (couplingLaplacian G f yStar).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, couplingLaplacian_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    rw [adjacencyWeight_symm G j i, hodd.deriv_sub_symm yStar j i]

/-- For an odd, symmetric, stable coupling, `couplingLaplacian G f yStar` is positive
semidefinite. -/
theorem posSemidef_couplingLaplacian [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → V → ℝ → ℝ} {yStar : V → ℝ}
    (hodd : IsOddSymmetricCoupling f) (hstab : IsStableAt G f yStar) :
    (couplingLaplacian G f yStar).PosSemidef := by
  rw [← couplingNetwork_laplacianMatrix hodd hstab]
  exact (couplingNetwork G f yStar hodd hstab).posSemidef_laplacianMatrix

end Linearization

section KuramotoAndErratum

variable {V : Type*}

/-- Sinusoidal Kuramoto coupling `f_{ij}(y) = K_{ij} sin y`. -/
noncomputable def kuramotoCoupling (K : V → V → ℝ) (i j : V) (y : ℝ) : ℝ :=
  K i j * Real.sin y

theorem kuramotoCoupling_def (K : V → V → ℝ) :
    kuramotoCoupling K = fun i j y ↦ K i j * Real.sin y := by rfl

@[simp, grind =]
theorem kuramotoCoupling_apply (K : V → V → ℝ) (i j : V) (y : ℝ) :
    kuramotoCoupling K i j y = K i j * Real.sin y := by rfl

@[simp, grind =]
theorem deriv_kuramotoCoupling (K : V → V → ℝ) (i j : V) (z : ℝ) :
    deriv (kuramotoCoupling K i j) z = K i j * Real.cos z := by
  rw [kuramotoCoupling_def]
  exact ((Real.hasDerivAt_sin z).const_mul (K i j)).deriv

/-- Symmetric weights `K_{ij} = K_{ji}` make `kuramotoCoupling K` an odd symmetric coupling. -/
theorem isOddSymmetricCoupling_kuramotoCoupling {K : V → V → ℝ}
    (hK : ∀ i j, K i j = K j i) : IsOddSymmetricCoupling (kuramotoCoupling K) := by
  refine ⟨fun i j y ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [kuramotoCoupling_apply, Real.sin_neg, mul_neg]
  · rw [kuramotoCoupling_def]
    exact (differentiable_const (K i j)).mul Real.differentiable_sin
  · ext y
    simp only [kuramotoCoupling_apply, hK i j]

/-- For positive edge weights `K_{ij} > 0` and phase differences `|y_i^* - y_j^*| < π / 2`,
`kuramotoCoupling K` is strictly attractive at `yStar`. -/
theorem isAttractiveAt_kuramotoCoupling {G : SimpleGraph V} {K : V → V → ℝ}
    (hK : ∀ i j, G.Adj i j → 0 < K i j) {yStar : V → ℝ}
    (hy : ∀ i j, G.Adj i j → |yStar i - yStar j| < Real.pi / 2) :
    IsAttractiveAt G (kuramotoCoupling K) yStar := by
  intro i j hij
  rw [deriv_kuramotoCoupling]
  exact mul_pos (hK i j hij) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hy i j hij)))

/-- Globally positive weights `K_{ij} > 0` make `kuramotoCoupling K` locally attractive with radius
`δ = π / 2`. -/
theorem isLocallyAttractive_kuramotoCoupling {K : V → V → ℝ} (hK : ∀ i j, 0 < K i j) :
    IsLocallyAttractive (kuramotoCoupling K) := by
  refine ⟨Real.pi / 2, Real.pi_div_two_pos, fun i j z hz ↦ ?_⟩
  rw [deriv_kuramotoCoupling]
  exact mul_pos (hK i j) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hz))

private lemma top_fin_three_connected : (⊤ : SimpleGraph (Fin 3)).Connected :=
  SimpleGraph.Connected.mk fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable huv

/-- Symmetric unequal edge weights on `Fin 3` (`1` on `{0, 1}`, `2` on `{0, 2}`, `3` on `{1, 2}`,
and `0` on the diagonal). -/
def k3UnequalWeight (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3
  else 0

theorem k3UnequalWeight_def :
    k3UnequalWeight = fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3
      else 0 := by rfl

@[simp, grind =]
theorem k3UnequalWeight_apply (i j : Fin 3) :
    k3UnequalWeight i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 2
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3
      else 0 := by rfl

/-- The unequal-weight `K_3` Kuramoto coupling is odd and symmetric. -/
theorem isOddSymmetricCoupling_k3Unequal :
    IsOddSymmetricCoupling (kuramotoCoupling k3UnequalWeight) :=
  isOddSymmetricCoupling_kuramotoCoupling fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [k3UnequalWeight_apply]

/-- The unequal-weight `K_3` Kuramoto coupling is strictly attractive on `K_3` at zero state. -/
theorem isAttractiveAt_k3Unequal :
    IsAttractiveAt (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0 :=
  isAttractiveAt_kuramotoCoupling
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [k3UnequalWeight_apply])
    (fun _ _ _ ↦ by simpa using Real.pi_div_two_pos)

/-- Connected unequal-weight `K_3` Kuramoto network witness: the complete graph on `Fin 3` is
connected, `y^* = 0` is an equilibrium for `ω = 0`, the coupling is odd, symmetric, and strictly
attractive, the induced resistor network is connected, and the Fréchet derivative of
`diffusiveDrift` equals `-(couplingLaplacian ...)`. -/
theorem k3Unequal_kuramoto_witness :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      IsEquilibrium (⊤ : SimpleGraph (Fin 3)) 0 (kuramotoCoupling k3UnequalWeight) 0 ∧
      IsOddSymmetricCoupling (kuramotoCoupling k3UnequalWeight) ∧
      IsAttractiveAt (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0 ∧
      (couplingNetwork (⊤ : SimpleGraph (Fin 3)) (kuramotoCoupling k3UnequalWeight) 0
        isOddSymmetricCoupling_k3Unequal isAttractiveAt_k3Unequal.isStableAt).Connected ∧
      fderiv ℝ (diffusiveDrift (⊤ : SimpleGraph (Fin 3)) 0
        (kuramotoCoupling k3UnequalWeight)) 0 =
        -(couplingLaplacian (⊤ : SimpleGraph (Fin 3))
          (kuramotoCoupling k3UnequalWeight) 0).mulVecLin.toContinuousLinearMap :=
  ⟨top_fin_three_connected,
    isEquilibrium_zero_of_odd _ isOddSymmetricCoupling_k3Unequal,
    isOddSymmetricCoupling_k3Unequal,
    isAttractiveAt_k3Unequal,
    couplingNetwork_connected top_fin_three_connected isOddSymmetricCoupling_k3Unequal
      isAttractiveAt_k3Unequal,
    fderiv_diffusiveDrift _ isOddSymmetricCoupling_k3Unequal.2.1 _ _⟩

/-- The literal entrywise expression `a_{ij} ∂_y f_{ij}(y_i^* - y_j^*)` printed in the paper's
Jacobian display equation. -/
noncomputable def literalPrintedJacobian (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ → ℝ) (yStar : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ adjacencyWeight G i j * deriv (f i j) (yStar i - yStar j)

theorem literalPrintedJacobian_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ → ℝ) (yStar : V → ℝ) :
    literalPrintedJacobian G f yStar =
      Matrix.of fun i j ↦ adjacencyWeight G i j * deriv (f i j) (yStar i - yStar j) := by rfl

@[simp, grind =]
theorem literalPrintedJacobian_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ → ℝ) (yStar : V → ℝ) (i j : V) :
    literalPrintedJacobian G f yStar i j =
      adjacencyWeight G i j * deriv (f i j) (yStar i - yStar j) := by rfl

/-- **Statement-discrepancy witness (Eq. (3))**: on the connected three-vertex complete Kuramoto
network with unit weights, zero driving `ω = 0`, and zero equilibrium `y^* = 0`, every standing
coupling hypothesis holds, yet `literalPrintedJacobian` disagrees with
`-fderiv ℝ (diffusiveDrift ...)`, does not annihilate the all-ones vector, and is not positive
semidefinite. -/
theorem erratum_jac_discrepancy_k3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let ω : Fin 3 → ℝ := 0
    let f := kuramotoCoupling (fun (_ _ : Fin 3) ↦ (1 : ℝ))
    let yStar : Fin 3 → ℝ := 0
    G.Connected ∧
      IsOddSymmetricCoupling f ∧
      IsLocallyAttractive f ∧
      IsEquilibrium G ω f yStar ∧
      IsAttractiveAt G f yStar ∧
      fderiv ℝ (diffusiveDrift G ω f) yStar ≠
        -(literalPrintedJacobian G f yStar).mulVecLin.toContinuousLinearMap ∧
      (literalPrintedJacobian G f yStar) *ᵥ (fun _ ↦ (1 : ℝ)) ≠ 0 ∧
      ¬ (literalPrintedJacobian G f yStar).PosSemidef := by
  intro G ω f yStar
  have hodd : IsOddSymmetricCoupling f := isOddSymmetricCoupling_kuramotoCoupling fun _ _ ↦ rfl
  have hloc : IsLocallyAttractive f := isLocallyAttractive_kuramotoCoupling fun _ _ ↦ one_pos
  have heq : IsEquilibrium G ω f yStar := isEquilibrium_zero_of_odd G hodd
  have hattr : IsAttractiveAt G f yStar :=
    isAttractiveAt_kuramotoCoupling (fun _ _ _ ↦ one_pos)
      (fun _ _ _ ↦ by simpa [yStar] using Real.pi_div_two_pos)
  have hones0 : ((literalPrintedJacobian G f yStar) *ᵥ (fun _ ↦ (1 : ℝ))) 0 = 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, literalPrintedJacobian_apply,
      adjacencyWeight_apply, f, yStar, Pi.zero_apply, sub_self, deriv_kuramotoCoupling,
      Real.cos_zero, mul_one, G, SimpleGraph.top_adj, ne_eq, Fin.isValue]
    norm_num
  have hmul_ne : (literalPrintedJacobian G f yStar) *ᵥ (fun _ ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    rw [hones0] at h00
    norm_num at h00
  have hfderiv_ne : fderiv ℝ (diffusiveDrift G ω f) yStar ≠
      -(literalPrintedJacobian G f yStar).mulVecLin.toContinuousLinearMap := by
    intro heq_fd
    rw [fderiv_diffusiveDrift G hodd.2.1 ω yStar] at heq_fd
    have happ := congrFun (congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) ↦
      T (fun _ ↦ (1 : ℝ))) heq_fd) 0
    simp only [neg_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, Pi.neg_apply] at happ
    rw [← couplingNetwork_laplacianMatrix hodd hattr.isStableAt,
      ElectricalNetwork.ResistorNetwork.laplacianMatrix_mulVec_const] at happ
    simp only [Pi.zero_apply, neg_zero] at happ
    rw [hones0] at happ
    norm_num at happ
  have hnpsd : ¬ (literalPrintedJacobian G f yStar).PosSemidef := by
    intro hpsd
    let v : Fin 3 → ℝ := fun | 0 => 1 | 1 => -1 | 2 => 0
    have hnonneg : 0 ≤ star v ⬝ᵥ (literalPrintedJacobian G f yStar).mulVec v :=
      hpsd.dotProduct_mulVec_nonneg v
    have hquad : star v ⬝ᵥ (literalPrintedJacobian G f yStar).mulVec v = -2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, v,
        literalPrintedJacobian_apply, adjacencyWeight_apply, f, yStar, Pi.zero_apply, sub_self,
        deriv_kuramotoCoupling, Real.cos_zero, mul_one, G, SimpleGraph.top_adj, ne_eq,
        Fin.isValue]
      norm_num
    linarith
  exact ⟨top_fin_three_connected, hodd, hloc, heq, hattr, hfderiv_ne, hmul_ne, hnpsd⟩

end KuramotoAndErratum

end Papers.arxiv_2002_00490

end
