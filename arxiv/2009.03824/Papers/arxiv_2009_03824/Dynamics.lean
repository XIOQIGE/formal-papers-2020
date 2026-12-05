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

public import Papers.arxiv_2009_03824.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Diffusive Network Dynamics, Linearization, Spectral Properties, and Modal Solutions

Formalization of Section 2 (Equations (1)–(5)) of `N_inference.tex` (`arXiv:2009.03824v1`):

## Main declarations

1. **Equilibria & Jacobian nullspace (Equations (1), (3))**:
   - `DiffusiveNetwork.isFixedPoint_const_of_natFreq_eq_zero`,
     `DiffusiveNetwork.IsFixedPoint.isSolution_const`: uniform equilibria when `ω = 0` and
     stationary trajectories at fixed points.
   - `DiffusiveNetwork.jacobianMatrix_mulVec_one`,
     `DiffusiveNetwork.jacobianMatrix_mulVec_const`, and
     `DiffusiveNetwork.zero_mem_spectrum_jacobianMatrix`:
     the all-ones vector lies in the right kernel of `N.jacobianMatrix xStar` (`λ₁ = 0`).
   - `DiffusiveNetwork.jacobianMatrix_diag_eq_unweighted_of_adj_one`: comparison of the true
     weighted diagonal `𝕁_{ii}(x^*)` with the unweighted sum in Equation (3) when `a_{ik} = 1`
     for all `k ≠ i`.
2. **Fréchet linearization (Equation (2))**:
   - `DiffusiveNetwork.hasFDerivAt_field`: Fréchet differentiability of `N.field 0` at `xStar` with
     derivative `(-(N.jacobianMatrix xStar).mulVecLin).toContinuousLinearMap`.
3. **Symmetric weighted Laplacian & spectral gap**:
   - `DiffusiveNetwork.toWeightedGraph` and `DiffusiveNetwork.ofWeightedGraph_jacobianMatrix`:
     realization of symmetric nonnegative Jacobian weights on a graph `G` as a
     `SimpleGraph.WeightedGraph V` whose Laplacian is `N.jacobianMatrix xStar`, together with
     Hermitian symmetry (`DiffusiveNetwork.isHermitian_jacobianMatrix`), positive semidefiniteness
     (`DiffusiveNetwork.posSemidef_jacobianMatrix`), eigenvalue nonnegativity
     (`DiffusiveNetwork.eigenvalues_jacobianMatrix_nonneg`), one-dimensional kernel
     (`DiffusiveNetwork.finrank_ker_toLin'_jacobianMatrix_eq_one`), and positivity and minimality
     of algebraic connectivity `λ₂ > 0`
     (`DiffusiveNetwork.algebraicConnectivity_toWeightedGraph_pos`,
     `DiffusiveNetwork.algebraicConnectivity_toWeightedGraph_le_eigenvalue`) for connected networks
     with `2 ≤ Fintype.card V`.
4. **Biorthogonal eigenbasis & forced modal ODEs (Equations (4)–(5))**:
   - `isBiorthogonalEigenbasis_symm`: any real symmetric (`IsHermitian`) matrix admits a
     self-dual biorthogonal eigenbasis `u = v = symmEigenvector hJ`.
   - `hasDerivAt_modalCoeff`: differentiation of the Duhamel integral `modalCoeff` verifying
     `ċ_α(t) = -λ_α c_α(t) + v_α · b(t)`.
   - `hasDerivAt_linearModalResponse` and `eq_linearModalResponse_of_hasDerivAt`: existence and
     uniqueness of the zero-initial-value solution `δ_j(t) = ∑_α c_α(t) u_{α,j}` to the forced
     linearized system `δ̇ = -𝕁 δ + b`.

## Source correspondence

Corresponds to `N_inference.tex` (`arXiv:2009.03824v1`), Section 2 (Equations (1)–(5)).

## Formalization notes

In Equation (3), the printed diagonal entry omits the interaction weight `a_{ik}`;
`DiffusiveNetwork.jacobianMatrix_diag_eq_unweighted_of_adj_one` shows that the true weighted
diagonal `DiffusiveNetwork.jacobianMatrix xStar i i` coincides with
`DiffusiveNetwork.unweightedDiagJacobian xStar i` when `a_{ik} = 1` for all `k ≠ i`. See
`README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix BigOperators
open PaperLib

namespace Papers.arxiv_2009_03824

/-! ### 1. Fixed Points, Jacobian Nullspace, and Fréchet Linearization (Equations (1)–(3)) -/

namespace DiffusiveNetwork

variable {V : Type*} (N : DiffusiveNetwork V)

/-- When all natural driving terms vanish (`ω = 0`), any uniform state `fun _ ↦ c` is a fixed
point of the unforced diffusive network (Equation (1)). -/
theorem isFixedPoint_const_of_natFreq_eq_zero [Fintype V] (hω : N.natFreq = 0) (c : ℝ) :
    N.IsFixedPoint (fun _ ↦ c) := by
  rw [N.isFixedPoint_def]
  intro i
  simp [hω, N.coupling_zero]

/-- For a fixed point `xStar` of the unforced network (`b = 0`), the stationary trajectory
`fun i _ ↦ xStar i` solves `N.IsSolution 0` (Equation (1)). -/
theorem IsFixedPoint.isSolution_const [Fintype V] {xStar : V → ℝ} (hx : N.IsFixedPoint xStar) :
    N.IsSolution 0 (fun i _ ↦ xStar i) := by
  rw [N.isSolution_def]
  intro i t
  have hxi : N.field 0 xStar i = 0 := (N.isFixedPoint_def xStar).mp hx i
  have h0 : (fun j ↦ (0 : V → ℝ → ℝ) j t) = 0 := rfl
  rw [h0, hxi]
  exact hasDerivAt_const t (xStar i)

/-- The all-ones vector lies in the right kernel of the Jacobian matrix `𝕁(x^*)`:
`𝕁(x^*) *ᵥ 1 = 0`, confirming the zero eigenvalue `λ₁ = 0`. -/
theorem jacobianMatrix_mulVec_one [Fintype V] [DecidableEq V] (xStar : V → ℝ) :
    N.jacobianMatrix xStar *ᵥ (fun _ ↦ 1) = 0 := by
  rw [N.jacobianMatrix_def]
  exact (Matrix.of (N.jacobianWeight xStar)).outLaplacian_mulVec_const 1

/-- Every constant vector `fun _ ↦ c` lies in the right kernel of `𝕁(x^*)`. -/
theorem jacobianMatrix_mulVec_const [Fintype V] [DecidableEq V] (xStar : V → ℝ) (c : ℝ) :
    N.jacobianMatrix xStar *ᵥ (fun _ ↦ c) = 0 := by
  rw [N.jacobianMatrix_def]
  exact (Matrix.of (N.jacobianWeight xStar)).outLaplacian_mulVec_const c

/-- On any nonempty vertex set, `0` lies in the real spectrum of `𝕁(x^*)`. -/
theorem zero_mem_spectrum_jacobianMatrix [Fintype V] [DecidableEq V] [Nonempty V]
    (xStar : V → ℝ) :
    (0 : ℝ) ∈ spectrum ℝ (N.jacobianMatrix xStar) := by
  rw [← Matrix.spectrum_toLin']
  refine (Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ : V ↦ (1 : ℝ)) ?_).mem_spectrum
  refine ⟨?_, fun h0 ↦ one_ne_zero (congr_fun h0 (Classical.arbitrary V))⟩
  rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply, N.jacobianMatrix_mulVec_one,
    zero_smul]

/-- When unit `i` interacts with every other unit `k ≠ i` with unit weight `a_{ik} = 1`, the
diagonal Jacobian entry `𝕁_{ii}(x^*)` equals the unweighted formula `unweightedDiagJacobian`
(Equation (3)). -/
theorem jacobianMatrix_diag_eq_unweighted_of_adj_one [Fintype V] [DecidableEq V]
    (xStar : V → ℝ) (i : V) (hadj : ∀ k ≠ i, N.adj i k = 1) :
    N.jacobianMatrix xStar i i = N.unweightedDiagJacobian xStar i := by
  rw [N.jacobianMatrix_diag, N.unweightedDiagJacobian_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hadj k (Finset.ne_of_mem_erase hk), one_mul]

private noncomputable def fieldCoordFDeriv [Fintype V] (xStar : V → ℝ) (i : V) :
    (V → ℝ) →L[ℝ] ℝ :=
  -∑ j : V, N.adj i j •
    (deriv (N.coupling i j) (xStar i - xStar j) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j))

private lemma fieldCoordFDeriv_apply [Fintype V] [DecidableEq V] (xStar : V → ℝ) (i : V)
    (h : V → ℝ) :
    N.fieldCoordFDeriv xStar i h = -((N.jacobianMatrix xStar *ᵥ h) i) := by
  simp only [fieldCoordFDeriv, neg_apply, sum_apply, smul_apply, sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, neg_inj]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag0 : N.adj i i * (deriv (N.coupling i i) (xStar i - xStar i) * (h i - h i)) = 0 := by
    ring
  rw [hdiag0, zero_add]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), N.jacobianMatrix_diag xStar i,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [N.jacobianMatrix_apply_of_ne xStar (Finset.ne_of_mem_erase hj).symm]
  ring

private lemma hasFDerivAt_field_coord [Fintype V] (xStar : V → ℝ) (i : V) :
    HasFDerivAt (fun x : V → ℝ ↦ N.field 0 x i) (N.fieldCoordFDeriv xStar i) xStar := by
  have heq : (fun x : V → ℝ ↦ N.field 0 x i) =
      fun x : V → ℝ ↦ N.natFreq i - ∑ j : V, N.adj i j * N.coupling i j (x i - x j) + 0 :=
    funext fun x ↦ N.field_def 0 x i
  rw [heq]
  have hterm : ∀ j ∈ (Finset.univ : Finset V),
      HasFDerivAt (fun x : V → ℝ ↦ N.adj i j * N.coupling i j (x i - x j))
        (N.adj i j •
          (deriv (N.coupling i j) (xStar i - xStar j) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j))) xStar := by
    intro j _
    have hdiff : HasFDerivAt (fun x : V → ℝ ↦ x i - x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) xStar :=
      (hasFDerivAt_apply i xStar).sub (hasFDerivAt_apply j xStar)
    have hc : HasDerivAt (N.coupling i j)
        (deriv (N.coupling i j) (xStar i - xStar j)) (xStar i - xStar j) :=
      (N.coupling_differentiable i j (xStar i - xStar j)).hasDerivAt
    exact (hc.comp_hasFDerivAt xStar hdiff).const_mul (N.adj i j)
  have hsum : HasFDerivAt
      (fun x : V → ℝ ↦ ∑ j : V, N.adj i j * N.coupling i j (x i - x j))
      (∑ j : V, N.adj i j •
        (deriv (N.coupling i j) (xStar i - xStar j) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j))) xStar :=
    HasFDerivAt.fun_sum hterm
  simpa [fieldCoordFDeriv] using ((hasFDerivAt_const (N.natFreq i) xStar).sub hsum).add_const 0

/-- Fréchet linearization of the unforced diffusive vector field `N.field 0` at `xStar`
(Equation (2)):
`HasFDerivAt (N.field 0) (-(N.jacobianMatrix xStar).mulVecLin).toContinuousLinearMap xStar`. -/
theorem hasFDerivAt_field [Fintype V] [DecidableEq V] (xStar : V → ℝ) :
    HasFDerivAt (N.field 0)
      (-(N.jacobianMatrix xStar).mulVecLin).toContinuousLinearMap xStar := by
  have hpi : ContinuousLinearMap.pi (N.fieldCoordFDeriv xStar) =
      (-(N.jacobianMatrix xStar).mulVecLin).toContinuousLinearMap := by
    ext h i
    simp [N.fieldCoordFDeriv_apply xStar i h]
  rw [← hpi]
  exact hasFDerivAt_pi.mpr fun i ↦ N.hasFDerivAt_field_coord xStar i

/-! ### 2. Undirected Weighted Graph Realization and Spectral Properties (Section 2) -/

/-- When the linearized Jacobian weights `w_{ij}(x^*)` are symmetric and supported strictly on
adjacent vertex pairs of a simple graph `G` with positive edge weights, `G` carries a canonical
`SimpleGraph.WeightedGraph V` structure whose combinatorial Laplacian equals
`N.jacobianMatrix xStar`. -/
noncomputable def toWeightedGraph [DecidableEq V] (xStar : V → ℝ) (G : SimpleGraph V)
    (hsymm : ∀ i j, N.jacobianWeight xStar i j = N.jacobianWeight xStar j i)
    (hpos : ∀ {i j}, G.Adj i j → 0 < N.jacobianWeight xStar i j)
    (hzero : ∀ {i j}, ¬ G.Adj i j → N.jacobianWeight xStar i j = 0) :
    SimpleGraph.WeightedGraph V where
  graph := G
  weight := N.jacobianWeight xStar
  weight_symm := hsymm
  weight_pos_of_adj := hpos
  weight_eq_zero_of_not_adj := hzero

/-- Underlying simple graph of `N.toWeightedGraph`. -/
@[simp] theorem toWeightedGraph_graph [DecidableEq V] (xStar : V → ℝ) (G : SimpleGraph V)
    (hsymm : ∀ i j, N.jacobianWeight xStar i j = N.jacobianWeight xStar j i)
    (hpos : ∀ {i j}, G.Adj i j → 0 < N.jacobianWeight xStar i j)
    (hzero : ∀ {i j}, ¬ G.Adj i j → N.jacobianWeight xStar i j = 0) :
    (N.toWeightedGraph xStar G hsymm hpos hzero).graph = G := by
  unfold toWeightedGraph; rfl

/-- Edge-weight function of `N.toWeightedGraph`. -/
theorem toWeightedGraph_weight_def [DecidableEq V] (xStar : V → ℝ) (G : SimpleGraph V)
    (hsymm : ∀ i j, N.jacobianWeight xStar i j = N.jacobianWeight xStar j i)
    (hpos : ∀ {i j}, G.Adj i j → 0 < N.jacobianWeight xStar i j)
    (hzero : ∀ {i j}, ¬ G.Adj i j → N.jacobianWeight xStar i j = 0) :
    (N.toWeightedGraph xStar G hsymm hpos hzero).weight = N.jacobianWeight xStar := by
  unfold toWeightedGraph; rfl

/-- Evaluation of `(N.toWeightedGraph ...).weight` at `(i, j)`. -/
@[simp] theorem toWeightedGraph_weight [DecidableEq V] (xStar : V → ℝ) (G : SimpleGraph V)
    (hsymm : ∀ i j, N.jacobianWeight xStar i j = N.jacobianWeight xStar j i)
    (hpos : ∀ {i j}, G.Adj i j → 0 < N.jacobianWeight xStar i j)
    (hzero : ∀ {i j}, ¬ G.Adj i j → N.jacobianWeight xStar i j = 0) (i j : V) :
    (N.toWeightedGraph xStar G hsymm hpos hzero).weight i j = N.jacobianWeight xStar i j := by
  rw [N.toWeightedGraph_weight_def]

/-- The combinatorial weighted Laplacian of `N.toWeightedGraph` coincides with
`N.jacobianMatrix xStar`. -/
@[simp] theorem toWeightedGraph_laplacian [Fintype V] [DecidableEq V]
    (xStar : V → ℝ) (G : SimpleGraph V)
    (hsymm : ∀ i j, N.jacobianWeight xStar i j = N.jacobianWeight xStar j i)
    (hpos : ∀ {i j}, G.Adj i j → 0 < N.jacobianWeight xStar i j)
    (hzero : ∀ {i j}, ¬ G.Adj i j → N.jacobianWeight xStar i j = 0) :
    (N.toWeightedGraph xStar G hsymm hpos hzero).laplacian = N.jacobianMatrix xStar := by
  rw [SimpleGraph.WeightedGraph.laplacian_def, SimpleGraph.WeightedGraph.weightMatrix_def,
    N.toWeightedGraph_weight_def, N.jacobianMatrix_def]

/-- Under symmetric positive edge Jacobian weights on `G`, `N.jacobianMatrix xStar` is
Hermitian (real symmetric). -/
theorem isHermitian_jacobianMatrix [Fintype V] [DecidableEq V]
    (xStar : V → ℝ) (G : SimpleGraph V)
    (hsymm : ∀ i j, N.jacobianWeight xStar i j = N.jacobianWeight xStar j i)
    (hpos : ∀ {i j}, G.Adj i j → 0 < N.jacobianWeight xStar i j)
    (hzero : ∀ {i j}, ¬ G.Adj i j → N.jacobianWeight xStar i j = 0) :
    (N.jacobianMatrix xStar).IsHermitian := by
  rw [← N.toWeightedGraph_laplacian xStar G hsymm hpos hzero]
  exact (N.toWeightedGraph xStar G hsymm hpos hzero).isHermitian_laplacian

/-- For the linear diffusive network `DiffusiveNetwork.ofWeightedGraph X ω` (`f_{ij}(z) = z`),
the Jacobian matrix at any state `xStar` equals `X.laplacian`. -/
@[simp] theorem ofWeightedGraph_jacobianMatrix [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) (ω xStar : V → ℝ) :
    (ofWeightedGraph X ω).jacobianMatrix xStar = X.laplacian := by
  rw [(ofWeightedGraph X ω).jacobianMatrix_def, SimpleGraph.WeightedGraph.laplacian_def,
    SimpleGraph.WeightedGraph.weightMatrix_def]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · have hcoupl : (ofWeightedGraph X ω).coupling i j = id :=
      funext fun z ↦ ofWeightedGraph_coupling X ω i j z
    simp [hij, hcoupl]

/-- Under symmetric positive edge Jacobian weights on `G`, `N.jacobianMatrix xStar` is positive
semidefinite. -/
theorem posSemidef_jacobianMatrix [Fintype V] [DecidableEq V]
    (xStar : V → ℝ) (G : SimpleGraph V)
    (hsymm : ∀ i j, N.jacobianWeight xStar i j = N.jacobianWeight xStar j i)
    (hpos : ∀ {i j}, G.Adj i j → 0 < N.jacobianWeight xStar i j)
    (hzero : ∀ {i j}, ¬ G.Adj i j → N.jacobianWeight xStar i j = 0) :
    (N.jacobianMatrix xStar).PosSemidef := by
  rw [← N.toWeightedGraph_laplacian xStar G hsymm hpos hzero]
  exact (N.toWeightedGraph xStar G hsymm hpos hzero).posSemidef_laplacian

/-- Every eigenvalue of `N.jacobianMatrix xStar` is nonnegative (`0 ≤ λ_α`). -/
theorem eigenvalues_jacobianMatrix_nonneg [Fintype V] [DecidableEq V]
    (xStar : V → ℝ) (G : SimpleGraph V)
    (hsymm : ∀ i j, N.jacobianWeight xStar i j = N.jacobianWeight xStar j i)
    (hpos : ∀ {i j}, G.Adj i j → 0 < N.jacobianWeight xStar i j)
    (hzero : ∀ {i j}, ¬ G.Adj i j → N.jacobianWeight xStar i j = 0)
    (hJ : (N.jacobianMatrix xStar).IsHermitian) (α : V) :
    0 ≤ hJ.eigenvalues α :=
  Matrix.PosSemidef.eigenvalues_nonneg
    (N.posSemidef_jacobianMatrix xStar G hsymm hpos hzero) α

/-- When `G` is connected, the kernel of `(N.jacobianMatrix xStar).toLin'` has dimension `1`
(spanned by the all-ones vector). -/
theorem finrank_ker_toLin'_jacobianMatrix_eq_one [Fintype V] [DecidableEq V]
    (xStar : V → ℝ) (G : SimpleGraph V)
    (hsymm : ∀ i j, N.jacobianWeight xStar i j = N.jacobianWeight xStar j i)
    (hpos : ∀ {i j}, G.Adj i j → 0 < N.jacobianWeight xStar i j)
    (hzero : ∀ {i j}, ¬ G.Adj i j → N.jacobianWeight xStar i j = 0)
    (hconn : G.Connected) :
    Module.finrank ℝ (LinearMap.ker (N.jacobianMatrix xStar).toLin') = 1 := by
  rw [← N.toWeightedGraph_laplacian xStar G hsymm hpos hzero]
  exact (N.toWeightedGraph xStar G hsymm hpos hzero).finrank_ker_toLin'_laplacian_eq_one hconn

/-- When `G` is connected and `2 ≤ Fintype.card V`, the weighted algebraic connectivity `λ₂` of
`N.toWeightedGraph` is strictly positive (`0 < λ₂`). -/
theorem algebraicConnectivity_toWeightedGraph_pos [Fintype V] [DecidableEq V]
    (xStar : V → ℝ) (G : SimpleGraph V)
    (hsymm : ∀ i j, N.jacobianWeight xStar i j = N.jacobianWeight xStar j i)
    (hpos : ∀ {i j}, G.Adj i j → 0 < N.jacobianWeight xStar i j)
    (hzero : ∀ {i j}, ¬ G.Adj i j → N.jacobianWeight xStar i j = 0)
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < (N.toWeightedGraph xStar G hsymm hpos hzero).algebraicConnectivity :=
  (N.toWeightedGraph xStar G hsymm hpos hzero).algebraicConnectivity_pos hconn hcard

/-- Every nonzero eigenvalue `hJ.eigenvalues α ≠ 0` of `N.jacobianMatrix xStar` is bounded below
by the algebraic connectivity `λ₂` of `N.toWeightedGraph`. -/
theorem algebraicConnectivity_toWeightedGraph_le_eigenvalue [Fintype V] [DecidableEq V]
    (xStar : V → ℝ) (G : SimpleGraph V)
    (hsymm : ∀ i j, N.jacobianWeight xStar i j = N.jacobianWeight xStar j i)
    (hpos : ∀ {i j}, G.Adj i j → 0 < N.jacobianWeight xStar i j)
    (hzero : ∀ {i j}, ¬ G.Adj i j → N.jacobianWeight xStar i j = 0)
    (hJ : (N.jacobianMatrix xStar).IsHermitian) {α : V} (hα : hJ.eigenvalues α ≠ 0) :
    (N.toWeightedGraph xStar G hsymm hpos hzero).algebraicConnectivity ≤ hJ.eigenvalues α := by
  let X := N.toWeightedGraph xStar G hsymm hpos hzero
  have hlap : X.laplacian = N.jacobianMatrix xStar :=
    N.toWeightedGraph_laplacian xStar G hsymm hpos hzero
  have heig_eq : X.isHermitian_laplacian.eigenvalues = hJ.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (by rw [hlap])
  rw [← heig_eq]
  exact X.algebraicConnectivity_le_of_eigenvalue_ne_zero (heig_eq.symm ▸ hα)

end DiffusiveNetwork

/-! ### 3. Biorthogonal Eigenbasis and Forced Modal Linear ODE (Equations (4)–(5)) -/

/-- Any real symmetric (`IsHermitian`) matrix `J : Matrix V V ℝ` admits a self-dual biorthogonal
eigenbasis `(symmEigenvector hJ, symmEigenvector hJ)` with eigenvalues `hJ.eigenvalues`. -/
theorem isBiorthogonalEigenbasis_symm {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsHermitian) :
    IsBiorthogonalEigenbasis J hJ.eigenvalues (symmEigenvector hJ) (symmEigenvector hJ) where
  right_eig α := by
    have hvec : symmEigenvector hJ α = ⇑(hJ.eigenvectorBasis α) :=
      funext fun i ↦ symmEigenvector_def hJ α i
    rw [hvec]
    exact hJ.mulVec_eigenvectorBasis α
  left_eig α := by
    have hvec : symmEigenvector hJ α = ⇑(hJ.eigenvectorBasis α) :=
      funext fun i ↦ symmEigenvector_def hJ α i
    have hsymm : Jᵀ = J := (Matrix.isHermitian_iff_isSymm.mp hJ).eq
    rw [hvec, ← Matrix.mulVec_transpose, hsymm]
    exact hJ.mulVec_eigenvectorBasis α
  biorth α β := by
    have hunit := congrFun (congrFun (Unitary.coe_star_mul_self hJ.eigenvectorUnitary) α) β
    simpa [Matrix.mul_apply, Matrix.star_apply, symmEigenvector_def, Matrix.one_apply] using hunit
  complete i j := by
    have hunit := congrFun (congrFun (Unitary.coe_mul_star_self hJ.eigenvectorUnitary) i) j
    simpa [Matrix.mul_apply, Matrix.star_apply, symmEigenvector_def, Matrix.one_apply] using hunit

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (c * u)) (Real.exp (c * t) * c) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ c * u) (c * 1) t := (hasDerivAt_id t).const_mul c
  rw [mul_one] at hlin
  exact (Real.hasDerivAt_exp (c * t)).comp t hlin

/-- Differentiation of the Duhamel modal coefficient (Equation (5)) verifies the decoupled scalar
linear ODE `ċ_α(t) = -λ_α c_α(t) + v_α · b(t)` (Equation (4)). -/
theorem hasDerivAt_modalCoeff {V : Type*} [Fintype V]
    (lam : ℝ) (v : V → ℝ) {b : V → ℝ → ℝ} (hb : ∀ k, Continuous (b k)) (t : ℝ) :
    HasDerivAt (modalCoeff lam v b) (-lam * modalCoeff lam v b t + ∑ k, v k * b k t) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * ∑ k : V, v k * b k s
  have hg : Continuous g := by fun_prop
  have hint : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 t) (hg.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
      hg.continuousAt
  have hexp : HasDerivAt (fun u ↦ Real.exp (-lam * u)) (Real.exp (-lam * t) * (-lam)) t :=
    hasDerivAt_exp_const_mul (-lam) t
  have hprod : HasDerivAt (modalCoeff lam v b)
      ((Real.exp (-lam * t) * (-lam)) * (∫ s in (0 : ℝ)..t, g s) +
        Real.exp (-lam * t) * g t) t := by
    have heq : modalCoeff lam v b =
        fun u ↦ Real.exp (-lam * u) * ∫ s in (0 : ℝ)..u, g s :=
      funext fun u ↦ modalCoeff_def lam v b u
    rw [heq]
    exact hexp.mul hint
  have hderiv_eq :
      (Real.exp (-lam * t) * (-lam)) * (∫ s in (0 : ℝ)..t, g s) + Real.exp (-lam * t) * g t =
        -lam * modalCoeff lam v b t + ∑ k, v k * b k t := by
    rw [modalCoeff_def]
    dsimp only [g]
    have hexp_cancel : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
      rw [← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero]
    calc
      (Real.exp (-lam * t) * -lam) * (∫ s in (0 : ℝ)..t, g s) +
          Real.exp (-lam * t) * (Real.exp (lam * t) * ∑ k, v k * b k t)
        = -lam * (Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s) +
            (Real.exp (-lam * t) * Real.exp (lam * t)) * ∑ k, v k * b k t := by ring
      _ = -lam * (Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, g s) + ∑ k, v k * b k t := by
            rw [hexp_cancel, one_mul]
  rwa [hderiv_eq] at hprod

/-- Recombining the modal coefficients `δ_j(t) = ∑_α c_α(t) u_{α,j}` solves the forced
linearized system `δ̇ = -𝕁 δ + b` (Equation (2)). -/
theorem hasDerivAt_linearModalResponse {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} {ev : V → ℝ} {u v : V → V → ℝ}
    (hJ : IsBiorthogonalEigenbasis J ev u v) {b : V → ℝ → ℝ} (hb : ∀ k, Continuous (b k))
    (j : V) (t : ℝ) :
    HasDerivAt (linearModalResponse ev u v b j)
      (-((J *ᵥ fun i ↦ linearModalResponse ev u v b i t) j) + b j t) t := by
  have heq : linearModalResponse ev u v b j =
      fun s ↦ ∑ α : V, modalCoeff (ev α) (v α) b s * u α j :=
    funext fun s ↦ linearModalResponse_def ev u v b j s
  rw [heq]
  have hsum : HasDerivAt (fun s ↦ ∑ α : V, modalCoeff (ev α) (v α) b s * u α j)
      (∑ α : V, (-ev α * modalCoeff (ev α) (v α) b t + ∑ k, v α k * b k t) * u α j) t :=
    HasDerivAt.fun_sum fun α _ ↦ (hasDerivAt_modalCoeff (ev α) (v α) hb t).mul_const (u α j)
  have hderiv_eq :
      (∑ α : V, (-ev α * modalCoeff (ev α) (v α) b t + ∑ k, v α k * b k t) * u α j) =
        -((J *ᵥ fun i ↦ linearModalResponse ev u v b i t) j) + b j t := by
    have h1 : (∑ α : V, modalCoeff (ev α) (v α) b t * (ev α * u α j)) =
        (J *ᵥ fun i ↦ linearModalResponse ev u v b i t) j := by
      have heig : ∀ α : V, ev α * u α j = ∑ i : V, J j i * u α i := fun α ↦ by
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
          (congr_fun (hJ.right_eig α) j).symm
      simp_rw [heig, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, linearModalResponse_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      ring
    have h2 : (∑ α : V, (∑ k : V, v α k * b k t) * u α j) = b j t := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hcomp : ∀ k : V, (∑ α : V, v α k * b k t * u α j) =
          (if j = k then 1 else 0) * b k t := fun k ↦ by
        have hmul : (∑ α : V, v α k * b k t * u α j) = (∑ α : V, u α j * v α k) * b k t := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          ring
        rw [hmul, hJ.complete j k]
      simp_rw [hcomp]
      simp
    calc
      (∑ α : V, (-ev α * modalCoeff (ev α) (v α) b t + ∑ k, v α k * b k t) * u α j)
        = -(∑ α : V, modalCoeff (ev α) (v α) b t * (ev α * u α j)) +
            ∑ α : V, (∑ k : V, v α k * b k t) * u α j := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              ring
      _ = -((J *ᵥ fun i ↦ linearModalResponse ev u v b i t) j) + b j t := by rw [h1, h2]
  rwa [hderiv_eq] at hsum

private lemma hasDerivAt_integratingFactor_mode {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} {ev : V → ℝ} {u v : V → V → ℝ}
    (hJ : IsBiorthogonalEigenbasis J ev u v) {b : V → ℝ → ℝ}
    {δ : V → ℝ → ℝ} (hδ : ∀ j t, HasDerivAt (δ j) (-((J *ᵥ fun i ↦ δ i t) j) + b j t) t)
    (α : V) (s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (ev α * r) * ∑ i : V, v α i * δ i r)
      (Real.exp (ev α * s) * ∑ k : V, v α k * b k s) s := by
  have hy : HasDerivAt (fun r ↦ ∑ i : V, v α i * δ i r)
      (∑ i : V, v α i * (-((J *ᵥ fun k ↦ δ k s) i) + b i s)) s :=
    HasDerivAt.fun_sum fun i _ ↦ (hδ i s).const_mul (v α i)
  have hy_eq : (∑ i : V, v α i * (-((J *ᵥ fun k ↦ δ k s) i) + b i s)) =
      -ev α * (∑ i : V, v α i * δ i s) + ∑ k : V, v α k * b k s := by
    have hleft : (∑ i : V, v α i * ((J *ᵥ fun k ↦ δ k s) i)) =
        ev α * ∑ k : V, v α k * δ k s := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hrow : ∀ k : V, (∑ i : V, v α i * (J i k * δ k s)) = ev α * (v α k * δ k s) := by
        intro k
        have hlk : ∑ i : V, v α i * J i k = ev α * v α k := by
          simpa [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] using
            congr_fun (hJ.left_eig α) k
        calc
          (∑ i : V, v α i * (J i k * δ k s))
            = (∑ i : V, v α i * J i k) * δ k s := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                ring
          _ = (ev α * v α k) * δ k s := by rw [hlk]
          _ = ev α * (v α k * δ k s) := by ring
      simp [hrow, ← Finset.mul_sum]
    calc
      (∑ i : V, v α i * (-((J *ᵥ fun k ↦ δ k s) i) + b i s))
        = -(∑ i : V, v α i * ((J *ᵥ fun k ↦ δ k s) i)) + ∑ k : V, v α k * b k s := by
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = -ev α * (∑ i : V, v α i * δ i s) + ∑ k : V, v α k * b k s := by
            rw [hleft]; ring
  rw [hy_eq] at hy
  have hexp : HasDerivAt (fun r ↦ Real.exp (ev α * r)) (Real.exp (ev α * s) * ev α) s :=
    hasDerivAt_exp_const_mul (ev α) s
  have hprod := hexp.mul hy
  have hprod_eq :
      (Real.exp (ev α * s) * ev α) * (∑ i : V, v α i * δ i s) +
        Real.exp (ev α * s) * (-ev α * (∑ i : V, v α i * δ i s) + ∑ k : V, v α k * b k s) =
      Real.exp (ev α * s) * ∑ k : V, v α k * b k s := by
    ring
  rwa [hprod_eq] at hprod

/-- Uniqueness of the zero-initial-value solution to `δ̇ = -𝕁 δ + b` (Equations (2), (4)–(5)):
any differentiable trajectory `δ` with `δ j 0 = 0` and `δ̇ = -𝕁 δ + b` equals
`linearModalResponse ev u v b`. -/
theorem eq_linearModalResponse_of_hasDerivAt {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} {ev : V → ℝ} {u v : V → V → ℝ}
    (hJ : IsBiorthogonalEigenbasis J ev u v) {b : V → ℝ → ℝ} (hb : ∀ k, Continuous (b k))
    {δ : V → ℝ → ℝ} (hδ0 : ∀ j, δ j 0 = 0)
    (hδ : ∀ j t, HasDerivAt (δ j) (-((J *ᵥ fun i ↦ δ i t) j) + b j t) t)
    (j : V) (t : ℝ) :
    δ j t = linearModalResponse ev u v b j t := by
  have hmode : ∀ α : V, (∑ i : V, v α i * δ i t) = modalCoeff (ev α) (v α) b t := by
    intro α
    have hg : Continuous (fun s ↦ Real.exp (ev α * s) * ∑ k : V, v α k * b k s) := by fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_integratingFactor_mode hJ hδ α s) (hg.intervalIntegrable 0 t)
    have h0 : Real.exp (ev α * 0) * ∑ i : V, v α i * δ i 0 = 0 := by simp [hδ0]
    rw [h0, sub_zero] at hint
    rw [modalCoeff_def, hint, ← mul_assoc, ← Real.exp_add,
      show -ev α * t + ev α * t = 0 by ring, Real.exp_zero, one_mul]
  rw [linearModalResponse_def]
  simp_rw [← hmode, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcomp : ∀ i : V, (∑ α : V, v α i * δ i t * u α j) =
      (if j = i then 1 else 0) * δ i t := fun i ↦ by
    have hmul : (∑ α : V, v α i * δ i t * u α j) = (∑ α : V, u α j * v α i) * δ i t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      ring
    rw [hmul, hJ.complete j i]
  simp_rw [hcomp]
  simp

end Papers.arxiv_2009_03824
