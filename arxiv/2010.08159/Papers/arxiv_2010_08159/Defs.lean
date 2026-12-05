module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, Victor M. Calo, "A boundary
   penalization technique to remove outliers from isogeometric analysis on tensor-product
   meshes", arXiv:2010.08159 (v1), https://arxiv.org/abs/2010.08159v1, DOI:
   https://doi.org/10.1016/j.cma.2021.113907. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.FiniteElement.ConstrainedGalerkin
public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Variational, B-Spline, and Boundary-Penalization Definitions

This module defines the continuous variational bilinear forms, exact Dirichlet and Neumann
eigenmodes, canonical uniform open B-spline Galerkin spaces and stiffness/mass matrices,
discrete-correction boundary-penalized bilinear forms in 1D and 2D, multidimensional
Kronecker-product discrete operators, and spectral error and condition-number metrics from
Quanling Deng and Victor M. Calo, *"A boundary penalization technique to remove outliers from
isogeometric analysis on tensor-product meshes"* (`arXiv:2010.08159v1`).

Generalized matrix eigenproblems reuse `FiniteElement.IsGeneralizedEigenpair` and prolongation
condensations reuse `FiniteElement.congruenceMatrix` from
`PaperLib.NumericalAnalysis.FiniteElement.ConstrainedGalerkin`.

## Main declarations

* `Papers.arxiv_2010_08159.energyBilin1D`, `Papers.arxiv_2010_08159.l2Bilin1D`,
  `Papers.arxiv_2010_08159.energyBilin2D`, `Papers.arxiv_2010_08159.l2Bilin2D`:
  one- and two-dimensional $H^1$ energy and $L^2$ inner-product bilinear forms on $[0, 1]^d$.
* `Papers.arxiv_2010_08159.neumannEigenvalue`, `Papers.arxiv_2010_08159.neumannCosineFun`,
  `Papers.arxiv_2010_08159.dirichletEigenvalue2D`,
  `Papers.arxiv_2010_08159.dirichletEigenfun2D`: exact continuous 1D Neumann and 2D Dirichlet
  eigenpairs (complementing `MeasureTheory.dirichletEigenvalue` and
  `MeasureTheory.dirichletSineFun`).
* `Papers.arxiv_2010_08159.uniformOpenKnot`, `Papers.arxiv_2010_08159.igaBasis1D`,
  `Papers.arxiv_2010_08159.igaDirichletBasis1D`, `Papers.arxiv_2010_08159.igaBasis2D`,
  `Papers.arxiv_2010_08159.igaBasis3D`, `Papers.arxiv_2010_08159.galerkinMatrix`:
  uniform open B-spline bases in 1D, 2D, and 3D built on `BSpline.clampedBasis`,
  `BSpline.clampedUniformKnot`, and `BSpline.tensorBasis`, together with Galerkin assembly.
* `Papers.arxiv_2010_08159.dirichletPenaltyOrder`,
  `Papers.arxiv_2010_08159.neumannPenaltyOrder`,
  `Papers.arxiv_2010_08159.boundaryDerivForm`,
  `Papers.arxiv_2010_08159.dirichletPenalizedA`,
  `Papers.arxiv_2010_08159.dirichletPenalizedB`,
  `Papers.arxiv_2010_08159.neumannPenalizedA`,
  `Papers.arxiv_2010_08159.neumannPenalizedB`,
  `Papers.arxiv_2010_08159.dirichletBoundaryPenalizedA2D`,
  `Papers.arxiv_2010_08159.dirichletBoundaryPenalizedB2D`: boundary-penalized bilinear forms.
* `Papers.arxiv_2010_08159.kroneckerStiffness2D`, `Papers.arxiv_2010_08159.kroneckerMass2D`,
  `Papers.arxiv_2010_08159.kroneckerStiffness3D`, `Papers.arxiv_2010_08159.kroneckerMass3D`:
  2D and 3D tensor-product stiffness and mass matrices via Kronecker products.
* `Papers.arxiv_2010_08159.relativeEigenvalueError`,
  `Papers.arxiv_2010_08159.scaledEigenfunctionError1D`,
  `Papers.arxiv_2010_08159.spectralConditionRatio`,
  `Papers.arxiv_2010_08159.conditionReductionRatio`,
  `Papers.arxiv_2010_08159.conditionReductionPercent`: spectral error and condition metrics.

## Source correspondence

* `or4IGArev.tex` (`arXiv:2010.08159v1`):
  * Section 2.
  * Section 3.
  * Section 4.
  * Section 6.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2010_08159/README.md` for notes on the modified
right-hand-side bilinear forms $\tilde b$ and $\hat b$ in  and
.
-/

public section

namespace Papers.arxiv_2010_08159

open scoped Kronecker

/-! ### 1. Continuous Variational Forms and Exact Eigenmodes -/

/-- One-dimensional $H^1$ energy bilinear form $a(w, v) = \int_0^1 w'(x) v'(x)\,dx$ on $[0, 1]$,
using derivatives within $[0, 1]$ so boundary endpoints are well-defined without two-sided junk
values. -/
noncomputable def energyBilin1D (w v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, derivWithin w (Set.Icc 0 1) x * derivWithin v (Set.Icc 0 1) x

theorem energyBilin1D_def (w v : ℝ → ℝ) :
    energyBilin1D w v =
      ∫ x in (0 : ℝ)..1, derivWithin w (Set.Icc 0 1) x * derivWithin v (Set.Icc 0 1) x := by
  rfl

/-- One-dimensional $L^2$ inner-product bilinear form $b(w, v) = \int_0^1 w(x) v(x)\,dx$
on $[0, 1]$. -/
noncomputable def l2Bilin1D (w v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, w x * v x

theorem l2Bilin1D_def (w v : ℝ → ℝ) :
    l2Bilin1D w v = ∫ x in (0 : ℝ)..1, w x * v x := by
  rfl

/-- Two-dimensional $H^1$ energy bilinear form
$a(w, v) = \int_0^1 \int_0^1 (\partial_x w\,\partial_x v + \partial_y w\,\partial_y v)\,dy\,dx$
on $[0, 1]^2$, using partial derivatives within $[0, 1]$. -/
noncomputable def energyBilin2D (w v : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    (derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x *
        derivWithin (fun t ↦ v (t, y)) (Set.Icc 0 1) x +
      derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y *
        derivWithin (fun t ↦ v (x, t)) (Set.Icc 0 1) y)

theorem energyBilin2D_def (w v : ℝ × ℝ → ℝ) :
    energyBilin2D w v =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        (derivWithin (fun t ↦ w (t, y)) (Set.Icc 0 1) x *
            derivWithin (fun t ↦ v (t, y)) (Set.Icc 0 1) x +
          derivWithin (fun t ↦ w (x, t)) (Set.Icc 0 1) y *
            derivWithin (fun t ↦ v (x, t)) (Set.Icc 0 1) y) := by
  rfl

/-- Two-dimensional $L^2$ inner-product bilinear form
$b(w, v) = \int_0^1 \int_0^1 w(x, y) v(x, y)\,dy\,dx$ on $[0, 1]^2$. -/
noncomputable def l2Bilin2D (w v : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, w (x, y) * v (x, y)

theorem l2Bilin2D_def (w v : ℝ × ℝ → ℝ) :
    l2Bilin2D w v = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, w (x, y) * v (x, y) := by
  rfl

/-- Exact 1D Neumann Laplacian eigenvalue $\lambda_j = j^2 \pi^2$ on $[0, 1]$ for $j \in \mathbb{N}$
(including the zero mode $j = 0$). -/
noncomputable def neumannEigenvalue (j : ℕ) : ℝ :=
  ((j : ℝ) * Real.pi) ^ 2

theorem neumannEigenvalue_def (j : ℕ) :
    neumannEigenvalue j = ((j : ℝ) * Real.pi) ^ 2 := by
  rfl

/-- Normalized exact 1D Neumann Laplacian eigenfunction on $[0, 1]$: constant $1$ for $j = 0$
and $\sqrt{2} \cos(j \pi x)$ for $j \ge 1$. -/
noncomputable def neumannCosineFun (j : ℕ) (x : ℝ) : ℝ :=
  if j = 0 then 1 else Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * x)

theorem neumannCosineFun_def (j : ℕ) :
    neumannCosineFun j =
      fun x ↦ if j = 0 then 1 else Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * x) := by
  rfl

@[simp, grind =]
theorem neumannCosineFun_apply (j : ℕ) (x : ℝ) :
    neumannCosineFun j x =
      if j = 0 then 1 else Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * x) := by
  rfl

/-- Exact 2D homogeneous-Dirichlet Laplacian eigenvalue
$\lambda_{j+1, k+1} = ((j + 1)^2 + (k + 1)^2) \pi^2$ on $[0, 1]^2$ (0-indexed in $j, k$). -/
noncomputable def dirichletEigenvalue2D (j k : ℕ) : ℝ :=
  (((j + 1) ^ 2 + (k + 1) ^ 2 : ℕ) : ℝ) * Real.pi ^ 2

theorem dirichletEigenvalue2D_def (j k : ℕ) :
    dirichletEigenvalue2D j k = (((j + 1) ^ 2 + (k + 1) ^ 2 : ℕ) : ℝ) * Real.pi ^ 2 := by
  rfl

/-- Normalized exact 2D homogeneous-Dirichlet Laplacian eigenfunction
$u_{j+1, k+1}(x, y) = 2 \sin((j + 1) \pi x) \sin((k + 1) \pi y)$ on $[0, 1]^2$. -/
noncomputable def dirichletEigenfun2D (j k : ℕ) (xy : ℝ × ℝ) : ℝ :=
  2 * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * xy.1) *
    Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * xy.2)

theorem dirichletEigenfun2D_def (j k : ℕ) :
    dirichletEigenfun2D j k = fun xy ↦
      2 * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * xy.1) *
        Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * xy.2) := by
  rfl

@[simp, grind =]
theorem dirichletEigenfun2D_apply (j k : ℕ) (xy : ℝ × ℝ) :
    dirichletEigenfun2D j k xy =
      2 * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * xy.1) *
        Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * xy.2) := by
  rfl

/-! ### 2. Uniform Open B-Spline Bases and Galerkin Matrices -/

/-- Uniform open (clamped) knot sequence on $[0, 1]$ with $N$ uniform mesh elements and polynomial
degree $p$, reusing `BSpline.clampedUniformKnot`. -/
noncomputable def uniformOpenKnot (N p : ℕ) : ℕ → ℝ :=
  BSpline.clampedUniformKnot (N + p - 1) p 0 1

theorem uniformOpenKnot_def (N p : ℕ) :
    uniformOpenKnot N p = BSpline.clampedUniformKnot (N + p - 1) p 0 1 := by
  rfl

@[simp, grind =]
theorem uniformOpenKnot_apply (N p j : ℕ) :
    uniformOpenKnot N p j = BSpline.clampedUniformKnot (N + p - 1) p 0 1 j := by
  rfl

/-- Full one-dimensional $C^{p-1}$ B-spline basis $\{\theta_p^j\}_{j=0}^{N+p-1}$ of degree $p$ on a
uniform $N$-element partition of $[0, 1]$, used directly for Neumann boundary conditions. -/
noncomputable def igaBasis1D (N p : ℕ) (j : Fin (N + p)) : ℝ → ℝ :=
  BSpline.clampedBasis (uniformOpenKnot N p) p (N + p - 1) j.1

theorem igaBasis1D_def (N p : ℕ) (j : Fin (N + p)) :
    igaBasis1D N p j = BSpline.clampedBasis (uniformOpenKnot N p) p (N + p - 1) j.1 := by
  rfl

@[simp, grind =]
theorem igaBasis1D_apply (N p : ℕ) (j : Fin (N + p)) (x : ℝ) :
    igaBasis1D N p j x = BSpline.clampedBasis (uniformOpenKnot N p) p (N + p - 1) j.1 x := by
  rfl

/-- Homogeneous-Dirichlet one-dimensional $C^{p-1}$ B-spline basis obtained by removing the first
and last boundary-interpolating splines, leaving $N + p - 2$ active basis functions. -/
noncomputable def igaDirichletBasis1D (N p : ℕ) (j : Fin (N + p - 2)) : ℝ → ℝ :=
  BSpline.clampedBasis (uniformOpenKnot N p) p (N + p - 1) (j.1 + 1)

theorem igaDirichletBasis1D_def (N p : ℕ) (j : Fin (N + p - 2)) :
    igaDirichletBasis1D N p j =
      BSpline.clampedBasis (uniformOpenKnot N p) p (N + p - 1) (j.1 + 1) := by
  rfl

@[simp, grind =]
theorem igaDirichletBasis1D_apply (N p : ℕ) (j : Fin (N + p - 2)) (x : ℝ) :
    igaDirichletBasis1D N p j x =
      BSpline.clampedBasis (uniformOpenKnot N p) p (N + p - 1) (j.1 + 1) x := by
  rfl

/-- Linear combination $\sum_j U_j \Phi_j$ in a finite basis $\Phi$. -/
noncomputable def basisExpansion {ι Ω : Type*} [Fintype ι]
    (Φ : ι → Ω → ℝ) (U : ι → ℝ) (x : Ω) : ℝ :=
  ∑ j : ι, U j * Φ j x

theorem basisExpansion_def {ι Ω : Type*} [Fintype ι] (Φ : ι → Ω → ℝ) (U : ι → ℝ) :
    basisExpansion Φ U = fun x ↦ ∑ j : ι, U j * Φ j x := by
  rfl

@[simp, grind =]
theorem basisExpansion_apply {ι Ω : Type*} [Fintype ι] (Φ : ι → Ω → ℝ) (U : ι → ℝ) (x : Ω) :
    basisExpansion Φ U x = ∑ j : ι, U j * Φ j x := by
  rfl

/-- Finite-dimensional approximation subspace $V^h_p = \mathrm{span}\{\Phi_j\}$ generated by an
indexed family of basis functions $\Phi$. -/
def approxSubspace {ι Ω : Type*} (Φ : ι → Ω → ℝ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (Set.range Φ)

theorem approxSubspace_def {ι Ω : Type*} (Φ : ι → Ω → ℝ) :
    approxSubspace Φ = Submodule.span ℝ (Set.range Φ) := by
  rfl

/-- Two-dimensional tensor-product basis $\Phi_x^{j_x}(x)\,\Phi_y^{j_y}(y)$ built via
`BSpline.tensorBasis`. -/
noncomputable def igaBasis2D {ιx ιy : Type*} (bx : ιx → ℝ → ℝ) (by_ : ιy → ℝ → ℝ) :
    ιx × ιy → ℝ × ℝ → ℝ :=
  BSpline.tensorBasis bx by_

theorem igaBasis2D_def {ιx ιy : Type*} (bx : ιx → ℝ → ℝ) (by_ : ιy → ℝ → ℝ) :
    igaBasis2D bx by_ = BSpline.tensorBasis bx by_ := by
  rfl

@[simp, grind =]
theorem igaBasis2D_apply {ιx ιy : Type*} (bx : ιx → ℝ → ℝ) (by_ : ιy → ℝ → ℝ)
    (j : ιx × ιy) (x : ℝ × ℝ) :
    igaBasis2D bx by_ j x = bx j.1 x.1 * by_ j.2 x.2 := by
  rfl

/-- Three-dimensional tensor-product basis
$\Phi_x^{j_x}(x)\,\Phi_y^{j_y}(y)\,\Phi_z^{j_z}(z)$ built via nested `BSpline.tensorBasis`. -/
noncomputable def igaBasis3D {ιx ιy ιz : Type*}
    (bx : ιx → ℝ → ℝ) (by_ : ιy → ℝ → ℝ) (bz : ιz → ℝ → ℝ) :
    (ιx × ιy) × ιz → (ℝ × ℝ) × ℝ → ℝ :=
  BSpline.tensorBasis (BSpline.tensorBasis bx by_) bz

theorem igaBasis3D_def {ιx ιy ιz : Type*}
    (bx : ιx → ℝ → ℝ) (by_ : ιy → ℝ → ℝ) (bz : ιz → ℝ → ℝ) :
    igaBasis3D bx by_ bz = BSpline.tensorBasis (BSpline.tensorBasis bx by_) bz := by
  rfl

@[simp, grind =]
theorem igaBasis3D_apply {ιx ιy ιz : Type*}
    (bx : ιx → ℝ → ℝ) (by_ : ιy → ℝ → ℝ) (bz : ιz → ℝ → ℝ)
    (j : (ιx × ιy) × ιz) (x : (ℝ × ℝ) × ℝ) :
    igaBasis3D bx by_ bz j x = bx j.1.1 x.1.1 * by_ j.1.2 x.1.2 * bz j.2 x.2 := by
  rfl

/-- Galerkin matrix $A_{k, l} = \mathcal{B}(\Phi_k, \Phi_l)$ associated to a bilinear functional
$\mathcal{B}$ and basis $\Phi$. -/
def galerkinMatrix {ι Ω : Type*} (bilin : (Ω → ℝ) → (Ω → ℝ) → ℝ) (Φ : ι → Ω → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun k l ↦ bilin (Φ k) (Φ l)

theorem galerkinMatrix_def {ι Ω : Type*} (bilin : (Ω → ℝ) → (Ω → ℝ) → ℝ) (Φ : ι → Ω → ℝ) :
    galerkinMatrix bilin Φ = Matrix.of fun k l ↦ bilin (Φ k) (Φ l) := by
  rfl

@[simp, grind =]
theorem galerkinMatrix_apply {ι Ω : Type*} (bilin : (Ω → ℝ) → (Ω → ℝ) → ℝ) (Φ : ι → Ω → ℝ)
    (k l : ι) :
    galerkinMatrix bilin Φ k l = bilin (Φ k) (Φ l) := by
  rfl

/-- Standard 1D homogeneous-Dirichlet IGA stiffness matrix
$K_{k, l} = a(\theta_p^k, \theta_p^l)$. -/
noncomputable def igaDirichletStiffness1D (N p : ℕ) :
    Matrix (Fin (N + p - 2)) (Fin (N + p - 2)) ℝ :=
  galerkinMatrix energyBilin1D (igaDirichletBasis1D N p)

theorem igaDirichletStiffness1D_def (N p : ℕ) :
    igaDirichletStiffness1D N p = galerkinMatrix energyBilin1D (igaDirichletBasis1D N p) := by
  rfl

@[simp, grind =]
theorem igaDirichletStiffness1D_apply (N p : ℕ) (k l : Fin (N + p - 2)) :
    igaDirichletStiffness1D N p k l =
      energyBilin1D (igaDirichletBasis1D N p k) (igaDirichletBasis1D N p l) := by
  rfl

/-- Standard 1D homogeneous-Dirichlet IGA mass matrix $M_{k, l} = b(\theta_p^k, \theta_p^l)$. -/
noncomputable def igaDirichletMass1D (N p : ℕ) :
    Matrix (Fin (N + p - 2)) (Fin (N + p - 2)) ℝ :=
  galerkinMatrix l2Bilin1D (igaDirichletBasis1D N p)

theorem igaDirichletMass1D_def (N p : ℕ) :
    igaDirichletMass1D N p = galerkinMatrix l2Bilin1D (igaDirichletBasis1D N p) := by
  rfl

@[simp, grind =]
theorem igaDirichletMass1D_apply (N p : ℕ) (k l : Fin (N + p - 2)) :
    igaDirichletMass1D N p k l =
      l2Bilin1D (igaDirichletBasis1D N p k) (igaDirichletBasis1D N p l) := by
  rfl

/-- Standard 1D Neumann IGA stiffness matrix $K_{k, l} = a(\theta_p^k, \theta_p^l)$. -/
noncomputable def igaNeumannStiffness1D (N p : ℕ) :
    Matrix (Fin (N + p)) (Fin (N + p)) ℝ :=
  galerkinMatrix energyBilin1D (igaBasis1D N p)

theorem igaNeumannStiffness1D_def (N p : ℕ) :
    igaNeumannStiffness1D N p = galerkinMatrix energyBilin1D (igaBasis1D N p) := by
  rfl

@[simp, grind =]
theorem igaNeumannStiffness1D_apply (N p : ℕ) (k l : Fin (N + p)) :
    igaNeumannStiffness1D N p k l =
      energyBilin1D (igaBasis1D N p k) (igaBasis1D N p l) := by
  rfl

/-- Standard 1D Neumann IGA mass matrix $M_{k, l} = b(\theta_p^k, \theta_p^l)$. -/
noncomputable def igaNeumannMass1D (N p : ℕ) :
    Matrix (Fin (N + p)) (Fin (N + p)) ℝ :=
  galerkinMatrix l2Bilin1D (igaBasis1D N p)

theorem igaNeumannMass1D_def (N p : ℕ) :
    igaNeumannMass1D N p = galerkinMatrix l2Bilin1D (igaBasis1D N p) := by
  rfl

@[simp, grind =]
theorem igaNeumannMass1D_apply (N p : ℕ) (k l : Fin (N + p)) :
    igaNeumannMass1D N p k l =
      l2Bilin1D (igaBasis1D N p k) (igaBasis1D N p l) := by
  rfl

/-! ### 3. Boundary-Penalized Bilinear Forms and Kronecker-Product Discretizations -/

/-- Number of Dirichlet boundary penalty terms $\alpha(p) = \lfloor (p - 1) / 2 \rfloor$. -/
def dirichletPenaltyOrder (p : ℕ) : ℕ :=
  (p - 1) / 2

theorem dirichletPenaltyOrder_def (p : ℕ) : dirichletPenaltyOrder p = (p - 1) / 2 := by
  rfl

/-- Number of Neumann boundary penalty terms $\beta(p) = \lfloor p / 2 \rfloor$. -/
def neumannPenaltyOrder (p : ℕ) : ℕ :=
  p / 2

theorem neumannPenaltyOrder_def (p : ℕ) : neumannPenaltyOrder p = p / 2 := by
  rfl

/-- Boundary $k$-th derivative bilinear form
$s^{(k)}(w, v) = w^{(k)}(0)\,v^{(k)}(0) + w^{(k)}(1)\,v^{(k)}(1)$, evaluated via iterated
derivatives within $[0, 1]$. -/
noncomputable def boundaryDerivForm (k : ℕ) (w v : ℝ → ℝ) : ℝ :=
  iteratedDerivWithin k w (Set.Icc 0 1) 0 * iteratedDerivWithin k v (Set.Icc 0 1) 0 +
    iteratedDerivWithin k w (Set.Icc 0 1) 1 * iteratedDerivWithin k v (Set.Icc 0 1) 1

theorem boundaryDerivForm_def (k : ℕ) (w v : ℝ → ℝ) :
    boundaryDerivForm k w v =
      iteratedDerivWithin k w (Set.Icc 0 1) 0 * iteratedDerivWithin k v (Set.Icc 0 1) 0 +
        iteratedDerivWithin k w (Set.Icc 0 1) 1 * iteratedDerivWithin k v (Set.Icc 0 1) 1 := by
  rfl

/-- Discretely corrected 1D Dirichlet stiffness bilinear form
$\tilde a(w, v) = \int_0^1 w' v'\,dx + \sum_{\ell=1}^{\alpha} \eta_{a,\ell} \pi^2 h^{6\ell-3}
s^{(2\ell)}(w, v)$. -/
noncomputable def dirichletPenalizedA (p : ℕ) (h : ℝ) (ηa : ℕ → ℝ) (w v : ℝ → ℝ) : ℝ :=
  energyBilin1D w v +
    ∑ l ∈ Finset.Icc 1 (dirichletPenaltyOrder p),
      ηa l * Real.pi ^ 2 * h ^ (6 * l - 3) * boundaryDerivForm (2 * l) w v

theorem dirichletPenalizedA_def (p : ℕ) (h : ℝ) (ηa : ℕ → ℝ) (w v : ℝ → ℝ) :
    dirichletPenalizedA p h ηa w v =
      energyBilin1D w v +
        ∑ l ∈ Finset.Icc 1 (dirichletPenaltyOrder p),
          ηa l * Real.pi ^ 2 * h ^ (6 * l - 3) * boundaryDerivForm (2 * l) w v := by
  rfl

/-- Discretely corrected 1D Dirichlet mass bilinear form
$\tilde b(w, v) = \int_0^1 w v\,dx + \sum_{\ell=1}^{\alpha} \eta_{b,\ell} h^{6\ell-1}
s^{(2\ell)}(w, v)$. -/
noncomputable def dirichletPenalizedB (p : ℕ) (h : ℝ) (ηb : ℕ → ℝ) (w v : ℝ → ℝ) : ℝ :=
  l2Bilin1D w v +
    ∑ l ∈ Finset.Icc 1 (dirichletPenaltyOrder p),
      ηb l * h ^ (6 * l - 1) * boundaryDerivForm (2 * l) w v

theorem dirichletPenalizedB_def (p : ℕ) (h : ℝ) (ηb : ℕ → ℝ) (w v : ℝ → ℝ) :
    dirichletPenalizedB p h ηb w v =
      l2Bilin1D w v +
        ∑ l ∈ Finset.Icc 1 (dirichletPenaltyOrder p),
          ηb l * h ^ (6 * l - 1) * boundaryDerivForm (2 * l) w v := by
  rfl

/-- 1D boundary-penalized Dirichlet stiffness matrix $\tilde K^{1D}$. -/
noncomputable def dcIgaDirichletK1D (N p : ℕ) (ηa : ℕ → ℝ) :
    Matrix (Fin (N + p - 2)) (Fin (N + p - 2)) ℝ :=
  galerkinMatrix (dirichletPenalizedA p (1 / (N : ℝ)) ηa) (igaDirichletBasis1D N p)

theorem dcIgaDirichletK1D_def (N p : ℕ) (ηa : ℕ → ℝ) :
    dcIgaDirichletK1D N p ηa =
      galerkinMatrix (dirichletPenalizedA p (1 / (N : ℝ)) ηa) (igaDirichletBasis1D N p) := by
  rfl

/-- 1D boundary-penalized Dirichlet mass matrix $\tilde M^{1D}$. -/
noncomputable def dcIgaDirichletM1D (N p : ℕ) (ηb : ℕ → ℝ) :
    Matrix (Fin (N + p - 2)) (Fin (N + p - 2)) ℝ :=
  galerkinMatrix (dirichletPenalizedB p (1 / (N : ℝ)) ηb) (igaDirichletBasis1D N p)

theorem dcIgaDirichletM1D_def (N p : ℕ) (ηb : ℕ → ℝ) :
    dcIgaDirichletM1D N p ηb =
      galerkinMatrix (dirichletPenalizedB p (1 / (N : ℝ)) ηb) (igaDirichletBasis1D N p) := by
  rfl

/-- Discretely corrected 1D Neumann stiffness bilinear form
$\hat a(w, v) = \int_0^1 w' v'\,dx + \sum_{\ell=1}^{\beta} \hat\eta_{a,\ell} \pi^2 h^{6\ell-5}
s^{(2\ell-1)}(w, v)$. -/
noncomputable def neumannPenalizedA (p : ℕ) (h : ℝ) (ηa : ℕ → ℝ) (w v : ℝ → ℝ) : ℝ :=
  energyBilin1D w v +
    ∑ l ∈ Finset.Icc 1 (neumannPenaltyOrder p),
      ηa l * Real.pi ^ 2 * h ^ (6 * l - 5) * boundaryDerivForm (2 * l - 1) w v

theorem neumannPenalizedA_def (p : ℕ) (h : ℝ) (ηa : ℕ → ℝ) (w v : ℝ → ℝ) :
    neumannPenalizedA p h ηa w v =
      energyBilin1D w v +
        ∑ l ∈ Finset.Icc 1 (neumannPenaltyOrder p),
          ηa l * Real.pi ^ 2 * h ^ (6 * l - 5) * boundaryDerivForm (2 * l - 1) w v := by
  rfl

/-- Discretely corrected 1D Neumann mass bilinear form
$\hat b(w, v) = \int_0^1 w v\,dx + \sum_{\ell=1}^{\beta} \hat\eta_{b,\ell} h^{6\ell-3}
s^{(2\ell-1)}(w, v)$. -/
noncomputable def neumannPenalizedB (p : ℕ) (h : ℝ) (ηb : ℕ → ℝ) (w v : ℝ → ℝ) : ℝ :=
  l2Bilin1D w v +
    ∑ l ∈ Finset.Icc 1 (neumannPenaltyOrder p),
      ηb l * h ^ (6 * l - 3) * boundaryDerivForm (2 * l - 1) w v

theorem neumannPenalizedB_def (p : ℕ) (h : ℝ) (ηb : ℕ → ℝ) (w v : ℝ → ℝ) :
    neumannPenalizedB p h ηb w v =
      l2Bilin1D w v +
        ∑ l ∈ Finset.Icc 1 (neumannPenaltyOrder p),
          ηb l * h ^ (6 * l - 3) * boundaryDerivForm (2 * l - 1) w v := by
  rfl

/-- 1D boundary-penalized Neumann stiffness matrix $\hat K^{1D}$. -/
noncomputable def dcIgaNeumannK1D (N p : ℕ) (ηa : ℕ → ℝ) :
    Matrix (Fin (N + p)) (Fin (N + p)) ℝ :=
  galerkinMatrix (neumannPenalizedA p (1 / (N : ℝ)) ηa) (igaBasis1D N p)

theorem dcIgaNeumannK1D_def (N p : ℕ) (ηa : ℕ → ℝ) :
    dcIgaNeumannK1D N p ηa =
      galerkinMatrix (neumannPenalizedA p (1 / (N : ℝ)) ηa) (igaBasis1D N p) := by
  rfl

/-- 1D boundary-penalized Neumann mass matrix $\hat M^{1D}$. -/
noncomputable def dcIgaNeumannM1D (N p : ℕ) (ηb : ℕ → ℝ) :
    Matrix (Fin (N + p)) (Fin (N + p)) ℝ :=
  galerkinMatrix (neumannPenalizedB p (1 / (N : ℝ)) ηb) (igaBasis1D N p)

theorem dcIgaNeumannM1D_def (N p : ℕ) (ηb : ℕ → ℝ) :
    dcIgaNeumannM1D N p ηb =
      galerkinMatrix (neumannPenalizedB p (1 / (N : ℝ)) ηb) (igaBasis1D N p) := by
  rfl

/-- Iterated 2D Laplacian $\Delta^\ell u$ on $[0, 1]^2$, computed via second partial derivatives
within $[0, 1]$ along each coordinate axis. -/
noncomputable def iteratedLaplacian2D : ℕ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | 0, u => u
  | l + 1, u => fun xy ↦
      iteratedDerivWithin 2 (fun t ↦ iteratedLaplacian2D l u (t, xy.2)) (Set.Icc 0 1) xy.1 +
        iteratedDerivWithin 2 (fun t ↦ iteratedLaplacian2D l u (xy.1, t)) (Set.Icc 0 1) xy.2

@[simp, grind =]
theorem iteratedLaplacian2D_zero (u : ℝ × ℝ → ℝ) :
    iteratedLaplacian2D 0 u = u := by
  rfl

theorem iteratedLaplacian2D_succ (l : ℕ) (u : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) :
    iteratedLaplacian2D (l + 1) u xy =
      iteratedDerivWithin 2 (fun t ↦ iteratedLaplacian2D l u (t, xy.2)) (Set.Icc 0 1) xy.1 +
        iteratedDerivWithin 2 (fun t ↦ iteratedLaplacian2D l u (xy.1, t)) (Set.Icc 0 1) xy.2 := by
  rfl

/-- Boundary $L^2(\partial\Omega)$ inner-product form on the four edges of $\Omega = [0, 1]^2$. -/
noncomputable def boundaryL2Form2D (f g : ℝ × ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (f (x, 0) * g (x, 0) + f (x, 1) * g (x, 1))) +
    ∫ y in (0 : ℝ)..1, (f (0, y) * g (0, y) + f (1, y) * g (1, y))

theorem boundaryL2Form2D_def (f g : ℝ × ℝ → ℝ) :
    boundaryL2Form2D f g =
      (∫ x in (0 : ℝ)..1, (f (x, 0) * g (x, 0) + f (x, 1) * g (x, 1))) +
        ∫ y in (0 : ℝ)..1, (f (0, y) * g (0, y) + f (1, y) * g (1, y)) := by
  rfl

/-- Alternative 2D boundary-Laplacian penalty form
$s^{(2\ell)}_{\partial\Omega}(w, v) = (\Delta^\ell w, \Delta^\ell v)_{\partial\Omega}$ on
$[0, 1]^2$. -/
noncomputable def boundaryLaplacianForm2D (l : ℕ) (w v : ℝ × ℝ → ℝ) : ℝ :=
  boundaryL2Form2D (iteratedLaplacian2D l w) (iteratedLaplacian2D l v)

theorem boundaryLaplacianForm2D_def (l : ℕ) (w v : ℝ × ℝ → ℝ) :
    boundaryLaplacianForm2D l w v =
      boundaryL2Form2D (iteratedLaplacian2D l w) (iteratedLaplacian2D l v) := by
  rfl

/-- Alternative 2D boundary-Laplacian penalized stiffness bilinear form on $[0, 1]^2$. -/
noncomputable def dirichletBoundaryPenalizedA2D
    (p : ℕ) (h : ℝ) (ηa : ℕ → ℝ) (w v : ℝ × ℝ → ℝ) : ℝ :=
  energyBilin2D w v +
    ∑ l ∈ Finset.Icc 1 (dirichletPenaltyOrder p),
      ηa l * Real.pi ^ 2 * h ^ (6 * l - 3) * boundaryLaplacianForm2D l w v

theorem dirichletBoundaryPenalizedA2D_def
    (p : ℕ) (h : ℝ) (ηa : ℕ → ℝ) (w v : ℝ × ℝ → ℝ) :
    dirichletBoundaryPenalizedA2D p h ηa w v =
      energyBilin2D w v +
        ∑ l ∈ Finset.Icc 1 (dirichletPenaltyOrder p),
          ηa l * Real.pi ^ 2 * h ^ (6 * l - 3) * boundaryLaplacianForm2D l w v := by
  rfl

/-- Alternative 2D boundary-Laplacian penalized mass bilinear form on $[0, 1]^2$. -/
noncomputable def dirichletBoundaryPenalizedB2D
    (p : ℕ) (h : ℝ) (ηb : ℕ → ℝ) (w v : ℝ × ℝ → ℝ) : ℝ :=
  l2Bilin2D w v +
    ∑ l ∈ Finset.Icc 1 (dirichletPenaltyOrder p),
      ηb l * h ^ (6 * l - 1) * boundaryLaplacianForm2D l w v

theorem dirichletBoundaryPenalizedB2D_def
    (p : ℕ) (h : ℝ) (ηb : ℕ → ℝ) (w v : ℝ × ℝ → ℝ) :
    dirichletBoundaryPenalizedB2D p h ηb w v =
      l2Bilin2D w v +
        ∑ l ∈ Finset.Icc 1 (dirichletPenaltyOrder p),
          ηb l * h ^ (6 * l - 1) * boundaryLaplacianForm2D l w v := by
  rfl

/-- 2D tensor-product stiffness matrix
$\tilde K^{1D}_x \otimes \tilde M^{1D}_y + \tilde M^{1D}_x \otimes \tilde K^{1D}_y$. -/
noncomputable def kroneckerStiffness2D {ιx ιy : Type*}
    (Kx Mx : Matrix ιx ιx ℝ) (Ky My : Matrix ιy ιy ℝ) :
    Matrix (ιx × ιy) (ιx × ιy) ℝ :=
  Kx ⊗ₖ My + Mx ⊗ₖ Ky

theorem kroneckerStiffness2D_def {ιx ιy : Type*}
    (Kx Mx : Matrix ιx ιx ℝ) (Ky My : Matrix ιy ιy ℝ) :
    kroneckerStiffness2D Kx Mx Ky My = Kx ⊗ₖ My + Mx ⊗ₖ Ky := by
  rfl

/-- 2D tensor-product mass matrix $\tilde M^{1D}_x \otimes \tilde M^{1D}_y$. -/
noncomputable def kroneckerMass2D {ιx ιy : Type*}
    (Mx : Matrix ιx ιx ℝ) (My : Matrix ιy ιy ℝ) :
    Matrix (ιx × ιy) (ιx × ιy) ℝ :=
  Mx ⊗ₖ My

theorem kroneckerMass2D_def {ιx ιy : Type*} (Mx : Matrix ιx ιx ℝ) (My : Matrix ιy ιy ℝ) :
    kroneckerMass2D Mx My = Mx ⊗ₖ My := by
  rfl

/-- 3D tensor-product stiffness matrix
$\tilde K_x \otimes \tilde M_y \otimes \tilde M_z + \tilde M_x \otimes \tilde K_y \otimes \tilde M_z
+ \tilde M_x \otimes \tilde M_y \otimes \tilde K_z$. -/
noncomputable def kroneckerStiffness3D {ιx ιy ιz : Type*}
    (Kx Mx : Matrix ιx ιx ℝ) (Ky My : Matrix ιy ιy ℝ) (Kz Mz : Matrix ιz ιz ℝ) :
    Matrix ((ιx × ιy) × ιz) ((ιx × ιy) × ιz) ℝ :=
  Kx ⊗ₖ My ⊗ₖ Mz + Mx ⊗ₖ Ky ⊗ₖ Mz + Mx ⊗ₖ My ⊗ₖ Kz

theorem kroneckerStiffness3D_def {ιx ιy ιz : Type*}
    (Kx Mx : Matrix ιx ιx ℝ) (Ky My : Matrix ιy ιy ℝ) (Kz Mz : Matrix ιz ιz ℝ) :
    kroneckerStiffness3D Kx Mx Ky My Kz Mz =
      Kx ⊗ₖ My ⊗ₖ Mz + Mx ⊗ₖ Ky ⊗ₖ Mz + Mx ⊗ₖ My ⊗ₖ Kz := by
  rfl

/-- 3D tensor-product mass matrix $\tilde M_x \otimes \tilde M_y \otimes \tilde M_z$. -/
noncomputable def kroneckerMass3D {ιx ιy ιz : Type*}
    (Mx : Matrix ιx ιx ℝ) (My : Matrix ιy ιy ℝ) (Mz : Matrix ιz ιz ℝ) :
    Matrix ((ιx × ιy) × ιz) ((ιx × ιy) × ιz) ℝ :=
  Mx ⊗ₖ My ⊗ₖ Mz

theorem kroneckerMass3D_def {ιx ιy ιz : Type*}
    (Mx : Matrix ιx ιx ℝ) (My : Matrix ιy ιy ℝ) (Mz : Matrix ιz ιz ℝ) :
    kroneckerMass3D Mx My Mz = Mx ⊗ₖ My ⊗ₖ Mz := by
  rfl

/-- Outer-product vector $(u \otimes v)_{(i, j)} = u_i v_j$ for 2D Kronecker eigenmodes. -/
noncomputable def outerVec2D {ιx ιy : Type*} (u : ιx → ℝ) (v : ιy → ℝ) : ιx × ιy → ℝ :=
  fun ij ↦ u ij.1 * v ij.2

theorem outerVec2D_def {ιx ιy : Type*} (u : ιx → ℝ) (v : ιy → ℝ) :
    outerVec2D u v = fun ij ↦ u ij.1 * v ij.2 := by
  rfl

@[simp, grind =]
theorem outerVec2D_apply {ιx ιy : Type*} (u : ιx → ℝ) (v : ιy → ℝ) (ij : ιx × ιy) :
    outerVec2D u v ij = u ij.1 * v ij.2 := by
  rfl

/-- Outer-product vector $(u \otimes v \otimes w)_{((i, j), k)} = u_i v_j w_k$ for 3D Kronecker
eigenmodes. -/
noncomputable def outerVec3D {ιx ιy ιz : Type*} (u : ιx → ℝ) (v : ιy → ℝ) (w : ιz → ℝ) :
    (ιx × ιy) × ιz → ℝ :=
  fun ijk ↦ u ijk.1.1 * v ijk.1.2 * w ijk.2

theorem outerVec3D_def {ιx ιy ιz : Type*} (u : ιx → ℝ) (v : ιy → ℝ) (w : ιz → ℝ) :
    outerVec3D u v w = fun ijk ↦ u ijk.1.1 * v ijk.1.2 * w ijk.2 := by
  rfl

@[simp, grind =]
theorem outerVec3D_apply {ιx ιy ιz : Type*} (u : ιx → ℝ) (v : ιy → ℝ) (w : ιz → ℝ)
    (ijk : (ιx × ιy) × ιz) :
    outerVec3D u v w ijk = u ijk.1.1 * v ijk.1.2 * w ijk.2 := by
  rfl

/-! ### 4. Spectral Error Metrics and Condition-Number Reduction Ratios -/

/-- Relative eigenvalue error $e_{\lambda} = (\lambda^h - \lambda) / \lambda$. -/
noncomputable def relativeEigenvalueError (lamH lamExact : ℝ) : ℝ :=
  (lamH - lamExact) / lamExact

theorem relativeEigenvalueError_def (lamH lamExact : ℝ) :
    relativeEigenvalueError lamH lamExact = (lamH - lamExact) / lamExact := by
  rfl

/-- Scaled 1D eigenfunction error in the $H^1$ energy seminorm
$e_u = |u - u^h|_{1, \Omega} / \lambda$. -/
noncomputable def scaledEigenfunctionError1D (u uh : ℝ → ℝ) (lamExact : ℝ) : ℝ :=
  Real.sqrt (energyBilin1D (u - uh) (u - uh)) / lamExact

theorem scaledEigenfunctionError1D_def (u uh : ℝ → ℝ) (lamExact : ℝ) :
    scaledEigenfunctionError1D u uh lamExact =
      Real.sqrt (energyBilin1D (u - uh) (u - uh)) / lamExact := by
  rfl

/-- Spectral condition ratio $\gamma = \lambda_{\max} / \lambda_{\min}$ of a positive spectrum. -/
noncomputable def spectralConditionRatio (lamMin lamMax : ℝ) : ℝ :=
  lamMax / lamMin

theorem spectralConditionRatio_def (lamMin lamMax : ℝ) :
    spectralConditionRatio lamMin lamMax = lamMax / lamMin := by
  rfl

/-- Condition number reduction ratio $\rho = \gamma / \tilde\gamma$. -/
noncomputable def conditionReductionRatio (gam gamTilde : ℝ) : ℝ :=
  gam / gamTilde

theorem conditionReductionRatio_def (gam gamTilde : ℝ) :
    conditionReductionRatio gam gamTilde = gam / gamTilde := by
  rfl

/-- Condition number reduction percentage $\varrho = 100 (\gamma - \tilde\gamma) / \gamma$. -/
noncomputable def conditionReductionPercent (gam gamTilde : ℝ) : ℝ :=
  100 * ((gam - gamTilde) / gam)

theorem conditionReductionPercent_def (gam gamTilde : ℝ) :
    conditionReductionPercent gam gamTilde = 100 * ((gam - gamTilde) / gam) := by
  rfl

end Papers.arxiv_2010_08159
