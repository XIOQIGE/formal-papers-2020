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

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Papers.arxiv_2010_08159.Defs

/-!
# Banded Toeplitz, Boundary-Reduction, and Dispersion Definitions

This module defines the banded symmetric Toeplitz matrices, boundary Hankel modification matrices,
closed-form discrete sine and cosine eigenpair expressions, $C^2$ cubic Dirichlet and $C^1$
quadratic Neumann stiffness/mass stencils and boundary corrections, prolongation reduction
matrices, and interior/boundary dispersion functions from Section 5 of Quanling Deng and
Victor M. Calo, *"A boundary penalization technique to remove outliers from isogeometric analysis
on tensor-product meshes"* (`arXiv:2010.08159v1`).

## Main declarations

* `Papers.arxiv_2010_08159.IsPersymmetric`, `Papers.arxiv_2010_08159.bandedToeplitz`,
  `Papers.arxiv_2010_08159.dirichletBoundaryMatrix`,
  `Papers.arxiv_2010_08159.dirichletBoundaryAdditive`,
  `Papers.arxiv_2010_08159.neumannBoundaryMatrix`,
  `Papers.arxiv_2010_08159.neumannBoundaryAdditive`,
  `Papers.arxiv_2010_08159.stencilCosSum`,
  `Papers.arxiv_2010_08159.case1Eigenvalue`, `Papers.arxiv_2010_08159.case1Eigenvector`,
  `Papers.arxiv_2010_08159.case2Eigenvalue`, `Papers.arxiv_2010_08159.case2Eigenvector`:
  banded Toeplitz plus boundary-reflection matrices and analytical sine/cosine eigenpairs built on
  `Matrix.toeplitz`, `Matrix.discreteSineMode`, and `Matrix.discreteCosineMode`.
* `Papers.arxiv_2010_08159.cubicStiffnessStencil`,
  `Papers.arxiv_2010_08159.cubicMassStencil`,
  `Papers.arxiv_2010_08159.cubicDirichletKFormula`,
  `Papers.arxiv_2010_08159.cubicDirichletMFormula`,
  `Papers.arxiv_2010_08159.cubicReductionMatrix`,
  `Papers.arxiv_2010_08159.cubicReducedK`, `Papers.arxiv_2010_08159.cubicReducedM`,
  `Papers.arxiv_2010_08159.cubicReducedEigenvalue`: $C^2$ cubic Dirichlet stiffness/mass
  matrices, boundary prolongation, condensed $(N - 1) \times (N - 1)$ matrices, and analytical
  eigenvalues.
* `Papers.arxiv_2010_08159.cubicInternalDispersion`,
  `Papers.arxiv_2010_08159.cubicBoundaryDispersionRow1`,
  `Papers.arxiv_2010_08159.cubicBoundaryDispersionRow2`,
  `Papers.arxiv_2010_08159.cubicBoundaryDispersionRow3`,
  `Papers.arxiv_2010_08159.cubicBoundaryDispersionRow4Sin`,
  `Papers.arxiv_2010_08159.cubicBoundaryDispersionRow4`: interior and boundary dispersion
  relations for $C^2$ cubic Dirichlet elements.
* `Papers.arxiv_2010_08159.quadStiffnessStencil`,
  `Papers.arxiv_2010_08159.quadMassStencil`,
  `Papers.arxiv_2010_08159.quadNeumannKFormula`,
  `Papers.arxiv_2010_08159.quadNeumannMFormula`,
  `Papers.arxiv_2010_08159.quadReductionMatrix`,
  `Papers.arxiv_2010_08159.quadReducedK`, `Papers.arxiv_2010_08159.quadReducedM`,
  `Papers.arxiv_2010_08159.quadReducedEigenvalue`,
  `Papers.arxiv_2010_08159.quadInternalDispersion`,
  `Papers.arxiv_2010_08159.quadBoundaryDispersionFirst`,
  `Papers.arxiv_2010_08159.quadBoundaryDispersionSecond`: $C^1$ quadratic Neumann matrices,
  boundary prolongation, condensed $N \times N$ matrices, analytical eigenvalues, and dispersion
  relations.

## Source correspondence

* `or4IGArev.tex` (`arXiv:2010.08159v1`):
  * Section 5.
  * Subsection 5.1.
  * Subsection 5.2.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2010_08159/README.md` for notes on bandwidth
non-overlap conditions in  and , the fourth-row constant
term $42 / 40319$ in , and the 0-based vs 1-based mode index pairing in
.
-/

public section

namespace Papers.arxiv_2010_08159

/-! ### 1. Banded Toeplitz + Boundary Matrices and Analytical Eigenpair Formulas -/

/-- Persymmetry across the anti-diagonal: $A_{n-1-k, n-1-i} = A_{i, k}$ for all $i, k$. -/
def IsPersymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i k : Fin n, A (Fin.rev k) (Fin.rev i) = A i k

@[simp, grind =]
theorem isPersymmetric_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsPersymmetric A ↔ ∀ i k : Fin n, A (Fin.rev k) (Fin.rev i) = A i k := by
  rfl

/-- Banded symmetric Toeplitz matrix $G^{(\xi)} \in \mathbb{R}^{n \times n}$ of bandwidth $m$
with $(i, k)$-entry $\xi_{|i - k|}$ for $|i - k| \le m$ and $0$ otherwise, built via
`Matrix.toeplitz`. -/
def bandedToeplitz (n m : ℕ) (ξ : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toeplitz n (fun d : ℤ ↦ if d.natAbs ≤ m then ξ d.natAbs else 0)

theorem bandedToeplitz_def (n m : ℕ) (ξ : ℕ → ℝ) :
    bandedToeplitz n m ξ =
      Matrix.toeplitz n (fun d : ℤ ↦ if d.natAbs ≤ m then ξ d.natAbs else 0) := by
  rfl

@[simp, grind =]
theorem bandedToeplitz_apply (n m : ℕ) (ξ : ℕ → ℝ) (i k : Fin n) :
    bandedToeplitz n m ξ i k =
      if ((k : ℤ) - (i : ℤ)).natAbs ≤ m then ξ ((k : ℤ) - (i : ℤ)).natAbs else 0 := by
  rfl

/-- Literal entrywise Dirichlet boundary modification matrix $H^{(\xi)} \in \mathbb{R}^{n \times n}$
setting $H^{(\xi)}_{j, k} = H^{(\xi)}_{n-j+1, n-k+1} = \xi_{j+k}$ for $1 \le j \le m - 1$ and
$1 \le k \le m - j$ (1-indexed), with lower-right assignment taking precedence on overlap when
$m > n$ (matching sequential in-place assignment on a zero matrix; for $m \le n$ the two blocks
are disjoint). -/
def dirichletBoundaryMatrix (n m : ℕ) (ξ : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    if (n - i.1) + (n - k.1) ≤ m then ξ ((n - i.1) + (n - k.1))
    else if i.1 + k.1 + 2 ≤ m then ξ (i.1 + k.1 + 2)
    else 0

theorem dirichletBoundaryMatrix_def (n m : ℕ) (ξ : ℕ → ℝ) :
    dirichletBoundaryMatrix n m ξ =
      Matrix.of fun i k ↦
        if (n - i.1) + (n - k.1) ≤ m then ξ ((n - i.1) + (n - k.1))
        else if i.1 + k.1 + 2 ≤ m then ξ (i.1 + k.1 + 2)
        else 0 := by
  rfl

@[simp, grind =]
theorem dirichletBoundaryMatrix_apply (n m : ℕ) (ξ : ℕ → ℝ) (i k : Fin n) :
    dirichletBoundaryMatrix n m ξ i k =
      if (n - i.1) + (n - k.1) ≤ m then ξ ((n - i.1) + (n - k.1))
      else if i.1 + k.1 + 2 ≤ m then ξ (i.1 + k.1 + 2)
      else 0 := by
  rfl

/-- Additive Dirichlet boundary reflection matrix summing the left-boundary and right-boundary
Hankel blocks; coincides with `dirichletBoundaryMatrix` whenever $m \le n$ and remains exact up to
$m \le n + 2$. -/
def dirichletBoundaryAdditive (n m : ℕ) (ξ : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    (if i.1 + k.1 + 2 ≤ m then ξ (i.1 + k.1 + 2) else 0) +
      (if (n - i.1) + (n - k.1) ≤ m then ξ ((n - i.1) + (n - k.1)) else 0)

theorem dirichletBoundaryAdditive_def (n m : ℕ) (ξ : ℕ → ℝ) :
    dirichletBoundaryAdditive n m ξ =
      Matrix.of fun i k ↦
        (if i.1 + k.1 + 2 ≤ m then ξ (i.1 + k.1 + 2) else 0) +
          (if (n - i.1) + (n - k.1) ≤ m then ξ ((n - i.1) + (n - k.1)) else 0) := by
  rfl

@[simp, grind =]
theorem dirichletBoundaryAdditive_apply (n m : ℕ) (ξ : ℕ → ℝ) (i k : Fin n) :
    dirichletBoundaryAdditive n m ξ i k =
      (if i.1 + k.1 + 2 ≤ m then ξ (i.1 + k.1 + 2) else 0) +
        (if (n - i.1) + (n - k.1) ≤ m then ξ ((n - i.1) + (n - k.1)) else 0) := by
  rfl

/-- Literal entrywise Neumann boundary modification matrix $H^{(\xi)} \in \mathbb{R}^{n \times n}$
setting $H^{(\xi)}_{j, k} = H^{(\xi)}_{n-j+1, n-k+1} = \xi_{j+k-1}$ for $1 \le j \le m$ and
$1 \le k \le m - j + 1$ (1-indexed), with lower-right assignment taking precedence on overlap when
$m \ge n$ (for $m < n$ the two blocks are disjoint). -/
def neumannBoundaryMatrix (n m : ℕ) (ξ : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    if (n - 1 - i.1) + (n - 1 - k.1) + 1 ≤ m then ξ ((n - 1 - i.1) + (n - 1 - k.1) + 1)
    else if i.1 + k.1 + 1 ≤ m then ξ (i.1 + k.1 + 1)
    else 0

theorem neumannBoundaryMatrix_def (n m : ℕ) (ξ : ℕ → ℝ) :
    neumannBoundaryMatrix n m ξ =
      Matrix.of fun i k ↦
        if (n - 1 - i.1) + (n - 1 - k.1) + 1 ≤ m then ξ ((n - 1 - i.1) + (n - 1 - k.1) + 1)
        else if i.1 + k.1 + 1 ≤ m then ξ (i.1 + k.1 + 1)
        else 0 := by
  rfl

@[simp, grind =]
theorem neumannBoundaryMatrix_apply (n m : ℕ) (ξ : ℕ → ℝ) (i k : Fin n) :
    neumannBoundaryMatrix n m ξ i k =
      if (n - 1 - i.1) + (n - 1 - k.1) + 1 ≤ m then ξ ((n - 1 - i.1) + (n - 1 - k.1) + 1)
      else if i.1 + k.1 + 1 ≤ m then ξ (i.1 + k.1 + 1)
      else 0 := by
  rfl

/-- Additive Neumann boundary reflection matrix summing the left-boundary and right-boundary
Hankel blocks; coincides with `neumannBoundaryMatrix` whenever $m < n$ and remains exact up to
$m \le n$. -/
def neumannBoundaryAdditive (n m : ℕ) (ξ : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    (if i.1 + k.1 + 1 ≤ m then ξ (i.1 + k.1 + 1) else 0) +
      (if (n - 1 - i.1) + (n - 1 - k.1) + 1 ≤ m then
        ξ ((n - 1 - i.1) + (n - 1 - k.1) + 1) else 0)

theorem neumannBoundaryAdditive_def (n m : ℕ) (ξ : ℕ → ℝ) :
    neumannBoundaryAdditive n m ξ =
      Matrix.of fun i k ↦
        (if i.1 + k.1 + 1 ≤ m then ξ (i.1 + k.1 + 1) else 0) +
          (if (n - 1 - i.1) + (n - 1 - k.1) + 1 ≤ m then
            ξ ((n - 1 - i.1) + (n - 1 - k.1) + 1) else 0) := by
  rfl

@[simp, grind =]
theorem neumannBoundaryAdditive_apply (n m : ℕ) (ξ : ℕ → ℝ) (i k : Fin n) :
    neumannBoundaryAdditive n m ξ i k =
      (if i.1 + k.1 + 1 ≤ m then ξ (i.1 + k.1 + 1) else 0) +
        (if (n - 1 - i.1) + (n - 1 - k.1) + 1 ≤ m then
          ξ ((n - 1 - i.1) + (n - 1 - k.1) + 1) else 0) := by
  rfl

/-- Cosine stencil symbol $\xi_0 + 2 \sum_{l=1}^{m} \xi_l \cos(l \theta)$. -/
noncomputable def stencilCosSum (m : ℕ) (ξ : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ξ 0 + 2 * ∑ l ∈ Finset.Icc 1 m, ξ l * Real.cos ((l : ℝ) * θ)

theorem stencilCosSum_def (m : ℕ) (ξ : ℕ → ℝ) (θ : ℝ) :
    stencilCosSum m ξ θ = ξ 0 + 2 * ∑ l ∈ Finset.Icc 1 m, ξ l * Real.cos ((l : ℝ) * θ) := by
  rfl

/-- Analytical generalized eigenvalue $\lambda_j$ for Dirichlet sine modes with step
$h = 1 / (n + 1)$ and 0-indexed mode $j \in \mathrm{Fin}\,n$ representing mode number $j + 1$. -/
noncomputable def case1Eigenvalue (n m : ℕ) (μ ν : ℕ → ℝ) (j : Fin n) : ℝ :=
  stencilCosSum m μ (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) /
    stencilCosSum m ν (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))

theorem case1Eigenvalue_def (n m : ℕ) (μ ν : ℕ → ℝ) (j : Fin n) :
    case1Eigenvalue n m μ ν j =
      stencilCosSum m μ (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) /
        stencilCosSum m ν (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
  rfl

/-- Analytical generalized eigenvector $X_j$ for Dirichlet sine modes,
$X_{j, k} = c \sin((j + 1) \pi (k + 1) / (n + 1))$, expressed via `Matrix.discreteSineMode`. -/
noncomputable def case1Eigenvector (n : ℕ) (c : ℝ) (j : Fin n) : Fin n → ℝ :=
  c • Matrix.discreteSineMode n j

theorem case1Eigenvector_def (n : ℕ) (c : ℝ) (j : Fin n) :
    case1Eigenvector n c j = c • Matrix.discreteSineMode n j := by
  rfl

@[simp, grind =]
theorem case1Eigenvector_apply (n : ℕ) (c : ℝ) (j k : Fin n) :
    case1Eigenvector n c j k =
      c * Real.sin ((((k.1 + 1) * (j.1 + 1) : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
  simp [case1Eigenvector, Matrix.discreteSineMode_apply]

/-- Analytical generalized eigenvalue $\lambda_{j+1}$ for Neumann cosine modes with step
$h = 1 / n$ and mode $j \in \mathrm{Fin}\,n$ representing $j \in \{0, \dots, n - 1\}$. -/
noncomputable def case2Eigenvalue (n m : ℕ) (μ ν : ℕ → ℝ) (j : Fin n) : ℝ :=
  stencilCosSum m μ ((j.1 : ℝ) * Real.pi / (n : ℝ)) /
    stencilCosSum m ν ((j.1 : ℝ) * Real.pi / (n : ℝ))

theorem case2Eigenvalue_def (n m : ℕ) (μ ν : ℕ → ℝ) (j : Fin n) :
    case2Eigenvalue n m μ ν j =
      stencilCosSum m μ ((j.1 : ℝ) * Real.pi / (n : ℝ)) /
        stencilCosSum m ν ((j.1 : ℝ) * Real.pi / (n : ℝ)) := by
  rfl

/-- Analytical generalized eigenvector $X_{j+1}$ for Neumann cosine modes,
$X_{j+1, k} = c \cos(j \pi (k + 1/2) / n)$ (0-indexed in $k$), expressed via
`Matrix.discreteCosineMode`. -/
noncomputable def case2Eigenvector (n : ℕ) (c : ℝ) (j : Fin n) : Fin n → ℝ :=
  c • Matrix.discreteCosineMode n j

theorem case2Eigenvector_def (n : ℕ) (c : ℝ) (j : Fin n) :
    case2Eigenvector n c j = c • Matrix.discreteCosineMode n j := by
  rfl

@[simp, grind =]
theorem case2Eigenvector_apply (n : ℕ) (c : ℝ) (j k : Fin n) :
    case2Eigenvector n c j k =
      c * Real.cos (((2 * (k.1 : ℝ) + 1) * (j.1 : ℝ) * Real.pi) / (2 * (n : ℝ))) := by
  simp [case2Eigenvector, Matrix.discreteCosineMode_apply]

/-! ### 2. $C^2$ Cubic Dirichlet Stencils, Boundary Corrections, Reductions, and Dispersion -/

/-- Interior stiffness stencil $\mu = \frac{1}{h}(\frac{2}{3}, -\frac{1}{8}, -\frac{1}{5},
-\frac{1}{120})$ for $C^2$ cubic Dirichlet elements ($m = 3$). -/
noncomputable def cubicStiffnessStencil (h : ℝ) : ℕ → ℝ
  | 0 => (1 / h) * (2 / 3)
  | 1 => (1 / h) * (-1 / 8)
  | 2 => (1 / h) * (-1 / 5)
  | 3 => (1 / h) * (-1 / 120)
  | _ => 0

@[simp]
theorem cubicStiffnessStencil_zero (h : ℝ) :
    cubicStiffnessStencil h 0 = (1 / h) * (2 / 3) := by rfl

@[simp]
theorem cubicStiffnessStencil_one (h : ℝ) :
    cubicStiffnessStencil h 1 = (1 / h) * (-1 / 8) := by rfl

@[simp]
theorem cubicStiffnessStencil_two (h : ℝ) :
    cubicStiffnessStencil h 2 = (1 / h) * (-1 / 5) := by rfl

@[simp]
theorem cubicStiffnessStencil_three (h : ℝ) :
    cubicStiffnessStencil h 3 = (1 / h) * (-1 / 120) := by rfl

theorem cubicStiffnessStencil_of_gt_three (h : ℝ) {k : ℕ} (hk : 3 < k) :
    cubicStiffnessStencil h k = 0 := by
  match k with
  | 0 | 1 | 2 | 3 => omega
  | _ + 4 => rfl

/-- Interior mass stencil $\nu = h(\frac{151}{315}, \frac{397}{1680}, \frac{1}{42},
\frac{1}{5040})$ for $C^2$ cubic Dirichlet elements ($m = 3$). -/
noncomputable def cubicMassStencil (h : ℝ) : ℕ → ℝ
  | 0 => h * (151 / 315)
  | 1 => h * (397 / 1680)
  | 2 => h * (1 / 42)
  | 3 => h * (1 / 5040)
  | _ => 0

@[simp]
theorem cubicMassStencil_zero (h : ℝ) :
    cubicMassStencil h 0 = h * (151 / 315) := by rfl

@[simp]
theorem cubicMassStencil_one (h : ℝ) :
    cubicMassStencil h 1 = h * (397 / 1680) := by rfl

@[simp]
theorem cubicMassStencil_two (h : ℝ) :
    cubicMassStencil h 2 = h * (1 / 42) := by rfl

@[simp]
theorem cubicMassStencil_three (h : ℝ) :
    cubicMassStencil h 3 = h * (1 / 5040) := by rfl

theorem cubicMassStencil_of_gt_three (h : ℝ) {k : ℕ} (hk : 3 < k) :
    cubicMassStencil h k = 0 := by
  match k with
  | 0 | 1 | 2 | 3 => omega
  | _ + 4 => rfl

/-- Left-boundary $4 \times 4$ stiffness correction $(K \cdot h - G)_{i, k}$ for unpenalized $C^2$
cubic Dirichlet B-splines at $x = 0$. -/
noncomputable def cubicLeftStiffnessCorr (i k : ℕ) : ℝ :=
  if i = 0 ∧ k = 0 then 5 / 6
  else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then 13 / 80
  else if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then -1 / 20
  else if (i = 0 ∧ k = 3) ∨ (i = 3 ∧ k = 0) then -1 / 240
  else if i = 1 ∧ k = 1 then 1 / 120
  else if (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then 11 / 120
  else if (i = 1 ∧ k = 3) ∨ (i = 3 ∧ k = 1) then 1 / 240
  else 0

theorem cubicLeftStiffnessCorr_eq (i k : ℕ) :
    cubicLeftStiffnessCorr i k =
      if i = 0 ∧ k = 0 then 5 / 6
      else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then 13 / 80
      else if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then -1 / 20
      else if (i = 0 ∧ k = 3) ∨ (i = 3 ∧ k = 0) then -1 / 240
      else if i = 1 ∧ k = 1 then 1 / 120
      else if (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then 11 / 120
      else if (i = 1 ∧ k = 3) ∨ (i = 3 ∧ k = 1) then 1 / 240
      else 0 := by
  rfl

/-- Left-boundary $4 \times 4$ mass correction $(M / h - G)_{i, k}$ for unpenalized $C^2$ cubic
Dirichlet B-splines at $x = 0$. -/
noncomputable def cubicLeftMassCorr (i k : ℕ) : ℝ :=
  if i = 0 ∧ k = 0 then -65 / 252
  else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then -269 / 3360
  else if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then 3 / 280
  else if (i = 0 ∧ k = 3) ∨ (i = 3 ∧ k = 0) then 1 / 10080
  else if i = 1 ∧ k = 1 then -769 / 5040
  else if (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then -59 / 5040
  else if (i = 1 ∧ k = 3) ∨ (i = 3 ∧ k = 1) then -1 / 10080
  else 0

theorem cubicLeftMassCorr_eq (i k : ℕ) :
    cubicLeftMassCorr i k =
      if i = 0 ∧ k = 0 then -65 / 252
      else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then -269 / 3360
      else if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then 3 / 280
      else if (i = 0 ∧ k = 3) ∨ (i = 3 ∧ k = 0) then 1 / 10080
      else if i = 1 ∧ k = 1 then -769 / 5040
      else if (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then -59 / 5040
      else if (i = 1 ∧ k = 3) ∨ (i = 3 ∧ k = 1) then -1 / 10080
      else 0 := by
  rfl

/-- Closed-form $(N + 1) \times (N + 1)$ stiffness matrix formula for unpenalized $C^2$ cubic
Dirichlet B-splines with mesh step $h = 1 / N$. -/
noncomputable def cubicDirichletKFormula (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  bandedToeplitz (N + 1) 3 (cubicStiffnessStencil (1 / (N : ℝ))) +
    (N : ℝ) • Matrix.of fun i k : Fin (N + 1) ↦
      cubicLeftStiffnessCorr i.1 k.1 + cubicLeftStiffnessCorr (N - i.1) (N - k.1)

theorem cubicDirichletKFormula_def (N : ℕ) :
    cubicDirichletKFormula N =
      bandedToeplitz (N + 1) 3 (cubicStiffnessStencil (1 / (N : ℝ))) +
        (N : ℝ) • Matrix.of fun i k : Fin (N + 1) ↦
          cubicLeftStiffnessCorr i.1 k.1 + cubicLeftStiffnessCorr (N - i.1) (N - k.1) := by
  rfl

/-- Closed-form $(N + 1) \times (N + 1)$ mass matrix formula for unpenalized $C^2$ cubic
Dirichlet B-splines with mesh step $h = 1 / N$. -/
noncomputable def cubicDirichletMFormula (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  bandedToeplitz (N + 1) 3 (cubicMassStencil (1 / (N : ℝ))) +
    (1 / (N : ℝ)) • Matrix.of fun i k : Fin (N + 1) ↦
      cubicLeftMassCorr i.1 k.1 + cubicLeftMassCorr (N - i.1) (N - k.1)

theorem cubicDirichletMFormula_def (N : ℕ) :
    cubicDirichletMFormula N =
      bandedToeplitz (N + 1) 3 (cubicMassStencil (1 / (N : ℝ))) +
        (1 / (N : ℝ)) • Matrix.of fun i k : Fin (N + 1) ↦
          cubicLeftMassCorr i.1 k.1 + cubicLeftMassCorr (N - i.1) (N - k.1) := by
  rfl

/-- Boundary-constraint prolongation matrix $P \in \mathbb{R}^{(N+1) \times (N-1)}$ implementing
$3 U_1 - U_2 = 0$ and $3 U_{N+1} - U_N = 0$ so that `FiniteElement.congruenceMatrix P K` and
`FiniteElement.congruenceMatrix P M` perform the symmetric boundary elimination. -/
noncomputable def cubicReductionMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i k ↦
    (if i.1 = 0 ∧ k.1 = 0 then (1 / 3 : ℝ) else 0) +
      (if i.1 = k.1 + 1 then (1 : ℝ) else 0) +
      (if i.1 = N ∧ k.1 + 2 = N then (1 / 3 : ℝ) else 0)

theorem cubicReductionMatrix_def (N : ℕ) :
    cubicReductionMatrix N =
      Matrix.of fun i k ↦
        (if i.1 = 0 ∧ k.1 = 0 then (1 / 3 : ℝ) else 0) +
          (if i.1 = k.1 + 1 then (1 : ℝ) else 0) +
          (if i.1 = N ∧ k.1 + 2 = N then (1 / 3 : ℝ) else 0) := by
  rfl

@[simp, grind =]
theorem cubicReductionMatrix_apply (N : ℕ) (i : Fin (N + 1)) (k : Fin (N - 1)) :
    cubicReductionMatrix N i k =
      (if i.1 = 0 ∧ k.1 = 0 then (1 / 3 : ℝ) else 0) +
        (if i.1 = k.1 + 1 then (1 : ℝ) else 0) +
        (if i.1 = N ∧ k.1 + 2 = N then (1 / 3 : ℝ) else 0) := by
  rfl

/-- Reduced $(N - 1) \times (N - 1)$ stiffness matrix $\tilde K$ for strongly penalized $C^2$ cubic
Dirichlet elements with $h = 1 / N$. -/
noncomputable def cubicReducedK (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  bandedToeplitz (N - 1) 3 (cubicStiffnessStencil (1 / (N : ℝ))) -
    dirichletBoundaryAdditive (N - 1) 3 (cubicStiffnessStencil (1 / (N : ℝ)))

theorem cubicReducedK_def (N : ℕ) :
    cubicReducedK N =
      bandedToeplitz (N - 1) 3 (cubicStiffnessStencil (1 / (N : ℝ))) -
        dirichletBoundaryAdditive (N - 1) 3 (cubicStiffnessStencil (1 / (N : ℝ))) := by
  rfl

/-- Reduced $(N - 1) \times (N - 1)$ mass matrix $\tilde M$ for strongly penalized $C^2$ cubic
Dirichlet elements with $h = 1 / N$. -/
noncomputable def cubicReducedM (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  bandedToeplitz (N - 1) 3 (cubicMassStencil (1 / (N : ℝ))) -
    dirichletBoundaryAdditive (N - 1) 3 (cubicMassStencil (1 / (N : ℝ)))

theorem cubicReducedM_def (N : ℕ) :
    cubicReducedM N =
      bandedToeplitz (N - 1) 3 (cubicMassStencil (1 / (N : ℝ))) -
        dirichletBoundaryAdditive (N - 1) 3 (cubicMassStencil (1 / (N : ℝ))) := by
  rfl

/-- Analytical eigenvalue $\lambda^h_{j+1}$ for reduced $C^2$ cubic Dirichlet elements with
$h = 1 / N$ and 0-indexed mode $j \in \mathrm{Fin}\,(N - 1)$. -/
noncomputable def cubicReducedEigenvalue (N : ℕ) (j : Fin (N - 1)) : ℝ :=
  let θ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi * (1 / (N : ℝ));
  -42 * (N : ℝ) ^ 2 +
    (1008 * (N : ℝ) ^ 2 * (52 + 49 * Real.cos θ + 4 * Real.cos (2 * θ))) /
      (1208 + 1191 * Real.cos θ + 120 * Real.cos (2 * θ) + Real.cos (3 * θ))

theorem cubicReducedEigenvalue_def (N : ℕ) (j : Fin (N - 1)) :
    cubicReducedEigenvalue N j =
      -42 * (N : ℝ) ^ 2 +
        (1008 * (N : ℝ) ^ 2 *
          (52 + 49 * Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (1 / (N : ℝ))) +
            4 * Real.cos (2 * (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (1 / (N : ℝ)))))) /
          (1208 + 1191 * Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (1 / (N : ℝ))) +
            120 * Real.cos (2 * (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (1 / (N : ℝ)))) +
            Real.cos (3 * (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (1 / (N : ℝ))))) := by
  rfl

/-- Interior dispersion function $\Lambda^h(\theta)$ for $C^2$ cubic Dirichlet elements, where
$\theta = \omega_j h$. -/
noncomputable def cubicInternalDispersion (θ : ℝ) : ℝ :=
  -42 +
    (1008 * (52 + 49 * Real.cos θ + 4 * Real.cos (2 * θ))) /
      (1208 + 1191 * Real.cos θ + 120 * Real.cos (2 * θ) + Real.cos (3 * θ))

theorem cubicInternalDispersion_def (θ : ℝ) :
    cubicInternalDispersion θ =
      -42 +
        (1008 * (52 + 49 * Real.cos θ + 4 * Real.cos (2 * θ))) /
          (1208 + 1191 * Real.cos θ + 120 * Real.cos (2 * θ) + Real.cos (3 * θ)) := by
  rfl

/-- First-row boundary dispersion function for unpenalized $C^2$ cubic Dirichlet elements. -/
noncomputable def cubicBoundaryDispersionRow1 (θ : ℝ) : ℝ :=
  -42 +
    (2016 * (10 + 11 * Real.cos θ + 2 * Real.cos (2 * θ))) /
      (430 + 526 * Real.cos θ + 116 * Real.cos (2 * θ) + Real.cos (3 * θ))

theorem cubicBoundaryDispersionRow1_def (θ : ℝ) :
    cubicBoundaryDispersionRow1 θ =
      -42 +
        (2016 * (10 + 11 * Real.cos θ + 2 * Real.cos (2 * θ))) /
          (430 + 526 * Real.cos θ + 116 * Real.cos (2 * θ) + Real.cos (3 * θ)) := by
  rfl

/-- Second-row boundary dispersion function for unpenalized $C^2$ cubic Dirichlet elements. -/
noncomputable def cubicBoundaryDispersionRow2 (θ : ℝ) : ℝ :=
  -42 +
    (4032 * (40 + 76 * Real.cos θ + 47 * Real.cos (2 * θ) + 4 * Real.cos (3 * θ))) /
      (3841 + 7066 * Real.cos θ + 4532 * Real.cos (2 * θ) + 478 * Real.cos (3 * θ) +
        4 * Real.cos (4 * θ))

theorem cubicBoundaryDispersionRow2_def (θ : ℝ) :
    cubicBoundaryDispersionRow2 θ =
      -42 +
        (4032 * (40 + 76 * Real.cos θ + 47 * Real.cos (2 * θ) + 4 * Real.cos (3 * θ))) /
          (3841 + 7066 * Real.cos θ + 4532 * Real.cos (2 * θ) + 478 * Real.cos (3 * θ) +
            4 * Real.cos (4 * θ)) := by
  rfl

/-- Third-row boundary dispersion function for unpenalized $C^2$ cubic Dirichlet elements. -/
noncomputable def cubicBoundaryDispersionRow3 (θ : ℝ) : ℝ :=
  -42 +
    (1008 * (57 + 96 * Real.cos θ + 108 * Real.cos (2 * θ) + 49 * Real.cos (3 * θ) +
      4 * Real.cos (4 * θ))) /
      (1355 + 2324 * Real.cos θ + 2536 * Real.cos (2 * θ) + 1192 * Real.cos (3 * θ) +
        120 * Real.cos (4 * θ) + Real.cos (5 * θ))

theorem cubicBoundaryDispersionRow3_def (θ : ℝ) :
    cubicBoundaryDispersionRow3 θ =
      -42 +
        (1008 * (57 + 96 * Real.cos θ + 108 * Real.cos (2 * θ) + 49 * Real.cos (3 * θ) +
          4 * Real.cos (4 * θ))) /
          (1355 + 2324 * Real.cos θ + 2536 * Real.cos (2 * θ) + 1192 * Real.cos (3 * θ) +
            120 * Real.cos (4 * θ) + Real.cos (5 * θ)) := by
  rfl

/-- Fourth-row boundary dispersion function in sine-sum ratio form for unpenalized $C^2$ cubic
Dirichlet elements (for $\sin\theta \ne 0$). -/
noncomputable def cubicBoundaryDispersionRow4Sin (θ : ℝ) : ℝ :=
  -42 +
    (84 * (96 * Real.sin (2 * θ) + 1176 * Real.sin (3 * θ) + 2496 * Real.sin (4 * θ) +
      1176 * Real.sin (5 * θ) + 96 * Real.sin (6 * θ))) /
      (3 * Real.sin θ + 239 * Real.sin (2 * θ) + 2382 * Real.sin (3 * θ) +
        4832 * Real.sin (4 * θ) + 2382 * Real.sin (5 * θ) + 240 * Real.sin (6 * θ) +
        2 * Real.sin (7 * θ))

theorem cubicBoundaryDispersionRow4Sin_def (θ : ℝ) :
    cubicBoundaryDispersionRow4Sin θ =
      -42 +
        (84 * (96 * Real.sin (2 * θ) + 1176 * Real.sin (3 * θ) + 2496 * Real.sin (4 * θ) +
          1176 * Real.sin (5 * θ) + 96 * Real.sin (6 * θ))) /
          (3 * Real.sin θ + 239 * Real.sin (2 * θ) + 2382 * Real.sin (3 * θ) +
            4832 * Real.sin (4 * θ) + 2382 * Real.sin (5 * θ) + 240 * Real.sin (6 * θ) +
            2 * Real.sin (7 * θ)) := by
  rfl

/-- Smooth cosine-factored fourth-row boundary dispersion function obtained by cancelling
$\sin\theta$ from `cubicBoundaryDispersionRow4Sin`, extending smoothly across $\theta = 0$. -/
noncomputable def cubicBoundaryDispersionRow4 (θ : ℝ) : ℝ :=
  -42 +
    (2016 * (98 + 224 * Real.cos θ + 196 * Real.cos (2 * θ) + 216 * Real.cos (3 * θ) +
      98 * Real.cos (4 * θ) + 8 * Real.cos (5 * θ))) /
      (4769 + 10622 * Real.cos θ + 9532 * Real.cos (2 * θ) + 10144 * Real.cos (3 * θ) +
        4768 * Real.cos (4 * θ) + 480 * Real.cos (5 * θ) + 4 * Real.cos (6 * θ))

theorem cubicBoundaryDispersionRow4_def (θ : ℝ) :
    cubicBoundaryDispersionRow4 θ =
      -42 +
        (2016 * (98 + 224 * Real.cos θ + 196 * Real.cos (2 * θ) + 216 * Real.cos (3 * θ) +
          98 * Real.cos (4 * θ) + 8 * Real.cos (5 * θ))) /
          (4769 + 10622 * Real.cos θ + 9532 * Real.cos (2 * θ) + 10144 * Real.cos (3 * θ) +
            4768 * Real.cos (4 * θ) + 480 * Real.cos (5 * θ) + 4 * Real.cos (6 * θ)) := by
  rfl

/-! ### 3. $C^1$ Quadratic Neumann Stencils, Boundary Corrections, Reductions, and Dispersion -/

/-- Interior stiffness stencil $\mu = \frac{1}{h}(1, -\frac{1}{3}, -\frac{1}{6})$ for $C^1$
quadratic Neumann elements ($m = 2$). -/
noncomputable def quadStiffnessStencil (h : ℝ) : ℕ → ℝ
  | 0 => (1 / h) * 1
  | 1 => (1 / h) * (-1 / 3)
  | 2 => (1 / h) * (-1 / 6)
  | _ => 0

@[simp]
theorem quadStiffnessStencil_zero (h : ℝ) :
    quadStiffnessStencil h 0 = (1 / h) * 1 := by rfl

@[simp]
theorem quadStiffnessStencil_one (h : ℝ) :
    quadStiffnessStencil h 1 = (1 / h) * (-1 / 3) := by rfl

@[simp]
theorem quadStiffnessStencil_two (h : ℝ) :
    quadStiffnessStencil h 2 = (1 / h) * (-1 / 6) := by rfl

theorem quadStiffnessStencil_of_gt_two (h : ℝ) {k : ℕ} (hk : 2 < k) :
    quadStiffnessStencil h k = 0 := by
  match k with
  | 0 | 1 | 2 => omega
  | _ + 3 => rfl

/-- Interior mass stencil $\nu = h(\frac{11}{20}, \frac{13}{60}, \frac{1}{120})$ for $C^1$
quadratic Neumann elements ($m = 2$). -/
noncomputable def quadMassStencil (h : ℝ) : ℕ → ℝ
  | 0 => h * (11 / 20)
  | 1 => h * (13 / 60)
  | 2 => h * (1 / 120)
  | _ => 0

@[simp]
theorem quadMassStencil_zero (h : ℝ) :
    quadMassStencil h 0 = h * (11 / 20) := by rfl

@[simp]
theorem quadMassStencil_one (h : ℝ) :
    quadMassStencil h 1 = h * (13 / 60) := by rfl

@[simp]
theorem quadMassStencil_two (h : ℝ) :
    quadMassStencil h 2 = h * (1 / 120) := by rfl

theorem quadMassStencil_of_gt_two (h : ℝ) {k : ℕ} (hk : 2 < k) :
    quadMassStencil h k = 0 := by
  match k with
  | 0 | 1 | 2 => omega
  | _ + 3 => rfl

/-- Left-boundary $3 \times 3$ stiffness correction $(K \cdot h - G)_{i, k}$ for unpenalized $C^1$
quadratic Neumann B-splines at $x = 0$. -/
noncomputable def quadLeftStiffnessCorr (i k : ℕ) : ℝ :=
  if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then 1 / 3
  else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then -2 / 3
  else if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then -1 / 6
  else if (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then 1 / 6
  else 0

theorem quadLeftStiffnessCorr_eq (i k : ℕ) :
    quadLeftStiffnessCorr i k =
      if (i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1) then 1 / 3
      else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then -2 / 3
      else if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then -1 / 6
      else if (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then 1 / 6
      else 0 := by
  rfl

/-- Left-boundary $3 \times 3$ mass correction $(M / h - G)_{i, k}$ for unpenalized $C^1$
quadratic Neumann B-splines at $x = 0$. -/
noncomputable def quadLeftMassCorr (i k : ℕ) : ℝ :=
  if i = 0 ∧ k = 0 then -7 / 20
  else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then -1 / 10
  else if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then 1 / 120
  else if i = 1 ∧ k = 1 then -13 / 60
  else if (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then -1 / 120
  else 0

theorem quadLeftMassCorr_eq (i k : ℕ) :
    quadLeftMassCorr i k =
      if i = 0 ∧ k = 0 then -7 / 20
      else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) then -1 / 10
      else if (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then 1 / 120
      else if i = 1 ∧ k = 1 then -13 / 60
      else if (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then -1 / 120
      else 0 := by
  rfl

/-- Closed-form $(N + 2) \times (N + 2)$ stiffness matrix formula for unpenalized $C^1$ quadratic
Neumann B-splines with mesh step $h = 1 / N$. -/
noncomputable def quadNeumannKFormula (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  bandedToeplitz (N + 2) 2 (quadStiffnessStencil (1 / (N : ℝ))) +
    (N : ℝ) • Matrix.of fun i k : Fin (N + 2) ↦
      quadLeftStiffnessCorr i.1 k.1 + quadLeftStiffnessCorr (N + 1 - i.1) (N + 1 - k.1)

theorem quadNeumannKFormula_def (N : ℕ) :
    quadNeumannKFormula N =
      bandedToeplitz (N + 2) 2 (quadStiffnessStencil (1 / (N : ℝ))) +
        (N : ℝ) • Matrix.of fun i k : Fin (N + 2) ↦
          quadLeftStiffnessCorr i.1 k.1 + quadLeftStiffnessCorr (N + 1 - i.1) (N + 1 - k.1) := by
  rfl

/-- Closed-form $(N + 2) \times (N + 2)$ mass matrix formula for unpenalized $C^1$ quadratic
Neumann B-splines with mesh step $h = 1 / N$. -/
noncomputable def quadNeumannMFormula (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
  bandedToeplitz (N + 2) 2 (quadMassStencil (1 / (N : ℝ))) +
    (1 / (N : ℝ)) • Matrix.of fun i k : Fin (N + 2) ↦
      quadLeftMassCorr i.1 k.1 + quadLeftMassCorr (N + 1 - i.1) (N + 1 - k.1)

theorem quadNeumannMFormula_def (N : ℕ) :
    quadNeumannMFormula N =
      bandedToeplitz (N + 2) 2 (quadMassStencil (1 / (N : ℝ))) +
        (1 / (N : ℝ)) • Matrix.of fun i k : Fin (N + 2) ↦
          quadLeftMassCorr i.1 k.1 + quadLeftMassCorr (N + 1 - i.1) (N + 1 - k.1) := by
  rfl

/-- Boundary-constraint prolongation matrix $Q \in \mathbb{R}^{(N+2) \times N}$ implementing
$U_1 - U_2 = 0$ and $U_{N+2} - U_{N+1} = 0$ so that `FiniteElement.congruenceMatrix Q K` and
`FiniteElement.congruenceMatrix Q M` perform the symmetric boundary elimination. -/
def quadReductionMatrix (N : ℕ) : Matrix (Fin (N + 2)) (Fin N) ℝ :=
  Matrix.of fun i k ↦
    (if i.1 = 0 ∧ k.1 = 0 then (1 : ℝ) else 0) +
      (if i.1 = k.1 + 1 then (1 : ℝ) else 0) +
      (if i.1 = N + 1 ∧ k.1 + 1 = N then (1 : ℝ) else 0)

theorem quadReductionMatrix_def (N : ℕ) :
    quadReductionMatrix N =
      Matrix.of fun i k ↦
        (if i.1 = 0 ∧ k.1 = 0 then (1 : ℝ) else 0) +
          (if i.1 = k.1 + 1 then (1 : ℝ) else 0) +
          (if i.1 = N + 1 ∧ k.1 + 1 = N then (1 : ℝ) else 0) := by
  rfl

@[simp, grind =]
theorem quadReductionMatrix_apply (N : ℕ) (i : Fin (N + 2)) (k : Fin N) :
    quadReductionMatrix N i k =
      (if i.1 = 0 ∧ k.1 = 0 then (1 : ℝ) else 0) +
        (if i.1 = k.1 + 1 then (1 : ℝ) else 0) +
        (if i.1 = N + 1 ∧ k.1 + 1 = N then (1 : ℝ) else 0) := by
  rfl

/-- Reduced $N \times N$ stiffness matrix $\tilde K$ for strongly penalized $C^1$ quadratic
Neumann elements with $h = 1 / N$. -/
noncomputable def quadReducedK (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  bandedToeplitz N 2 (quadStiffnessStencil (1 / (N : ℝ))) +
    neumannBoundaryAdditive N 2 (quadStiffnessStencil (1 / (N : ℝ)))

theorem quadReducedK_def (N : ℕ) :
    quadReducedK N =
      bandedToeplitz N 2 (quadStiffnessStencil (1 / (N : ℝ))) +
        neumannBoundaryAdditive N 2 (quadStiffnessStencil (1 / (N : ℝ))) := by
  rfl

/-- Reduced $N \times N$ mass matrix $\tilde M$ for strongly penalized $C^1$ quadratic
Neumann elements with $h = 1 / N$. -/
noncomputable def quadReducedM (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  bandedToeplitz N 2 (quadMassStencil (1 / (N : ℝ))) +
    neumannBoundaryAdditive N 2 (quadMassStencil (1 / (N : ℝ)))

theorem quadReducedM_def (N : ℕ) :
    quadReducedM N =
      bandedToeplitz N 2 (quadMassStencil (1 / (N : ℝ))) +
        neumannBoundaryAdditive N 2 (quadMassStencil (1 / (N : ℝ))) := by
  rfl

/-- Analytical eigenvalue $\lambda^h_{j+1}$ for reduced $C^1$ quadratic Neumann elements with
$h = 1 / N$ and mode $j \in \mathrm{Fin}\,N$ ($j \in \{0, \dots, N - 1\}$). -/
noncomputable def quadReducedEigenvalue (N : ℕ) (j : Fin N) : ℝ :=
  let θ := (j.1 : ℝ) * Real.pi * (1 / (N : ℝ));
  -20 * (N : ℝ) ^ 2 +
    (240 * (N : ℝ) ^ 2 * (3 + 2 * Real.cos θ)) /
      (33 + 26 * Real.cos θ + Real.cos (2 * θ))

theorem quadReducedEigenvalue_def (N : ℕ) (j : Fin N) :
    quadReducedEigenvalue N j =
      -20 * (N : ℝ) ^ 2 +
        (240 * (N : ℝ) ^ 2 * (3 + 2 * Real.cos ((j.1 : ℝ) * Real.pi * (1 / (N : ℝ))))) /
          (33 + 26 * Real.cos ((j.1 : ℝ) * Real.pi * (1 / (N : ℝ))) +
            Real.cos (2 * ((j.1 : ℝ) * Real.pi * (1 / (N : ℝ))))) := by
  rfl

/-- Interior dispersion function $\Lambda^h(\theta)$ for $C^1$ quadratic Neumann elements, where
$\theta = \omega_j h$. -/
noncomputable def quadInternalDispersion (θ : ℝ) : ℝ :=
  -20 + (240 * (3 + 2 * Real.cos θ)) / (33 + 26 * Real.cos θ + Real.cos (2 * θ))

theorem quadInternalDispersion_def (θ : ℝ) :
    quadInternalDispersion θ =
      -20 + (240 * (3 + 2 * Real.cos θ)) / (33 + 26 * Real.cos θ + Real.cos (2 * θ)) := by
  rfl

/-- Second-row boundary dispersion function
$40 \sin^2(\theta) / (15 + 24 \cos\theta + \cos(2\theta))$ for unpenalized $C^1$ quadratic Neumann
elements. -/
noncomputable def quadBoundaryDispersionFirst (θ : ℝ) : ℝ :=
  (40 * Real.sin θ ^ 2) / (15 + 24 * Real.cos θ + Real.cos (2 * θ))

theorem quadBoundaryDispersionFirst_def (θ : ℝ) :
    quadBoundaryDispersionFirst θ =
      (40 * Real.sin θ ^ 2) / (15 + 24 * Real.cos θ + Real.cos (2 * θ)) := by
  rfl

/-- First-row boundary dispersion function $-20 + 200 / (9 + \cos\theta)$ for unpenalized $C^1$
quadratic Neumann elements. -/
noncomputable def quadBoundaryDispersionSecond (θ : ℝ) : ℝ :=
  -20 + 200 / (9 + Real.cos θ)

theorem quadBoundaryDispersionSecond_def (θ : ℝ) :
    quadBoundaryDispersionSecond θ = -20 + 200 / (9 + Real.cos θ) := by
  rfl

end Papers.arxiv_2010_08159
