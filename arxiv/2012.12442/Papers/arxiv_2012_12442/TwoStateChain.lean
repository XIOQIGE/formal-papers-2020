module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Frumento, "Dynamical Systems and
   Markov Chains", arXiv:2012.12442 (v1), https://arxiv.org/abs/2012.12442v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Two-State Markov Chain and Worked Trajectories

This module formalizes the concrete $2 \times 2$ column-stochastic transition matrix
$$A = \begin{bmatrix} 4/5 & 1/10 \\ 1/5 & 9/10 \end{bmatrix},$$
its characteristic polynomial, eigenvalues $\{1, 7/10\}$, eigenspaces, unit eigenvectors matching
the numerical spectral output, explicit eigenbasis coordinate functionals, unique stationary
probability vector on the unit-sum hyperplane, closed-form $k$-step matrix power formula, and four
worked trajectories $\mathbf{p}, \mathbf{q}, \mathbf{r}, \mathbf{s}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_12442.transitionMatrix`: the $2 \times 2$ column-stochastic matrix $A$ with
  columns $(4/5, 1/5)^T$ and $(1/10, 9/10)^T$, together with `transitionMatrix_pos`,
  `transitionMatrix_mem_colStochastic`, `transitionMatrix_not_mem_rowStochastic`,
  `transitionMatrix_not_isSymm`, `trace_transitionMatrix`, and `det_transitionMatrix`.
* `Papers.arxiv_2012_12442.det_transitionMatrix_sub_smul`,
  `Papers.arxiv_2012_12442.det_transitionMatrix_sub_smul_eq_zero_iff`,
  `Papers.arxiv_2012_12442.hasEigenvalue_transitionMatrix_iff`,
  `Papers.arxiv_2012_12442.secondEigenvalue_mem_Ioo`, and
  `Papers.arxiv_2012_12442.abs_secondEigenvalue_lt_one`: factored characteristic polynomial
  $\det(A - \mu I) = (\mu - 1)(\mu - 7/10)$, exact eigenvalue classification, and strict spectral
  gap bounds $7/10 \in (0, 1)$ and $|7/10| < 1$.
* `Papers.arxiv_2012_12442.steadyEigenvector`, `Papers.arxiv_2012_12442.decayEigenvector`,
  `Papers.arxiv_2012_12442.eigenspace_transitionMatrix_one`, and
  `Papers.arxiv_2012_12442.eigenspace_transitionMatrix_decay`: eigenvectors $(1, 2)^T$ and
  $(-1, 1)^T$ and one-dimensional eigenspace identifications.
* `Papers.arxiv_2012_12442.matlabDecayEigenvector` and
  `Papers.arxiv_2012_12442.matlabSteadyEigenvector`: unit-norm eigenvectors
  $\frac{1}{\sqrt{2}}(-1, 1)^T$ and $-\frac{1}{\sqrt{5}}(1, 2)^T$ with strict $10^{-4}$ interval
  enclosures matching four-decimal numerical output.
* `Papers.arxiv_2012_12442.steadyCoeff`, `Papers.arxiv_2012_12442.decayCoeff`,
  `Papers.arxiv_2012_12442.twoStateEigenbasis`, and
  `Papers.arxiv_2012_12442.stationaryProbVec`: closed-form eigenbasis coordinates
  $c_1(\mathbf{x}) = (x_0 + x_1)/3$ and $c_2(\mathbf{x}) = (x_1 - 2 x_0)/3$, the associated basis
  of `EuclideanSpace ℝ (Fin 2)`, and the unique unit-sum stationary vector $(1/3, 2/3)^T$.
* `Papers.arxiv_2012_12442.toEuclideanLin_transitionMatrix_pow`,
  `Papers.arxiv_2012_12442.initP`, `Papers.arxiv_2012_12442.initQ`,
  `Papers.arxiv_2012_12442.initR`, and `Papers.arxiv_2012_12442.initS`: exact $k$-step matrix
  power action and exact step-$1$, step-$k$, and four-decimal step-$15$ evaluations for the four
  deterministic initial states.

## Source correspondence

* Section 3.2 (`main.tex`, lines 75–86): definition of $A$, characteristic equation
  $\det(A - \lambda I) = 0$, eigenvalues $1$ and $0.7$, homogeneous equations
  $(A - \lambda I)\mathbf{v} = \mathbf{0}$ with eigenvectors $\mathbf{v}_1 = (1, 2)^T$ and
  $\mathbf{v}_2 = (-1, 1)^T$, $k$-step evolution formula, and worked evolutions from initial states
  $\mathbf{p}, \mathbf{q}, \mathbf{r}, \mathbf{s}$ at $k = 1$ and $k = 15$.
* Section 5 (`main.tex`, line 96): spectral location $0 < \lambda_2 < 1$ of the subdominant
  eigenvalue.
* Appendix A (`main.tex`, lines 103–194): numerical spectral decomposition `[V, D] = eig(A)` and
  $15$-step matrix power iterations `A^i * p`, `A^i * q`, `A^i * r`, `A^i * s`.

## Formalization Notes

None in Section 3.2 or Appendix A (`arXiv:2012.12442v1`). All algebraic eigenvalues, eigenvectors,
and rounded four-decimal numerical outputs in Section 3.2 and Appendix A agree with exact
rational and real arithmetic within $< 5 \times 10^{-5}$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2012_12442

/-! ### 1. Transition matrix and structural properties -/

/-- The concrete $2 \times 2$ column-stochastic transition matrix
$A = \begin{bmatrix} 4/5 & 1/10 \\ 1/5 & 9/10 \end{bmatrix}$. -/
noncomputable def transitionMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 4 / 5
    | 0, 1 => 1 / 10
    | 1, 0 => 1 / 5
    | 1, 1 => 9 / 10

/-- Explicit entrywise formula for `transitionMatrix`. -/
theorem transitionMatrix_def :
    transitionMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 4 / 5
      | 0, 1 => 1 / 10
      | 1, 0 => 1 / 5
      | 1, 1 => 9 / 10 := by
  rfl

@[simp, grind =]
theorem transitionMatrix_zero_zero : transitionMatrix 0 0 = 4 / 5 := by rfl

@[simp, grind =]
theorem transitionMatrix_zero_one : transitionMatrix 0 1 = 1 / 10 := by rfl

@[simp, grind =]
theorem transitionMatrix_one_zero : transitionMatrix 1 0 = 1 / 5 := by rfl

@[simp, grind =]
theorem transitionMatrix_one_one : transitionMatrix 1 1 = 9 / 10 := by rfl

/-- First coordinate of the Euclidean linear action of `transitionMatrix`. -/
theorem toEuclideanLin_transitionMatrix_zero (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin transitionMatrix x 0 = 4 / 5 * x 0 + 1 / 10 * x 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second coordinate of the Euclidean linear action of `transitionMatrix`. -/
theorem toEuclideanLin_transitionMatrix_one (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin transitionMatrix x 1 = 1 / 5 * x 0 + 9 / 10 * x 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every entry of `transitionMatrix` is strictly positive. -/
theorem transitionMatrix_pos : ∀ i j : Fin 2, 0 < transitionMatrix i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Every entry of `transitionMatrix` is nonnegative. -/
theorem transitionMatrix_nonneg : ∀ i j : Fin 2, 0 ≤ transitionMatrix i j :=
  fun i j ↦ (transitionMatrix_pos i j).le

/-- The matrix `transitionMatrix` is column-stochastic: its entries are nonnegative and each column
sums to $1$. -/
theorem transitionMatrix_mem_colStochastic :
    transitionMatrix ∈ Matrix.colStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨transitionMatrix_nonneg, fun j ↦ ?_⟩
  fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

/-- The matrix `transitionMatrix` is not row-stochastic because its first row sums to
$9/10 \neq 1$. -/
theorem transitionMatrix_not_mem_rowStochastic :
    transitionMatrix ∉ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  rintro ⟨-, hrow⟩
  have h0 := hrow 0
  simp [Fin.sum_univ_two] at h0
  norm_num at h0

/-- The matrix `transitionMatrix` is not symmetric because its off-diagonal entries $1/10$ and
$1/5$ differ. -/
theorem transitionMatrix_not_isSymm : ¬ transitionMatrix.IsSymm := by
  intro hsymm
  have h01 : transitionMatrix 1 0 = transitionMatrix 0 1 := by
    simpa using congr_fun (congr_fun hsymm.eq 0) 1
  norm_num at h01

/-- The trace of `transitionMatrix` equals $17/10$. -/
@[simp]
theorem trace_transitionMatrix : Matrix.trace transitionMatrix = 17 / 10 := by
  simp [Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- The determinant of `transitionMatrix` equals $7/10$. -/
@[simp]
theorem det_transitionMatrix : Matrix.det transitionMatrix = 7 / 10 := by
  rw [Matrix.det_fin_two]
  simp
  norm_num

/-! ### 2. Characteristic equation and spectral gap -/

/-- Factored characteristic polynomial identity $\det(A - \mu I) = (\mu - 1)(\mu - 7/10)$ for
`transitionMatrix`. -/
theorem det_transitionMatrix_sub_smul (μ : ℝ) :
    (transitionMatrix - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (μ - 1) * (μ - 7 / 10) := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- The characteristic equation $\det(A - \mu I) = 0$ holds if and only if $\mu = 1$ or
$\mu = 7/10$. -/
theorem det_transitionMatrix_sub_smul_eq_zero_iff (μ : ℝ) :
    (transitionMatrix - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔ μ = 1 ∨ μ = 7 / 10 := by
  rw [det_transitionMatrix_sub_smul, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The subdominant eigenvalue $7/10$ lies strictly between $0$ and $1$. -/
theorem secondEigenvalue_mem_Ioo : (7 / 10 : ℝ) ∈ Set.Ioo 0 1 := by
  simp only [Set.mem_Ioo]
  norm_num

/-- The subdominant eigenvalue $7/10$ has strict modulus bound $|7/10| < 1$. -/
theorem abs_secondEigenvalue_lt_one : |(7 / 10 : ℝ)| < 1 := by
  norm_num

/-! ### 3. Eigenvectors, eigenspaces, and unit eigenvectors -/

/-- Steady-state eigenvector $\mathbf{v}_1 = (1, 2)^T$ associated with eigenvalue $1$. -/
noncomputable def steadyEigenvector : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]

/-- Explicit definition of `steadyEigenvector`. -/
theorem steadyEigenvector_def : steadyEigenvector = !₂[1, 2] := by rfl

@[simp, grind =]
theorem steadyEigenvector_zero : steadyEigenvector 0 = 1 := by rfl

@[simp, grind =]
theorem steadyEigenvector_one : steadyEigenvector 1 = 2 := by rfl

/-- The eigenvector `steadyEigenvector` is nonzero. -/
theorem steadyEigenvector_ne_zero : steadyEigenvector ≠ 0 := by
  intro h
  have h0 : steadyEigenvector 0 = 0 := by simp [h]
  norm_num at h0

/-- Transient decay eigenvector $\mathbf{v}_2 = (-1, 1)^T$ associated with eigenvalue $7/10$. -/
noncomputable def decayEigenvector : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]

/-- Explicit definition of `decayEigenvector`. -/
theorem decayEigenvector_def : decayEigenvector = !₂[-1, 1] := by rfl

@[simp, grind =]
theorem decayEigenvector_zero : decayEigenvector 0 = -1 := by rfl

@[simp, grind =]
theorem decayEigenvector_one : decayEigenvector 1 = 1 := by rfl

/-- The eigenvector `decayEigenvector` is nonzero. -/
theorem decayEigenvector_ne_zero : decayEigenvector ≠ 0 := by
  intro h
  have h1 : decayEigenvector 1 = 0 := by simp [h]
  norm_num at h1

/-- Homogeneous linear system $(A - 1 \cdot I)\mathbf{v}_1 = \mathbf{0}$ for `steadyEigenvector`. -/
theorem transitionMatrix_sub_one_mulVec_steadyEigenvector :
    (transitionMatrix - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
      steadyEigenvector.ofLp = 0 := by
  ext i
  fin_cases i <;>
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num

/-- Homogeneous linear system $(A - \frac{7}{10} I)\mathbf{v}_2 = \mathbf{0}$ for
`decayEigenvector`. -/
theorem transitionMatrix_sub_decay_mulVec_decayEigenvector :
    (transitionMatrix - (7 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
      decayEigenvector.ofLp = 0 := by
  ext i
  fin_cases i <;>
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num

/-- The Euclidean linear operator of `transitionMatrix` fixes `steadyEigenvector`. -/
@[simp]
theorem toEuclideanLin_transitionMatrix_steadyEigenvector :
    Matrix.toEuclideanLin transitionMatrix steadyEigenvector = steadyEigenvector := by
  ext i
  fin_cases i
  · change Matrix.toEuclideanLin transitionMatrix steadyEigenvector 0 = steadyEigenvector 0
    rw [toEuclideanLin_transitionMatrix_zero]
    simp
    norm_num
  · change Matrix.toEuclideanLin transitionMatrix steadyEigenvector 1 = steadyEigenvector 1
    rw [toEuclideanLin_transitionMatrix_one]
    simp
    norm_num

/-- The Euclidean linear operator of `transitionMatrix` scales `decayEigenvector` by $7/10$. -/
@[simp]
theorem toEuclideanLin_transitionMatrix_decayEigenvector :
    Matrix.toEuclideanLin transitionMatrix decayEigenvector =
      (7 / 10 : ℝ) • decayEigenvector := by
  ext i
  fin_cases i
  · change Matrix.toEuclideanLin transitionMatrix decayEigenvector 0 =
        ((7 / 10 : ℝ) • decayEigenvector) 0
    rw [toEuclideanLin_transitionMatrix_zero]
    simp
    norm_num
  · change Matrix.toEuclideanLin transitionMatrix decayEigenvector 1 =
        ((7 / 10 : ℝ) • decayEigenvector) 1
    rw [toEuclideanLin_transitionMatrix_one]
    simp
    norm_num

/-- `steadyEigenvector` is an eigenvector of `Matrix.toEuclideanLin transitionMatrix` with
eigenvalue $1$. -/
theorem hasEigenvector_steadyEigenvector :
    Module.End.HasEigenvector (Matrix.toEuclideanLin transitionMatrix) 1 steadyEigenvector := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, steadyEigenvector_ne_zero⟩
  simp

/-- `decayEigenvector` is an eigenvector of `Matrix.toEuclideanLin transitionMatrix` with
eigenvalue $7/10$. -/
theorem hasEigenvector_decayEigenvector :
    Module.End.HasEigenvector (Matrix.toEuclideanLin transitionMatrix) (7 / 10)
      decayEigenvector := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, decayEigenvector_ne_zero⟩
  simp

/-- A real scalar $\mu$ is an eigenvalue of `Matrix.toEuclideanLin transitionMatrix` if and only if
$\mu = 1$ or $\mu = 7/10$. -/
theorem hasEigenvalue_transitionMatrix_iff (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin transitionMatrix) μ ↔
      μ = 1 ∨ μ = 7 / 10 := by
  constructor
  · intro hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have h0 : 4 / 5 * v 0 + 1 / 10 * v 1 = μ * v 0 := by
      simpa [toEuclideanLin_transitionMatrix_zero] using congr_arg (fun w ↦ w 0) hv_mem
    have h1 : 1 / 5 * v 0 + 9 / 10 * v 1 = μ * v 1 := by
      simpa [toEuclideanLin_transitionMatrix_one] using congr_arg (fun w ↦ w 1) hv_mem
    have hchar0 : (μ - 1) * (μ - 7 / 10) * v 0 = 0 := by
      linear_combination -(μ - 9 / 10) * h0 - (1 / 10) * h1
    have hchar1 : (μ - 1) * (μ - 7 / 10) * v 1 = 0 := by
      linear_combination -(1 / 5) * h0 - (μ - 4 / 5) * h1
    by_contra hnot
    have hprod_ne : (μ - 1) * (μ - 7 / 10) ≠ 0 := by
      rw [mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]
      exact ⟨fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr h)⟩
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hchar0).resolve_left hprod_ne
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hchar1).resolve_left hprod_ne
    apply hv_ne
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  · rintro (rfl | rfl)
    · exact Module.End.hasEigenvalue_of_hasEigenvector hasEigenvector_steadyEigenvector
    · exact Module.End.hasEigenvalue_of_hasEigenvector hasEigenvector_decayEigenvector

/-- The eigenspace of `Matrix.toEuclideanLin transitionMatrix` for eigenvalue $1$ is the real line
spanned by `steadyEigenvector`. -/
theorem eigenspace_transitionMatrix_one :
    Module.End.eigenspace (Matrix.toEuclideanLin transitionMatrix) 1 =
      Submodule.span ℝ {steadyEigenvector} := by
  refine le_antisymm ?_
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hasEigenvector_steadyEigenvector.1)
  intro x hx
  rw [Module.End.mem_eigenspace_iff, one_smul] at hx
  have h0 : 4 / 5 * x 0 + 1 / 10 * x 1 = x 0 := by
    simpa [toEuclideanLin_transitionMatrix_zero] using congr_arg (fun w ↦ w 0) hx
  rw [Submodule.mem_span_singleton]
  refine ⟨x 0, ?_⟩
  ext i
  fin_cases i
  · simp
  · simp
    linarith

/-- The eigenspace of `Matrix.toEuclideanLin transitionMatrix` for eigenvalue $7/10$ is the real
line spanned by `decayEigenvector`. -/
theorem eigenspace_transitionMatrix_decay :
    Module.End.eigenspace (Matrix.toEuclideanLin transitionMatrix) (7 / 10) =
      Submodule.span ℝ {decayEigenvector} := by
  refine le_antisymm ?_
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hasEigenvector_decayEigenvector.1)
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx
  have h0 : 4 / 5 * x 0 + 1 / 10 * x 1 = 7 / 10 * x 0 := by
    simpa [toEuclideanLin_transitionMatrix_zero] using congr_arg (fun w ↦ w 0) hx
  rw [Submodule.mem_span_singleton]
  refine ⟨-x 0, ?_⟩
  ext i
  fin_cases i
  · simp
  · simp
    linarith

/-- The Euclidean norm of `steadyEigenvector` equals $\sqrt{5}$. -/
@[simp]
theorem norm_steadyEigenvector : ‖steadyEigenvector‖ = Real.sqrt 5 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]
  norm_num

/-- The Euclidean norm of `decayEigenvector` equals $\sqrt{2}$. -/
@[simp]
theorem norm_decayEigenvector : ‖decayEigenvector‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]
  norm_num

/-- Unit eigenvector $\frac{1}{\sqrt{2}}(-1, 1)^T$ for eigenvalue $7/10$, matching the first column
of the numerical eigenvector matrix `V` in `[V, D] = eig(A)`. -/
noncomputable def matlabDecayEigenvector : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt 2)⁻¹ • decayEigenvector

/-- Explicit definition of `matlabDecayEigenvector`. -/
theorem matlabDecayEigenvector_def :
    matlabDecayEigenvector = (Real.sqrt 2)⁻¹ • decayEigenvector := by
  rfl

@[simp, grind =]
theorem matlabDecayEigenvector_zero : matlabDecayEigenvector 0 = -(Real.sqrt 2)⁻¹ := by
  simp [matlabDecayEigenvector]

@[simp, grind =]
theorem matlabDecayEigenvector_one : matlabDecayEigenvector 1 = (Real.sqrt 2)⁻¹ := by
  simp [matlabDecayEigenvector]

/-- Unit eigenvector $-\frac{1}{\sqrt{5}}(1, 2)^T$ for eigenvalue $1$, matching the second column
of the numerical eigenvector matrix `V` in `[V, D] = eig(A)`. -/
noncomputable def matlabSteadyEigenvector : EuclideanSpace ℝ (Fin 2) :=
  -(Real.sqrt 5)⁻¹ • steadyEigenvector

/-- Explicit definition of `matlabSteadyEigenvector`. -/
theorem matlabSteadyEigenvector_def :
    matlabSteadyEigenvector = -(Real.sqrt 5)⁻¹ • steadyEigenvector := by
  rfl

@[simp, grind =]
theorem matlabSteadyEigenvector_zero : matlabSteadyEigenvector 0 = -(Real.sqrt 5)⁻¹ := by
  simp [matlabSteadyEigenvector]

@[simp, grind =]
theorem matlabSteadyEigenvector_one : matlabSteadyEigenvector 1 = -((Real.sqrt 5)⁻¹ * 2) := by
  simp [matlabSteadyEigenvector]

/-- `matlabDecayEigenvector` has unit Euclidean norm. -/
@[simp]
theorem norm_matlabDecayEigenvector : ‖matlabDecayEigenvector‖ = 1 := by
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [matlabDecayEigenvector_def, norm_smul, norm_decayEigenvector,
    Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le)]
  exact inv_mul_cancel₀ hsqrt.ne'

/-- `matlabSteadyEigenvector` has unit Euclidean norm. -/
@[simp]
theorem norm_matlabSteadyEigenvector : ‖matlabSteadyEigenvector‖ = 1 := by
  have hsqrt : (0 : ℝ) < Real.sqrt 5 := by positivity
  rw [matlabSteadyEigenvector_def, neg_smul, norm_neg, norm_smul, norm_steadyEigenvector,
    Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le)]
  exact inv_mul_cancel₀ hsqrt.ne'

/-- `matlabDecayEigenvector` is scaled by $7/10$ under `Matrix.toEuclideanLin transitionMatrix`. -/
@[simp]
theorem toEuclideanLin_transitionMatrix_matlabDecayEigenvector :
    Matrix.toEuclideanLin transitionMatrix matlabDecayEigenvector =
      (7 / 10 : ℝ) • matlabDecayEigenvector := by
  rw [matlabDecayEigenvector_def, map_smul, toEuclideanLin_transitionMatrix_decayEigenvector,
    smul_comm]

/-- `matlabSteadyEigenvector` is fixed by `Matrix.toEuclideanLin transitionMatrix`. -/
@[simp]
theorem toEuclideanLin_transitionMatrix_matlabSteadyEigenvector :
    Matrix.toEuclideanLin transitionMatrix matlabSteadyEigenvector = matlabSteadyEigenvector := by
  rw [matlabSteadyEigenvector_def, map_smul, toEuclideanLin_transitionMatrix_steadyEigenvector]

/-- `matlabDecayEigenvector` is a nonzero eigenvector for eigenvalue $7/10$. -/
theorem hasEigenvector_matlabDecayEigenvector :
    Module.End.HasEigenvector (Matrix.toEuclideanLin transitionMatrix) (7 / 10)
      matlabDecayEigenvector := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · exact toEuclideanLin_transitionMatrix_matlabDecayEigenvector
  · intro h
    have hn : ‖matlabDecayEigenvector‖ = 0 := by simp [h]
    rw [norm_matlabDecayEigenvector] at hn
    exact one_ne_zero hn

/-- `matlabSteadyEigenvector` is a nonzero eigenvector for eigenvalue $1$. -/
theorem hasEigenvector_matlabSteadyEigenvector :
    Module.End.HasEigenvector (Matrix.toEuclideanLin transitionMatrix) 1
      matlabSteadyEigenvector := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · simp
  · intro h
    have hn : ‖matlabSteadyEigenvector‖ = 0 := by simp [h]
    rw [norm_matlabSteadyEigenvector] at hn
    exact one_ne_zero hn

private lemma inv_sqrt_two_bounds :
    (7071 / 10000 : ℝ) < (Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹ < 7072 / 10000 := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h_upper_sq : Real.sqrt 2 < 10000 / 7071 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h_lower_sq : (10000 / 7072 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hsqrt_pos]
    simpa using h_upper_sq
  · rw [inv_lt_comm₀ hsqrt_pos (by norm_num)]
    simpa using h_lower_sq

private lemma inv_sqrt_five_bounds :
    (4472 / 10000 : ℝ) < (Real.sqrt 5)⁻¹ ∧ (Real.sqrt 5)⁻¹ < 4473 / 10000 := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 5 := by positivity
  have h_upper_sq : Real.sqrt 5 < 10000 / 4472 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h_lower_sq : (10000 / 4473 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hsqrt_pos]
    simpa using h_upper_sq
  · rw [inv_lt_comm₀ hsqrt_pos (by norm_num)]
    simpa using h_lower_sq

/-- Strict four-decimal interval enclosure $(-0.7072, -0.7071)$ for the first entry of
`matlabDecayEigenvector`. -/
theorem matlabDecayEigenvector_zero_mem_Ioo :
    matlabDecayEigenvector 0 ∈ Set.Ioo (-7072 / 10000) (-7071 / 10000) := by
  obtain ⟨hl, hu⟩ := inv_sqrt_two_bounds
  rw [matlabDecayEigenvector_zero, Set.mem_Ioo]
  constructor <;> linarith

/-- Strict four-decimal interval enclosure $(0.7071, 0.7072)$ for the second entry of
`matlabDecayEigenvector`. -/
theorem matlabDecayEigenvector_one_mem_Ioo :
    matlabDecayEigenvector 1 ∈ Set.Ioo (7071 / 10000) (7072 / 10000) := by
  rw [matlabDecayEigenvector_one, Set.mem_Ioo]
  exact inv_sqrt_two_bounds

/-- Strict four-decimal interval enclosure $(-0.4473, -0.4472)$ for the first entry of
`matlabSteadyEigenvector`. -/
theorem matlabSteadyEigenvector_zero_mem_Ioo :
    matlabSteadyEigenvector 0 ∈ Set.Ioo (-4473 / 10000) (-4472 / 10000) := by
  obtain ⟨hl, hu⟩ := inv_sqrt_five_bounds
  rw [matlabSteadyEigenvector_zero, Set.mem_Ioo]
  constructor <;> linarith

/-- Strict four-decimal interval enclosure $(-0.8945, -0.8944)$ for the second entry of
`matlabSteadyEigenvector`. -/
theorem matlabSteadyEigenvector_one_mem_Ioo :
    matlabSteadyEigenvector 1 ∈ Set.Ioo (-8945 / 10000) (-8944 / 10000) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 5 := by positivity
  have h_upper_sq : Real.sqrt 5 < 20000 / 8944 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h_lower_sq : (20000 / 8945 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hl : (8944 / 20000 : ℝ) < (Real.sqrt 5)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hsqrt_pos]
    simpa using h_upper_sq
  have hu : (Real.sqrt 5)⁻¹ < 8945 / 20000 := by
    rw [inv_lt_comm₀ hsqrt_pos (by norm_num)]
    simpa using h_lower_sq
  rw [matlabSteadyEigenvector_one, Set.mem_Ioo]
  constructor <;> linarith

/-! ### 4. Eigenbasis, explicit coordinates, and unique stationary distribution -/

/-- The ordered pair of eigenvalues $(1, 7/10)$ of `transitionMatrix`. -/
noncomputable def twoStateEigenvalues : Fin 2 → ℝ := ![1, 7 / 10]

/-- Explicit definition of `twoStateEigenvalues`. -/
theorem twoStateEigenvalues_def : twoStateEigenvalues = ![1, 7 / 10] := by rfl

@[simp, grind =]
theorem twoStateEigenvalues_zero : twoStateEigenvalues 0 = 1 := by rfl

@[simp, grind =]
theorem twoStateEigenvalues_one : twoStateEigenvalues 1 = 7 / 10 := by rfl

/-- The subdominant entry `twoStateEigenvalues 1` lies strictly in $(0, 1)$. -/
theorem twoStateEigenvalues_one_mem_Ioo : twoStateEigenvalues 1 ∈ Set.Ioo 0 1 := by
  simpa using secondEigenvalue_mem_Ioo

/-- The subdominant entry `twoStateEigenvalues 1` satisfies $|7/10| < 1$. -/
theorem abs_twoStateEigenvalues_one_lt_one : |twoStateEigenvalues 1| < 1 := by
  simpa using abs_secondEigenvalue_lt_one

/-- Coordinate functional $c_1(\mathbf{x}) = (x_0 + x_1) / 3$ along `steadyEigenvector` in the
eigenbasis expansion $\mathbf{x} = c_1 \mathbf{v}_1 + c_2 \mathbf{v}_2$. -/
noncomputable def steadyCoeff (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 + x 1) / 3

/-- Explicit formula for `steadyCoeff`. -/
@[grind =]
theorem steadyCoeff_def (x : EuclideanSpace ℝ (Fin 2)) :
    steadyCoeff x = (x 0 + x 1) / 3 := by
  rfl

/-- Coordinate functional $c_2(\mathbf{x}) = (x_1 - 2 x_0) / 3$ along `decayEigenvector` in the
eigenbasis expansion $\mathbf{x} = c_1 \mathbf{v}_1 + c_2 \mathbf{v}_2$. -/
noncomputable def decayCoeff (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 1 - 2 * x 0) / 3

/-- Explicit formula for `decayCoeff`. -/
@[grind =]
theorem decayCoeff_def (x : EuclideanSpace ℝ (Fin 2)) :
    decayCoeff x = (x 1 - 2 * x 0) / 3 := by
  rfl

@[simp]
theorem steadyCoeff_zero : steadyCoeff 0 = 0 := by
  simp [steadyCoeff]

@[simp]
theorem decayCoeff_zero : decayCoeff 0 = 0 := by
  simp [decayCoeff]

/-- `steadyCoeff` is additive on `EuclideanSpace ℝ (Fin 2)`. -/
theorem steadyCoeff_add (x y : EuclideanSpace ℝ (Fin 2)) :
    steadyCoeff (x + y) = steadyCoeff x + steadyCoeff y := by
  simp [steadyCoeff]
  ring

/-- `steadyCoeff` is homogeneous with respect to real scalar multiplication. -/
theorem steadyCoeff_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    steadyCoeff (c • x) = c * steadyCoeff x := by
  simp [steadyCoeff]
  ring

/-- `steadyCoeff` preserves vector subtraction on `EuclideanSpace ℝ (Fin 2)`. -/
theorem steadyCoeff_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    steadyCoeff (x - y) = steadyCoeff x - steadyCoeff y := by
  simp [steadyCoeff]
  ring

/-- `decayCoeff` is additive on `EuclideanSpace ℝ (Fin 2)`. -/
theorem decayCoeff_add (x y : EuclideanSpace ℝ (Fin 2)) :
    decayCoeff (x + y) = decayCoeff x + decayCoeff y := by
  simp [decayCoeff]
  ring

/-- `decayCoeff` is homogeneous with respect to real scalar multiplication. -/
theorem decayCoeff_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    decayCoeff (c • x) = c * decayCoeff x := by
  simp [decayCoeff]
  ring

/-- `decayCoeff` preserves vector subtraction on `EuclideanSpace ℝ (Fin 2)`. -/
theorem decayCoeff_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    decayCoeff (x - y) = decayCoeff x - decayCoeff y := by
  simp [decayCoeff]
  ring

@[simp]
theorem steadyCoeff_steadyEigenvector : steadyCoeff steadyEigenvector = 1 := by
  simp [steadyCoeff]
  norm_num

@[simp]
theorem steadyCoeff_decayEigenvector : steadyCoeff decayEigenvector = 0 := by
  simp [steadyCoeff]

@[simp]
theorem decayCoeff_steadyEigenvector : decayCoeff steadyEigenvector = 0 := by
  simp [decayCoeff]

@[simp]
theorem decayCoeff_decayEigenvector : decayCoeff decayEigenvector = 1 := by
  simp [decayCoeff]
  norm_num

/-- Every vector $\mathbf{x} \in \mathbb{R}^2$ decomposes as
$\mathbf{x} = c_1(\mathbf{x})\mathbf{v}_1 + c_2(\mathbf{x})\mathbf{v}_2$. -/
theorem eq_steadyCoeff_smul_add_decayCoeff_smul (x : EuclideanSpace ℝ (Fin 2)) :
    x = steadyCoeff x • steadyEigenvector + decayCoeff x • decayEigenvector := by
  ext i
  fin_cases i
  · simp [steadyCoeff, decayCoeff]
    ring
  · simp [steadyCoeff, decayCoeff]
    ring

/-- Uniqueness of the eigenbasis decomposition: a vector $\mathbf{x}$ equals
$c_1 \mathbf{v}_1 + c_2 \mathbf{v}_2$ if and only if $c_1 = c_1(\mathbf{x})$ and
$c_2 = c_2(\mathbf{x})$. -/
theorem eq_smul_steadyEigenvector_add_smul_decayEigenvector_iff
    (x : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) :
    x = c₁ • steadyEigenvector + c₂ • decayEigenvector ↔
      c₁ = steadyCoeff x ∧ c₂ = decayCoeff x := by
  constructor
  · intro hx
    have h0 : x 0 = c₁ + -c₂ := by
      simpa using congr_arg (fun w ↦ w 0) hx
    have h1 : x 1 = c₁ * 2 + c₂ := by
      simpa using congr_arg (fun w ↦ w 1) hx
    rw [steadyCoeff_def, decayCoeff_def]
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact eq_steadyCoeff_smul_add_decayCoeff_smul x

private noncomputable def twoStateCoordEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![steadyCoeff x, decayCoeff x]
  map_add' x y := by
    ext i
    fin_cases i
    · simp [steadyCoeff_add]
    · simp [decayCoeff_add]
  map_smul' c x := by
    ext i
    fin_cases i
    · simp [steadyCoeff_smul]
    · simp [decayCoeff_smul]
  invFun c := c 0 • steadyEigenvector + c 1 • decayEigenvector
  left_inv x := (eq_steadyCoeff_smul_add_decayCoeff_smul x).symm
  right_inv c := by
    ext i
    fin_cases i
    · simp [steadyCoeff_add, steadyCoeff_smul]
    · simp [decayCoeff_add, decayCoeff_smul]

/-- Eigenbasis $(\mathbf{v}_1, \mathbf{v}_2)$ of `EuclideanSpace ℝ (Fin 2)` diagonalizing
`Matrix.toEuclideanLin transitionMatrix`. -/
noncomputable def twoStateEigenbasis :
    Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Module.Basis.ofEquivFun twoStateCoordEquiv

@[simp]
theorem twoStateEigenbasis_zero : twoStateEigenbasis 0 = steadyEigenvector := by
  rw [twoStateEigenbasis, Module.Basis.coe_ofEquivFun]
  change (Pi.single 0 1 : Fin 2 → ℝ) 0 • steadyEigenvector +
      (Pi.single 0 1 : Fin 2 → ℝ) 1 • decayEigenvector = steadyEigenvector
  simp

@[simp]
theorem twoStateEigenbasis_one : twoStateEigenbasis 1 = decayEigenvector := by
  rw [twoStateEigenbasis, Module.Basis.coe_ofEquivFun]
  change (Pi.single 1 1 : Fin 2 → ℝ) 0 • steadyEigenvector +
      (Pi.single 1 1 : Fin 2 → ℝ) 1 • decayEigenvector = decayEigenvector
  simp

/-- Explicit vector lookup formula for `twoStateEigenbasis`. -/
theorem twoStateEigenbasis_apply (j : Fin 2) :
    twoStateEigenbasis j = ![steadyEigenvector, decayEigenvector] j := by
  fin_cases j <;> simp

@[simp]
theorem twoStateEigenbasis_repr_zero (x : EuclideanSpace ℝ (Fin 2)) :
    twoStateEigenbasis.repr x 0 = steadyCoeff x := by
  rfl

@[simp]
theorem twoStateEigenbasis_repr_one (x : EuclideanSpace ℝ (Fin 2)) :
    twoStateEigenbasis.repr x 1 = decayCoeff x := by
  rfl

/-- Each basis vector of `twoStateEigenbasis` is scaled by the corresponding entry of
`twoStateEigenvalues` under `Matrix.toEuclideanLin transitionMatrix`. -/
theorem toEuclideanLin_transitionMatrix_twoStateEigenbasis (j : Fin 2) :
    Matrix.toEuclideanLin transitionMatrix (twoStateEigenbasis j) =
      twoStateEigenvalues j • twoStateEigenbasis j := by
  fin_cases j <;> simp

/-- Unique stationary probability distribution $\boldsymbol{\pi} = (1/3, 2/3)^T$ of
`transitionMatrix`. -/
noncomputable def stationaryProbVec : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 2 / 3]

/-- Explicit definition of `stationaryProbVec`. -/
theorem stationaryProbVec_def : stationaryProbVec = !₂[1 / 3, 2 / 3] := by rfl

@[simp, grind =]
theorem stationaryProbVec_zero : stationaryProbVec 0 = 1 / 3 := by rfl

@[simp, grind =]
theorem stationaryProbVec_one : stationaryProbVec 1 = 2 / 3 := by rfl

/-- `stationaryProbVec` equals $(1/3)\mathbf{v}_1$. -/
theorem stationaryProbVec_eq_smul_steadyEigenvector :
    stationaryProbVec = (1 / 3 : ℝ) • steadyEigenvector := by
  ext i
  fin_cases i
  · simp
  · simp
    norm_num

/-- Every coordinate of `stationaryProbVec` is strictly positive. -/
theorem stationaryProbVec_pos : ∀ i : Fin 2, 0 < stationaryProbVec i := by
  intro i
  fin_cases i <;> simp

/-- Every coordinate of `stationaryProbVec` is nonnegative. -/
theorem stationaryProbVec_nonneg : ∀ i : Fin 2, 0 ≤ stationaryProbVec i :=
  fun i ↦ (stationaryProbVec_pos i).le

/-- The coordinates of `stationaryProbVec` sum to $1$. -/
theorem sum_stationaryProbVec : ∑ i : Fin 2, stationaryProbVec i = 1 := by
  simp [Fin.sum_univ_two]
  norm_num

@[simp]
theorem steadyCoeff_stationaryProbVec : steadyCoeff stationaryProbVec = 1 / 3 := by
  simp [steadyCoeff]
  norm_num

@[simp]
theorem decayCoeff_stationaryProbVec : decayCoeff stationaryProbVec = 0 := by
  simp [decayCoeff]
  norm_num

/-- Any vector whose coordinates sum to $1$ has steady-state coefficient $1/3$. -/
theorem steadyCoeff_of_sum_eq_one {x : EuclideanSpace ℝ (Fin 2)} (hx : ∑ i : Fin 2, x i = 1) :
    steadyCoeff x = 1 / 3 := by
  rw [Fin.sum_univ_two] at hx
  rw [steadyCoeff_def, hx]

/-- `stationaryProbVec` is invariant under `Matrix.toEuclideanLin transitionMatrix`. -/
@[simp]
theorem toEuclideanLin_transitionMatrix_stationaryProbVec :
    Matrix.toEuclideanLin transitionMatrix stationaryProbVec = stationaryProbVec := by
  rw [stationaryProbVec_eq_smul_steadyEigenvector, map_smul,
    toEuclideanLin_transitionMatrix_steadyEigenvector]

/-- Among vectors whose coordinates sum to $1$, `stationaryProbVec` is the unique fixed point of
`Matrix.toEuclideanLin transitionMatrix`. -/
theorem toEuclideanLin_transitionMatrix_eq_self_iff_of_sum_eq_one
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ∑ i : Fin 2, x i = 1) :
    Matrix.toEuclideanLin transitionMatrix x = x ↔ x = stationaryProbVec := by
  constructor
  · intro hfix
    rw [Fin.sum_univ_two] at hx
    have h0 : 4 / 5 * x 0 + 1 / 10 * x 1 = x 0 := by
      simpa [toEuclideanLin_transitionMatrix_zero] using congr_arg (fun w ↦ w 0) hfix
    ext i
    fin_cases i
    · simp
      linarith
    · simp
      linarith
  · rintro rfl
    exact toEuclideanLin_transitionMatrix_stationaryProbVec

/-! ### 5. Closed-form $k$-step matrix power action and worked trajectories -/

/-- The $k$-th power of `transitionMatrix` fixes `steadyEigenvector` for every
$k \in \mathbb{N}$. -/
theorem toEuclideanLin_transitionMatrix_pow_steadyEigenvector (k : ℕ) :
    Matrix.toEuclideanLin (transitionMatrix ^ k) steadyEigenvector = steadyEigenvector := by
  rw [Matrix.toLpLin_pow, hasEigenvector_steadyEigenvector.pow_apply, one_pow, one_smul]

/-- The $k$-th power of `transitionMatrix` scales `decayEigenvector` by $(7/10)^k$ for every
$k \in \mathbb{N}$. -/
theorem toEuclideanLin_transitionMatrix_pow_decayEigenvector (k : ℕ) :
    Matrix.toEuclideanLin (transitionMatrix ^ k) decayEigenvector =
      ((7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [Matrix.toLpLin_pow, hasEigenvector_decayEigenvector.pow_apply]

/-- Closed-form $k$-step evolution under `transitionMatrix`:
$A^k \mathbf{x} = c_1(\mathbf{x})\mathbf{v}_1 + c_2(\mathbf{x})(7/10)^k \mathbf{v}_2$. -/
theorem toEuclideanLin_transitionMatrix_pow (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (transitionMatrix ^ k) x =
      steadyCoeff x • steadyEigenvector +
        (decayCoeff x * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  conv_lhs => rw [eq_steadyCoeff_smul_add_decayCoeff_smul x]
  rw [map_add, map_smul, map_smul, toEuclideanLin_transitionMatrix_pow_steadyEigenvector,
    toEuclideanLin_transitionMatrix_pow_decayEigenvector, smul_smul]

/-- Closed-form $k$-step evolution for any unit-sum vector $\mathbf{x}$:
$A^k \mathbf{x} = \boldsymbol{\pi} + c_2(\mathbf{x})(7/10)^k \mathbf{v}_2$. -/
theorem toEuclideanLin_transitionMatrix_pow_of_sum_eq_one (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ∑ i : Fin 2, x i = 1) :
    Matrix.toEuclideanLin (transitionMatrix ^ k) x =
      stationaryProbVec + (decayCoeff x * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [toEuclideanLin_transitionMatrix_pow, steadyCoeff_of_sum_eq_one hx,
    ← stationaryProbVec_eq_smul_steadyEigenvector]

/-- First worked initial vector $\mathbf{p} = (2, 4)^T$, lying on the steady-state eigenspace. -/
noncomputable def initP : EuclideanSpace ℝ (Fin 2) := !₂[2, 4]

/-- Explicit definition of `initP`. -/
theorem initP_def : initP = !₂[2, 4] := by rfl

@[simp, grind =]
theorem initP_zero : initP 0 = 2 := by rfl

@[simp, grind =]
theorem initP_one : initP 1 = 4 := by rfl

/-- Second worked initial vector $\mathbf{q} = (-6, 6)^T$, lying on the transient decay
eigenspace. -/
noncomputable def initQ : EuclideanSpace ℝ (Fin 2) := !₂[-6, 6]

/-- Explicit definition of `initQ`. -/
theorem initQ_def : initQ = !₂[-6, 6] := by rfl

@[simp, grind =]
theorem initQ_zero : initQ 0 = -6 := by rfl

@[simp, grind =]
theorem initQ_one : initQ 1 = 6 := by rfl

/-- Third worked initial vector $\mathbf{r} = (7, 2)^T$. -/
noncomputable def initR : EuclideanSpace ℝ (Fin 2) := !₂[7, 2]

/-- Explicit definition of `initR`. -/
theorem initR_def : initR = !₂[7, 2] := by rfl

@[simp, grind =]
theorem initR_zero : initR 0 = 7 := by rfl

@[simp, grind =]
theorem initR_one : initR 1 = 2 := by rfl

/-- Fourth worked initial vector $\mathbf{s} = (-5, -4)^T$. -/
noncomputable def initS : EuclideanSpace ℝ (Fin 2) := !₂[-5, -4]

/-- Explicit definition of `initS`. -/
theorem initS_def : initS = !₂[-5, -4] := by rfl

@[simp, grind =]
theorem initS_zero : initS 0 = -5 := by rfl

@[simp, grind =]
theorem initS_one : initS 1 = -4 := by rfl

@[simp]
theorem steadyCoeff_initP : steadyCoeff initP = 2 := by
  simp [steadyCoeff]
  norm_num

@[simp]
theorem decayCoeff_initP : decayCoeff initP = 0 := by
  simp [decayCoeff]
  norm_num

@[simp]
theorem steadyCoeff_initQ : steadyCoeff initQ = 0 := by
  simp [steadyCoeff]

@[simp]
theorem decayCoeff_initQ : decayCoeff initQ = 6 := by
  simp [decayCoeff]
  norm_num

@[simp]
theorem steadyCoeff_initR : steadyCoeff initR = 3 := by
  simp [steadyCoeff]
  norm_num

@[simp]
theorem decayCoeff_initR : decayCoeff initR = -4 := by
  simp [decayCoeff]
  norm_num

@[simp]
theorem steadyCoeff_initS : steadyCoeff initS = -3 := by
  simp [steadyCoeff]
  norm_num

@[simp]
theorem decayCoeff_initS : decayCoeff initS = 2 := by
  simp [decayCoeff]
  norm_num

/-- One-step image of $\mathbf{p}$: $A \mathbf{p} = (2, 4)^T = \mathbf{p}$. -/
@[simp]
theorem toEuclideanLin_transitionMatrix_initP :
    Matrix.toEuclideanLin transitionMatrix initP = !₂[2, 4] := by
  ext i
  fin_cases i
  · change Matrix.toEuclideanLin transitionMatrix initP 0 = (!₂[2, 4] : EuclideanSpace ℝ (Fin 2)) 0
    rw [toEuclideanLin_transitionMatrix_zero]
    simp
    norm_num
  · change Matrix.toEuclideanLin transitionMatrix initP 1 = (!₂[2, 4] : EuclideanSpace ℝ (Fin 2)) 1
    rw [toEuclideanLin_transitionMatrix_one]
    simp
    norm_num

/-- Exact invariance of $\mathbf{p}$ under every power $A^k$: $A^k \mathbf{p} = \mathbf{p}$. -/
theorem toEuclideanLin_transitionMatrix_pow_initP (k : ℕ) :
    Matrix.toEuclideanLin (transitionMatrix ^ k) initP = initP := by
  rw [toEuclideanLin_transitionMatrix_pow, steadyCoeff_initP, decayCoeff_initP, zero_mul,
    zero_smul, add_zero]
  ext i
  fin_cases i
  · simp
  · simp
    norm_num

/-- One-step image of $\mathbf{q}$: $A \mathbf{q} = (-21/5, 21/5)^T = (-4.2, 4.2)^T$. -/
theorem toEuclideanLin_transitionMatrix_initQ :
    Matrix.toEuclideanLin transitionMatrix initQ = !₂[-21 / 5, 21 / 5] := by
  ext i
  fin_cases i
  · change Matrix.toEuclideanLin transitionMatrix initQ 0 =
        (!₂[-21 / 5, 21 / 5] : EuclideanSpace ℝ (Fin 2)) 0
    rw [toEuclideanLin_transitionMatrix_zero]
    simp
    norm_num
  · change Matrix.toEuclideanLin transitionMatrix initQ 1 =
        (!₂[-21 / 5, 21 / 5] : EuclideanSpace ℝ (Fin 2)) 1
    rw [toEuclideanLin_transitionMatrix_one]
    simp
    norm_num

/-- Exact $k$-step image of $\mathbf{q}$: $A^k \mathbf{q} = 6 (7/10)^k \mathbf{v}_2$. -/
theorem toEuclideanLin_transitionMatrix_pow_initQ (k : ℕ) :
    Matrix.toEuclideanLin (transitionMatrix ^ k) initQ =
      (6 * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [toEuclideanLin_transitionMatrix_pow, steadyCoeff_initQ, decayCoeff_initQ, zero_smul,
    zero_add]

/-- One-step image of $\mathbf{r}$: $A \mathbf{r} = (29/5, 16/5)^T = (5.8, 3.2)^T$. -/
theorem toEuclideanLin_transitionMatrix_initR :
    Matrix.toEuclideanLin transitionMatrix initR = !₂[29 / 5, 16 / 5] := by
  ext i
  fin_cases i
  · change Matrix.toEuclideanLin transitionMatrix initR 0 =
        (!₂[29 / 5, 16 / 5] : EuclideanSpace ℝ (Fin 2)) 0
    rw [toEuclideanLin_transitionMatrix_zero]
    simp
    norm_num
  · change Matrix.toEuclideanLin transitionMatrix initR 1 =
        (!₂[29 / 5, 16 / 5] : EuclideanSpace ℝ (Fin 2)) 1
    rw [toEuclideanLin_transitionMatrix_one]
    simp
    norm_num

/-- Exact $k$-step image of $\mathbf{r}$:
$A^k \mathbf{r} = 3 \mathbf{v}_1 - 4 (7/10)^k \mathbf{v}_2$. -/
theorem toEuclideanLin_transitionMatrix_pow_initR (k : ℕ) :
    Matrix.toEuclideanLin (transitionMatrix ^ k) initR =
      (3 : ℝ) • steadyEigenvector + (-4 * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [toEuclideanLin_transitionMatrix_pow, steadyCoeff_initR, decayCoeff_initR]

/-- One-step image of $\mathbf{s}$: $A \mathbf{s} = (-22/5, -23/5)^T = (-4.4, -4.6)^T$. -/
theorem toEuclideanLin_transitionMatrix_initS :
    Matrix.toEuclideanLin transitionMatrix initS = !₂[-22 / 5, -23 / 5] := by
  ext i
  fin_cases i
  · change Matrix.toEuclideanLin transitionMatrix initS 0 =
        (!₂[-22 / 5, -23 / 5] : EuclideanSpace ℝ (Fin 2)) 0
    rw [toEuclideanLin_transitionMatrix_zero]
    simp
    norm_num
  · change Matrix.toEuclideanLin transitionMatrix initS 1 =
        (!₂[-22 / 5, -23 / 5] : EuclideanSpace ℝ (Fin 2)) 1
    rw [toEuclideanLin_transitionMatrix_one]
    simp
    norm_num

/-- Exact $k$-step image of $\mathbf{s}$:
$A^k \mathbf{s} = -3 \mathbf{v}_1 + 2 (7/10)^k \mathbf{v}_2$. -/
theorem toEuclideanLin_transitionMatrix_pow_initS (k : ℕ) :
    Matrix.toEuclideanLin (transitionMatrix ^ k) initS =
      (-3 : ℝ) • steadyEigenvector + (2 * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [toEuclideanLin_transitionMatrix_pow, steadyCoeff_initS, decayCoeff_initS]

/-- Coordinatewise four-decimal accuracy of $A^{15}\mathbf{q}$ against $(-0.0285, 0.0285)^T$ within
error $< 1/20000 = 5 \times 10^{-5}$. -/
theorem abs_toEuclideanLin_transitionMatrix_pow_fifteen_initQ_sub_lt (i : Fin 2) :
    |Matrix.toEuclideanLin (transitionMatrix ^ 15) initQ i -
        (!₂[-285 / 10000, 285 / 10000] : EuclideanSpace ℝ (Fin 2)) i| < 1 / 20000 := by
  rw [toEuclideanLin_transitionMatrix_pow_initQ]
  fin_cases i <;> simp <;> norm_num

/-- Euclidean norm accuracy of $A^{15}\mathbf{q}$ against $(-0.0285, 0.0285)^T$ within
$< 1/20000$. -/
theorem norm_toEuclideanLin_transitionMatrix_pow_fifteen_initQ_sub_lt :
    ‖Matrix.toEuclideanLin (transitionMatrix ^ 15) initQ -
        !₂[-285 / 10000, 285 / 10000]‖ < 1 / 20000 := by
  rw [toEuclideanLin_transitionMatrix_pow_initQ, EuclideanSpace.norm_eq,
    Real.sqrt_lt' (by norm_num)]
  simp [Fin.sum_univ_two]
  norm_num

/-- Coordinatewise four-decimal accuracy of $A^{15}\mathbf{r}$ against $(3.019, 5.981)^T$ within
error $< 1/20000 = 5 \times 10^{-5}$. -/
theorem abs_toEuclideanLin_transitionMatrix_pow_fifteen_initR_sub_lt (i : Fin 2) :
    |Matrix.toEuclideanLin (transitionMatrix ^ 15) initR i -
        (!₂[3019 / 1000, 5981 / 1000] : EuclideanSpace ℝ (Fin 2)) i| < 1 / 20000 := by
  rw [toEuclideanLin_transitionMatrix_pow_initR]
  fin_cases i <;> simp <;> norm_num

/-- Euclidean norm accuracy of $A^{15}\mathbf{r}$ against $(3.019, 5.981)^T$ within $< 1/20000$. -/
theorem norm_toEuclideanLin_transitionMatrix_pow_fifteen_initR_sub_lt :
    ‖Matrix.toEuclideanLin (transitionMatrix ^ 15) initR -
        !₂[3019 / 1000, 5981 / 1000]‖ < 1 / 20000 := by
  rw [toEuclideanLin_transitionMatrix_pow_initR, EuclideanSpace.norm_eq,
    Real.sqrt_lt' (by norm_num)]
  simp [Fin.sum_univ_two]
  norm_num

/-- Coordinatewise four-decimal accuracy of $A^{15}\mathbf{s}$ against $(-3.0095, -5.9905)^T$
within error $< 1/20000 = 5 \times 10^{-5}$. -/
theorem abs_toEuclideanLin_transitionMatrix_pow_fifteen_initS_sub_lt (i : Fin 2) :
    |Matrix.toEuclideanLin (transitionMatrix ^ 15) initS i -
        (!₂[-30095 / 10000, -59905 / 10000] : EuclideanSpace ℝ (Fin 2)) i| < 1 / 20000 := by
  rw [toEuclideanLin_transitionMatrix_pow_initS]
  fin_cases i <;> simp <;> norm_num

/-- Euclidean norm accuracy of $A^{15}\mathbf{s}$ against $(-3.0095, -5.9905)^T$ within
$< 1/20000$. -/
theorem norm_toEuclideanLin_transitionMatrix_pow_fifteen_initS_sub_lt :
    ‖Matrix.toEuclideanLin (transitionMatrix ^ 15) initS -
        !₂[-30095 / 10000, -59905 / 10000]‖ < 1 / 20000 := by
  rw [toEuclideanLin_transitionMatrix_pow_initS, EuclideanSpace.norm_eq,
    Real.sqrt_lt' (by norm_num)]
  simp [Fin.sum_univ_two]
  norm_num

end Papers.arxiv_2012_12442
