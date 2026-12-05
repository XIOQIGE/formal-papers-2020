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

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_2012_12442.LinearEvolution
public import Papers.arxiv_2012_12442.TwoStateChain

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady-State Convergence, Spectral vs. Orthogonal Projection, and Reversible Geometry

This module completes the formalization of `arXiv:2012.12442v1` under standard Lean axioms,
connecting the general eigenbasis evolution theory to the concrete two-state Markov chain,
establishing the affine decay geometry and geometric contraction rate, analyzing the statement
discrepancy concerning orthogonal projection onto the unit eigenspace, and proving both sharp
repairs together with a symmetric doubly-stochastic positive benchmark:

1. **Concrete steady-state evolution and convergence**: closed-form `euclideanOrbit` representation
   on `transitionMatrix`, asymptotic convergence $\mathbf{x}_k \to c_1(\mathbf{x}_0)\mathbf{v}_1$
   instantiated from `tendsto_euclideanOrbit_of_eigenbasis`, convergence of every probability
   vector to `stationaryProbVec`, and exact asymptotic limits of the four worked trajectories
   $\mathbf{p}, \mathbf{q}, \mathbf{r}, \mathbf{s}$.
2. **Affine decay direction and geometric contraction**: transient residual formula along
   $\mathbf{v}_2 = (-1, 1)^T$, single-step increment direction, closed-form Euclidean distance
   $|c_2(\mathbf{x}_0)|\sqrt{2}\,(7/10)^k$, exact $(7/10)$-contraction per step, and strict
   distance decrease outside the unit eigenspace.
3. **Euclidean non-orthogonality and intended-domain counterexamples**: computation of the
   Euclidean inner products $\langle \mathbf{v}_1, \mathbf{v}_2 \rangle = 1$ and
   $\langle \hat{\mathbf{v}}_1, \hat{\mathbf{v}}_2 \rangle = -1/\sqrt{10}$, closed-form formula
   for the Euclidean orthogonal projection onto `steadyEigenspace`, exact coincidence criterion
   $c_2(\mathbf{x}) = 0$, and explicit counterexamples on the worked states
   $\mathbf{q}, \mathbf{r}, \mathbf{s}$ as well as the genuine Markov probability state
   $\mathbf{e}_0 = (1, 0)^T$.
4. **Sharp repaired projection characterizations**:
   * *Oblique spectral projection* (`steadySpectralProj`): idempotent rank-one projection onto
     `steadyEigenspace` along the $(7/10)$-eigenspace to which `euclideanOrbit transitionMatrix x₀`
     converges for all $\mathbf{x}_0 \in \mathbb{R}^2$.
   * *Detailed-balance $\boldsymbol{\pi}^{-1}$-weighted inner product* (`stationaryInner`):
     detailed balance of `transitionMatrix` with respect to `stationaryProbVec`, symmetry,
     bilinearity, positive definiteness, self-adjointness of `transitionMatrix`,
     $\boldsymbol{\pi}^{-1}$-orthogonality of $(\mathbf{v}_1, \mathbf{v}_2)$, and unique
     variational/orthogonal-projection characterization of `steadySpectralProj`.
5. **Symmetric doubly-stochastic positive benchmark**: the $2 \times 2$ symmetric doubly-stochastic
   matrix with entries $17/20$ and $3/20$ sharing eigenvalues $\{1, 7/10\}$ with
   `transitionMatrix`, whose trajectories converge to the standard Euclidean orthogonal projection
   onto its unit eigenspace for every initial state.

## Main declarations

* `Papers.arxiv_2012_12442.euclideanOrbit_transitionMatrix`,
  `Papers.arxiv_2012_12442.tendsto_euclideanOrbit_transitionMatrix`,
  `Papers.arxiv_2012_12442.tendsto_euclideanOrbit_transitionMatrix_stationaryProbVec`:
  closed-form orbit and asymptotic steady-state convergence for `transitionMatrix`.
* `Papers.arxiv_2012_12442.euclideanOrbit_transitionMatrix_sub_steady`,
  `Papers.arxiv_2012_12442.euclideanOrbit_transitionMatrix_succ_sub`,
  `Papers.arxiv_2012_12442.norm_euclideanOrbit_transitionMatrix_sub_steady_succ`,
  `Papers.arxiv_2012_12442.norm_euclideanOrbit_transitionMatrix_sub_steady_succ_lt`:
  affine decay along `decayEigenvector` and strict geometric contraction in Euclidean norm.
* `Papers.arxiv_2012_12442.inner_steadyEigenvector_decayEigenvector`,
  `Papers.arxiv_2012_12442.inner_matlabSteadyEigenvector_matlabDecayEigenvector`,
  `Papers.arxiv_2012_12442.steadyEigenspace`,
  `Papers.arxiv_2012_12442.starProjection_steadyEigenspace_apply`,
  `Papers.arxiv_2012_12442.steadyCoeff_smul_eq_starProjection_steadyEigenspace_iff`,
  `Papers.arxiv_2012_12442.pureStateZero`:
  Euclidean non-orthogonality, orthogonal projection formula, exact coincidence criterion, and
  intended-domain counterexamples.
* `Papers.arxiv_2012_12442.steadySpectralProj`,
  `Papers.arxiv_2012_12442.transitionMatrix_detailed_balance`,
  `Papers.arxiv_2012_12442.stationaryInner`,
  `Papers.arxiv_2012_12442.eq_steadySpectralProj_iff_stationaryInner_eq_zero`,
  `Papers.arxiv_2012_12442.stationaryInner_sub_steadySpectralProj_lt`:
  oblique spectral projection and reversible $\boldsymbol{\pi}^{-1}$-weighted orthogonal projection
  characterization.
* `Papers.arxiv_2012_12442.symmStochasticMatrix`,
  `Papers.arxiv_2012_12442.symmEigenbasis`,
  `Papers.arxiv_2012_12442.tendsto_euclideanOrbit_symmStochasticMatrix_starProjection`:
  symmetric doubly-stochastic Markov chain benchmark with genuine Euclidean orthogonal-projection
  convergence.

## Source correspondence

* Section 3.2 (`main.tex`, lines 76–86): long-term convergence
  $\mathbf{x}_k \to c_1 \mathbf{v}_1$ and asymptotic limits of $\mathbf{p}, \mathbf{q}, \mathbf{r},
  \mathbf{s}$.
* Section 4, paragraph 1 (`main.tex`, lines 88–90): convergence
  toward $\mathrm{span}_{\mathbb{R}}\{(1, 2)^T\}$ along trajectories parallel to $(-1, 1)^T$.
* Section 4, paragraph 2 & Section 5 (`main.tex`, lines 91–97):
  orthogonality and orthogonal-projection discussion for the eigenvectors of $A$, together with the
  spectral location $0 < \lambda_2 < 1$ and $\lambda_1 = 1$.

## Formalization Notes

* Section 4, paragraph 2 (`arXiv:2012.12442v1`, lines 91–93) and Section 5 (line 96) state that the
  eigenvectors of $A$ are orthogonal in $\mathbb{R}^2$ and conclude that the long-term limit of
  $\mathbf{x}_k = A^k \mathbf{x}_0$ is the orthogonal projection of $\mathbf{x}_0$ onto the
  eigenspace for eigenvalue $1$. Because $A$ is column-stochastic but non-symmetric, its
  eigenvectors $\mathbf{v}_1 = (1, 2)^T$ and $\mathbf{v}_2 = (-1, 1)^T$ satisfy
  $\langle \mathbf{v}_1, \mathbf{v}_2 \rangle = 1 \neq 0$ under the standard Euclidean inner
  product (and the unit eigenvectors satisfy
  $\langle \hat{\mathbf{v}}_1, \hat{\mathbf{v}}_2 \rangle = -1/\sqrt{10} \neq 0$). Consequently,
  the Euclidean orthogonal projection onto `steadyEigenspace` disagrees with the true limit
  $c_1(\mathbf{x}_0)\mathbf{v}_1$ whenever $c_2(\mathbf{x}_0) \neq 0$, including on the worked
  states $\mathbf{q}, \mathbf{r}, \mathbf{s}$ and on the Markov probability state
  $\mathbf{e}_0 = (1, 0)^T$ (whose Euclidean orthogonal projection $(1/5, 2/5)^T$ has coordinate
  sum $3/5 \neq 1$). The statement holds sharply either when interpreted via the oblique spectral
  projection `steadySpectralProj` along $\mathrm{span}_{\mathbb{R}}\{\mathbf{v}_2\}$, when
  $\mathbb{R}^2$ is equipped with the reversible $\boldsymbol{\pi}^{-1}$-weighted inner product
  `stationaryInner`, or when $A$ is symmetric doubly-stochastic (`symmStochasticMatrix`).
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2012_12442

/-! ### 1. Concrete steady-state evolution and convergence for `transitionMatrix` -/

private lemma abs_twoStateEigenvalues_lt_one_of_ne_zero :
    ∀ j : Fin 2, j ≠ 0 → |twoStateEigenvalues j| < 1 := by
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · exact abs_twoStateEigenvalues_one_lt_one

/-- Closed-form $k$-step `euclideanOrbit` formula for `transitionMatrix`:
$\mathbf{x}_k = c_1(\mathbf{x}_0)\mathbf{v}_1 + c_2(\mathbf{x}_0)(7/10)^k \mathbf{v}_2$. -/
theorem euclideanOrbit_transitionMatrix (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    euclideanOrbit transitionMatrix x₀ k =
      steadyCoeff x₀ • steadyEigenvector +
        (decayCoeff x₀ * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [euclideanOrbit_eq_toEuclideanLin_pow, toEuclideanLin_transitionMatrix_pow]

/-- Closed-form $k$-step `euclideanOrbit` formula for `transitionMatrix` on any unit-sum vector:
$\mathbf{x}_k = \boldsymbol{\pi} + c_2(\mathbf{x}_0)(7/10)^k \mathbf{v}_2$. -/
theorem euclideanOrbit_transitionMatrix_of_sum_eq_one {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : ∑ i : Fin 2, x₀ i = 1) (k : ℕ) :
    euclideanOrbit transitionMatrix x₀ k =
      stationaryProbVec + (decayCoeff x₀ * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [euclideanOrbit_eq_toEuclideanLin_pow, toEuclideanLin_transitionMatrix_pow_of_sum_eq_one k hx₀]

/-- Probability-vector invariance of `euclideanOrbit transitionMatrix`: if `x₀` has nonnegative
coordinates summing to $1$, then every iterate `euclideanOrbit transitionMatrix x₀ k` has
nonnegative coordinates summing to $1$. -/
theorem euclideanOrbit_transitionMatrix_nonneg_and_sum_eq_one {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hx₁ : ∑ i, x₀ i = 1) (k : ℕ) :
    (∀ i, 0 ≤ euclideanOrbit transitionMatrix x₀ k i) ∧
      ∑ i, euclideanOrbit transitionMatrix x₀ k i = 1 :=
  euclideanOrbit_nonneg_and_sum_eq_one_of_mem_colStochastic
    transitionMatrix_mem_colStochastic hx₀ hx₁ k

/-- Long-term steady-state convergence of `euclideanOrbit transitionMatrix`: for every initial
state `x₀`, the trajectory converges to `steadyCoeff x₀ • steadyEigenvector` as $k \to \infty$. -/
theorem tendsto_euclideanOrbit_transitionMatrix (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (euclideanOrbit transitionMatrix x₀) Filter.atTop
      (nhds (steadyCoeff x₀ • steadyEigenvector)) := by
  have h := tendsto_euclideanOrbit_of_eigenbasis twoStateEigenbasis
    toEuclideanLin_transitionMatrix_twoStateEigenbasis twoStateEigenvalues_zero
    abs_twoStateEigenvalues_lt_one_of_ne_zero x₀
  rwa [twoStateEigenbasis_repr_zero, twoStateEigenbasis_zero] at h

/-- Probability-vector conservation in the steady-state limit of `transitionMatrix`: for every
initial probability distribution `x₀`, the spectral limit `steadyCoeff x₀ • steadyEigenvector` is a
probability distribution. -/
theorem steadyCoeff_smul_steadyEigenvector_nonneg_and_sum_eq_one {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hx₁ : ∑ i, x₀ i = 1) :
    (∀ i, 0 ≤ (steadyCoeff x₀ • steadyEigenvector) i) ∧
      ∑ i, (steadyCoeff x₀ • steadyEigenvector) i = 1 := by
  have h := eigenbasis_term_nonneg_and_sum_eq_one_of_mem_colStochastic
    transitionMatrix_mem_colStochastic twoStateEigenbasis
    toEuclideanLin_transitionMatrix_twoStateEigenbasis twoStateEigenvalues_zero
    abs_twoStateEigenvalues_lt_one_of_ne_zero hx₀ hx₁
  rwa [twoStateEigenbasis_repr_zero, twoStateEigenbasis_zero] at h

/-- Every unit-sum initial vector `x₀` converges under `euclideanOrbit transitionMatrix` to the
unique stationary probability vector `stationaryProbVec`. -/
theorem tendsto_euclideanOrbit_transitionMatrix_of_sum_eq_one {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : ∑ i, x₀ i = 1) :
    Filter.Tendsto (euclideanOrbit transitionMatrix x₀) Filter.atTop (nhds stationaryProbVec) := by
  have h := tendsto_euclideanOrbit_transitionMatrix x₀
  rwa [steadyCoeff_of_sum_eq_one hx₁, ← stationaryProbVec_eq_smul_steadyEigenvector] at h

/-- Every initial Markov probability distribution `x₀` (`∀ i, 0 ≤ x₀ i` and `∑ i, x₀ i = 1`)
converges under `euclideanOrbit transitionMatrix` to `stationaryProbVec`. -/
theorem tendsto_euclideanOrbit_transitionMatrix_stationaryProbVec {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hx₁ : ∑ i, x₀ i = 1) :
    Filter.Tendsto (euclideanOrbit transitionMatrix x₀) Filter.atTop (nhds stationaryProbVec) := by
  have hprob := steadyCoeff_smul_steadyEigenvector_nonneg_and_sum_eq_one hx₀ hx₁
  have hfix : Matrix.toEuclideanLin transitionMatrix (steadyCoeff x₀ • steadyEigenvector) =
      steadyCoeff x₀ • steadyEigenvector := by
    rw [map_smul, toEuclideanLin_transitionMatrix_steadyEigenvector]
  have heq : steadyCoeff x₀ • steadyEigenvector = stationaryProbVec :=
    (toEuclideanLin_transitionMatrix_eq_self_iff_of_sum_eq_one hprob.2).mp hfix
  rw [← heq]
  exact tendsto_euclideanOrbit_transitionMatrix x₀

/-- The worked initial vector `initP` equals `(2 : ℝ) • steadyEigenvector`. -/
theorem initP_eq_smul_steadyEigenvector : initP = (2 : ℝ) • steadyEigenvector := by
  ext i
  fin_cases i
  · simp
  · simp
    norm_num

/-- Every iterate of `euclideanOrbit transitionMatrix` starting from `initP` equals `initP`. -/
theorem euclideanOrbit_transitionMatrix_initP (k : ℕ) :
    euclideanOrbit transitionMatrix initP k = initP := by
  rw [euclideanOrbit_eq_toEuclideanLin_pow, toEuclideanLin_transitionMatrix_pow_initP]

/-- Asymptotic convergence of the worked trajectory from `initP` to
`initP = (2 : ℝ) • steadyEigenvector`. -/
theorem tendsto_euclideanOrbit_transitionMatrix_initP :
    Filter.Tendsto (euclideanOrbit transitionMatrix initP) Filter.atTop (nhds initP) := by
  have h := tendsto_euclideanOrbit_transitionMatrix initP
  rwa [steadyCoeff_initP, ← initP_eq_smul_steadyEigenvector] at h

/-- Explicit $k$-step `euclideanOrbit` formula for the worked initial state `initQ`. -/
theorem euclideanOrbit_transitionMatrix_initQ (k : ℕ) :
    euclideanOrbit transitionMatrix initQ k = (6 * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [euclideanOrbit_eq_toEuclideanLin_pow, toEuclideanLin_transitionMatrix_pow_initQ]

/-- Asymptotic convergence of the worked trajectory from `initQ` to `0`. -/
theorem tendsto_euclideanOrbit_transitionMatrix_initQ :
    Filter.Tendsto (euclideanOrbit transitionMatrix initQ) Filter.atTop (nhds 0) := by
  have h := tendsto_euclideanOrbit_transitionMatrix initQ
  rwa [steadyCoeff_initQ, zero_smul] at h

/-- Explicit $k$-step `euclideanOrbit` formula for the worked initial state `initR`. -/
theorem euclideanOrbit_transitionMatrix_initR (k : ℕ) :
    euclideanOrbit transitionMatrix initR k =
      (3 : ℝ) • steadyEigenvector + (-4 * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [euclideanOrbit_eq_toEuclideanLin_pow, toEuclideanLin_transitionMatrix_pow_initR]

/-- Asymptotic convergence of the worked trajectory from `initR` to `(3, 6)^T`. -/
theorem tendsto_euclideanOrbit_transitionMatrix_initR :
    Filter.Tendsto (euclideanOrbit transitionMatrix initR) Filter.atTop (nhds (!₂[3, 6])) := by
  have h := tendsto_euclideanOrbit_transitionMatrix initR
  have hlim : steadyCoeff initR • steadyEigenvector = !₂[3, 6] := by
    rw [steadyCoeff_initR]
    ext i
    fin_cases i
    · simp
    · simp
      norm_num
  rwa [hlim] at h

/-- Explicit $k$-step `euclideanOrbit` formula for the worked initial state `initS`. -/
theorem euclideanOrbit_transitionMatrix_initS (k : ℕ) :
    euclideanOrbit transitionMatrix initS k =
      (-3 : ℝ) • steadyEigenvector + (2 * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [euclideanOrbit_eq_toEuclideanLin_pow, toEuclideanLin_transitionMatrix_pow_initS]

/-- Asymptotic convergence of the worked trajectory from `initS` to `(-3, -6)^T`. -/
theorem tendsto_euclideanOrbit_transitionMatrix_initS :
    Filter.Tendsto (euclideanOrbit transitionMatrix initS) Filter.atTop (nhds (!₂[-3, -6])) := by
  have h := tendsto_euclideanOrbit_transitionMatrix initS
  have hlim : steadyCoeff initS • steadyEigenvector = !₂[-3, -6] := by
    rw [steadyCoeff_initS]
    ext i
    fin_cases i
    · simp
    · simp
      norm_num
  rwa [hlim] at h

/-! ### 2. Affine decay direction along `decayEigenvector` and geometric contraction -/

/-- Transient residual identity: subtracting the steady-state limit
`steadyCoeff x₀ • steadyEigenvector` from the $k$-th iterate leaves a scalar multiple of
`decayEigenvector`, so every iterate lies on the affine line
`steadyCoeff x₀ • steadyEigenvector + ℝ ∙ decayEigenvector`. -/
theorem euclideanOrbit_transitionMatrix_sub_steady (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    euclideanOrbit transitionMatrix x₀ k - steadyCoeff x₀ • steadyEigenvector =
      (decayCoeff x₀ * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [euclideanOrbit_transitionMatrix, add_sub_cancel_left]

/-- Every transient residual
`euclideanOrbit transitionMatrix x₀ k - steadyCoeff x₀ • steadyEigenvector` belongs to the
one-dimensional subspace spanned by `decayEigenvector`. -/
theorem euclideanOrbit_transitionMatrix_sub_steady_mem_span (x₀ : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) :
    euclideanOrbit transitionMatrix x₀ k - steadyCoeff x₀ • steadyEigenvector ∈
      Submodule.span ℝ {decayEigenvector} := by
  rw [euclideanOrbit_transitionMatrix_sub_steady]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self decayEigenvector)

/-- Single-step displacement identity: each step increment
`euclideanOrbit transitionMatrix x₀ (k + 1) - euclideanOrbit transitionMatrix x₀ k` points along
`decayEigenvector` with scalar factor `(-3 / 10) * decayCoeff x₀ * (7 / 10) ^ k`. -/
theorem euclideanOrbit_transitionMatrix_succ_sub (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    euclideanOrbit transitionMatrix x₀ (k + 1) - euclideanOrbit transitionMatrix x₀ k =
      (-3 / 10 * decayCoeff x₀ * (7 / 10 : ℝ) ^ k) • decayEigenvector := by
  rw [euclideanOrbit_transitionMatrix x₀ (k + 1), euclideanOrbit_transitionMatrix x₀ k,
    add_sub_add_left_eq_sub, ← sub_smul]
  congr 1
  ring

/-- Every single-step increment of `euclideanOrbit transitionMatrix` lies in
`Submodule.span ℝ {decayEigenvector}`. -/
theorem euclideanOrbit_transitionMatrix_succ_sub_mem_span (x₀ : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) :
    euclideanOrbit transitionMatrix x₀ (k + 1) - euclideanOrbit transitionMatrix x₀ k ∈
      Submodule.span ℝ {decayEigenvector} := by
  rw [euclideanOrbit_transitionMatrix_succ_sub]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self decayEigenvector)

/-- Closed-form Euclidean distance from the $k$-th iterate to the steady-state limit:
$\|\mathbf{x}_k - c_1(\mathbf{x}_0)\mathbf{v}_1\| = |c_2(\mathbf{x}_0)| \sqrt{2}\, (7/10)^k$. -/
theorem norm_euclideanOrbit_transitionMatrix_sub_steady (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖euclideanOrbit transitionMatrix x₀ k - steadyCoeff x₀ • steadyEigenvector‖ =
      |decayCoeff x₀| * Real.sqrt 2 * (7 / 10 : ℝ) ^ k := by
  have hpow_nonneg : (0 : ℝ) ≤ (7 / 10 : ℝ) ^ k := by positivity
  rw [euclideanOrbit_transitionMatrix_sub_steady, norm_smul, norm_decayEigenvector,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nonneg]
  ring

/-- Exact step-to-step geometric contraction of the Euclidean distance to the steady-state limit by
the subdominant eigenvalue $7/10$. -/
theorem norm_euclideanOrbit_transitionMatrix_sub_steady_succ (x₀ : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) :
    ‖euclideanOrbit transitionMatrix x₀ (k + 1) - steadyCoeff x₀ • steadyEigenvector‖ =
      (7 / 10) * ‖euclideanOrbit transitionMatrix x₀ k - steadyCoeff x₀ • steadyEigenvector‖ := by
  rw [norm_euclideanOrbit_transitionMatrix_sub_steady,
    norm_euclideanOrbit_transitionMatrix_sub_steady, pow_succ]
  ring

/-- A state `x` belongs to the unit eigenspace of `Matrix.toEuclideanLin transitionMatrix` if and
only if its transient coordinate `decayCoeff x` vanishes. -/
theorem mem_eigenspace_transitionMatrix_one_iff_decayCoeff_eq_zero
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Module.End.eigenspace (Matrix.toEuclideanLin transitionMatrix) 1 ↔ decayCoeff x = 0 := by
  rw [eigenspace_transitionMatrix_one, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [decayCoeff_smul, decayCoeff_steadyEigenvector, mul_zero]
  · intro hx
    refine ⟨steadyCoeff x, ?_⟩
    conv_rhs => rw [eq_steadyCoeff_smul_add_decayCoeff_smul x]
    rw [hx, zero_smul, add_zero]

/-- Strict single-step decrease of the Euclidean distance to the steady-state limit whenever
`decayCoeff x₀ ≠ 0`. -/
theorem norm_euclideanOrbit_transitionMatrix_sub_steady_succ_lt_of_decayCoeff_ne_zero
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : decayCoeff x₀ ≠ 0) (k : ℕ) :
    ‖euclideanOrbit transitionMatrix x₀ (k + 1) - steadyCoeff x₀ • steadyEigenvector‖ <
      ‖euclideanOrbit transitionMatrix x₀ k - steadyCoeff x₀ • steadyEigenvector‖ := by
  have habs_pos : 0 < |decayCoeff x₀| := abs_pos.mpr hx₀
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hpow_pos : (0 : ℝ) < (7 / 10 : ℝ) ^ k := by positivity
  have hnorm_pos :
      0 < ‖euclideanOrbit transitionMatrix x₀ k - steadyCoeff x₀ • steadyEigenvector‖ := by
    rw [norm_euclideanOrbit_transitionMatrix_sub_steady]
    positivity
  rw [norm_euclideanOrbit_transitionMatrix_sub_steady_succ]
  linarith

/-- Strict single-step decrease of the Euclidean distance to the steady-state limit whenever the
initial state `x₀` lies outside the unit eigenspace of `transitionMatrix`. -/
theorem norm_euclideanOrbit_transitionMatrix_sub_steady_succ_lt {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∉ Module.End.eigenspace (Matrix.toEuclideanLin transitionMatrix) 1) (k : ℕ) :
    ‖euclideanOrbit transitionMatrix x₀ (k + 1) - steadyCoeff x₀ • steadyEigenvector‖ <
      ‖euclideanOrbit transitionMatrix x₀ k - steadyCoeff x₀ • steadyEigenvector‖ := by
  have hdecay : decayCoeff x₀ ≠ 0 :=
    mt (mem_eigenspace_transitionMatrix_one_iff_decayCoeff_eq_zero x₀).mpr hx₀
  exact norm_euclideanOrbit_transitionMatrix_sub_steady_succ_lt_of_decayCoeff_ne_zero hdecay k

/-! ### 3. Euclidean non-orthogonality and counterexamples on intended-domain states -/

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Standard Euclidean inner product of `steadyEigenvector` and `decayEigenvector`:
$\langle (1, 2)^T, (-1, 1)^T \rangle = 1$. -/
theorem inner_steadyEigenvector_decayEigenvector :
    ⟪steadyEigenvector, decayEigenvector⟫_ℝ = 1 := by
  rw [inner_fin_two]
  simp
  norm_num

/-- `steadyEigenvector` and `decayEigenvector` are not orthogonal under the standard Euclidean
inner product on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_steadyEigenvector_decayEigenvector_ne_zero :
    ⟪steadyEigenvector, decayEigenvector⟫_ℝ ≠ 0 := by
  rw [inner_steadyEigenvector_decayEigenvector]
  exact one_ne_zero

/-- Standard Euclidean inner product of the unit eigenvectors `matlabSteadyEigenvector` and
`matlabDecayEigenvector`:
$\langle \hat{\mathbf{v}}_1, \hat{\mathbf{v}}_2 \rangle = -1 / \sqrt{10}$. -/
theorem inner_matlabSteadyEigenvector_matlabDecayEigenvector :
    ⟪matlabSteadyEigenvector, matlabDecayEigenvector⟫_ℝ = -(Real.sqrt 10)⁻¹ := by
  rw [matlabSteadyEigenvector_def, matlabDecayEigenvector_def, real_inner_smul_left,
    real_inner_smul_right, inner_steadyEigenvector_decayEigenvector, mul_one, neg_mul,
    ← mul_inv, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5) 2]
  norm_num

/-- The unit eigenvectors `matlabSteadyEigenvector` and `matlabDecayEigenvector` are not orthogonal
under the standard Euclidean inner product. -/
theorem inner_matlabSteadyEigenvector_matlabDecayEigenvector_ne_zero :
    ⟪matlabSteadyEigenvector, matlabDecayEigenvector⟫_ℝ ≠ 0 := by
  rw [inner_matlabSteadyEigenvector_matlabDecayEigenvector, neg_ne_zero]
  have hpos : (0 : ℝ) < Real.sqrt 10 := by positivity
  exact inv_ne_zero hpos.ne'

/-- The unit eigenspace $\ker(A - I)$ of `Matrix.toEuclideanLin transitionMatrix` as a submodule of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def steadyEigenspace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Module.End.eigenspace (Matrix.toEuclideanLin transitionMatrix) 1

/-- Explicit definition of `steadyEigenspace`. -/
theorem steadyEigenspace_def :
    steadyEigenspace = Module.End.eigenspace (Matrix.toEuclideanLin transitionMatrix) 1 := by
  rfl

/-- `steadyEigenspace` is the one-dimensional real subspace spanned by `steadyEigenvector`. -/
theorem steadyEigenspace_eq_span :
    steadyEigenspace = Submodule.span ℝ {steadyEigenvector} := by
  rw [steadyEigenspace_def, eigenspace_transitionMatrix_one]

/-- Membership in `steadyEigenspace` is equivalent to `decayCoeff x = 0`. -/
theorem mem_steadyEigenspace_iff_decayCoeff_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ steadyEigenspace ↔ decayCoeff x = 0 := by
  rw [steadyEigenspace_def]
  exact mem_eigenspace_transitionMatrix_one_iff_decayCoeff_eq_zero x

/-- Closed-form Euclidean orthogonal projection onto `steadyEigenspace`:
$P^{\perp}_{\mathrm{span}\{\mathbf{v}_1\}}(\mathbf{x}) = \frac{x_0 + 2 x_1}{5} \mathbf{v}_1$. -/
theorem starProjection_steadyEigenspace_apply (x : EuclideanSpace ℝ (Fin 2)) :
    steadyEigenspace.starProjection x = ((x 0 + 2 * x 1) / 5) • steadyEigenvector := by
  have hmem : ((x 0 + 2 * x 1) / 5) • steadyEigenvector ∈ steadyEigenspace := by
    rw [steadyEigenspace_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self steadyEigenvector)
  have horth0 :
      ⟪x - ((x 0 + 2 * x 1) / 5) • steadyEigenvector, steadyEigenvector⟫_ℝ = 0 := by
    rw [inner_fin_two]
    simp
    ring
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  rw [steadyEigenspace_eq_span, Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  rw [real_inner_smul_right, horth0, mul_zero]

/-- Difference between the Euclidean orthogonal projection onto `steadyEigenspace` and the true
steady-state limit `steadyCoeff x • steadyEigenvector`: the discrepancy equals
`(decayCoeff x / 5) • steadyEigenvector`. -/
theorem starProjection_steadyEigenspace_sub_steadyCoeff_smul (x : EuclideanSpace ℝ (Fin 2)) :
    steadyEigenspace.starProjection x - steadyCoeff x • steadyEigenvector =
      (decayCoeff x / 5) • steadyEigenvector := by
  rw [starProjection_steadyEigenspace_apply, ← sub_smul, steadyCoeff_def, decayCoeff_def]
  congr 1
  ring

/-- Exact pointwise coincidence criterion: the asymptotic limit `steadyCoeff x • steadyEigenvector`
equals the Euclidean orthogonal projection `steadyEigenspace.starProjection x` if and only if
`decayCoeff x = 0`. -/
theorem steadyCoeff_smul_eq_starProjection_steadyEigenspace_iff (x : EuclideanSpace ℝ (Fin 2)) :
    steadyCoeff x • steadyEigenvector = steadyEigenspace.starProjection x ↔
      decayCoeff x = 0 := by
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, starProjection_steadyEigenspace_sub_steadyCoeff_smul,
    smul_eq_zero, or_iff_left steadyEigenvector_ne_zero, div_eq_zero_iff]
  norm_num

/-- Equivalently, `steadyCoeff x • steadyEigenvector = steadyEigenspace.starProjection x` holds if
and only if `x` already lies in `steadyEigenspace`. -/
theorem steadyCoeff_smul_eq_starProjection_steadyEigenspace_iff_mem
    (x : EuclideanSpace ℝ (Fin 2)) :
    steadyCoeff x • steadyEigenvector = steadyEigenspace.starProjection x ↔
      x ∈ steadyEigenspace := by
  rw [steadyCoeff_smul_eq_starProjection_steadyEigenspace_iff,
    mem_steadyEigenspace_iff_decayCoeff_eq_zero]

/-- Universal refutation of Euclidean orthogonal-projection coincidence: it is not true that
`steadyCoeff x • steadyEigenvector = steadyEigenspace.starProjection x` for all
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem not_forall_steadyCoeff_smul_eq_starProjection_steadyEigenspace :
    ¬ ∀ x : EuclideanSpace ℝ (Fin 2),
      steadyCoeff x • steadyEigenvector = steadyEigenspace.starProjection x := by
  intro hall
  have hbasis : ∀ x : EuclideanSpace ℝ (Fin 2),
      twoStateEigenbasis.repr x 0 • twoStateEigenbasis 0 =
        (Submodule.span ℝ {twoStateEigenbasis 0}).starProjection x := by
    intro x
    simpa [← steadyEigenspace_eq_span] using hall x
  have horth :=
    (forall_eigenbasis_term_eq_starProjection_iff twoStateEigenbasis 0).mp hbasis 1 one_ne_zero
  rw [twoStateEigenbasis_zero, twoStateEigenbasis_one] at horth
  exact inner_steadyEigenvector_decayEigenvector_ne_zero horth

/-- Positive boundary check on `initP`: because `initP` already belongs to `steadyEigenspace`, its
Euclidean orthogonal projection equals `initP` and coincides with its steady-state limit. -/
theorem initP_mem_steadyEigenspace : initP ∈ steadyEigenspace := by
  rw [mem_steadyEigenspace_iff_decayCoeff_eq_zero]
  exact decayCoeff_initP

/-- Euclidean orthogonal projection of `initP` onto `steadyEigenspace`. -/
theorem starProjection_steadyEigenspace_initP :
    steadyEigenspace.starProjection initP = initP := by
  rw [← (steadyCoeff_smul_eq_starProjection_steadyEigenspace_iff_mem initP).mpr
    initP_mem_steadyEigenspace, steadyCoeff_initP, ← initP_eq_smul_steadyEigenvector]

/-- Euclidean orthogonal projection of the worked state `initQ = (-6, 6)^T` onto
`steadyEigenspace`: $P^{\perp}(\mathbf{q}) = (6/5, 12/5)^T$. -/
theorem starProjection_steadyEigenspace_initQ :
    steadyEigenspace.starProjection initQ = !₂[6 / 5, 12 / 5] := by
  rw [starProjection_steadyEigenspace_apply]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- `steadyEigenspace.starProjection initQ` disagrees with the true limit `0` of `initQ`. -/
theorem starProjection_steadyEigenspace_initQ_ne_zero :
    steadyEigenspace.starProjection initQ ≠ 0 := by
  rw [starProjection_steadyEigenspace_initQ]
  intro h
  have h0 : (!₂[6 / 5, 12 / 5] : EuclideanSpace ℝ (Fin 2)) 0 =
      (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    congr_arg (fun w ↦ w 0) h
  norm_num at h0

/-- Counterexample on `initQ`: `euclideanOrbit transitionMatrix initQ` does not converge to the
Euclidean orthogonal projection `steadyEigenspace.starProjection initQ`. -/
theorem not_tendsto_euclideanOrbit_transitionMatrix_starProjection_initQ :
    ¬ Filter.Tendsto (euclideanOrbit transitionMatrix initQ) Filter.atTop
      (nhds (steadyEigenspace.starProjection initQ)) := by
  intro h
  exact starProjection_steadyEigenspace_initQ_ne_zero
    (tendsto_nhds_unique h tendsto_euclideanOrbit_transitionMatrix_initQ)

/-- Euclidean orthogonal projection of the worked state `initR = (7, 2)^T` onto
`steadyEigenspace`: $P^{\perp}(\mathbf{r}) = (11/5, 22/5)^T$. -/
theorem starProjection_steadyEigenspace_initR :
    steadyEigenspace.starProjection initR = !₂[11 / 5, 22 / 5] := by
  rw [starProjection_steadyEigenspace_apply]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- `steadyEigenspace.starProjection initR` disagrees with the true limit `(3, 6)^T` of `initR`. -/
theorem starProjection_steadyEigenspace_initR_ne_limit :
    steadyEigenspace.starProjection initR ≠ !₂[3, 6] := by
  rw [starProjection_steadyEigenspace_initR]
  intro h
  have h0 : (!₂[11 / 5, 22 / 5] : EuclideanSpace ℝ (Fin 2)) 0 =
      (!₂[3, 6] : EuclideanSpace ℝ (Fin 2)) 0 :=
    congr_arg (fun w ↦ w 0) h
  norm_num at h0

/-- Counterexample on `initR`: `euclideanOrbit transitionMatrix initR` does not converge to the
Euclidean orthogonal projection `steadyEigenspace.starProjection initR`. -/
theorem not_tendsto_euclideanOrbit_transitionMatrix_starProjection_initR :
    ¬ Filter.Tendsto (euclideanOrbit transitionMatrix initR) Filter.atTop
      (nhds (steadyEigenspace.starProjection initR)) := by
  intro h
  exact starProjection_steadyEigenspace_initR_ne_limit
    (tendsto_nhds_unique h tendsto_euclideanOrbit_transitionMatrix_initR)

/-- Euclidean orthogonal projection of the worked state `initS = (-5, -4)^T` onto
`steadyEigenspace`: $P^{\perp}(\mathbf{s}) = (-13/5, -26/5)^T$. -/
theorem starProjection_steadyEigenspace_initS :
    steadyEigenspace.starProjection initS = !₂[-13 / 5, -26 / 5] := by
  rw [starProjection_steadyEigenspace_apply]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- `steadyEigenspace.starProjection initS` disagrees with the true limit `(-3, -6)^T` of
`initS`. -/
theorem starProjection_steadyEigenspace_initS_ne_limit :
    steadyEigenspace.starProjection initS ≠ !₂[-3, -6] := by
  rw [starProjection_steadyEigenspace_initS]
  intro h
  have h0 : (!₂[-13 / 5, -26 / 5] : EuclideanSpace ℝ (Fin 2)) 0 =
      (!₂[-3, -6] : EuclideanSpace ℝ (Fin 2)) 0 :=
    congr_arg (fun w ↦ w 0) h
  norm_num at h0

/-- Counterexample on `initS`: `euclideanOrbit transitionMatrix initS` does not converge to the
Euclidean orthogonal projection `steadyEigenspace.starProjection initS`. -/
theorem not_tendsto_euclideanOrbit_transitionMatrix_starProjection_initS :
    ¬ Filter.Tendsto (euclideanOrbit transitionMatrix initS) Filter.atTop
      (nhds (steadyEigenspace.starProjection initS)) := by
  intro h
  exact starProjection_steadyEigenspace_initS_ne_limit
    (tendsto_nhds_unique h tendsto_euclideanOrbit_transitionMatrix_initS)

/-- Pure Markov probability state $\mathbf{e}_0 = (1, 0)^T$ concentrated on state `0`. -/
noncomputable def pureStateZero : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- Explicit definition of `pureStateZero`. -/
theorem pureStateZero_def : pureStateZero = !₂[1, 0] := by rfl

@[simp, grind =]
theorem pureStateZero_zero : pureStateZero 0 = 1 := by rfl

@[simp, grind =]
theorem pureStateZero_one : pureStateZero 1 = 0 := by rfl

/-- Every coordinate of `pureStateZero` is nonnegative. -/
theorem pureStateZero_nonneg : ∀ i : Fin 2, 0 ≤ pureStateZero i := by
  intro i
  fin_cases i <;> simp

/-- The coordinates of `pureStateZero` sum to $1$, so `pureStateZero` is a genuine Markov
probability distribution on `Fin 2`. -/
theorem sum_pureStateZero : ∑ i : Fin 2, pureStateZero i = 1 := by
  simp [Fin.sum_univ_two]

@[simp]
theorem steadyCoeff_pureStateZero : steadyCoeff pureStateZero = 1 / 3 := by
  rw [steadyCoeff_def]
  simp

@[simp]
theorem decayCoeff_pureStateZero : decayCoeff pureStateZero = -2 / 3 := by
  rw [decayCoeff_def]
  simp

/-- Euclidean orthogonal projection of the Markov probability state `pureStateZero` onto
`steadyEigenspace`: $P^{\perp}(\mathbf{e}_0) = (1/5, 2/5)^T$. -/
theorem starProjection_steadyEigenspace_pureStateZero :
    steadyEigenspace.starProjection pureStateZero = !₂[1 / 5, 2 / 5] := by
  rw [starProjection_steadyEigenspace_apply]
  ext i
  fin_cases i <;> simp
  norm_num

/-- The coordinates of `steadyEigenspace.starProjection pureStateZero` sum to $3/5$. -/
theorem sum_starProjection_steadyEigenspace_pureStateZero :
    ∑ i : Fin 2, steadyEigenspace.starProjection pureStateZero i = 3 / 5 := by
  rw [starProjection_steadyEigenspace_pureStateZero, Fin.sum_univ_two]
  simp
  norm_num

/-- The Euclidean orthogonal projection of `pureStateZero` onto `steadyEigenspace` does not have
unit total mass ($3/5 \neq 1$), so it is not a probability distribution. -/
theorem sum_starProjection_steadyEigenspace_pureStateZero_ne_one :
    ∑ i : Fin 2, steadyEigenspace.starProjection pureStateZero i ≠ 1 := by
  rw [sum_starProjection_steadyEigenspace_pureStateZero]
  norm_num

/-- Starting from `pureStateZero`, the Markov trajectory `euclideanOrbit transitionMatrix`
converges to `stationaryProbVec = (1/3, 2/3)^T`. -/
theorem tendsto_euclideanOrbit_transitionMatrix_pureStateZero :
    Filter.Tendsto (euclideanOrbit transitionMatrix pureStateZero) Filter.atTop
      (nhds stationaryProbVec) :=
  tendsto_euclideanOrbit_transitionMatrix_stationaryProbVec pureStateZero_nonneg sum_pureStateZero

/-- `stationaryProbVec` disagrees with `steadyEigenspace.starProjection pureStateZero`. -/
theorem stationaryProbVec_ne_starProjection_steadyEigenspace_pureStateZero :
    stationaryProbVec ≠ steadyEigenspace.starProjection pureStateZero := by
  rw [starProjection_steadyEigenspace_pureStateZero]
  intro h
  have h0 : stationaryProbVec 0 = (!₂[1 / 5, 2 / 5] : EuclideanSpace ℝ (Fin 2)) 0 :=
    congr_arg (fun w ↦ w 0) h
  simp at h0

/-- Counterexample on the genuine Markov probability state `pureStateZero`: the orbit
`euclideanOrbit transitionMatrix pureStateZero` does not converge to
`steadyEigenspace.starProjection pureStateZero`. -/
theorem not_tendsto_euclideanOrbit_transitionMatrix_starProjection_pureStateZero :
    ¬ Filter.Tendsto (euclideanOrbit transitionMatrix pureStateZero) Filter.atTop
      (nhds (steadyEigenspace.starProjection pureStateZero)) := by
  intro h
  exact stationaryProbVec_ne_starProjection_steadyEigenspace_pureStateZero
    (tendsto_nhds_unique tendsto_euclideanOrbit_transitionMatrix_pureStateZero h)

/-- On the affine hyperplane $\sum_i x_i = 1$, the Euclidean orthogonal projection
`steadyEigenspace.starProjection x` agrees with `stationaryProbVec` if and only if
`x = stationaryProbVec`. -/
theorem starProjection_steadyEigenspace_eq_stationaryProbVec_iff_of_sum_eq_one
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ∑ i : Fin 2, x i = 1) :
    steadyEigenspace.starProjection x = stationaryProbVec ↔ x = stationaryProbVec := by
  have hlim : steadyCoeff x • steadyEigenvector = stationaryProbVec := by
    rw [steadyCoeff_of_sum_eq_one hx, ← stationaryProbVec_eq_smul_steadyEigenvector]
  calc steadyEigenspace.starProjection x = stationaryProbVec
    _ ↔ steadyCoeff x • steadyEigenvector = steadyEigenspace.starProjection x := by
        rw [hlim, eq_comm]
    _ ↔ x ∈ steadyEigenspace := steadyCoeff_smul_eq_starProjection_steadyEigenspace_iff_mem x
    _ ↔ Matrix.toEuclideanLin transitionMatrix x = x := by
        rw [steadyEigenspace_def, Module.End.mem_eigenspace_iff, one_smul]
    _ ↔ x = stationaryProbVec := toEuclideanLin_transitionMatrix_eq_self_iff_of_sum_eq_one hx

/-! ### 4. Sharp repaired statements: oblique spectral projection and reversible inner product -/

/-- Repair A — Oblique spectral projection onto `steadyEigenspace` along the $(7/10)$-eigenspace,
defined as `eigenbasisProj twoStateEigenbasis 0`. -/
noncomputable def steadySpectralProj :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  eigenbasisProj twoStateEigenbasis 0

/-- Explicit definition of `steadySpectralProj`. -/
theorem steadySpectralProj_def :
    steadySpectralProj = eigenbasisProj twoStateEigenbasis 0 := by
  rfl

@[simp, grind =]
theorem steadySpectralProj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    steadySpectralProj x = steadyCoeff x • steadyEigenvector := by
  rw [steadySpectralProj_def, eigenbasisProj_apply, twoStateEigenbasis_repr_zero,
    twoStateEigenbasis_zero]

/-- `steadySpectralProj` is idempotent on every vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem steadySpectralProj_idem (x : EuclideanSpace ℝ (Fin 2)) :
    steadySpectralProj (steadySpectralProj x) = steadySpectralProj x := by
  rw [steadySpectralProj_def]
  exact eigenbasisProj_idem twoStateEigenbasis 0 x

/-- `steadySpectralProj` is an idempotent linear endomorphism of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isIdempotentElem_steadySpectralProj : IsIdempotentElem steadySpectralProj := by
  rw [steadySpectralProj_def]
  exact isIdempotentElem_eigenbasisProj twoStateEigenbasis 0

/-- The range of `steadySpectralProj` is `steadyEigenspace`. -/
theorem range_steadySpectralProj : LinearMap.range steadySpectralProj = steadyEigenspace := by
  rw [steadySpectralProj_def, range_eigenbasisProj, twoStateEigenbasis_zero,
    steadyEigenspace_eq_span]

/-- The kernel of `steadySpectralProj` is the transient $(7/10)$-eigenspace of
`Matrix.toEuclideanLin transitionMatrix`. -/
theorem ker_steadySpectralProj :
    LinearMap.ker steadySpectralProj =
      Module.End.eigenspace (Matrix.toEuclideanLin transitionMatrix) (7 / 10) := by
  have himg : twoStateEigenbasis '' {j : Fin 2 | j ≠ 0} = {decayEigenvector} := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      fin_cases j
      · exact absurd rfl hj
      · exact twoStateEigenbasis_one
    · rintro rfl
      exact ⟨1, one_ne_zero, twoStateEigenbasis_one⟩
  rw [steadySpectralProj_def, ker_eigenbasisProj, himg, eigenspace_transitionMatrix_decay]

/-- `steadySpectralProj` maps every unit-sum vector to `stationaryProbVec`. -/
theorem steadySpectralProj_eq_stationaryProbVec_of_sum_eq_one {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : ∑ i : Fin 2, x₀ i = 1) :
    steadySpectralProj x₀ = stationaryProbVec := by
  rw [steadySpectralProj_apply, steadyCoeff_of_sum_eq_one hx₁,
    ← stationaryProbVec_eq_smul_steadyEigenvector]

/-- Universal repaired convergence theorem (oblique spectral form): for every initial vector
`x₀ : EuclideanSpace ℝ (Fin 2)`, `euclideanOrbit transitionMatrix x₀` converges to
`steadySpectralProj x₀`. -/
theorem tendsto_euclideanOrbit_transitionMatrix_steadySpectralProj
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (euclideanOrbit transitionMatrix x₀) Filter.atTop
      (nhds (steadySpectralProj x₀)) := by
  rw [steadySpectralProj_apply]
  exact tendsto_euclideanOrbit_transitionMatrix x₀

/-- Detailed balance (reversibility) of `transitionMatrix` with respect to `stationaryProbVec`:
$A_{i j} \pi_j = A_{j i} \pi_i$ for all $i, j \in \mathrm{Fin}\,2$. -/
theorem transitionMatrix_detailed_balance (i j : Fin 2) :
    transitionMatrix i j * stationaryProbVec j = transitionMatrix j i * stationaryProbVec i := by
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Repair B — Stationary-reciprocal ($\boldsymbol{\pi}^{-1}$-weighted) inner product
$\langle \mathbf{x}, \mathbf{y} \rangle_{\boldsymbol{\pi}^{-1}} = \sum_i x_i y_i / \pi_i$
associated with the reversible Markov chain `transitionMatrix` (well-defined with strictly positive
denominators by `stationaryProbVec_pos`). -/
noncomputable def stationaryInner (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, (x i * y i) / stationaryProbVec i

/-- Explicit sum definition of `stationaryInner`. -/
theorem stationaryInner_def (x y : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner x y = ∑ i : Fin 2, (x i * y i) / stationaryProbVec i := by
  rfl

/-- Closed-form coordinate expression for `stationaryInner`:
$\langle \mathbf{x}, \mathbf{y} \rangle_{\boldsymbol{\pi}^{-1}} =
3 x_0 y_0 + \frac{3}{2} x_1 y_1$. -/
theorem stationaryInner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner x y = 3 * x 0 * y 0 + 3 / 2 * x 1 * y 1 := by
  rw [stationaryInner_def, Fin.sum_univ_two, stationaryProbVec_zero, stationaryProbVec_one]
  ring

/-- Symmetry of `stationaryInner`. -/
theorem stationaryInner_comm (x y : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner x y = stationaryInner y x := by
  rw [stationaryInner_eq, stationaryInner_eq]
  ring

@[simp]
theorem stationaryInner_zero_left (y : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner 0 y = 0 := by
  rw [stationaryInner_eq]
  simp

@[simp]
theorem stationaryInner_zero_right (x : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner x 0 = 0 := by
  rw [stationaryInner_eq]
  simp

/-- Left additivity of `stationaryInner`. -/
theorem stationaryInner_add_left (x₁ x₂ y : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner (x₁ + x₂) y = stationaryInner x₁ y + stationaryInner x₂ y := by
  rw [stationaryInner_eq, stationaryInner_eq, stationaryInner_eq]
  simp
  ring

/-- Right additivity of `stationaryInner`. -/
theorem stationaryInner_add_right (x y₁ y₂ : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner x (y₁ + y₂) = stationaryInner x y₁ + stationaryInner x y₂ := by
  rw [stationaryInner_comm, stationaryInner_add_left, stationaryInner_comm y₁ x,
    stationaryInner_comm y₂ x]

/-- Left real-scalar homogeneity of `stationaryInner`. -/
theorem stationaryInner_smul_left (c : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner (c • x) y = c * stationaryInner x y := by
  rw [stationaryInner_eq, stationaryInner_eq]
  simp
  ring

/-- Right real-scalar homogeneity of `stationaryInner`. -/
theorem stationaryInner_smul_right (c : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner x (c • y) = c * stationaryInner x y := by
  rw [stationaryInner_comm, stationaryInner_smul_left, stationaryInner_comm]

/-- Left subtraction linearity of `stationaryInner`. -/
theorem stationaryInner_sub_left (x₁ x₂ y : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner (x₁ - x₂) y = stationaryInner x₁ y - stationaryInner x₂ y := by
  rw [stationaryInner_eq, stationaryInner_eq, stationaryInner_eq]
  simp
  ring

/-- Right subtraction linearity of `stationaryInner`. -/
theorem stationaryInner_sub_right (x y₁ y₂ : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner x (y₁ - y₂) = stationaryInner x y₁ - stationaryInner x y₂ := by
  rw [stationaryInner_comm, stationaryInner_sub_left, stationaryInner_comm y₁ x,
    stationaryInner_comm y₂ x]

/-- Bundled real bilinear form on `EuclideanSpace ℝ (Fin 2)` corresponding to `stationaryInner`. -/
noncomputable def stationaryBilin :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ stationaryInner x y
      map_add' := stationaryInner_add_right x
      map_smul' := fun c y ↦ stationaryInner_smul_right c x y }
  map_add' x₁ x₂ := by
    ext y
    exact stationaryInner_add_left x₁ x₂ y
  map_smul' c x := by
    ext y
    exact stationaryInner_smul_left c x y

@[simp, grind =]
theorem stationaryBilin_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    stationaryBilin x y = stationaryInner x y := by
  rfl

/-- Nonnegativity of the quadratic form `stationaryInner x x`. -/
theorem stationaryInner_self_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ stationaryInner x x := by
  have hsq : stationaryInner x x = 3 * (x 0) ^ 2 + 3 / 2 * (x 1) ^ 2 := by
    rw [stationaryInner_eq]
    ring
  rw [hsq]
  positivity

/-- Positive definiteness of `stationaryInner`: `stationaryInner x x = 0` if and only if
`x = 0`. -/
theorem stationaryInner_self_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner x x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hsq_eq : stationaryInner x x = 3 * (x 0) ^ 2 + 3 / 2 * (x 1) ^ 2 := by
      rw [stationaryInner_eq]
      ring
    rw [hsq_eq] at hx
    have h0_nonneg : 0 ≤ (x 0) ^ 2 := sq_nonneg (x 0)
    have h1_nonneg : 0 ≤ (x 1) ^ 2 := sq_nonneg (x 1)
    have h0_sq : (x 0) ^ 2 = 0 := by linarith
    have h1_sq : (x 1) ^ 2 = 0 := by linarith
    have h0 : x 0 = 0 := sq_eq_zero_iff.mp h0_sq
    have h1 : x 1 = 0 := sq_eq_zero_iff.mp h1_sq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl
    exact stationaryInner_zero_left 0

/-- Strict positivity of `stationaryInner x x` for every nonzero vector `x`. -/
theorem stationaryInner_self_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < stationaryInner x x :=
  lt_of_le_of_ne (stationaryInner_self_nonneg x)
    (Ne.symm ((stationaryInner_self_eq_zero_iff x).not.mpr hx))

/-- Self-adjointness of `Matrix.toEuclideanLin transitionMatrix` with respect to `stationaryInner`,
induced by detailed balance. -/
theorem stationaryInner_toEuclideanLin_transitionMatrix (x y : EuclideanSpace ℝ (Fin 2)) :
    stationaryInner (Matrix.toEuclideanLin transitionMatrix x) y =
      stationaryInner x (Matrix.toEuclideanLin transitionMatrix y) := by
  rw [stationaryInner_eq, stationaryInner_eq, toEuclideanLin_transitionMatrix_zero,
    toEuclideanLin_transitionMatrix_one, toEuclideanLin_transitionMatrix_zero,
    toEuclideanLin_transitionMatrix_one]
  ring

/-- Orthogonality of `steadyEigenvector` and `decayEigenvector` under `stationaryInner`:
$\langle \mathbf{v}_1, \mathbf{v}_2 \rangle_{\boldsymbol{\pi}^{-1}} = 0$. -/
theorem stationaryInner_steadyEigenvector_decayEigenvector :
    stationaryInner steadyEigenvector decayEigenvector = 0 := by
  rw [stationaryInner_eq]
  simp

/-- Orthogonality of the unit eigenvectors `matlabSteadyEigenvector` and `matlabDecayEigenvector`
under `stationaryInner`. -/
theorem stationaryInner_matlabSteadyEigenvector_matlabDecayEigenvector :
    stationaryInner matlabSteadyEigenvector matlabDecayEigenvector = 0 := by
  rw [matlabSteadyEigenvector_def, matlabDecayEigenvector_def, stationaryInner_smul_left,
    stationaryInner_smul_right, stationaryInner_steadyEigenvector_decayEigenvector, mul_zero,
    mul_zero]

/-- Residual orthogonality under `stationaryInner`: for every initial vector `x₀` and every
`w ∈ steadyEigenspace`, the residual `x₀ - steadySpectralProj x₀` is `stationaryInner`-orthogonal
to `w`. -/
theorem stationaryInner_sub_steadySpectralProj_eq_zero (x₀ : EuclideanSpace ℝ (Fin 2))
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ steadyEigenspace) :
    stationaryInner w (x₀ - steadySpectralProj x₀) = 0 := by
  rw [steadyEigenspace_eq_span, Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  have hres : x₀ - steadySpectralProj x₀ = decayCoeff x₀ • decayEigenvector := by
    rw [steadySpectralProj_apply]
    conv_lhs =>
      enter [1]
      rw [eq_steadyCoeff_smul_add_decayCoeff_smul x₀]
    exact add_sub_cancel_left (steadyCoeff x₀ • steadyEigenvector)
      (decayCoeff x₀ • decayEigenvector)
  rw [hres, stationaryInner_smul_left, stationaryInner_smul_right,
    stationaryInner_steadyEigenvector_decayEigenvector, mul_zero, mul_zero]

/-- `steadySpectralProj x₀` always belongs to `steadyEigenspace`. -/
theorem steadySpectralProj_mem_steadyEigenspace (x₀ : EuclideanSpace ℝ (Fin 2)) :
    steadySpectralProj x₀ ∈ steadyEigenspace := by
  rw [← range_steadySpectralProj]
  exact LinearMap.mem_range_self steadySpectralProj x₀

/-- Unique `stationaryInner`-orthogonal projection characterization: a vector `u` belongs to
`steadyEigenspace` with `stationaryInner w (x₀ - u) = 0` for all `w ∈ steadyEigenspace` if and only
if `u = steadySpectralProj x₀`. -/
theorem eq_steadySpectralProj_iff_stationaryInner_eq_zero (x₀ u : EuclideanSpace ℝ (Fin 2)) :
    (u ∈ steadyEigenspace ∧ ∀ w ∈ steadyEigenspace, stationaryInner w (x₀ - u) = 0) ↔
      u = steadySpectralProj x₀ := by
  constructor
  · rintro ⟨hu, horth⟩
    set d : EuclideanSpace ℝ (Fin 2) := steadySpectralProj x₀ - u
    have hd_mem : d ∈ steadyEigenspace :=
      steadyEigenspace.sub_mem (steadySpectralProj_mem_steadyEigenspace x₀) hu
    have hsplit : x₀ - u = (x₀ - steadySpectralProj x₀) + d := by
      simp [d]
    have hd_zero := horth d hd_mem
    rw [hsplit, stationaryInner_add_right,
      stationaryInner_sub_steadySpectralProj_eq_zero x₀ hd_mem, zero_add,
      stationaryInner_self_eq_zero_iff] at hd_zero
    exact (sub_eq_zero.mp hd_zero).symm
  · rintro rfl
    exact ⟨steadySpectralProj_mem_steadyEigenspace x₀,
      fun w hw ↦ stationaryInner_sub_steadySpectralProj_eq_zero x₀ hw⟩

/-- Pythagorean identity for `stationaryInner` along `steadyEigenspace`: for every `u ∈
steadyEigenspace`, the weighted squared distance from `x₀` to `u` decomposes into the squared
distance to `steadySpectralProj x₀` plus the squared distance between `steadySpectralProj x₀` and
`u`. -/
theorem stationaryInner_sub_eq_add_sq (x₀ : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ steadyEigenspace) :
    stationaryInner (x₀ - u) (x₀ - u) =
      stationaryInner (x₀ - steadySpectralProj x₀) (x₀ - steadySpectralProj x₀) +
        stationaryInner (steadySpectralProj x₀ - u) (steadySpectralProj x₀ - u) := by
  set r : EuclideanSpace ℝ (Fin 2) := x₀ - steadySpectralProj x₀
  set d : EuclideanSpace ℝ (Fin 2) := steadySpectralProj x₀ - u
  have hd_mem : d ∈ steadyEigenspace :=
    steadyEigenspace.sub_mem (steadySpectralProj_mem_steadyEigenspace x₀) hu
  have hsplit : x₀ - u = r + d := by
    simp [r, d]
  have horth_dr : stationaryInner d r = 0 :=
    stationaryInner_sub_steadySpectralProj_eq_zero x₀ hd_mem
  have horth_rd : stationaryInner r d = 0 := by
    rw [stationaryInner_comm, horth_dr]
  rw [hsplit, stationaryInner_add_left, stationaryInner_add_right, stationaryInner_add_right,
    horth_rd, horth_dr]
  ring

/-- `steadySpectralProj x₀` minimizes `stationaryInner (x₀ - u) (x₀ - u)` over all
`u ∈ steadyEigenspace`. -/
theorem stationaryInner_sub_steadySpectralProj_le (x₀ : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ steadyEigenspace) :
    stationaryInner (x₀ - steadySpectralProj x₀) (x₀ - steadySpectralProj x₀) ≤
      stationaryInner (x₀ - u) (x₀ - u) := by
  rw [stationaryInner_sub_eq_add_sq x₀ hu]
  linarith [stationaryInner_self_nonneg (steadySpectralProj x₀ - u)]

/-- Strict variational minimization: for every `u ∈ steadyEigenspace` with
`u ≠ steadySpectralProj x₀`, `steadySpectralProj x₀` achieves strictly smaller `stationaryInner`
squared residual than `u`. -/
theorem stationaryInner_sub_steadySpectralProj_lt (x₀ : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ steadyEigenspace)
    (hne : u ≠ steadySpectralProj x₀) :
    stationaryInner (x₀ - steadySpectralProj x₀) (x₀ - steadySpectralProj x₀) <
      stationaryInner (x₀ - u) (x₀ - u) := by
  have hd_ne : steadySpectralProj x₀ - u ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [stationaryInner_sub_eq_add_sq x₀ hu]
  linarith [stationaryInner_self_pos_of_ne_zero hd_ne]

/-! ### 5. Positive Euclidean benchmark: symmetric doubly-stochastic $2 \times 2$ Markov chain -/

/-- Symmetric doubly-stochastic $2 \times 2$ transition matrix
$S = \begin{bmatrix} 17/20 & 3/20 \\ 3/20 & 17/20 \end{bmatrix}$ sharing the spectrum
$\{1, 7/10\}$ with `transitionMatrix`. -/
noncomputable def symmStochasticMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 17 / 20
    | 0, 1 => 3 / 20
    | 1, 0 => 3 / 20
    | 1, 1 => 17 / 20

/-- Explicit entrywise formula for `symmStochasticMatrix`. -/
theorem symmStochasticMatrix_def :
    symmStochasticMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 17 / 20
      | 0, 1 => 3 / 20
      | 1, 0 => 3 / 20
      | 1, 1 => 17 / 20 := by
  rfl

@[simp, grind =]
theorem symmStochasticMatrix_zero_zero : symmStochasticMatrix 0 0 = 17 / 20 := by rfl

@[simp, grind =]
theorem symmStochasticMatrix_zero_one : symmStochasticMatrix 0 1 = 3 / 20 := by rfl

@[simp, grind =]
theorem symmStochasticMatrix_one_zero : symmStochasticMatrix 1 0 = 3 / 20 := by rfl

@[simp, grind =]
theorem symmStochasticMatrix_one_one : symmStochasticMatrix 1 1 = 17 / 20 := by rfl

private lemma toEuclideanLin_symmStochasticMatrix_zero (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin symmStochasticMatrix x 0 = 17 / 20 * x 0 + 3 / 20 * x 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma toEuclideanLin_symmStochasticMatrix_one (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin symmStochasticMatrix x 1 = 3 / 20 * x 0 + 17 / 20 * x 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every entry of `symmStochasticMatrix` is strictly positive. -/
theorem symmStochasticMatrix_pos : ∀ i j : Fin 2, 0 < symmStochasticMatrix i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- `symmStochasticMatrix` is symmetric ($S^T = S$). -/
theorem symmStochasticMatrix_isSymm : symmStochasticMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `symmStochasticMatrix` is column-stochastic. -/
theorem symmStochasticMatrix_mem_colStochastic :
    symmStochasticMatrix ∈ Matrix.colStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun i j ↦ (symmStochasticMatrix_pos i j).le, fun j ↦ ?_⟩
  fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

/-- `symmStochasticMatrix` is row-stochastic. -/
theorem symmStochasticMatrix_mem_rowStochastic :
    symmStochasticMatrix ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ (symmStochasticMatrix_pos i j).le, fun i ↦ ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num

/-- `symmStochasticMatrix` is doubly stochastic. -/
theorem symmStochasticMatrix_mem_doublyStochastic :
    symmStochasticMatrix ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ (symmStochasticMatrix_pos i j).le, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

/-- Factored characteristic polynomial $\det(S - \mu I) = (\mu - 1)(\mu - 7/10)$ of
`symmStochasticMatrix`, identical to that of `transitionMatrix`. -/
theorem det_symmStochasticMatrix_sub_smul (μ : ℝ) :
    (symmStochasticMatrix - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (μ - 1) * (μ - 7 / 10) := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Steady-state eigenvector $\mathbf{w}_1 = (1, 1)^T$ of `symmStochasticMatrix` for eigenvalue
$1$. -/
noncomputable def symmSteadyEigenvector : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]

/-- Explicit definition of `symmSteadyEigenvector`. -/
theorem symmSteadyEigenvector_def : symmSteadyEigenvector = !₂[1, 1] := by rfl

@[simp, grind =]
theorem symmSteadyEigenvector_zero : symmSteadyEigenvector 0 = 1 := by rfl

@[simp, grind =]
theorem symmSteadyEigenvector_one : symmSteadyEigenvector 1 = 1 := by rfl

/-- `symmSteadyEigenvector` is nonzero. -/
theorem symmSteadyEigenvector_ne_zero : symmSteadyEigenvector ≠ 0 := by
  intro h
  have h0 : symmSteadyEigenvector 0 = 0 := by simp [h]
  norm_num at h0

/-- `Matrix.toEuclideanLin symmStochasticMatrix` fixes `symmSteadyEigenvector`. -/
@[simp]
theorem toEuclideanLin_symmStochasticMatrix_symmSteadyEigenvector :
    Matrix.toEuclideanLin symmStochasticMatrix symmSteadyEigenvector = symmSteadyEigenvector := by
  ext i
  fin_cases i
  · change Matrix.toEuclideanLin symmStochasticMatrix symmSteadyEigenvector 0 =
        symmSteadyEigenvector 0
    rw [toEuclideanLin_symmStochasticMatrix_zero]
    simp
    norm_num
  · change Matrix.toEuclideanLin symmStochasticMatrix symmSteadyEigenvector 1 =
        symmSteadyEigenvector 1
    rw [toEuclideanLin_symmStochasticMatrix_one]
    simp
    norm_num

/-- `Matrix.toEuclideanLin symmStochasticMatrix` scales `decayEigenvector = (-1, 1)^T` by
$7/10$. -/
@[simp]
theorem toEuclideanLin_symmStochasticMatrix_decayEigenvector :
    Matrix.toEuclideanLin symmStochasticMatrix decayEigenvector =
      (7 / 10 : ℝ) • decayEigenvector := by
  ext i
  fin_cases i
  · change Matrix.toEuclideanLin symmStochasticMatrix decayEigenvector 0 =
        ((7 / 10 : ℝ) • decayEigenvector) 0
    rw [toEuclideanLin_symmStochasticMatrix_zero]
    simp
    norm_num
  · change Matrix.toEuclideanLin symmStochasticMatrix decayEigenvector 1 =
        ((7 / 10 : ℝ) • decayEigenvector) 1
    rw [toEuclideanLin_symmStochasticMatrix_one]
    simp
    norm_num

/-- `symmSteadyEigenvector` and `decayEigenvector` are orthogonal under the standard Euclidean
inner product: $\langle (1, 1)^T, (-1, 1)^T \rangle = 0$. -/
theorem inner_symmSteadyEigenvector_decayEigenvector :
    ⟪symmSteadyEigenvector, decayEigenvector⟫_ℝ = 0 := by
  rw [inner_fin_two]
  simp

/-- The unit eigenspace of `Matrix.toEuclideanLin symmStochasticMatrix` equals
`Submodule.span ℝ {symmSteadyEigenvector}`. -/
theorem eigenspace_symmStochasticMatrix_one :
    Module.End.eigenspace (Matrix.toEuclideanLin symmStochasticMatrix) 1 =
      Submodule.span ℝ {symmSteadyEigenvector} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  · intro x hx
    rw [Module.End.mem_eigenspace_iff, one_smul] at hx
    have h0 : 17 / 20 * x 0 + 3 / 20 * x 1 = x 0 := by
      simpa [toEuclideanLin_symmStochasticMatrix_zero] using congr_arg (fun w ↦ w 0) hx
    rw [Submodule.mem_span_singleton]
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      linarith
  · rw [Module.End.mem_eigenspace_iff, one_smul]
    exact toEuclideanLin_symmStochasticMatrix_symmSteadyEigenvector

private noncomputable def symmCoordEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![(x 0 + x 1) / 2, (x 1 - x 0) / 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  invFun c := c 0 • symmSteadyEigenvector + c 1 • decayEigenvector
  left_inv x := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv c := by
    ext i
    fin_cases i <;> simp; ring

/-- Euclidean-orthogonal eigenbasis $((1, 1)^T, (-1, 1)^T)$ of `EuclideanSpace ℝ (Fin 2)`
diagonalizing `Matrix.toEuclideanLin symmStochasticMatrix`. -/
noncomputable def symmEigenbasis :
    Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Module.Basis.ofEquivFun symmCoordEquiv

private lemma symmEigenbasis_def :
    symmEigenbasis = Module.Basis.ofEquivFun symmCoordEquiv := by
  rfl

@[simp]
theorem symmEigenbasis_zero : symmEigenbasis 0 = symmSteadyEigenvector := by
  rw [symmEigenbasis_def, Module.Basis.coe_ofEquivFun]
  change (Pi.single 0 1 : Fin 2 → ℝ) 0 • symmSteadyEigenvector +
      (Pi.single 0 1 : Fin 2 → ℝ) 1 • decayEigenvector = symmSteadyEigenvector
  simp

@[simp]
theorem symmEigenbasis_one : symmEigenbasis 1 = decayEigenvector := by
  rw [symmEigenbasis_def, Module.Basis.coe_ofEquivFun]
  change (Pi.single 1 1 : Fin 2 → ℝ) 0 • symmSteadyEigenvector +
      (Pi.single 1 1 : Fin 2 → ℝ) 1 • decayEigenvector = decayEigenvector
  simp

@[simp]
theorem symmEigenbasis_repr_zero (x : EuclideanSpace ℝ (Fin 2)) :
    symmEigenbasis.repr x 0 = (x 0 + x 1) / 2 := by
  rfl

@[simp]
theorem symmEigenbasis_repr_one (x : EuclideanSpace ℝ (Fin 2)) :
    symmEigenbasis.repr x 1 = (x 1 - x 0) / 2 := by
  rfl

/-- Each basis vector of `symmEigenbasis` is scaled by `twoStateEigenvalues j` under
`Matrix.toEuclideanLin symmStochasticMatrix`. -/
theorem toEuclideanLin_symmStochasticMatrix_symmEigenbasis (j : Fin 2) :
    Matrix.toEuclideanLin symmStochasticMatrix (symmEigenbasis j) =
      twoStateEigenvalues j • symmEigenbasis j := by
  fin_cases j <;> simp

/-- Pairwise Euclidean orthogonality of `symmEigenbasis`. -/
theorem pairwise_orthogonal_symmEigenbasis :
    Pairwise fun i j ↦ ⟪symmEigenbasis i, symmEigenbasis j⟫_ℝ = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change ⟪symmEigenbasis 0, symmEigenbasis 1⟫_ℝ = 0
    rw [symmEigenbasis_zero, symmEigenbasis_one]
    exact inner_symmSteadyEigenvector_decayEigenvector
  · change ⟪symmEigenbasis 1, symmEigenbasis 0⟫_ℝ = 0
    rw [symmEigenbasis_one, symmEigenbasis_zero, real_inner_comm]
    exact inner_symmSteadyEigenvector_decayEigenvector
  · exact absurd rfl hij

private lemma inner_symmEigenbasis_zero_eq_zero_of_ne :
    ∀ j : Fin 2, j ≠ 0 → ⟪symmEigenbasis 0, symmEigenbasis j⟫_ℝ = 0 :=
  fun _ hj ↦ pairwise_orthogonal_symmEigenbasis hj.symm

/-- Closed-form Euclidean orthogonal projection onto the unit eigenspace of
`symmStochasticMatrix`:
$P^{\perp}_{\ker(S - I)}(\mathbf{x}) = \frac{x_0 + x_1}{2} (1, 1)^T$. -/
theorem starProjection_eigenspace_symmStochasticMatrix_one (x : EuclideanSpace ℝ (Fin 2)) :
    (Module.End.eigenspace (Matrix.toEuclideanLin symmStochasticMatrix) 1).starProjection x =
      ((x 0 + x 1) / 2) • symmSteadyEigenvector := by
  rw [eigenspace_symmStochasticMatrix_one, ← symmEigenbasis_zero,
    ← eigenbasis_term_eq_starProjection_of_pairwise_orthogonal symmEigenbasis
      pairwise_orthogonal_symmEigenbasis 0 x,
    symmEigenbasis_repr_zero, symmEigenbasis_zero]

/-- Positive Euclidean benchmark: because `symmStochasticMatrix` is symmetric and its eigenbasis
`symmEigenbasis` is Euclidean-orthogonal, `euclideanOrbit symmStochasticMatrix x₀` converges to the
standard Euclidean orthogonal projection onto its unit eigenspace for every initial state
`x₀ : EuclideanSpace ℝ (Fin 2)`. -/
theorem tendsto_euclideanOrbit_symmStochasticMatrix_starProjection
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (euclideanOrbit symmStochasticMatrix x₀) Filter.atTop
      (nhds ((Module.End.eigenspace (Matrix.toEuclideanLin symmStochasticMatrix) 1).starProjection
        x₀)) := by
  rw [eigenspace_symmStochasticMatrix_one, ← symmEigenbasis_zero]
  exact tendsto_euclideanOrbit_starProjection_of_inner_eq_zero symmEigenbasis
    toEuclideanLin_symmStochasticMatrix_symmEigenbasis twoStateEigenvalues_zero
    abs_twoStateEigenvalues_lt_one_of_ne_zero inner_symmEigenbasis_zero_eq_zero_of_ne x₀

end Papers.arxiv_2012_12442
