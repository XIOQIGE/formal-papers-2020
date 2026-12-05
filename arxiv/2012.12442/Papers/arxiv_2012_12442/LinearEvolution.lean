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
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discrete Linear Evolution, Stochastic Invariance, and Spectral Projection

This module formalizes the general discrete-time linear dynamical system and Markov chain theory
underlying `arXiv:2012.12442v1` under standard Lean axioms:

1. **Discrete linear difference recurrences**: `linearOrbit` on `n → R` and `euclideanOrbit` on
   `EuclideanSpace ℝ n` for $\mathbf{x}_{k+1} = A \mathbf{x}_k$, together with step-$1$, step-$2$,
   semigroup addition, linearity, and matrix-power $\mathbf{x}_k = A^k \mathbf{x}_0$ formulas.
2. **Column-stochastic Markov invariance**: nonnegativity preservation, total-mass conservation
   $\sum_i (\mathbf{x}_k)_i = \sum_i (\mathbf{x}_0)_i$, upper bounds by $1$, and probability-vector
   invariance ($\forall i,\, 0 \le x_i$ and $\sum_i x_i = 1$) for column-stochastic matrices
   `A ∈ Matrix.colStochastic R n`.
3. **Eigenbasis expansion and closed-form evolution**: coordinate expansion of $\mathbf{x}_0$,
   first and second iterates $\mathbf{x}_1, \mathbf{x}_2$, general $k$-th iterate
   $\mathbf{x}_k = \sum_j (c_j \mu_j^k) \mathbf{v}_j$, and eigenbasis coordinate scaling
   $b.\mathrm{repr}\,(\mathbf{x}_k)\,j = \mu_j^k \cdot b.\mathrm{repr}\,\mathbf{x}_0\,j$.
4. **Long-term steady-state convergence**: convergence $\mathbf{x}_k \to c_{i_0} \mathbf{v}_{i_0}$
   as $k \to \infty$ when $\mu_{i_0} = 1$ and $|\mu_j| < 1$ for all $j \ne i_0$, fixed-point and
   unit-eigenspace membership of the limit, and probability-vector conservation of the steady state
   under column-stochastic evolution.
5. **Oblique spectral projection vs. orthogonal projection**: the rank-one coordinate projection
   `eigenbasisProj` onto $\mathrm{span}_{\mathbb{R}}\{\mathbf{v}_{i_0}\}$ along the complementary
   basis vectors, together with pointwise and universal criteria
   (`eigenbasis_term_eq_starProjection_iff`, `forall_eigenbasis_term_eq_starProjection_iff`)
   characterizing when it agrees with `Submodule.starProjection`.

## Main declarations

* `Papers.arxiv_2012_12442.linearOrbit`: discrete-time orbit of $\mathbf{x}_{k+1} = A\mathbf{x}_k$
  on `n → R`.
* `Papers.arxiv_2012_12442.euclideanOrbit`: discrete-time orbit of
  $\mathbf{x}_{k+1} = A\mathbf{x}_k$ on `EuclideanSpace ℝ n`.
* `Papers.arxiv_2012_12442.linearOrbit_eq_pow_mulVec`,
  `Papers.arxiv_2012_12442.euclideanOrbit_eq_toEuclideanLin_pow`: matrix-power formulas
  $\mathbf{x}_k = A^k \mathbf{x}_0$.
* `Papers.arxiv_2012_12442.linearOrbit_nonneg_and_sum_eq_one_of_mem_colStochastic`,
  `Papers.arxiv_2012_12442.euclideanOrbit_nonneg_and_sum_eq_one_of_mem_colStochastic`:
  invariance of probability vectors under column-stochastic evolution.
* `Papers.arxiv_2012_12442.linearOrbit_eq_sum_eigenbasis`,
  `Papers.arxiv_2012_12442.euclideanOrbit_eq_sum_eigenbasis`: closed-form $k$-step eigenbasis
  expansion $\mathbf{x}_k = \sum_j (c_j \mu_j^k) \mathbf{v}_j$.
* `Papers.arxiv_2012_12442.tendsto_linearOrbit_of_eigenbasis`,
  `Papers.arxiv_2012_12442.tendsto_euclideanOrbit_of_eigenbasis`: steady-state convergence as
  $k \to \infty$ when $\mu_{i_0} = 1$ and $|\mu_j| < 1$ for $j \ne i_0$.
* `Papers.arxiv_2012_12442.eigenbasis_term_nonneg_and_sum_eq_one_of_mem_colStochastic`:
  probability-vector conservation in the steady-state limit.
* `Papers.arxiv_2012_12442.eigenbasisProj`: rank-one coordinate projection
  $x \mapsto b.\mathrm{repr}\,x\,i_0 \bullet b\,i_0$.
* `Papers.arxiv_2012_12442.forall_eigenbasis_term_eq_starProjection_iff`,
  `Papers.arxiv_2012_12442.eigenbasis_term_eq_starProjection_of_pairwise_orthogonal`:
  equivalence between spectral coordinate projection and orthogonal projection onto
  $\mathrm{span}_{\mathbb{R}}\{b\,i_0\}$.

## Source correspondence

* Section 2 (`main.tex`, lines 52–63): discrete difference system
  $\mathbf{x}_{k+1} = A \mathbf{x}_k$ (`linearOrbit`, `euclideanOrbit`) and stochastic Markov
  state evolution (`nonneg_linearOrbit_of_mem_colStochastic`,
  `sum_linearOrbit_of_mem_colStochastic`,
  `linearOrbit_nonneg_and_sum_eq_one_of_mem_colStochastic`).
* Section 3.1 (`main.tex`, lines 65–73): eigenbasis expansion of
  $\mathbf{x}_0$, first two steps $\mathbf{x}_1, \mathbf{x}_2$, general $k$-th state
  $\mathbf{x}_k = \sum_j c_j \lambda_j^k \mathbf{v}_j$ (`linearOrbit_zero_eq_sum_eigenbasis`,
  `linearOrbit_one_eq_sum_mulVec_eigenbasis`, `linearOrbit_one_eq_sum_eigenbasis`,
  `linearOrbit_two_eq_sum_eigenbasis`, `linearOrbit_eq_sum_eigenbasis`, and Euclidean
  counterparts).
* Section 3.1 line 72 & Section 3.2 line 76: asymptotic limit $\mathbf{x}_k \to c_1 \mathbf{v}_1$
  as $k \to \infty$ when $\lambda_1 = 1$ and $|\lambda_j| < 1$ for $j \ne 1$
  (`tendsto_linearOrbit_of_eigenbasis`, `tendsto_euclideanOrbit_of_eigenbasis`,
  `mulVec_eigenbasis_term_eq_self`, `toEuclideanLin_eigenbasis_term_eq_self`,
  `eigenbasis_term_mem_eigenspace_one`, `eigenbasis_term_mem_span`).
* Section 4 (`main.tex`, lines 87–93): transient residual
  decomposition (`euclideanOrbit_sub_eigenbasis_term_eq_sum`) and comparison between the spectral
  limit $c_{i_0} \mathbf{v}_{i_0}$ (`eigenbasisProj`) and the orthogonal projection onto
  $\mathrm{span}_{\mathbb{R}}\{\mathbf{v}_{i_0}\}$ (`forall_eigenbasis_term_eq_starProjection_iff`,
  `eigenbasis_term_eq_starProjection_of_inner_eq_zero`,
  `eigenbasis_term_eq_starProjection_of_pairwise_orthogonal`).

## Formalization Notes

* Sections 2 and 3.1 require no statement repairs. For Section 4's discussion of orthogonal
  projection onto the unit eigenspace, `forall_eigenbasis_term_eq_starProjection_iff` establishes
  the exact necessary and sufficient condition $\forall j \ne i_0,\, \langle b\,i_0, b\,j \rangle
  = 0$ under which the oblique eigenbasis limit $b.\mathrm{repr}\,x_0\,i_0 \bullet b\,i_0$ agrees
  with `Submodule.starProjection` for all initial states $x_0$.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2012_12442

/-! ### 1. Discrete linear difference recurrence and matrix-power formulas -/

section LinearOrbit

variable {n R : Type*} [Fintype n]

/-- Discrete-time linear orbit on `n → R` generated by the recurrence
$\mathbf{x}_{k+1} = A \mathbf{x}_k$ starting from initial state `x₀`. -/
def linearOrbit [Semiring R] (A : Matrix n n R) (x₀ : n → R) (k : ℕ) : n → R :=
  (A *ᵥ ·)^[k] x₀

lemma linearOrbit_def [Semiring R] (A : Matrix n n R) (x₀ : n → R) (k : ℕ) :
    linearOrbit A x₀ k = (A *ᵥ ·)^[k] x₀ := by
  rfl

@[simp, grind =]
lemma linearOrbit_zero [Semiring R] (A : Matrix n n R) (x₀ : n → R) :
    linearOrbit A x₀ 0 = x₀ := by
  rfl

@[simp, grind =]
lemma linearOrbit_succ [Semiring R] (A : Matrix n n R) (x₀ : n → R) (k : ℕ) :
    linearOrbit A x₀ (k + 1) = A *ᵥ linearOrbit A x₀ k := by
  exact Function.iterate_succ_apply' (A *ᵥ ·) k x₀

/-- First iterate $\mathbf{x}_1 = A \mathbf{x}_0$ of `linearOrbit`. -/
theorem linearOrbit_one [Semiring R] (A : Matrix n n R) (x₀ : n → R) :
    linearOrbit A x₀ 1 = A *ᵥ x₀ := by
  simp

/-- Second iterate $\mathbf{x}_2 = A (A \mathbf{x}_0)$ of `linearOrbit`. -/
theorem linearOrbit_two [Semiring R] (A : Matrix n n R) (x₀ : n → R) :
    linearOrbit A x₀ 2 = A *ᵥ (A *ᵥ x₀) := by
  simp

/-- Semigroup property of `linearOrbit`: evolving for `k + m` steps equals evolving for `k` steps
from the `m`-th state. -/
theorem linearOrbit_add_steps [Semiring R] (A : Matrix n n R) (x₀ : n → R) (k m : ℕ) :
    linearOrbit A x₀ (k + m) = linearOrbit A (linearOrbit A x₀ m) k := by
  exact Function.iterate_add_apply (A *ᵥ ·) k m x₀

@[simp, grind =]
lemma linearOrbit_zero_right [Semiring R] (A : Matrix n n R) (k : ℕ) :
    linearOrbit A 0 k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Additivity of `linearOrbit` in the initial state. -/
theorem linearOrbit_add [Semiring R] (A : Matrix n n R) (x₀ y₀ : n → R) (k : ℕ) :
    linearOrbit A (x₀ + y₀) k = linearOrbit A x₀ k + linearOrbit A y₀ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, Matrix.mulVec_add]

/-- Scalar homogeneity of `linearOrbit` in the initial state over a commutative semiring. -/
theorem linearOrbit_smul [CommSemiring R] (A : Matrix n n R) (c : R) (x₀ : n → R) (k : ℕ) :
    linearOrbit A (c • x₀) k = c • linearOrbit A x₀ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, Matrix.mulVec_smul]

/-- Finite-sum linearity of `linearOrbit` in the initial state. -/
theorem linearOrbit_sum {ι : Type*} [Semiring R] (A : Matrix n n R) (s : Finset ι)
    (f : ι → n → R) (k : ℕ) :
    linearOrbit A (∑ j ∈ s, f j) k = ∑ j ∈ s, linearOrbit A (f j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, linearOrbit_add, ih]

/-- Matrix-power formula $\mathbf{x}_k = A^k \mathbf{x}_0$ for `linearOrbit`. -/
theorem linearOrbit_eq_pow_mulVec [DecidableEq n] [Semiring R] (A : Matrix n n R) (x₀ : n → R)
    (k : ℕ) :
    linearOrbit A x₀ k = (A ^ k) *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [linearOrbit_succ, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Second iterate $\mathbf{x}_2 = A^2 \mathbf{x}_0$ of `linearOrbit` in matrix-power form. -/
theorem linearOrbit_two_eq_sq_mulVec [DecidableEq n] [Semiring R] (A : Matrix n n R)
    (x₀ : n → R) :
    linearOrbit A x₀ 2 = (A ^ 2) *ᵥ x₀ := by
  exact linearOrbit_eq_pow_mulVec A x₀ 2

end LinearOrbit

section EuclideanOrbit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Discrete-time linear orbit on `EuclideanSpace ℝ n` generated by the recurrence
$\mathbf{x}_{k+1} = A \mathbf{x}_k$ via `Matrix.toEuclideanLin A`. -/
noncomputable def euclideanOrbit (A : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    EuclideanSpace ℝ n :=
  (Matrix.toEuclideanLin A)^[k] x₀

lemma euclideanOrbit_def (A : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    euclideanOrbit A x₀ k = (Matrix.toEuclideanLin A)^[k] x₀ := by
  rfl

@[simp, grind =]
lemma euclideanOrbit_zero (A : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n) :
    euclideanOrbit A x₀ 0 = x₀ := by
  rfl

@[simp, grind =]
lemma euclideanOrbit_succ (A : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    euclideanOrbit A x₀ (k + 1) = Matrix.toEuclideanLin A (euclideanOrbit A x₀ k) := by
  exact Function.iterate_succ_apply' (Matrix.toEuclideanLin A) k x₀

@[simp, grind =]
lemma ofLp_euclideanOrbit (A : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    WithLp.ofLp (euclideanOrbit A x₀ k) = linearOrbit A (WithLp.ofLp x₀) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [euclideanOrbit_succ, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, ih, ← linearOrbit_succ]

@[simp, grind =]
lemma toLp_linearOrbit (A : Matrix n n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    WithLp.toLp 2 (linearOrbit A x₀ k) = euclideanOrbit A (WithLp.toLp 2 x₀) k := by
  apply WithLp.ofLp_injective 2
  simp

/-- First iterate $\mathbf{x}_1 = A \mathbf{x}_0$ of `euclideanOrbit`. -/
theorem euclideanOrbit_one (A : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n) :
    euclideanOrbit A x₀ 1 = Matrix.toEuclideanLin A x₀ := by
  simp

/-- Second iterate $\mathbf{x}_2 = A (A \mathbf{x}_0)$ of `euclideanOrbit`. -/
theorem euclideanOrbit_two (A : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n) :
    euclideanOrbit A x₀ 2 = Matrix.toEuclideanLin A (Matrix.toEuclideanLin A x₀) := by
  simp

/-- Semigroup property of `euclideanOrbit`. -/
theorem euclideanOrbit_add_steps (A : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n) (k m : ℕ) :
    euclideanOrbit A x₀ (k + m) = euclideanOrbit A (euclideanOrbit A x₀ m) k := by
  exact Function.iterate_add_apply (Matrix.toEuclideanLin A) k m x₀

@[simp, grind =]
lemma euclideanOrbit_zero_right (A : Matrix n n ℝ) (k : ℕ) :
    euclideanOrbit A 0 k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Additivity of `euclideanOrbit` in the initial state. -/
theorem euclideanOrbit_add (A : Matrix n n ℝ) (x₀ y₀ : EuclideanSpace ℝ n) (k : ℕ) :
    euclideanOrbit A (x₀ + y₀) k = euclideanOrbit A x₀ k + euclideanOrbit A y₀ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Scalar homogeneity of `euclideanOrbit` in the initial state. -/
theorem euclideanOrbit_smul (A : Matrix n n ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    euclideanOrbit A (c • x₀) k = c • euclideanOrbit A x₀ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Finite-sum linearity of `euclideanOrbit` in the initial state. -/
theorem euclideanOrbit_sum {ι : Type*} (A : Matrix n n ℝ) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ n) (k : ℕ) :
    euclideanOrbit A (∑ j ∈ s, f j) k = ∑ j ∈ s, euclideanOrbit A (f j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, euclideanOrbit_add, ih]

/-- Matrix-power formula $\mathbf{x}_k = A^k \mathbf{x}_0$ for `euclideanOrbit` via
`Matrix.toEuclideanLin (A ^ k)`. -/
theorem euclideanOrbit_eq_toEuclideanLin_pow (A : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n)
    (k : ℕ) :
    euclideanOrbit A x₀ k = Matrix.toEuclideanLin (A ^ k) x₀ := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_euclideanOrbit, linearOrbit_eq_pow_mulVec, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

/-- Endomorphism-power formula for `euclideanOrbit`. -/
theorem euclideanOrbit_eq_pow_apply (A : Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    euclideanOrbit A x₀ k = ((Matrix.toEuclideanLin A) ^ k) x₀ := by
  rw [euclideanOrbit_eq_toEuclideanLin_pow, Matrix.toLpLin_pow]

end EuclideanOrbit

/-! ### 2. Column-stochastic Markov invariance -/

section ColStochastic

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- Column-stochastic evolution preserves componentwise nonnegativity on `n → R`. -/
theorem nonneg_linearOrbit_of_mem_colStochastic [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix n n R} (hA : A ∈ Matrix.colStochastic R n) {x₀ : n → R}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (k : ℕ) (i : n) :
    0 ≤ linearOrbit A x₀ k i := by
  rw [linearOrbit_eq_pow_mulVec]
  exact Matrix.nonneg_mulVec_of_mem_colStochastic (pow_mem hA k) hx₀ i

/-- Column-stochastic evolution preserves the total coordinate sum $\sum_i x_i$ on `n → R`. -/
theorem sum_linearOrbit_of_mem_colStochastic [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix n n R} (hA : A ∈ Matrix.colStochastic R n) (x₀ : n → R) (k : ℕ) :
    ∑ i, linearOrbit A x₀ k i = ∑ i, x₀ i := by
  rw [linearOrbit_eq_pow_mulVec]
  exact Matrix.sum_mulVec_of_mem_colStochastic (pow_mem hA k)

/-- Column-stochastic evolution preserves unit total mass $\sum_i x_i = 1$ on `n → R`. -/
theorem sum_linearOrbit_eq_one_of_mem_colStochastic [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {A : Matrix n n R} (hA : A ∈ Matrix.colStochastic R n) {x₀ : n → R}
    (hx₁ : ∑ i, x₀ i = 1) (k : ℕ) :
    ∑ i, linearOrbit A x₀ k i = 1 := by
  rw [sum_linearOrbit_of_mem_colStochastic hA, hx₁]

/-- Column-stochastic evolution preserves probability vectors ($\forall i,\, 0 \le x_i$ and
$\sum_i x_i = 1$) on `n → R`. -/
theorem linearOrbit_nonneg_and_sum_eq_one_of_mem_colStochastic [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {A : Matrix n n R} (hA : A ∈ Matrix.colStochastic R n) {x₀ : n → R}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hx₁ : ∑ i, x₀ i = 1) (k : ℕ) :
    (∀ i, 0 ≤ linearOrbit A x₀ k i) ∧ ∑ i, linearOrbit A x₀ k i = 1 := by
  exact ⟨nonneg_linearOrbit_of_mem_colStochastic hA hx₀ k,
    sum_linearOrbit_eq_one_of_mem_colStochastic hA hx₁ k⟩

/-- Every coordinate of a probability vector's `linearOrbit` under a column-stochastic matrix is
at most `1`. -/
theorem linearOrbit_le_one_of_mem_colStochastic [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix n n R} (hA : A ∈ Matrix.colStochastic R n) {x₀ : n → R}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hx₁ : ∑ i, x₀ i = 1) (k : ℕ) (i : n) :
    linearOrbit A x₀ k i ≤ 1 := by
  rw [← sum_linearOrbit_eq_one_of_mem_colStochastic hA hx₁ k]
  exact Finset.single_le_sum (fun j _ ↦ nonneg_linearOrbit_of_mem_colStochastic hA hx₀ k j)
    (Finset.mem_univ i)

/-- Column-stochastic evolution preserves componentwise nonnegativity on `EuclideanSpace ℝ n`. -/
theorem nonneg_euclideanOrbit_of_mem_colStochastic {A : Matrix n n ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ n) {x₀ : EuclideanSpace ℝ n} (hx₀ : ∀ i, 0 ≤ x₀ i)
    (k : ℕ) (i : n) :
    0 ≤ euclideanOrbit A x₀ k i := by
  rw [ofLp_euclideanOrbit]
  exact nonneg_linearOrbit_of_mem_colStochastic hA hx₀ k i

/-- Column-stochastic evolution preserves the total coordinate sum $\sum_i x_i$ on
`EuclideanSpace ℝ n`. -/
theorem sum_euclideanOrbit_of_mem_colStochastic {A : Matrix n n ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ n) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    ∑ i, euclideanOrbit A x₀ k i = ∑ i, x₀ i := by
  rw [ofLp_euclideanOrbit]
  exact sum_linearOrbit_of_mem_colStochastic hA (WithLp.ofLp x₀) k

/-- Column-stochastic evolution preserves unit total mass $\sum_i x_i = 1$ on
`EuclideanSpace ℝ n`. -/
theorem sum_euclideanOrbit_eq_one_of_mem_colStochastic {A : Matrix n n ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ n) {x₀ : EuclideanSpace ℝ n} (hx₁ : ∑ i, x₀ i = 1)
    (k : ℕ) :
    ∑ i, euclideanOrbit A x₀ k i = 1 := by
  rw [sum_euclideanOrbit_of_mem_colStochastic hA, hx₁]

/-- Column-stochastic evolution preserves probability vectors ($\forall i,\, 0 \le x_i$ and
$\sum_i x_i = 1$) on `EuclideanSpace ℝ n`. -/
theorem euclideanOrbit_nonneg_and_sum_eq_one_of_mem_colStochastic {A : Matrix n n ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ n) {x₀ : EuclideanSpace ℝ n} (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hx₁ : ∑ i, x₀ i = 1) (k : ℕ) :
    (∀ i, 0 ≤ euclideanOrbit A x₀ k i) ∧ ∑ i, euclideanOrbit A x₀ k i = 1 := by
  exact ⟨nonneg_euclideanOrbit_of_mem_colStochastic hA hx₀ k,
    sum_euclideanOrbit_eq_one_of_mem_colStochastic hA hx₁ k⟩

/-- Every coordinate of a probability vector's `euclideanOrbit` under a column-stochastic matrix
is at most `1`. -/
theorem euclideanOrbit_le_one_of_mem_colStochastic {A : Matrix n n ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ n) {x₀ : EuclideanSpace ℝ n} (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hx₁ : ∑ i, x₀ i = 1) (k : ℕ) (i : n) :
    euclideanOrbit A x₀ k i ≤ 1 := by
  rw [← sum_euclideanOrbit_eq_one_of_mem_colStochastic hA hx₁ k]
  exact Finset.single_le_sum (fun j _ ↦ nonneg_euclideanOrbit_of_mem_colStochastic hA hx₀ k j)
    (Finset.mem_univ i)

end ColStochastic

/-! ### 3. Eigenbasis expansion and closed-form $k$-step evolution -/

section EigenbasisEvolution

/-- Iterate scaling of an eigenvector under `linearOrbit`:
$(A \cdot)^k \mathbf{v}_j = \mu_j^k \mathbf{v}_j$. -/
theorem linearOrbit_eigenvector {n R : Type*} [Fintype n] [CommSemiring R] {A : Matrix n n R}
    {v : n → R} {μ : R} (hv : A *ᵥ v = μ • v) (k : ℕ) :
    linearOrbit A v k = (μ ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [linearOrbit_succ, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ, mul_comm]

/-- Initial-state expansion $\mathbf{x}_0 = \sum_j c_j \mathbf{v}_j$ of `linearOrbit` in a basis
`b`, with $c_j = b.\mathrm{repr}\,\mathbf{x}_0\,j$. -/
theorem linearOrbit_zero_eq_sum_eigenbasis {ι n R : Type*} [Fintype ι] [Fintype n] [Semiring R]
    (A : Matrix n n R) (b : Module.Basis ι R (n → R)) (x₀ : n → R) :
    linearOrbit A x₀ 0 = ∑ j, b.repr x₀ j • b j := by
  rw [linearOrbit_zero, b.sum_repr]

/-- First-step linearity expansion $\mathbf{x}_1 = \sum_j c_j (A \mathbf{v}_j)$ of `linearOrbit`
in a basis `b`. -/
theorem linearOrbit_one_eq_sum_mulVec_eigenbasis {ι n R : Type*} [Fintype ι] [Fintype n]
    [CommSemiring R] (A : Matrix n n R) (b : Module.Basis ι R (n → R)) (x₀ : n → R) :
    linearOrbit A x₀ 1 = ∑ j, b.repr x₀ j • (A *ᵥ b j) := by
  conv_lhs => rw [← b.sum_repr x₀]
  rw [linearOrbit_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [linearOrbit_smul, linearOrbit_one]

/-- Closed-form $k$-th iterate $\mathbf{x}_k = \sum_j (c_j \mu_j^k) \mathbf{v}_j$ of `linearOrbit`
in an eigenbasis `b` with eigenvalues `μ`. -/
theorem linearOrbit_eq_sum_eigenbasis {ι n R : Type*} [Fintype ι] [Fintype n] [CommSemiring R]
    {A : Matrix n n R} (b : Module.Basis ι R (n → R)) {μ : ι → R}
    (hb : ∀ j, A *ᵥ b j = μ j • b j) (x₀ : n → R) (k : ℕ) :
    linearOrbit A x₀ k = ∑ j, (b.repr x₀ j * μ j ^ k) • b j := by
  conv_lhs => rw [← b.sum_repr x₀]
  rw [linearOrbit_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [linearOrbit_smul, linearOrbit_eigenvector (hb j) k, smul_smul]

/-- First-iterate eigenbasis expansion $\mathbf{x}_1 = \sum_j (c_j \mu_j) \mathbf{v}_j$ of
`linearOrbit`. -/
theorem linearOrbit_one_eq_sum_eigenbasis {ι n R : Type*} [Fintype ι] [Fintype n]
    [CommSemiring R] {A : Matrix n n R} (b : Module.Basis ι R (n → R)) {μ : ι → R}
    (hb : ∀ j, A *ᵥ b j = μ j • b j) (x₀ : n → R) :
    linearOrbit A x₀ 1 = ∑ j, (b.repr x₀ j * μ j) • b j := by
  simpa using linearOrbit_eq_sum_eigenbasis b hb x₀ 1

/-- Second-iterate eigenbasis expansion $\mathbf{x}_2 = \sum_j (c_j \mu_j^2) \mathbf{v}_j$ of
`linearOrbit`. -/
theorem linearOrbit_two_eq_sum_eigenbasis {ι n R : Type*} [Fintype ι] [Fintype n]
    [CommSemiring R] {A : Matrix n n R} (b : Module.Basis ι R (n → R)) {μ : ι → R}
    (hb : ∀ j, A *ᵥ b j = μ j • b j) (x₀ : n → R) :
    linearOrbit A x₀ 2 = ∑ j, (b.repr x₀ j * μ j ^ 2) • b j := by
  exact linearOrbit_eq_sum_eigenbasis b hb x₀ 2

/-- Coordinate scaling $b.\mathrm{repr}\,(\mathbf{x}_k)\,j = \mu_j^k \cdot b.\mathrm{repr}\,x_0\,j$
along `linearOrbit` in an eigenbasis `b` (without requiring `Fintype ι`). -/
theorem repr_linearOrbit_of_eigenbasis {ι n R : Type*} [Fintype n] [CommSemiring R]
    {A : Matrix n n R} (b : Module.Basis ι R (n → R)) {μ : ι → R}
    (hb : ∀ j, A *ᵥ b j = μ j • b j) (x₀ : n → R) (k : ℕ) (j : ι) :
    b.repr (linearOrbit A x₀ k) j = μ j ^ k * b.repr x₀ j := by
  classical
  rw [← b.coord_apply]
  conv_lhs => rw [← b.linearCombination_repr x₀]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, linearOrbit_sum, map_sum]
  have hterm : ∀ i ∈ (b.repr x₀).support,
      (b.coord j) (linearOrbit A (b.repr x₀ i • b i) k) =
        if i = j then μ j ^ k * b.repr x₀ j else 0 := by
    intro i _
    rw [linearOrbit_smul, linearOrbit_eigenvector (hb i) k, smul_smul, map_smul,
      b.coord_apply, b.repr_self, smul_eq_mul, Finsupp.single_apply]
    split_ifs with hij
    · subst hij
      rw [mul_one, mul_comm]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hj : j ∈ (b.repr x₀).support
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    rw [Finsupp.notMem_support_iff.mp hj, mul_zero]

/-- Iterate scaling of an eigenvector under `euclideanOrbit`. -/
theorem euclideanOrbit_eigenvector {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    {v : EuclideanSpace ℝ n} {μ : ℝ} (hv : Matrix.toEuclideanLin A v = μ • v) (k : ℕ) :
    euclideanOrbit A v k = (μ ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [euclideanOrbit_succ, ih, map_smul, hv, smul_smul, pow_succ, mul_comm]

/-- Initial-state expansion $\mathbf{x}_0 = \sum_j c_j \mathbf{v}_j$ of `euclideanOrbit` in a
basis `b`. -/
theorem euclideanOrbit_zero_eq_sum_eigenbasis {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (A : Matrix n n ℝ) (b : Module.Basis ι ℝ (EuclideanSpace ℝ n))
    (x₀ : EuclideanSpace ℝ n) :
    euclideanOrbit A x₀ 0 = ∑ j, b.repr x₀ j • b j := by
  rw [euclideanOrbit_zero, b.sum_repr]

/-- First-step linearity expansion $\mathbf{x}_1 = \sum_j c_j (A \mathbf{v}_j)$ of
`euclideanOrbit` in a basis `b`. -/
theorem euclideanOrbit_one_eq_sum_apply_eigenbasis {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (A : Matrix n n ℝ) (b : Module.Basis ι ℝ (EuclideanSpace ℝ n))
    (x₀ : EuclideanSpace ℝ n) :
    euclideanOrbit A x₀ 1 = ∑ j, b.repr x₀ j • Matrix.toEuclideanLin A (b j) := by
  conv_lhs => rw [euclideanOrbit_one, ← b.sum_repr x₀]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]

/-- Closed-form $k$-th iterate $\mathbf{x}_k = \sum_j (c_j \mu_j^k) \mathbf{v}_j$ of
`euclideanOrbit` in an eigenbasis `b` with eigenvalues `μ`. -/
theorem euclideanOrbit_eq_sum_eigenbasis {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (b : Module.Basis ι ℝ (EuclideanSpace ℝ n)) {μ : ι → ℝ}
    (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    euclideanOrbit A x₀ k = ∑ j, (b.repr x₀ j * μ j ^ k) • b j := by
  conv_lhs => rw [← b.sum_repr x₀]
  rw [euclideanOrbit_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euclideanOrbit_smul, euclideanOrbit_eigenvector (hb j) k, smul_smul]

/-- First-iterate eigenbasis expansion $\mathbf{x}_1 = \sum_j (c_j \mu_j) \mathbf{v}_j$ of
`euclideanOrbit`. -/
theorem euclideanOrbit_one_eq_sum_eigenbasis {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (b : Module.Basis ι ℝ (EuclideanSpace ℝ n)) {μ : ι → ℝ}
    (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) (x₀ : EuclideanSpace ℝ n) :
    euclideanOrbit A x₀ 1 = ∑ j, (b.repr x₀ j * μ j) • b j := by
  simpa using euclideanOrbit_eq_sum_eigenbasis b hb x₀ 1

/-- Second-iterate eigenbasis expansion $\mathbf{x}_2 = \sum_j (c_j \mu_j^2) \mathbf{v}_j$ of
`euclideanOrbit`. -/
theorem euclideanOrbit_two_eq_sum_eigenbasis {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (b : Module.Basis ι ℝ (EuclideanSpace ℝ n)) {μ : ι → ℝ}
    (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) (x₀ : EuclideanSpace ℝ n) :
    euclideanOrbit A x₀ 2 = ∑ j, (b.repr x₀ j * μ j ^ 2) • b j := by
  exact euclideanOrbit_eq_sum_eigenbasis b hb x₀ 2

/-- Coordinate scaling $b.\mathrm{repr}\,(\mathbf{x}_k)\,j = \mu_j^k \cdot b.\mathrm{repr}\,x_0\,j$
along `euclideanOrbit` in an eigenbasis `b`. -/
theorem repr_euclideanOrbit_of_eigenbasis {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (b : Module.Basis ι ℝ (EuclideanSpace ℝ n)) {μ : ι → ℝ}
    (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) (x₀ : EuclideanSpace ℝ n) (k : ℕ)
    (j : ι) :
    b.repr (euclideanOrbit A x₀ k) j = μ j ^ k * b.repr x₀ j := by
  classical
  have : Finite ι := Module.Finite.finite_basis b
  cases nonempty_fintype ι
  rw [← b.coord_apply, euclideanOrbit_eq_sum_eigenbasis b hb x₀ k, map_sum]
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      (b.coord j) ((b.repr x₀ i * μ i ^ k) • b i) =
        if i = j then μ j ^ k * b.repr x₀ j else 0 := by
    intro i _
    rw [map_smul, b.coord_apply, b.repr_self, smul_eq_mul, Finsupp.single_apply]
    split_ifs with hij
    · subst hij
      ring
    · ring
  rw [Finset.sum_congr rfl hterm]
  simp

end EigenbasisEvolution

/-! ### 4. Long-term convergence to the unit eigenspace and steady-state simplex conservation -/

section SteadyStateConvergence

private lemma tendsto_eigenbasis_sum {ι E : Type*} [Fintype ι] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E]
    (b : Module.Basis ι ℝ E) {μ : ι → ℝ} {i₀ : ι} (hμ₁ : μ i₀ = 1)
    (hμ_lt : ∀ j, j ≠ i₀ → |μ j| < 1) (x₀ : E) :
    Filter.Tendsto (fun k : ℕ ↦ ∑ j, (b.repr x₀ j * μ j ^ k) • b j) Filter.atTop
      (nhds (b.repr x₀ i₀ • b i₀)) := by
  classical
  have hgoal : b.repr x₀ i₀ • b i₀ =
      ∑ j : ι, if j = i₀ then b.repr x₀ i₀ • b i₀ else 0 := by
    simp
  rw [hgoal]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hj : j = i₀
  · subst hj
    simp [hμ₁, tendsto_const_nhds]
  · simp only [hj, ↓reduceIte]
    have hpow : Filter.Tendsto (fun k : ℕ ↦ μ j ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hμ_lt j hj)
    have hmul : Filter.Tendsto (fun k : ℕ ↦ b.repr x₀ j * μ j ^ k) Filter.atTop
        (nhds (b.repr x₀ j * 0)) :=
      hpow.const_mul (b.repr x₀ j)
    simpa using hmul.smul_const (b j)

/-- Long-term convergence of `linearOrbit`: if `b` is an eigenbasis of `A` on `n → ℝ` with simple
dominant unit eigenvalue `μ i₀ = 1` and `|μ j| < 1` for all `j ≠ i₀`, then `linearOrbit A x₀ k`
converges to `b.repr x₀ i₀ • b i₀` as $k \to \infty$. -/
theorem tendsto_linearOrbit_of_eigenbasis {ι n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (b : Module.Basis ι ℝ (n → ℝ)) {μ : ι → ℝ} (hb : ∀ j, A *ᵥ b j = μ j • b j) {i₀ : ι}
    (hμ₁ : μ i₀ = 1) (hμ_lt : ∀ j, j ≠ i₀ → |μ j| < 1) (x₀ : n → ℝ) :
    Filter.Tendsto (linearOrbit A x₀) Filter.atTop (nhds (b.repr x₀ i₀ • b i₀)) := by
  have : Finite ι := Module.Finite.finite_basis b
  cases nonempty_fintype ι
  have heq : linearOrbit A x₀ = fun k : ℕ ↦ ∑ j, (b.repr x₀ j * μ j ^ k) • b j :=
    funext (linearOrbit_eq_sum_eigenbasis b hb x₀)
  rw [heq]
  exact tendsto_eigenbasis_sum b hμ₁ hμ_lt x₀

/-- Long-term convergence of `euclideanOrbit`: if `b` is an eigenbasis of `Matrix.toEuclideanLin A`
on `EuclideanSpace ℝ n` with `μ i₀ = 1` and `|μ j| < 1` for all `j ≠ i₀`, then
`euclideanOrbit A x₀ k` converges to `b.repr x₀ i₀ • b i₀` as $k \to \infty$. -/
theorem tendsto_euclideanOrbit_of_eigenbasis {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (b : Module.Basis ι ℝ (EuclideanSpace ℝ n)) {μ : ι → ℝ}
    (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1)
    (hμ_lt : ∀ j, j ≠ i₀ → |μ j| < 1) (x₀ : EuclideanSpace ℝ n) :
    Filter.Tendsto (euclideanOrbit A x₀) Filter.atTop (nhds (b.repr x₀ i₀ • b i₀)) := by
  have : Finite ι := Module.Finite.finite_basis b
  cases nonempty_fintype ι
  have heq : euclideanOrbit A x₀ = fun k : ℕ ↦ ∑ j, (b.repr x₀ j * μ j ^ k) • b j :=
    funext (euclideanOrbit_eq_sum_eigenbasis b hb x₀)
  rw [heq]
  exact tendsto_eigenbasis_sum b hμ₁ hμ_lt x₀

/-- Steady-state invariance of the asymptotic limit `b.repr x₀ i₀ • b i₀` under `A *ᵥ ·` when
`μ i₀ = 1`. -/
theorem mulVec_eigenbasis_term_eq_self {ι n R : Type*} [Fintype n] [CommSemiring R]
    {A : Matrix n n R} (b : Module.Basis ι R (n → R)) {μ : ι → R}
    (hb : ∀ j, A *ᵥ b j = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1) (x₀ : n → R) :
    A *ᵥ (b.repr x₀ i₀ • b i₀) = b.repr x₀ i₀ • b i₀ := by
  rw [Matrix.mulVec_smul, hb i₀, hμ₁, one_smul]

/-- Steady-state invariance of the asymptotic limit `b.repr x₀ i₀ • b i₀` under
`Matrix.toEuclideanLin A` when `μ i₀ = 1`. -/
theorem toEuclideanLin_eigenbasis_term_eq_self {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (b : Module.Basis ι ℝ (EuclideanSpace ℝ n)) {μ : ι → ℝ}
    (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1)
    (x₀ : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin A (b.repr x₀ i₀ • b i₀) = b.repr x₀ i₀ • b i₀ := by
  rw [map_smul, hb i₀, hμ₁, one_smul]

/-- The asymptotic limit `b.repr x₀ i₀ • b i₀` lies in the unit eigenspace
`Module.End.eigenspace (Matrix.toEuclideanLin A) 1` when `μ i₀ = 1`. -/
theorem eigenbasis_term_mem_eigenspace_one {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (b : Module.Basis ι ℝ (EuclideanSpace ℝ n)) {μ : ι → ℝ}
    (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1)
    (x₀ : EuclideanSpace ℝ n) :
    b.repr x₀ i₀ • b i₀ ∈ Module.End.eigenspace (Matrix.toEuclideanLin A) 1 := by
  rw [Module.End.mem_eigenspace_iff, one_smul]
  exact toEuclideanLin_eigenbasis_term_eq_self b hb hμ₁ x₀

/-- The coordinate projection term `b.repr x₀ i₀ • b i₀` belongs to `Submodule.span R {b i₀}`. -/
theorem eigenbasis_term_mem_span {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (i₀ : ι) (x₀ : M) :
    b.repr x₀ i₀ • b i₀ ∈ Submodule.span R {b i₀} := by
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (b i₀))

/-- Transient residual decomposition of `linearOrbit` when `μ i₀ = 1`: subtracting the steady-state
component `b.repr x₀ i₀ • b i₀` leaves the sum over complementary modes `j ≠ i₀`. -/
theorem linearOrbit_sub_eigenbasis_term_eq_sum {ι n R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [CommRing R] {A : Matrix n n R} (b : Module.Basis ι R (n → R)) {μ : ι → R}
    (hb : ∀ j, A *ᵥ b j = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1) (x₀ : n → R) (k : ℕ) :
    linearOrbit A x₀ k - b.repr x₀ i₀ • b i₀ =
      ∑ j ∈ Finset.univ.erase i₀, (b.repr x₀ j * μ j ^ k) • b j := by
  rw [linearOrbit_eq_sum_eigenbasis b hb x₀ k,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (b.repr x₀ j * μ j ^ k) • b j)
      (Finset.mem_univ i₀)]
  simp [hμ₁]

/-- Transient residual decomposition of `euclideanOrbit` when `μ i₀ = 1`: subtracting the
steady-state component `b.repr x₀ i₀ • b i₀` leaves the sum over complementary modes `j ≠ i₀`. -/
theorem euclideanOrbit_sub_eigenbasis_term_eq_sum {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (b : Module.Basis ι ℝ (EuclideanSpace ℝ n))
    {μ : ι → ℝ} (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1)
    (x₀ : EuclideanSpace ℝ n) (k : ℕ) :
    euclideanOrbit A x₀ k - b.repr x₀ i₀ • b i₀ =
      ∑ j ∈ Finset.univ.erase i₀, (b.repr x₀ j * μ j ^ k) • b j := by
  rw [euclideanOrbit_eq_sum_eigenbasis b hb x₀ k,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (b.repr x₀ j * μ j ^ k) • b j)
      (Finset.mem_univ i₀)]
  simp [hμ₁]

/-- Nonnegativity of the steady-state limit on `n → ℝ` under column-stochastic evolution from a
nonnegative initial vector. -/
theorem nonneg_linearOrbit_limit_of_mem_colStochastic {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A ∈ Matrix.colStochastic ℝ n) (b : Module.Basis ι ℝ (n → ℝ))
    {μ : ι → ℝ} (hb : ∀ j, A *ᵥ b j = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1)
    (hμ_lt : ∀ j, j ≠ i₀ → |μ j| < 1) {x₀ : n → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) (i : n) :
    0 ≤ (b.repr x₀ i₀ • b i₀) i := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ linearOrbit A x₀ k i) Filter.atTop
      (nhds ((b.repr x₀ i₀ • b i₀) i)) :=
    ((continuous_apply i).tendsto _).comp (tendsto_linearOrbit_of_eigenbasis b hb hμ₁ hμ_lt x₀)
  exact ge_of_tendsto' hlim fun k ↦ nonneg_linearOrbit_of_mem_colStochastic hA hx₀ k i

/-- Total-mass conservation $\sum_i (b.\mathrm{repr}\,x_0\,i_0 \bullet b\,i_0)_i = \sum_i (x_0)_i$
in the steady-state limit on `n → ℝ` under column-stochastic evolution. -/
theorem sum_linearOrbit_limit_of_mem_colStochastic {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A ∈ Matrix.colStochastic ℝ n) (b : Module.Basis ι ℝ (n → ℝ))
    {μ : ι → ℝ} (hb : ∀ j, A *ᵥ b j = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1)
    (hμ_lt : ∀ j, j ≠ i₀ → |μ j| < 1) (x₀ : n → ℝ) :
    ∑ i, (b.repr x₀ i₀ • b i₀) i = ∑ i, x₀ i := by
  have hcont : Continuous (fun y : n → ℝ ↦ ∑ i, y i) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ∑ i, linearOrbit A x₀ k i) Filter.atTop
      (nhds (∑ i, (b.repr x₀ i₀ • b i₀) i)) :=
    (hcont.tendsto _).comp (tendsto_linearOrbit_of_eigenbasis b hb hμ₁ hμ_lt x₀)
  have hconst : (fun k : ℕ ↦ ∑ i, linearOrbit A x₀ k i) = fun _ ↦ ∑ i, x₀ i :=
    funext (sum_linearOrbit_of_mem_colStochastic hA x₀)
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Probability-vector conservation of the steady-state limit on `n → ℝ` under column-stochastic
evolution. -/
theorem linearOrbit_limit_nonneg_and_sum_eq_one_of_mem_colStochastic {ι n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A ∈ Matrix.colStochastic ℝ n)
    (b : Module.Basis ι ℝ (n → ℝ)) {μ : ι → ℝ} (hb : ∀ j, A *ᵥ b j = μ j • b j) {i₀ : ι}
    (hμ₁ : μ i₀ = 1) (hμ_lt : ∀ j, j ≠ i₀ → |μ j| < 1) {x₀ : n → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hx₁ : ∑ i, x₀ i = 1) :
    (∀ i, 0 ≤ (b.repr x₀ i₀ • b i₀) i) ∧ ∑ i, (b.repr x₀ i₀ • b i₀) i = 1 := by
  exact ⟨nonneg_linearOrbit_limit_of_mem_colStochastic hA b hb hμ₁ hμ_lt hx₀,
    (sum_linearOrbit_limit_of_mem_colStochastic hA b hb hμ₁ hμ_lt x₀).trans hx₁⟩

/-- Nonnegativity of the steady-state limit `b.repr x₀ i₀ • b i₀` on `EuclideanSpace ℝ n` under
column-stochastic evolution from a nonnegative initial vector. -/
theorem nonneg_eigenbasis_term_of_mem_colStochastic {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A ∈ Matrix.colStochastic ℝ n)
    (b : Module.Basis ι ℝ (EuclideanSpace ℝ n)) {μ : ι → ℝ}
    (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1)
    (hμ_lt : ∀ j, j ≠ i₀ → |μ j| < 1) {x₀ : EuclideanSpace ℝ n} (hx₀ : ∀ i, 0 ≤ x₀ i)
    (i : n) :
    0 ≤ (b.repr x₀ i₀ • b i₀) i := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ euclideanOrbit A x₀ k i) Filter.atTop
      (nhds ((b.repr x₀ i₀ • b i₀) i)) :=
    ((PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i).tendsto _).comp
      (tendsto_euclideanOrbit_of_eigenbasis b hb hμ₁ hμ_lt x₀)
  exact ge_of_tendsto' hlim fun k ↦ nonneg_euclideanOrbit_of_mem_colStochastic hA hx₀ k i

/-- Total-mass conservation $\sum_i (b.\mathrm{repr}\,x_0\,i_0 \bullet b\,i_0)_i = \sum_i (x_0)_i$
in the steady-state limit on `EuclideanSpace ℝ n` under column-stochastic evolution. -/
theorem sum_eigenbasis_term_of_mem_colStochastic {ι n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A ∈ Matrix.colStochastic ℝ n)
    (b : Module.Basis ι ℝ (EuclideanSpace ℝ n)) {μ : ι → ℝ}
    (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1)
    (hμ_lt : ∀ j, j ≠ i₀ → |μ j| < 1) (x₀ : EuclideanSpace ℝ n) :
    ∑ i, (b.repr x₀ i₀ • b i₀) i = ∑ i, x₀ i := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ n ↦ ∑ i, y i) :=
    continuous_finsetSum Finset.univ fun i _ ↦ PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ∑ i, euclideanOrbit A x₀ k i) Filter.atTop
      (nhds (∑ i, (b.repr x₀ i₀ • b i₀) i)) :=
    (hcont.tendsto _).comp (tendsto_euclideanOrbit_of_eigenbasis b hb hμ₁ hμ_lt x₀)
  have hconst : (fun k : ℕ ↦ ∑ i, euclideanOrbit A x₀ k i) = fun _ ↦ ∑ i, x₀ i :=
    funext (sum_euclideanOrbit_of_mem_colStochastic hA x₀)
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Probability-vector conservation of the steady-state limit `b.repr x₀ i₀ • b i₀` on
`EuclideanSpace ℝ n` when `A ∈ Matrix.colStochastic ℝ n`, `∀ i, 0 ≤ x₀ i`, and `∑ i, x₀ i = 1`. -/
theorem eigenbasis_term_nonneg_and_sum_eq_one_of_mem_colStochastic {ι n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A ∈ Matrix.colStochastic ℝ n)
    (b : Module.Basis ι ℝ (EuclideanSpace ℝ n)) {μ : ι → ℝ}
    (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1)
    (hμ_lt : ∀ j, j ≠ i₀ → |μ j| < 1) {x₀ : EuclideanSpace ℝ n} (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hx₁ : ∑ i, x₀ i = 1) :
    (∀ i, 0 ≤ (b.repr x₀ i₀ • b i₀) i) ∧ ∑ i, (b.repr x₀ i₀ • b i₀) i = 1 := by
  exact ⟨nonneg_eigenbasis_term_of_mem_colStochastic hA b hb hμ₁ hμ_lt hx₀,
    (sum_eigenbasis_term_of_mem_colStochastic hA b hb hμ₁ hμ_lt x₀).trans hx₁⟩

end SteadyStateConvergence

/-! ### 5. Spectral coordinate projection vs. orthogonal projection (`Submodule.starProjection`) -/

section SpectralProjection

/-- Rank-one coordinate projection `x ↦ b.repr x i₀ • b i₀` onto `Submodule.span R {b i₀}`
associated with index `i₀` of a basis `b : Module.Basis ι R M`. -/
noncomputable def eigenbasisProj {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (i₀ : ι) : M →ₗ[R] M :=
  LinearMap.toSpanSingleton R M (b i₀) ∘ₗ b.coord i₀

lemma eigenbasisProj_def {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (i₀ : ι) :
    eigenbasisProj b i₀ = LinearMap.toSpanSingleton R M (b i₀) ∘ₗ b.coord i₀ := by
  rfl

@[simp, grind =]
lemma eigenbasisProj_apply {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (i₀ : ι) (x : M) :
    eigenbasisProj b i₀ x = b.repr x i₀ • b i₀ := by
  rfl

/-- `eigenbasisProj b i₀ x` always belongs to `Submodule.span R {b i₀}`. -/
theorem eigenbasisProj_mem_span {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (i₀ : ι) (x : M) :
    eigenbasisProj b i₀ x ∈ Submodule.span R {b i₀} := by
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (b i₀))

/-- `eigenbasisProj b i₀` fixes `b i₀`. -/
theorem eigenbasisProj_self {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (i₀ : ι) :
    eigenbasisProj b i₀ (b i₀) = b i₀ := by
  simp [b.repr_self]

/-- `eigenbasisProj b i₀` vanishes on every complementary basis vector `b j` (`j ≠ i₀`). -/
theorem eigenbasisProj_basis_ne {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) {i₀ j : ι} (hj : j ≠ i₀) :
    eigenbasisProj b i₀ (b j) = 0 := by
  rw [eigenbasisProj_apply, b.repr_self, Finsupp.single_eq_of_ne' hj, zero_smul]

/-- `eigenbasisProj b i₀` fixes every vector in `Submodule.span R {b i₀}`. -/
theorem eigenbasisProj_eq_self_of_mem_span {ι R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (b : Module.Basis ι R M) (i₀ : ι) {x : M}
    (hx : x ∈ Submodule.span R {b i₀}) :
    eigenbasisProj b i₀ x = x := by
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  rw [map_smul, eigenbasisProj_self]

/-- `eigenbasisProj b i₀` is idempotent on every vector `x : M`. -/
theorem eigenbasisProj_idem {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (i₀ : ι) (x : M) :
    eigenbasisProj b i₀ (eigenbasisProj b i₀ x) = eigenbasisProj b i₀ x := by
  exact eigenbasisProj_eq_self_of_mem_span b i₀ (eigenbasisProj_mem_span b i₀ x)

/-- `eigenbasisProj b i₀` is an idempotent linear endomorphism of `M`. -/
theorem isIdempotentElem_eigenbasisProj {ι R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (b : Module.Basis ι R M) (i₀ : ι) :
    IsIdempotentElem (eigenbasisProj b i₀) := by
  ext x
  exact eigenbasisProj_idem b i₀ x

/-- The range of `eigenbasisProj b i₀` is `Submodule.span R {b i₀}`. -/
@[simp, grind =]
theorem range_eigenbasisProj {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (i₀ : ι) :
    LinearMap.range (eigenbasisProj b i₀) = Submodule.span R {b i₀} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact eigenbasisProj_mem_span b i₀ x
  · intro hy
    exact ⟨y, eigenbasisProj_eq_self_of_mem_span b i₀ hy⟩

/-- The kernel of `eigenbasisProj b i₀` is spanned by the complementary basis vectors
`{b j | j ≠ i₀}`. -/
theorem ker_eigenbasisProj {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (i₀ : ι) :
    LinearMap.ker (eigenbasisProj b i₀) = Submodule.span R (b '' {j : ι | j ≠ i₀}) := by
  ext x
  rw [LinearMap.mem_ker]
  have hker : eigenbasisProj b i₀ x = 0 ↔ b.repr x i₀ = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [eigenbasisProj_apply, h, zero_smul]⟩
    have hc := congrArg (b.coord i₀) h
    simpa [eigenbasisProj_apply, b.coord_apply, b.repr_self] using hc
  rw [hker]
  constructor
  · intro hx
    have hlin := (b.linearCombination_repr x).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    rw [hlin]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hj_ne : j ≠ i₀ := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hj) hx
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj_ne, rfl⟩)
  · intro hx
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hx
    rcases hy with ⟨j, hj, rfl⟩
    rw [b.repr_self, Finsupp.single_eq_of_ne' hj]

/-- Pointwise criterion: for an individual initial state `x₀`, the coordinate projection term
`b.repr x₀ i₀ • b i₀` agrees with `(Submodule.span ℝ {b i₀}).starProjection x₀` if and only if
the residual `x₀ - b.repr x₀ i₀ • b i₀` is orthogonal to `b i₀`. -/
theorem eigenbasis_term_eq_starProjection_iff {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Module.Basis ι ℝ E) (i₀ : ι) (x₀ : E) :
    b.repr x₀ i₀ • b i₀ = (Submodule.span ℝ {b i₀}).starProjection x₀ ↔
      ⟪b i₀, x₀ - b.repr x₀ i₀ • b i₀⟫_ℝ = 0 := by
  set K : Submodule ℝ E := Submodule.span ℝ {b i₀}
  have hmem : b.repr x₀ i₀ • b i₀ ∈ K :=
    Submodule.smul_mem K _ (Submodule.mem_span_singleton_self (b i₀))
  constructor
  · intro h
    rw [h, real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero x₀ (b i₀)
      (Submodule.mem_span_singleton_self (b i₀))
  · intro h
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    rw [real_inner_smul_right, real_inner_comm, h, mul_zero]

/-- Sharp universal characterization: the spectral coordinate projection `b.repr x₀ i₀ • b i₀`
equals the orthogonal projection `(Submodule.span ℝ {b i₀}).starProjection x₀` for all `x₀ : E`
if and only if every complementary basis vector `b j` (`j ≠ i₀`) is orthogonal to `b i₀`. -/
theorem forall_eigenbasis_term_eq_starProjection_iff {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Module.Basis ι ℝ E) (i₀ : ι) :
    (∀ x₀, b.repr x₀ i₀ • b i₀ = (Submodule.span ℝ {b i₀}).starProjection x₀) ↔
      ∀ j, j ≠ i₀ → ⟪b i₀, b j⟫_ℝ = 0 := by
  constructor
  · intro h j hj
    have hbj := (eigenbasis_term_eq_starProjection_iff b i₀ (b j)).mp (h (b j))
    have hzero : b.repr (b j) i₀ • b i₀ = 0 := eigenbasisProj_basis_ne b hj
    rwa [hzero, sub_zero] at hbj
  · intro horth x₀
    rw [eigenbasis_term_eq_starProjection_iff]
    set z : E := x₀ - b.repr x₀ i₀ • b i₀
    have hz_i₀ : b.repr z i₀ = 0 := by
      simp [z, b.repr_self]
    have hz_eq : z = ∑ j ∈ (b.repr z).support, (b.repr z j) • b j := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr z).symm
    rw [hz_eq, inner_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ne : j ≠ i₀ := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hj) hz_i₀
    rw [real_inner_smul_right, horth j hj_ne, mul_zero]

/-- When all complementary basis vectors `b j` (`j ≠ i₀`) are orthogonal to `b i₀`, the
coordinate projection `b.repr x₀ i₀ • b i₀` agrees with
`(Submodule.span ℝ {b i₀}).starProjection x₀`. -/
theorem eigenbasis_term_eq_starProjection_of_inner_eq_zero {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Module.Basis ι ℝ E) {i₀ : ι}
    (horth : ∀ j, j ≠ i₀ → ⟪b i₀, b j⟫_ℝ = 0) (x₀ : E) :
    b.repr x₀ i₀ • b i₀ = (Submodule.span ℝ {b i₀}).starProjection x₀ := by
  exact (forall_eigenbasis_term_eq_starProjection_iff b i₀).mpr horth x₀

/-- When a basis `b` is pairwise orthogonal, every coordinate projection term
`b.repr x₀ i₀ • b i₀` equals `(Submodule.span ℝ {b i₀}).starProjection x₀`. -/
theorem eigenbasis_term_eq_starProjection_of_pairwise_orthogonal {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : Module.Basis ι ℝ E)
    (horth : Pairwise fun i j ↦ ⟪b i, b j⟫_ℝ = 0) (i₀ : ι) (x₀ : E) :
    b.repr x₀ i₀ • b i₀ = (Submodule.span ℝ {b i₀}).starProjection x₀ := by
  exact eigenbasis_term_eq_starProjection_of_inner_eq_zero b (fun _ hj ↦ horth hj.symm) x₀

/-- Inner-product formula for the `i₀`-th basis coordinate when all complementary basis vectors
are orthogonal to `b i₀`: `b.repr x₀ i₀ * ‖b i₀‖ ^ 2 = ⟪b i₀, x₀⟫_ℝ`. -/
theorem repr_mul_norm_sq_eq_inner_of_inner_eq_zero {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Module.Basis ι ℝ E) {i₀ : ι}
    (horth : ∀ j, j ≠ i₀ → ⟪b i₀, b j⟫_ℝ = 0) (x₀ : E) :
    b.repr x₀ i₀ * ‖b i₀‖ ^ 2 = ⟪b i₀, x₀⟫_ℝ := by
  have h := (eigenbasis_term_eq_starProjection_iff b i₀ x₀).mp
    (eigenbasis_term_eq_starProjection_of_inner_eq_zero b horth x₀)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_eq_zero] at h
  exact h.symm

/-- If a complementary basis vector `b j` (`j ≠ i₀`) satisfies `⟪b i₀, b j⟫_ℝ ≠ 0`, then at
`x₀ = b j` the coordinate projection `b.repr (b j) i₀ • b i₀ = 0` disagrees with
`(Submodule.span ℝ {b i₀}).starProjection (b j)`. -/
theorem eigenbasis_term_ne_starProjection_of_inner_ne_zero {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Module.Basis ι ℝ E) {i₀ j : ι} (hj : j ≠ i₀)
    (h_inner : ⟪b i₀, b j⟫_ℝ ≠ 0) :
    b.repr (b j) i₀ • b i₀ ≠ (Submodule.span ℝ {b i₀}).starProjection (b j) := by
  rw [ne_eq, eigenbasis_term_eq_starProjection_iff]
  have hzero : b.repr (b j) i₀ • b i₀ = 0 := eigenbasisProj_basis_ne b hj
  rwa [hzero, sub_zero]

/-- When `b` is an eigenbasis of `Matrix.toEuclideanLin A` with `μ i₀ = 1`, `|μ j| < 1` for
`j ≠ i₀`, and every complementary eigenvector `b j` (`j ≠ i₀`) is orthogonal to `b i₀`, the
Euclidean orbit `euclideanOrbit A x₀` converges to the orthogonal projection
`(Submodule.span ℝ {b i₀}).starProjection x₀`. -/
theorem tendsto_euclideanOrbit_starProjection_of_inner_eq_zero {ι n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (b : Module.Basis ι ℝ (EuclideanSpace ℝ n)) {μ : ι → ℝ}
    (hb : ∀ j, Matrix.toEuclideanLin A (b j) = μ j • b j) {i₀ : ι} (hμ₁ : μ i₀ = 1)
    (hμ_lt : ∀ j, j ≠ i₀ → |μ j| < 1) (horth : ∀ j, j ≠ i₀ → ⟪b i₀, b j⟫_ℝ = 0)
    (x₀ : EuclideanSpace ℝ n) :
    Filter.Tendsto (euclideanOrbit A x₀) Filter.atTop
      (nhds ((Submodule.span ℝ {b i₀}).starProjection x₀)) := by
  rw [← eigenbasis_term_eq_starProjection_of_inner_eq_zero b horth x₀]
  exact tendsto_euclideanOrbit_of_eigenbasis b hb hμ₁ hμ_lt x₀

end SpectralProjection

end Papers.arxiv_2012_12442
