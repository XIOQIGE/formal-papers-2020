# Formalization of Berger–Lindner (`arxiv-2011.08530`)

Complete, `sorry`-free formalization under standard Lean axioms of:

> David Berger and Alexander Lindner, *A Cramér–Wold device for infinite divisibility of $\mathbb{Z}^d$-valued distributions*, Bernoulli **28** (2022), 1276–1283 (`main.tex`, `arXiv:2011.08530`).

## Formalization Notes

Source file: `main.tex` (David Berger and Alexander Lindner, *A Cramér–Wold device for infinite divisibility of $\mathbb{Z}^d$-valued distributions*, `arXiv:2011.08530`).

---

### 1. Statement Discrepancy in Remark 4.2(b), Condition `(iv)`

1. **Exact source location**:
   `main.tex`, Section 4, Remark 4.2(b), lines 302–303:
   > "(b) Let $Y$ be a $\mathbb{Z}^d$-valued random vector, $A$ an invertible $\mathbb{R}^{d\times d}$ matrix and $v\in \mathbb{R}^d$. Denote $X:= A Y + v$ Then it is well known that $\mathcal{L}(X)$ is infinitely divisible if and only if $\mathcal{L}(Y)$ is. Since $a^T Y = (a^T A) X + a^T v$, it is easily seen that the characterisations of Theorem \ref{thm-CW} carry over word by word to $X=AY+v$, i.e. to distributions concentrated on the lattice $v + A \mathbb{Z}^d$."

2. **Mathematical explanation and counterexample**:
   - First, the inline algebraic identity $a^T Y = (a^T A) X + a^T v$'' is a slip for
     $$a^T X = a^T (A Y + v) = (A^T a)^T Y + a^T v.$$
   - Second, condition `(iv)` of Theorem 4.1 (, `main.tex` line 286) tests whether $\widehat{\mathcal{L}(X)}(z) \neq 0$ for all $z \in \mathbb{R}^d$ and whether there exists $a = (a_1, \dots, a_d)^T \in \mathbb{R}^d$ with $a_1, \dots, a_d$ linearly independent over $\mathbb{Q}$ such that $\mathcal{L}(a^T X)$ is infinitely divisible. Carried over *word for word* to $X = A Y + v$, this condition does not hold when $A \in \mathrm{GL}_d(\mathbb{R})$ has irrational entries: $\mathbb{Q}$-linear independence of the standard coordinates of $a$ does not imply $\mathbb{Q}$-linear independence of the coordinates of $A^T a$, so $y \mapsto \langle A^T a, y \rangle$ need not be injective on $\mathbb{Z}^d$.
   - Concretely, in dimension $d = 2$, let $\eta$ be a $\mathbb{Z}$-valued random variable with distribution $\frac{3}{4}\delta_0 + \frac{1}{4}\delta_2$ (which has everywhere nonzero characteristic function $\frac{3}{4} + \frac{1}{4} e^{2 i t}$ yet is not infinitely divisible because its unique signed Lévy measure assigns negative mass $-1/18$ to $\{4\}$), set $Y = (0, \eta)^T \in \mathbb{Z}^2$, choose
     $$A = \begin{pmatrix} 1 & -\sqrt{2} \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R}), \qquad v = 0, \qquad X = A Y = (-\sqrt{2}\,\eta, \eta)^T, \qquad a = (1, \sqrt{2})^T.$$
     Then $\det A = 1$, $\widehat{\mathcal{L}(X)}(z) = \frac{3}{4} + \frac{1}{4}\exp(2 i (-\sqrt{2} z_1 + z_2)) \neq 0$ for all $z \in \mathbb{R}^2$, the coordinates $1, \sqrt{2}$ of $a$ are linearly independent over $\mathbb{Q}$, and $A^T a = (1, 0)^T$ yields $a^T X = (A^T a)^T Y = 0$, so $\mathcal{L}(a^T X) = \delta_0$ is infinitely divisible. Yet neither $\mathcal{L}(Y)$ nor $\mathcal{L}(X)$ is infinitely divisible.

3. **Compiling Lean counterexample**:
   `Papers.arxiv_2011_08530.exists_affineLattice_counterexample_cond_iv` in `Papers/arxiv_2011_08530/DirectionalProjection.lean` (constructed from `remarkCounterexampleProb`, `remarkCounterexampleLatticeRV`, `remarkCounterexampleMatrix`, `remarkCounterexampleAffineRV`, and `remarkCounterexampleDir`) compiles under standard Lean axioms and zero `sorry`s, exhibiting `(P₀, Y, X, A, v, a)` satisfying every remaining original hypothesis of Remark 4.2(b) and condition `(iv)` while proving `¬ IsInfinitelyDivisible (P₀.map X) ∧ ¬ IsInfinitelyDivisible (P₀.map Y)`.

4. **Sharp amended theorem and valid general cases**:
   - **Corrected inner-product and projection-law identities**: `Papers.arxiv_2011_08530.inner_toEuclideanCLM_add` and `Papers.arxiv_2011_08530.projLaw_toEuclideanCLM_add` in `Papers/arxiv_2011_08530/DirectionalProjection.lean`.
   - **Valid word-for-word 4-way theorem for every $A \in \mathrm{GL}_d(\mathbb{R})$**: `Papers.arxiv_2011_08530.isInfinitelyDivisible_affineLattice_iff` and `Papers.arxiv_2011_08530.tfae_isInfinitelyDivisible_affineLattice_valid` in `Papers/arxiv_2011_08530/CramerWold.lean` prove that conditions `(i)`, `(ii)`, `(iii)` ($a \in \mathbb{N}_0^d$), and `(v)` (sphere-cone sequence) of Theorem 4.1 carry over word for word to $X = A Y + v$ for every invertible real matrix $A$.
   - **Sharp repaired 5-way theorem for every $A \in \mathrm{GL}_d(\mathbb{R})$**: `Papers.arxiv_2011_08530.tfae_isInfinitelyDivisible_affineLattice_repaired` in `Papers/arxiv_2011_08530/CramerWold.lean` restores the full 5-way equivalence by testing $\mathbb{Q}$-linear independence on the coordinates of $A^T a$.
   - **Word-for-word 5-way theorem for rational $A \in \mathrm{GL}_d(\mathbb{Q})$**: `Papers.arxiv_2011_08530.tfae_isInfinitelyDivisible_affineLattice_rat` in `Papers/arxiv_2011_08530/CramerWold.lean` proves that whenever $A$ is the real cast of an invertible rational matrix $Q \in \mathrm{GL}_d(\mathbb{Q})$, $\mathbb{Q}$-linear independence of $A^T a$ is equivalent to $\mathbb{Q}$-linear independence of $a$, so all five conditions `(i)`–`(v)` hold verbatim on $a$.

---

### 2. Minor Proof-Prose Slip in Theorem 3.2 (Statement Unchanged)

- **Location**: `main.tex`, Section 3, proof of Theorem 3.2, line 233.
- **Formalization note**: In the deduction `(iii) → (iv)`, the proof writes ``choosing $\mu_3 = \delta_k \ast \mu_1$ and $\mu_4 = \mu_3$'', which is a typographical slip for $\mu_4 = \mu_2$ in $\widehat{\mu}(z) = \widehat{\mu}_3(z) / \widehat{\mu}_4(z)$. The statement of Theorem 3.2 itself holds verbatim with zero modifications and is formalized faithfully in `Papers.arxiv_2011_08530.tfae_charFun_ne_zero_of_intLattice` (`Papers/arxiv_2011_08530/QuasiLevy.lean`).

## Source & Attribution

- **Title**: *A Cramér–Wold device for infinite divisibility of Zd-valued distributions*
- **Author(s)**: David Berger, Alexander Lindner
- **Copyright**: Copyright © 2022 David Berger, Alexander Lindner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08530 (`arXiv:2011.08530`); DOI: https://doi.org/10.3150/21-bej1386; Bernoulli (Rank #74)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architectural Overview

### General Analytical & Probabilistic Foundations (`PaperLib/`)

Domain-reusable analytical and probabilistic prerequisites are developed in three `PaperLib` modules:

1. **`PaperLib/Analysis/Complex/DistinguishedLog.lean`**:
   Global distinguished logarithms `Complex.IsDistinguishedLog` and `Complex.continuousLog` on topological real vector spaces, uniqueness on preconnected spaces, multiplicative/Hermitian algebra, and segmentwise uniform convergence stability.
2. **`PaperLib/Analysis/Fourier/WienerLogarithm.lean`**:
   Coordinatewise $2\pi$-periodic functions (`DiscreteConvolution.IsCoordTwoPiPeriodic`), torus bridge (`UnitAddTorus (Fin d)`), function-level multidimensional Wiener algebra (`DiscreteConvolution.MemWienerAlgebra`), multidimensional Wiener–Lévy holomorphic functional calculus composition, trigonometric polynomial uniform approximation, periodic Wiener logarithms (**Proposition 3.1**), and unique Bohr–Calderón integer winding decomposition.
3. **`PaperLib/Probability/InfinitelyDivisible/{WeakClosure,SignedLevy}.lean`** + **`InfinitelyDivisible.lean`** (extending `PaperLib/Probability/InfinitelyDivisible/Basic.lean`):
   Linear/inner-product/affine pushforward closure, continuous-logarithm $n$-th convolution roots, weak-convergence closure (`ProbabilityTheory.isInfinitelyDivisible_of_tendsto`), finite-activity signed Lévy–Khintchine exponents (`ProbabilityTheory.signedFiniteLevyExponent`), 1D signed Lévy projections (`ProbabilityTheory.signedLevyProj`), signed Lévy uniqueness and positivity under infinite divisibility, infinitely divisible quotient factorizations, and the two-point separating witness `ProbabilityTheory.twoPointQuasiID`.

### Paper Modules (`Papers/arxiv_2011_08530/`, `namespace Papers.arxiv_2011_08530`)

1. **`Papers/arxiv_2011_08530/Basic.lean`**:
   Embeddings and closed Borel subsets for $\mathbb{Z}^d$, $\mathbb{Z}^d \setminus \{0\}$, and $\mathbb{N}_0^d$ in `EuclideanSpace ℝ (Fin d)`, bridge between $\mathbb{Z}^d$-supported finite measures and `AddLpOneAlgebra (Fin d → ℤ)`, $\mathbb{Q}$-linear independence injectivity and signed-measure atom recovery, positive-orthant $\mathbb{N}_0^d$ sphere density, Baire existence of $\mathbb{Q}$-linearly independent directions in open sphere subsets, `[0, 2π]^d` cubes inside open radial cones, and sphere homeomorphisms induced by continuous linear equivalences.
2. **`Papers/arxiv_2011_08530/QuasiLevy.lean`**:
   Compound Poisson laws supported in $\mathbb{Z}^d \setminus \{0\}$ (`IsNonzeroIntCompoundPoisson`), unique signed Lévy–Khintchine representation (`charFun_ne_zero_iff_existsUnique_signedLevy_of_intLattice`), **Theorem 3.2** (`tfae_charFun_ne_zero_of_intLattice`, `tfae_charFun_map_intVec_ne_zero`), **Remark 3.3** (`IsQuasiInfinitelyDivisible`, `isQuasiInfinitelyDivisible_iff_charFun_ne_zero_of_intLattice`), and separating witnesses on `EuclideanSpace ℝ (Fin 2)`.
3. **`Papers/arxiv_2011_08530/DirectionalProjection.lean`**:
   Directional projection law `projLaw`, weak continuity and closedness/cone-invariance of infinitely divisible projection directions, affine matrix adjoint identities, the `(v) → (iv)` sphere-cone theorem (`charFun_ne_zero_and_exists_ratLinearIndependent_of_sphere_seq_intLattice`), and the compiling 2D counterexample `exists_affineLattice_counterexample_cond_iv` to naive word-for-word condition `(iv)` in **Remark 4.2(b)**.
4. **`Papers/arxiv_2011_08530/CramerWold.lean`**:
   Signed Lévy positivity from a single $\mathbb{Q}$-linearly independent infinitely divisible projection, **Theorem 4.1** in full 5-way form (`tfae_isInfinitelyDivisible_intLattice`, `tfae_isInfinitelyDivisible_intVec_comp`, `tfae_isInfinitelyDivisible_measure_intLattice`) and dimension-free 4-way / `iff` forms (`tfae_isInfinitelyDivisible_intLattice_four`), **Remark 4.2(a)** (`support_projLaw_subset_range_natCast_of_natLattice`, `isInfinitelyDivisible_iff_forall_natLattice_of_natLattice`), **Remark 4.2(b)** valid word-for-word 4-way (`tfae_isInfinitelyDivisible_affineLattice_valid`), sharp repaired 5-way (`tfae_isInfinitelyDivisible_affineLattice_repaired`), and rational-matrix 5-way (`tfae_isInfinitelyDivisible_affineLattice_rat`) theorems, plus active positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Module | Primary Lean Declarations (`Papers.arxiv_2011_08530` unless qualified) |
|:--- |:--- |:--- |
| Abstract (line 143) | `CramerWold`, `QuasiLevy` | `isInfinitelyDivisible_iff_forall_projLaw_of_intLattice`, `isInfinitelyDivisible_iff_forall_natVec_projLaw_of_intLattice`, `charFun_ne_zero_iff_existsUnique_signedLevy_of_intLattice` |
| Section 2 Preliminaries | `PaperLib.Probability.InfinitelyDivisible` | `ProbabilityTheory.IsInfinitelyDivisible`, `ProbabilityTheory.isInfinitelyDivisible_compoundPoissonSemigroup`, `ProbabilityTheory.IsInfinitelyDivisible.charFun_ne_zero`, `ProbabilityTheory.isInfinitelyDivisible_of_tendsto` |
| Proposition 3.1 | `PaperLib.Analysis.Fourier.WienerLogarithm` | `DiscreteConvolution.memWienerAlgebra_distinguishedLog`, `DiscreteConvolution.memWienerAlgebra_of_exp_eq` |
| Theorem 3.2 | `QuasiLevy` | `tfae_charFun_ne_zero_of_intLattice`, `tfae_charFun_map_intVec_ne_zero`, `charFun_ne_zero_iff_existsUnique_signedLevy_of_intLattice`, `charFun_eq_exp_vectorMeasure_integral_iff` |
| Remark 3.3 | `QuasiLevy` | `IsQuasiInfinitelyDivisible`, `isQuasiInfinitelyDivisible_iff_charFun_ne_zero_of_intLattice`, `twoPointQuasiIDFinTwo`, `not_isInfinitelyDivisible_twoPointQuasiIDFinTwo` |
| Theorem 4.1 | `CramerWold`, `DirectionalProjection` | `tfae_isInfinitelyDivisible_intLattice`, `tfae_isInfinitelyDivisible_intVec_comp`, `tfae_isInfinitelyDivisible_measure_intLattice`, `tfae_isInfinitelyDivisible_intLattice_four` |
| Remark 4.2(a) (lines 300–301) | `CramerWold` | `support_projLaw_subset_range_natCast_of_natLattice`, `isInfinitelyDivisible_iff_forall_natLattice_of_natLattice`, `projLaw_natVec_comp_eq_map_natCast`, `isInfinitelyDivisible_natVec_comp_iff` |
| Remark 4.2(b) (lines 302–303) | `DirectionalProjection`, `CramerWold` | `inner_toEuclideanCLM_add`, `exists_affineLattice_counterexample_cond_iv`, `tfae_isInfinitelyDivisible_affineLattice_valid`, `tfae_isInfinitelyDivisible_affineLattice_repaired`, `tfae_isInfinitelyDivisible_affineLattice_rat` |
