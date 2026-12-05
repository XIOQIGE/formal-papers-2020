# On Distance Matrices of Helm Graphs Obtained from Wheel Graphs with an Even Number of Vertices (`arxiv-2012.12705`)

## Source & Attribution

- **Title**: *On distance matrices of helm graphs obtained from wheel graphs with an even number of vertices*
- **Author(s)**: Shivani Goel
- **Source**: https://arxiv.org/abs/2012.12705
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

Complete Lean 4 formalization of Shivani Goel (2020), *"On distance matrices of helm graphs
obtained from wheel graphs with an even number of vertices"* (`arXiv:2012.12705`, staged at
`main.tex`).

## Module Structure

Umbrella module: `Papers/arxiv_2012_12705.lean` (`Papers.arxiv_2012_12705`), with all paper-specific
declarations scoped inside `namespace Papers.«arxiv_2012_12705»`.

1. **`Papers/arxiv_2012_12705/HelmGraph.lean`** — Combinatorial models of wheel graphs
   (`wheelGraphBlock`, `wheelGraphFin`, isomorphic to `SimpleGraph.wheelGraph`) and helm graphs
   (`helmGraphBlock`, `helmGraph`), connectivity, exact vertex count $2n - 1$ and edge counts
   $2(n - 1)$ / $3(n - 1)$ (Preliminary `(P4)`), all-pairs shortest-path distance formulas
   (Preliminary `(P7)`, Eq. `(1)`), and concrete $7 \times 7$ ($H_4$) and $11 \times 11$ ($H_6$)
   distance matrices.
2. **`Papers/arxiv_2012_12705/Circulant.lean`** — First-row circulant calculus
   (`rowCirculant_const`, `rowCirculant_transpose`, `isSymm_rowCirculant_of_neg`,
   `rowCirculant_mul_rowCirculant`, `rowCirculant_mulVec_one`, `one_vecMul_rowCirculant`,
   Preliminary `(P6)`, reusing `Matrix.rowCirculant` from
   `PaperLib.LinearAlgebra.Matrix.CirculantSpectral`), the case-split rank-one matrix determinant
   lemma (`det_add_vecMulVec_ite`, Preliminary `(P10)`, reusing `Matrix.det_add_vecMulVec` from
   `PaperLib.LinearAlgebra.Matrix.Woodbury` and `Matrix.det_add_vecMulVec_adjugate` from
   `PaperLib.Combinatorics.SpectralGraph.JoinSpectrum`), alternating odd sum
   (`helm_alternating_odd_sum`, Preliminary `(P8)`), cycle and chord circulants
   (`helmCycleCirculant`, `helmChordCirculant`, Preliminary `(P7)`, Section 2.1), Lemma 1
   (`helmFVec_apply`), Lemma 2 (`helmMatrixB_eq`), and positive definiteness + determinant
   $2^{n - 3}$ of the wheel-rim Laplacian block (`wheelRimLaplacian`).
3. **`Papers/arxiv_2012_12705/Determinant.lean`** — Block decompositions of $D(W_n)$ and $D(H_n)$,
   wheel distance determinant $\det(M) = 1 - n$ (Eq. `(10)`), Theorem 1 even wheel distance inverse
   (`inv_distanceMatrix_wheelGraphFin`), Lemma 3 off-diagonal block products, Lemma 4 Schur
   complement $\widetilde{M} = -2I - \frac{4}{n - 1}J$ and $\det(\widetilde{M}) = (-3) 2^{n - 1}$,
   and Theorem 2 helm distance determinant $\det(D(H_n)) = 3(n - 1) 2^{n - 1}$
   (`det_distanceMatrix_helmGraph`), invertibility, and concrete $H_4$/$H_6$ evaluations (`72` and
   `480`).
4. **`Papers/arxiv_2012_12705/SpecialLaplacian.lean`** — Definition of the special Laplacian matrix
   $\mathcal{L}$ (`helmSpecialLaplacian`, Eq. `(2)`) and perturbation vector $u$ (`helmVecU`),
   concrete $H_4$ and $H_6$ special Laplacians, completion-of-squares quadratic form, Theorem 4 zero
   row/column sums and $\mathrm{rank}(\mathcal{L}) = 2n - 2$ (`rank_helmSpecialLaplacian`),
   Theorem 5 positive semidefiniteness (`posSemidef_helmSpecialLaplacian`), and Theorem 6 uniform
   cofactor $2^{n - 3}$ (`cofactor_helmSpecialLaplacian`).
5. **`Papers/arxiv_2012_12705/Inverse.lean`** — Lemma 5 block product formula for $\mathcal{L} D$,
   identities $\mathcal{L} D + 2 I_m = 2 u \mathbf{1}_m'$ (Eq. `(13)`) and
   $D u = \frac{3(n - 1)}{4}\mathbf{1}_m$ (Eq. `(14)`), Theorem 3 closed-form inverse
   $D(H_n)^{-1} = -\frac{1}{2}\mathcal{L} + \frac{4}{3(n - 1)} u u'$
   (`inv_distanceMatrix_helmGraph`), explicit $H_4$ (Eq. `(11)`) and $H_6$ (unnumbered display
   equation) inverse evaluations, and the centering-projection / Moore–Penrose pseudoinverse
   identities $P D P = -2 \mathcal{L}^\dagger$ and
   $D = \mathrm{diag}(\mathcal{L}^\dagger) J_m + J_m \mathrm{diag}(\mathcal{L}^\dagger) -
   2 \mathcal{L}^\dagger$ (Eq. `(16)`).
6. **`Papers/arxiv_2012_12705/EuclideanDistance.lean`** — Canonical Euclidean distance matrix
   predicate (`IsEuclideanDistanceMatrix`, Preliminary `(P11)`), principal-submatrix closure,
   Courant–Fischer spectral inertia (together with the compiling `Fin 2` zero-matrix disproof and
   sharp `A ≠ 0` repair documented in `## Formalization Notes`), and proofs (under standard Lean
   axioms) that $D(W_n)$ and $D(H_n)$ are Euclidean distance matrices for all $n \ge 4$ (even or
   odd).
7. **`Papers/arxiv_2012_12705/Interlacing.lean`** — Sorted eigenvalue positivity/vanishing for
   $\mathcal{L}$ and $\mathcal{L}^\dagger$, Theorem 7 Cauchy eigenvalue interlacing
   $$0 > -\frac{2}{\lambda_1} \ge \mu_2 \ge -\frac{2}{\lambda_2} \ge \cdots \ge
   -\frac{2}{\lambda_{m - 1}} \ge \mu_m$$
   (`helmGraph_eigenvalues₀_interlacing`) directly on `Matrix.IsHermitian.eigenvalues₀` with
   hypotheses `4 ≤ n` and `Even n` only, plus joint concrete specializations on $H_4$ and $H_6$
   (`helmGraph_four_main_results`, `helmGraph_six_main_results`).

## Formalization Notes

Source: Shivani Goel, *"On distance matrices of helm graphs obtained from wheel graphs with an even
number of vertices"*, `main.tex`.

All numbered lemmas and theorems in Section 3 (Lemmas 1–5 and Theorems 1–7) are mathematically true
as stated and are formalized without any added repair hypotheses (with Lemmas 1, 2, and 5
generalized from $n \ge 8$ to all even $n \ge 4$). Below we record one genuine boundary omission in
Preliminary `(P11)` together with three minor non-statement notational typos in prose and
intermediate proof steps.

---

### 1. Preliminary `(P11)`: Omitted Nonzero Condition `A ≠ 0` for Positive Eigenvalue

1. **Exact source location**:
   `main.tex`, Section 2 (Preliminaries), compiled item `(P11)` (line 214):
   > *"An $n \times n$ non-negative symmetric matrix $A$ is called a Euclidean distance matrix, if
   > all the diagonal entries are equal to zero and $x'Ax \leq 0$ for all $x \in \{\mathbf{1}\}^{\perp}.$
   > A Euclidean distance matrix has exactly one positive eigenvalue."*
2. **Mathematical counterexample**:
   In Alfakih (*Euclidean Distance Matrices and Their Applications in Rigidity Theory*, Ch. 3), the
   one-positive-eigenvalue property holds for **nonzero** Euclidean distance matrices ($A \ne 0$,
   corresponding to point configurations with at least two distinct points). For any $n \ge 1$
   (e.g. $n = 2$), the zero matrix $A = 0 \in \mathbb{R}^{n \times n}$ is entrywise nonnegative,
   symmetric, has zero diagonal, and satisfies $x' A x = 0 \le 0$ for all $x \in \{\mathbf{1}\}^\perp$,
   so it satisfies every clause of `(P11)`'s definition of a Euclidean distance matrix; however, all
   of its eigenvalues are $0$, so it has $0 \ne 1$ positive eigenvalues.
3. **Lean 4 counterexample and formalization**:
   In `Papers/arxiv_2012_12705/EuclideanDistance.lean` (inside `namespace Papers.«arxiv_2012_12705»`):
   - `isEuclideanDistanceMatrix_zero` proves `IsEuclideanDistanceMatrix (0 : Matrix ι ι ℝ)`.
   - `card_pos_eigenvalues₀_zero_fin_two` proves that the number of positive sorted eigenvalues of
     `0 : Matrix (Fin 2) (Fin 2) ℝ` is `0`.
   - `not_forall_isEuclideanDistanceMatrix_card_pos_eigenvalues₀_eq_one` refutes the unqualified
     universal claim on `Matrix (Fin 2) (Fin 2) ℝ`.
4. **Sharp amended theorem**:
   In `Papers/arxiv_2012_12705/EuclideanDistance.lean`:
   - `IsEuclideanDistanceMatrix.eigenvalues₀_nonpos_of_one_le` proves unconditionally (for every EDM
     $A$, including $A = 0$) that all sorted eigenvalues from index `1` onward are $\le 0$.
   - `IsEuclideanDistanceMatrix.eigenvalues₀_zero_pos` and
     `IsEuclideanDistanceMatrix.card_pos_eigenvalues₀_eq_one` prove under the sharp condition
     `hne : A ≠ 0` that $A$ has `2 ≤ Fintype.card ι`, strictly positive top eigenvalue $\mu_0 > 0$,
     and **exactly one** positive eigenvalue.
   - In the paper's downstream application on line 827 ($D = D(H_n)$ for even $n \ge 4$), $D$ is
     invertible on $2n - 1 \ge 7$ vertices, which automatically implies $D \ne 0$
     (`ne_zero_of_isUnit`), so no extra hypothesis propagates to any paper theorem.

---

### 2. Non-Statement Prose and Proof-Step Typos (No Hypothesis Repairs Needed)

- **Introduction summary rank typo (`main.tex` line 158)**:
  The introductory overview writes $\mathrm{rank}(\mathcal{L}) = n - 1$, whereas $\mathcal{L}$ has
  order $m = 2n - 1$ and Section 3.3 (line 760 and Theorem 4, line 762) states and proves the
  actual theorem $\mathrm{rank}(\mathcal{L}) = m - 1 = 2n - 2$ (`rank_helmSpecialLaplacian`).
- **Missing comma in the inline `H_6` tuple (`main.tex` line 614)**:
  In the $H_6$ ($m = 11$) example, $u$ is displayed as
  $\frac{1}{4}(-1,-1,-1-1,-1,-1,2,2,2,2,2)'$ (missing a comma in `-1-1`, which would have length 10
  instead of 11); the general definition in Theorem 3 (line 709) gives the 11-entry vector
  $\frac{1}{4}(-1,-1,-1,-1,-1,-1,2,2,2,2,2)'$ (`helmVecU 6`), matching the displayed $11 \times 11$
  inverse matrix in the unnumbered $H_6$ inverse display equation (`helmSix_inv_formula_eq`).
- **Denominator typo in the centering projection (`main.tex` lines 788–789)**:
  In the proof of Theorem 5, the orthogonal projection onto $\{\mathbf{1}_m\}^\perp$ is written
  $P := I_m - \frac{J_m}{n}$ instead of $P := I_m - \frac{J_m}{m}$ (where $m = 2n - 1$). Using the
  dimension-matched centering projection $I_m - \frac{1}{2n - 1} J_m$ (`helmCenteringProj`), all
  claimed Moore–Penrose identities $\mathcal{L}\mathcal{L}^\dagger = P$, $P D P = -2 \mathcal{L}^\dagger$,
  and Eq. `(16)` hold identically (`helmSpecialLaplacian_mul_pinv`,
  `helmCenteringProj_mul_distanceMatrix_mul_helmCenteringProj`, `distanceMatrix_helmGraph_eq_pinv`).
