# Analytical Expression and Deconstruction of the Volume of the Controllability Ellipsoid

## Source & Attribution

- **Title**: *Analytical Expression and Deconstruction of the Volume of the Controllability Ellipsoid*
- **Author(s)**: Mingwang Zhao
- **Copyright**: Copyright © 2020 Mingwang Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.05528 (`arXiv:2004.05528v1`); arXiv eess.SY (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and formalization notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, analytical volume formulas, geometric deconstructions, and numerical examples in `arXiv:2004.05528v1` (`paper02v2.tex`) inside `namespace Papers.arxiv_2004_05528`. Every theorem and verification is proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

Several statement discrepancies and conventions in the source preprint—the omitted complex conjugation in Theorem 3 (Section 4, Eqs. (27)–(31)), the biorthogonality normalization in Theorems 2 and 3 (Eqs. (20)–(21) and (27)–(28)), the `-1/2` exponent typo in the ellipsoid quadratic form (Section 3.1, Eqs. (24)–(25)), and the scaling of $\hat{b}$ in Section 5 Example 1 (Eq. (34) and Table 1)—are documented with formal counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2004_05528/Defs.lean`](Papers/arxiv_2004_05528/Defs.lean): Finite- and infinite-horizon controllability Gramians (Eqs. (2), (7)), Schur stability, discrete-time Lyapunov equation, hypersphere volume coefficient $H_n = \pi^{n/2}/\Gamma(n/2 + 1)$ (Eqs. (18)–(19)) identified with the Lebesgue volume of the unit ball in `EuclideanSpace ℝ (Fin n)`, symmetric positive-semidefinite matrix square root $G^{1/2}$, controllability ellipsoid $E(G) = \{G^{1/2} z : \|z\|_2 \le 1\}$ (Eq. (3)), quadratic-form characterization $x^{\mathrm{T}} G^{-1} x \le 1$, exact ellipsoid volume $H_n \sqrt{\det G}$ (Eq. (17)), congruence covariance (Eq. (4)), Pick kernel matrix (Eq. (8)), and analytical shape/size factors (Eqs. (22)–(23), (26), (29)–(30)).
- [`Papers/arxiv_2004_05528/RealEigenvalues.lean`](Papers/arxiv_2004_05528/RealEigenvalues.lean): Section 2 finite- and infinite-horizon Gramians for single-input diagonal canonical systems (Eqs. (5)–(7)), Pick's determinant formula and Theorem 1 (`theorem1_pickDeterminant`, Eqs. (8)–(15)) evaluating $F_\infty^{\lambda_1,\dots,\lambda_n} = \det[(1 - \lambda_i \lambda_j)^{-1}]$, diagonal ellipsoid determinant and volume (Eqs. (16)–(17)), Theorem 2 (`theorem2_det_infiniteControllabilityGramian`, `theorem2_volume_infiniteControllabilityEllipsoid`, Eqs. (20)–(21)) for general real-diagonalizable systems, and the non-normal biorthogonality counterexample (`theorem2_unit_left_eigenvector_counterexample`).
- [`Papers/arxiv_2004_05528/Deconstruction.lean`](Papers/arxiv_2004_05528/Deconstruction.lean): Section 3 multiplicative decomposition $F_1 = \prod_{1 \le i < j \le n} F_{1,i,j}$ (Eqs. (22), (26)), bounds $0 \le F_{1,i,j} < 1$, strict monotonicity with respect to eigenvalue separation, circumscribed hypercube $[-F_{2,i}, F_{2,i}]$ and circumscribed parallelotope $P([-F_{2,i}, F_{2,i}])$ volumes (Section 3.4), tight containment of $\overline{E}_\infty$ and $E_\infty$, and comparative volume monotonicity theorems.
- [`Papers/arxiv_2004_05528/ComplexEigenvalues.lean`](Papers/arxiv_2004_05528/ComplexEigenvalues.lean): Section 4 Hermitian infinite-horizon Gramian, repaired Theorem 3 (`theorem3_complex_det_infiniteControllabilityGramian`, `theorem3_real_system_complex_eigenvalues`, Eqs. (27)–(28)), compiling counterexample (`complex_eigenvalue_formula_counterexample`) showing $64/225 \ne 64/81$ for the un-conjugated expression in Eq. (27), conjugate-pair 2D section shape factor identity (repairing Eq. (31)), and strict monotonicity for the Eq. (32) family $A_a = \begin{bmatrix} 0.8 & -a \\ a & 0.8 \end{bmatrix}$.
- [`Papers/arxiv_2004_05528/Examples.lean`](Papers/arxiv_2004_05528/Examples.lean): Section 5 Example 1 verification for the $3 \times 3$ companion matrix in Eq. (33) with eigenvalues $0.6, 0.8, 0.9$, exact shape factors $F_{1,1,2} = 5/13$, $F_{1,1,3} = 15/23$, $F_{1,2,3} = 5/14$, $F_1 = 375/4186$ (Table 1), exact Gramian determinant and volume, and exact evaluation of the rounded diagonal system in Eq. (34).

## Formalization Notes

This section documents statement discrepancies, normalization clarifications, and formal counterexamples encountered while formalizing Mingwang Zhao, *"Analytical Expression and Deconstruction of the Volume of the Controllability Ellipsoid"* (`arXiv:2004.05528v1`, `paper02v2.tex`), together with the corresponding repaired Lean statements.

### 1. Complex Conjugation in Theorem 3 (Section 4, Theorem 3, Eqs. (27)–(31))

- **Source location**: Section 4, Theorem 3, Eqs. (27)–(31).
- **Observation**: For a system $\Sigma(A, B)$ with complex eigenvalues $\lambda_1, \dots, \lambda_n$ in the open unit disk ($|\lambda_i| < 1$), the infinite-horizon controllability Gramian in complex eigen-coordinates satisfies
  $$P^{-1} G_\infty (P^{\mathrm{H}})^{-1} = \sum_{k=0}^\infty \Lambda^k (P^{-1} B)(P^{-1} B)^{\mathrm{H}} (\Lambda^{\mathrm{H}})^k = \left[\frac{(q_i B)\overline{(q_j B)}}{1 - \lambda_i \overline{\lambda_j}}\right]_{1 \le i, j \le n},$$
  which is a Hermitian Pick-type matrix involving $\overline{\lambda_j}$ and $\overline{q_j B}$. Eqs. (27)–(29) omit complex conjugation on $\lambda_j$ in $1 - \lambda_i \lambda_j$ and write an algebraic square rather than a squared modulus; consequently, Eq. (31) for a conjugate pair $\lambda_j = \overline{\lambda_i}$ ($\mathrm{Im}(\lambda_i) \ge 0$) writes $\frac{2\,\mathrm{Im}(\lambda_i)}{1 - |\lambda_i|^2}$ (from $|1 - \lambda_i \overline{\lambda_i}| = 1 - |\lambda_i|^2$, which can exceed $1$, e.g. at $4/5 + (3/10)i$) instead of the Hermitian denominator $|1 - \lambda_i^2| = \sqrt{(1 - |\lambda_i|^2)^2 + 4(\mathrm{Im}(\lambda_i))^2}$.
- **Counterexample (`Papers.arxiv_2004_05528.complex_eigenvalue_formula_counterexample`)**: Consider the real Schur-stable controllable system
  $$A = \begin{bmatrix} 0 & -1/2 \\ 1/2 & 0 \end{bmatrix}, \qquad B = \begin{bmatrix} 1 \\ 0 \end{bmatrix},$$
  with eigenvalues $\lambda_0 = i/2$, $\lambda_1 = -i/2$, right eigenvector matrix $P = \begin{bmatrix} 1 & 1 \\ -i & i \end{bmatrix}$, and inverse $Q = P^{-1} = \begin{bmatrix} 1/2 & i/2 \\ 1/2 & -i/2 \end{bmatrix}$ ($q_0 B = q_1 B = 1/2$, $\det P = 2i$). Solving $G_\infty - A G_\infty A^{\mathrm{T}} = B B^{\mathrm{T}}$ gives $G_\infty = \mathrm{diag}(16/15, 4/15)$, so the true determinant is
  $$\det G_\infty = \frac{64}{225},$$
  whereas the literal un-conjugated expression (`paperComplexDetFormula`) evaluates to
  $$\left(2i \cdot \frac{-i}{1 - (i/2)(-i/2)}\right)^2 \cdot \frac{(1/2)^2}{3/4} \cdot \frac{(1/2)^2}{3/4} = \left(\frac{8}{3}\right)^2 \cdot \frac{1}{9} = \frac{64}{81} \ne \frac{64}{225}.$$
- **Repaired statement (`Papers.arxiv_2004_05528.theorem3_complex_det_infiniteControllabilityGramian`, `Papers.arxiv_2004_05528.theorem3_real_system_complex_eigenvalues`, `Papers.arxiv_2004_05528.complexSectionShapeFactor2D_conj`)**:
  $$\det G_\infty = \|\det P\|^2 \left[\prod_{1 \le i < j \le n} \frac{\|\lambda_j - \lambda_i\|^2}{\|1 - \lambda_i \overline{\lambda_j}\|^2}\right] \prod_{i=1}^n \frac{\|q_i B\|^2}{1 - \|\lambda_i\|^2}, \qquad \mathrm{vol}(E_\infty) = H_n \|\det P\| \left[\prod_{1 \le i < j \le n} \frac{\|\lambda_j - \lambda_i\|}{\|1 - \lambda_i \overline{\lambda_j}\|}\right] \prod_{i=1}^n \frac{\|q_i B\|}{\sqrt{1 - \|\lambda_i\|^2}},$$
  and for a conjugate pair $\lambda_j = \overline{\lambda_i}$ ($\mathrm{Im}(\lambda_i) \ge 0$), $F_{1, i, j}^{\mathbb{C}} = \frac{2\,\mathrm{Im}(\lambda_i)}{\sqrt{(1 - \|\lambda_i\|^2)^2 + 4\,(\mathrm{Im}(\lambda_i))^2}}$.

### 2. Biorthogonality Normalization in Theorems 2 and 3 (Section 2, Theorem 2, Eqs. (16)–(17) and (20)–(21); Section 4, Theorem 3, Eqs. (27)–(28))

- **Source location**: Section 2, Eqs. (16)–(17), Theorem 2, Eqs. (20)–(21); Section 4, Theorem 3, Eqs. (27)–(28).
- **Observation**: The statements of Theorems 2 and 3 describe $P$ as formed from unit right eigenvectors of $A$ and $q_i$ as the $i$-th unit left eigenvector of $A$. In the similarity transformation $\overline{G}_\infty = P^{-1} G_\infty P^{-\mathrm{T}}$ (Eq. (4)), the projections $q_i B$ must come from the rows $q_i$ of $Q = P^{-1}$ (satisfying biorthogonality $P Q = Q P = I$). When $A$ is non-normal and the columns of $P$ have unit Euclidean norm, the rows of $P^{-1}$ generally satisfy $\|q_i\|_2 > 1$, so independently rescaling the left eigenvectors to unit norm scales $\det G_\infty$ by $\prod_i \|q_i\|_2^{-2}$. In addition, Eqs. (16)–(17) and Eq. (20) print $F_N^{\lambda_1, \dots, \lambda_n}$ where the infinite-horizon Pick factor $F_\infty^{\lambda_1, \dots, \lambda_n}$ from Theorem 1 (Eq. (8)) is intended.
- **Counterexample (`Papers.arxiv_2004_05528.theorem2_unit_left_eigenvector_counterexample`)**: For the non-normal Schur-stable system
  $$A = \begin{bmatrix} 0 & 1 \\ 0 & 1/2 \end{bmatrix}, \qquad B = \begin{bmatrix} 0 \\ 1 \end{bmatrix},$$
  with eigenvalues $\lambda = (0, 1/2)$, unit right-eigenvector matrix $P_{\mathrm{unit}} = \begin{bmatrix} 1 & 2/\sqrt{5} \\ 0 & 1/\sqrt{5} \end{bmatrix}$, and unit left-eigenvector matrix $Q_{\mathrm{unit}} = \begin{bmatrix} 1/\sqrt{5} & -2/\sqrt{5} \\ 0 & 1 \end{bmatrix}$, the true infinite-horizon Gramian determinant is $\det G_\infty = 4/3$, whereas using unit left eigenvectors in Eq. (20) evaluates to $4/75 \ne 4/3$ (off by a factor of $25$).
- **Repaired statement (`Papers.arxiv_2004_05528.theorem2_det_infiniteControllabilityGramian`, `Papers.arxiv_2004_05528.theorem2_volume_infiniteControllabilityEllipsoid`, `Papers.arxiv_2004_05528.theorem3_complex_det_infiniteControllabilityGramian`, `Papers.arxiv_2004_05528.theorem3_real_system_complex_eigenvalues`)**: All four theorems assume biorthogonal eigenvector matrices $P Q = Q P = I$ with $Q A P = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ and $q_i B = (Q B)_{i, 0}$ (which applies to any invertible eigenvector matrix $P$, including unit-column $P$ paired with $Q = P^{-1}$), and use the infinite-horizon Pick factor $F_\infty^{\lambda_1, \dots, \lambda_n}$ (`realPickDetFactor lam`).

### 3. Exponent Typo in the Ellipsoid Quadratic Form (Section 3.1, Eqs. (24)–(25))

- **Source location**: Section 3.1, Eqs. (24)–(25) (relative to Eq. (3)).
- **Observation**: Given $E_N = \{x = G_N^{1/2} z : \|z\|_2 \le 1\}$ (Eq. (3)) with $G_N \succ 0$, substituting $z = G_N^{-1/2} x$ into $\|z\|_2^2 = z^{\mathrm{T}} z \le 1$ gives $x^{\mathrm{T}} G_N^{-1} x \le 1$. Eqs. (24)–(25) print the exponent $-1/2$ instead of $-1$ ($x^{\mathrm{T}} G_N^{-1/2} x \le 1$, which instead defines $\{G_N^{1/4} z : \|z\|_2 \le 1\}$; for instance, with $G = \mathrm{diag}(4, 1)$ and $x = (3/2, 0)$, we have $x \in E(G)$ since $x^{\mathrm{T}} G^{-1} x = 9/16 \le 1$, whereas $x^{\mathrm{T}} G^{-1/2} x = 9/8 > 1$).
- **Repaired statement (`Papers.arxiv_2004_05528.mem_controllabilityEllipsoid_iff_quadForm`, `Papers.arxiv_2004_05528.mem_controllabilityEllipsoid_diagonal_iff_quadForm`)**: For $G \succ 0$,
  $$x \in E(G) \iff x^{\mathrm{T}} G^{-1} x \le 1.$$

### 4. Scaling Note in Section 5 Example 1 (Example 1, Eqs. (33)–(34), and Table 1)

- **Source location**: Section 5, Example 1, Eqs. (33)–(34), and Table 1.
- **Note**: For the companion matrix $(A_0, B_0)$ in Eq. (33) with eigenvalues $\lambda = (0.6, 0.8, 0.9)$, normalizing the Vandermonde right eigenvectors $p_i$ to unit Euclidean norm gives projections $\|p_i\|_2 |q_i B_0| = \left(\frac{50}{3}\sqrt{1.4896},\; 50\sqrt{2.0496},\; \frac{100}{3}\sqrt{2.4661}\right) \approx (20.3415, 71.5821, 52.3460)$, which is $10$ times the rounded vector $\hat{b} = [2.034, 7.158, 5.235]^{\mathrm{T}}$ displayed in Eq. (34). Both the exact unscaled results for $(A_0, B_0)$ (`Papers.arxiv_2004_05528.example1_exact_gramian_det_and_volume`) and the exact results for the stated $(\hat{A}, \hat{b})$ (`Papers.arxiv_2004_05528.example1_rounded_diagonal_system`) are proved in [`Papers/arxiv_2004_05528/Examples.lean`](Papers/arxiv_2004_05528/Examples.lean).
