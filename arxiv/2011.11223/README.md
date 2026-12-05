# Distributed Algorithms to Determine Eigenvectors of Matrices on Spatially Distributed Networks

Lean 4 formalization of the mathematical definitions, convergence theorems, distributed vertex-level realizations, polynomial filter constructions, and spectral properties from:

> Nazar Emirov, Cheng Cheng, Qiyu Sun, and Zhihua Qu, *"Distributed algorithms to determine eigenvectors of matrices on spatially distributed networks"*, [`arXiv:2011.11223v1`](https://arxiv.org/abs/2011.11223) (2020).

## Formalization Notes

The notes below record a typographical index discrepancy identified during the formalization of Nazar Emirov, Cheng Cheng, Qiyu Sun, and Zhihua Qu, *"Distributed algorithms to determine eigenvectors of matrices on spatially distributed networks"*, [`arXiv:2011.11223v1`](https://arxiv.org/abs/2011.11223) (compiled source `EigenvaluesArXiv3.tex`).

### 1. Unbound Row Index in Eq. `\eqref{Rpreconditionsym.def}` (Section 4, line 541)

- **Source location**: `EigenvaluesArXiv3.tex` (`arXiv:2011.11223v1`), Section 4, Eq. `\eqref{Rpreconditionsym.def}`, line 541.
- **Compiled statement**:
  $$\widehat{Q}_c^{\mathrm{sym}}(i, i) = \max\Big\{\sum_{k \in V} \widehat{A}(j, k), c\Big\}, \quad i \in V.$$
- **Note**: The right-hand side sums over row $j$ rather than the diagonal index $i$ appearing on the left-hand side, leaving $j$ unbound. By contrast, Algorithm 4.2 (, line 606) defines the output at vertex $i$ using $a_1(i) = (\widehat{\mathbf{A}}\mathbf{1})(i) = \sum_{k \in V} \widehat{A}(i, k)$:
  $$\widehat{Q}_c^{\mathrm{sym}}(i, i) = \max(a_1(i), c) = \max\Big\{\sum_{k \in V} \widehat{A}(i, k), c\Big\}.$$
  If the literal right-hand side of Eq. `\eqref{Rpreconditionsym.def}` is evaluated at a vertex $j \ne i$ (for instance, a leaf vertex when $i$ has higher degree), the resulting diagonal entry can be strictly smaller than the $i$-th row $\ell^1$ sum $\sum_{k \in B(i, \omega(\mathbf{A}))} |A(i, k)|$, so the row-sum condition `\eqref{symmetricmain.thm.eq1}` and positive semidefiniteness of $\widehat{\mathbf{Q}}_c^{\mathrm{sym}} - \mathbf{A}$ need not hold.
- **Counterexample in Lean**: Formalized in [`Papers.arxiv_2011_11223.erratum_Rpreconditionsym_counterexample`](Papers/arxiv_2011_11223/PolynomialFilter.lean) on the connected 3-vertex path graph $P_3$ (`pathThreeGraph` on `Fin 3`, edges $0 \sim 1 \sim 2$) with the symmetric positive-semidefinite degree-1 polynomial graph filter $\mathbf{A} = \mathbf{I} + \frac{1}{2}\mathbf{S} \succeq 0$ (`S = pathThreeShift 0`), $c = \frac{1}{2}$, center vertex $i = 1$, and unbound row index $j = 0$:
  - `literalUnboundSymPrecondDiag pathThreeShift L h (1 / 2) 0 = 3 / 2`, whereas the $\omega(\mathbf{A})$-hop row sum at $i = 1$ is $\sum_{k \in B(1, 1)} |A(1, k)| = 2 > 3/2$, violating `\eqref{symmetricmain.thm.eq1}`;
  - $\frac{3}{2}\mathbf{I} - \mathbf{A}$ has quadratic form $-\frac{1}{2} < 0$ on the all-ones vector, so $\neg (\frac{3}{2}\mathbf{I} - \mathbf{A}).\mathrm{PosSemidef}$.
- **Amended formalization**: Replacing $j$ by $i$ in [`Papers.arxiv_2011_11223.oneHopSymPrecondDiag`](Papers/arxiv_2011_11223/PolynomialFilter.lean) restores both the row-sum domination inequality `\eqref{symmetricmain.thm.eq1}` (`sum_hopBall_norm_le_oneHopSymPrecondDiag`), positive semidefiniteness of $\widehat{\mathbf{Q}}_c^{\mathrm{sym}} - \mathbf{A}$ (`posSemidef_oneHopSymPrecondMatrixC_sub`), and exact agreement with Algorithm 4.2 (`oneHopPrecondAlg_eq`).

## Source & Attribution

- **Title**: *Distributed algorithms to determine eigenvectors of matrices on spatially distributed networks*
- **Author(s)**: Nazar Emirov, Cheng Cheng, Qiyu Sun, Zhihua Qu
- **Copyright**: Copyright © 2020 Nazar Emirov, Cheng Cheng, Qiyu Sun, Zhihua Qu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.11223 (`arXiv:2011.11223v1`); arXiv cs.DC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, theorems, distributed algorithm equivalences, and spectral estimates in Sections 1–5 and Appendix A of `arXiv:2011.11223v1` (compiled LaTeX source `EigenvaluesArXiv3.tex`, lines 1–971) are formalized inside `namespace Papers.arxiv_2011_11223` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s or custom axioms:

- **Sections 1–2 & Appendix A (`GeodesicWidth.lean`, `PGDA.lean`)**:
  - Closed $s$-hop neighborhoods $B(i, s)$, geodesic-width $\omega(\mathbf{A})$, and the diagonal preconditioning matrix $\mathbf{P}_{\mathbf{A}}$.
  - Schur-test quadratic inequality $\mathbf{Q}^2 - \mathbf{A}^*\mathbf{A} \succeq 0$ whenever $\mathbf{Q} - \mathbf{P}_{\mathbf{A}} \succeq 0$ for diagonal $\mathbf{Q}$.
  - Theorem 2.1 (`pgda_converges`): exponential convergence of the Preconditioned Gradient Descent Algorithm (PGDA) $\mathbf{x}_{n+1} = (\mathbf{I} - \mathbf{Q}^{-2}\mathbf{A}^*\mathbf{A})\mathbf{x}_n$ to an element of $\ker \mathbf{A}$, constructive preconditioner $\mathbf{Q}_c$, reduction to arbitrary eigenvalues $\lambda$ via $\mathbf{A} = \mathbf{H} - \lambda\mathbf{I}$, almost-sure non-vanishing of the limit under i.i.d. $\mathrm{Uniform}[0, 1]$ initialization, vertex-level realization equivalence for Algorithm 2.1, and column-stochastic/eigenvalue-$1$ properties of the hyperlink matrix $\mathbf{W}$.
- **Section 3 (`SPGDA.lean`)**:
  - Diagonal-dominance positive semidefiniteness $\mathbf{Q}^{\mathrm{sym}} - \mathbf{A} \succeq 0$ for positive semidefinite $\mathbf{A}$ and row-sum dominating diagonal $\mathbf{Q}^{\mathrm{sym}}$.
  - Theorem 3.1 (`spgda_converges`): exponential convergence of the Symmetric Preconditioned Gradient Descent Algorithm (SPGDA) $\mathbf{x}_{n+1} = (\mathbf{I} - (\mathbf{Q}^{\mathrm{sym}})^{-1}\mathbf{A})\mathbf{x}_n$, principal eigenvector extraction for $\lambda_{\min}$ and $\lambda_{\max}$ of Hermitian matrices, almost-sure non-vanishing under i.i.d. $\mathrm{Uniform}[0, 1]$ initialization, constructive preconditioner $\mathbf{Q}_c^{\mathrm{sym}}$, and Algorithm 3.1 vertex-level equivalence.
- **Section 4 (`PolynomialFilter.lean`)**:
  - Graph shifts ($\omega(\mathbf{S}) \le 1$), multivariate polynomial graph filters $\mathbf{A} = h(\mathbf{S}_1, \ldots, \mathbf{S}_d)$ with $\omega(\mathbf{A}) \le \sum_{k=1}^d L_k$, adjoint polynomial filter representation, and entrywise norm majorant $\widehat{\mathbf{A}}$ satisfying $|A(i, j)| \le \widehat{A}(i, j)$.
  - 1-hop distributed preconditioners $\widehat{\mathbf{Q}}_c$ and repaired $\widehat{\mathbf{Q}}_c^{\mathrm{sym}}$, vertex-level 1-hop realizations (Algorithms 4.1 and 4.2), and an explicit counterexample (`erratum_Rpreconditionsym_counterexample`) to the unbound-index typo in Eq. `\eqref{Rpreconditionsym.def}` (see `## Formalization Notes`).
- **Section 5 (`SplineSimulations.lean`)**:
  - Proximity graphs $\mathcal{G}_N$ on $[0, 1]^2$ with distance threshold $\sqrt{2/N}$ and unit-disk graph realization.
  - Lowpass spline graph filters $\mathbf{H}_{0, m}^{\mathrm{spln}} = (\mathbf{I} - \frac{1}{2}\mathbf{L}^{\mathrm{sym}})^m$ ($m \ge 1$), spectral enclosure in $[0, 1]$ with maximal eigenvalue $1$, and PGDA/SPGDA convergence to $1$-eigenvectors.
  - Schur norm $\|\mathbf{A}\|_{\mathcal{S}}$, centralized reductions `GDASchur` and `SGDASchur` for $c \ge \|\mathbf{A}\|_{\mathcal{S}}$, logarithmic convergence errors $\mathrm{CE}(n)$ and normalized residues $\mathrm{NR}(n)$, and a concrete non-complete 4-cycle proximity witness on $[0, 1]^2$ (`splineLowpass_squareCycle_joint_witness`). (Monte Carlo numerical plots in Figure 1 are empirical experiments rather than formal theorems; their mathematical definitions and asymptotic convergence properties are formalized.)

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [GeodesicWidth.lean](Papers/arxiv_2011_11223/GeodesicWidth.lean) | Sections 1–2, Appendix A | `hopBall`, `HasGeodesicWidthLe`, `geodesicWidth`, `precondDiag`, `precondMatrixC`, `posSemidef_sq_sub_conjTranspose_mul_self` |
| [PGDA.lean](Papers/arxiv_2011_11223/PGDA.lean) | Section 2, Appendix A | `hermitianUnitProj`, `hermitian_contraction_converges`, `pgdaIter`, `pgda_converges`, `distPrecondMatrixC`, `pgda_eigenvalue_converges`, `pgda_eigenvalue_ae_ne_zero`, `pgdaAlgoIter_eq_pgdaIter`, `hyperlinkMatrix` |
| [SPGDA.lean](Papers/arxiv_2011_11223/SPGDA.lean) | Section 3 | `symPrecond_posSemidef`, `spgdaIter`, `spgda_converges`, `hermitianMinEigenvalue`, `hermitianMaxEigenvalue`, `spgda_minEigenvalue_converges`, `spgda_maxEigenvalue_converges`, `distSymPrecondMatrixC`, `spgdaAlgoIter_eq_spgdaIter` |
| [PolynomialFilter.lean](Papers/arxiv_2011_11223/PolynomialFilter.lean) | Section 4 | `IsGraphShift`, `polyGraphFilter`, `geodesicWidth_polyGraphFilter_le`, `conjTranspose_polyGraphFilter`, `majorantPolyFilter`, `oneHopPrecondMatrixC`, `oneHopSymPrecondDiag`, `oneHopPolyIter_eq`, `oneHopMaxIter_eq_oneHopPrecondDiag`, `erratum_Rpreconditionsym_counterexample` |
| [SplineSimulations.lean](Papers/arxiv_2011_11223/SplineSimulations.lean) | Section 5 | `InUnitSquare`, `proximityGraph`, `isUnitDiskGraph_proximityGraph`, `splineLowpassFilter`, `eigenvalue_splineLowpassFilter_mem_Icc`, `exists_eigenvalue_one_splineLowpassFilter`, `schurNorm`, `pgdaStep_gdaSchur`, `spgdaStep_sgdaSchur`, `convergenceError`, `normalizedResidue`, `splineLowpass_squareCycle_joint_witness` |
