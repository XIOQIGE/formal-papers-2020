# Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices (`arXiv:2012.04031`)

Lean 4 formalization of *Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices* by Grigoriy Blekherman, Santanu S. Dey, Kevin Shu, and Shengding Sun, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five minor statement discrepancies identified while formalizing `revision.tex` (*Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices*, `arXiv:2012.04031`). None of these items affects the main theorems of the paper (`thm:min_eigen`, `cor:improve`, `thm:k=n-1`, `thm:struc`, `thm:kn-2`, `thm:k3`, or `thm:eigenvalues_s42`). Each discrepancy is verified with a compiling Lean 4 counterexample on canonical carriers together with its sharp amended theorem under standard Lean axioms.

---

### 1. Section 2.3 Unlabelled Lemma (`revision.tex`, lines 391–393): Omission of Nonzero-Eigenvalue Condition

- **Compiled source statement** (`revision.tex`, lines 391–393, `arXiv:2012.04031`):
  > *If $\lambda \in H(e^4_2)$, so that $e^4_2(\lambda) = 0$ and $\lambda$ has at most one negative eigenvalue, then $\lambda$ is a vector of eigenvalues for [a] matrix which is diagonally congruent to $G(4,2)$.*
- **Note**: In Section 1.3 (`revision.tex`, lines 246–250), diagonal congruence to $G(n,k)$ is defined via a diagonal matrix $D$ with nonzero diagonal entries (`IsDiagonallyCongruent M (genMat 4 2)`). Because $\det G(4,2) = -16 \ne 0$, every matrix diagonally congruent to $G(4,2)$ is nonsingular and has negative inertia $1$ (`1` negative eigenvalue and `3` strictly positive eigenvalues). By contrast, boundary vectors $\lambda \in H(e_2^4)$ with $e_2^4(\lambda) = 0$ and at most one negative entry can have zero entries — both with zero negative entries, such as $\lambda = (1, 0, 0, 0)$, and with one negative entry, such as $\lambda = (-1, 0, 2, 2)$ (note that Section 8's Theorem `thm:eigenvalues_s42` avoids this issue by requiring one negative entry and concluding membership in $\mathcal{S}^{4,2}$ rather than diagonal congruence to $G(4,2)$).
- **Compiled Lean counterexamples** (`Papers/arxiv_2012_04031/QuarticS42.lean`):
  - `Papers.arxiv_2012_04031.counterexample_lem_boundary_four_two_one_zero` ($\lambda = (1, 0, 0, 0)$)
  - `Papers.arxiv_2012_04031.counterexample_lem_boundary_four_two_singular` ($\lambda = (-1, 0, 2, 2)$)
- **Repaired Lean theorem** (`Papers/arxiv_2012_04031/QuarticS42.lean`):
  - `Papers.arxiv_2012_04031.lem_boundary_four_two_congr` (adds `∀ i : Fin 4, v i ≠ 0`; Section 8's `thm_eigenvalues_s42` is proved without this hypothesis by realizing singular boundary vectors via zero-padded matrices in $\mathcal{S}^{3,2}$).

---

### 2. Section 8 Lemma `lem:almost_nonnegative_roots` (`revision.tex`, lines 1192–1194): Omission of $a_2 = 0$ and $a_0 \ne 0$

- **Compiled source statement** (`revision.tex`, lines 1192–1194, `arXiv:2012.04031`):
  > *$p$ is almost-nonnegative rooted if and only if there is some nonsingular diagonal matrix $D$, so that $p$ is the characteristic polynomial of $DG(4,2)D$.*
- **Note**: For any nonsingular diagonal matrix $D = \mathrm{diag}(d_1, d_2, d_3, d_4)$ (`d_i ≠ 0`), the characteristic polynomial of $D G(4,2) D$ is monic of degree $4$ with $x^2$-coefficient $a_2 = 0$ (all $2 \times 2$ principal minors of $G(4,2)$ vanish) and constant term $a_0 = -16 \prod_{i=1}^4 d_i^2 < 0$ (`charpoly_diag_mul_genMat_four_two`). However, `IsAlmostNonnegativeRooted` (`revision.tex`, line 1190) does not constrain $a_2$ (since $a_2$ is replaced by the free parameter $k$ in $q(x) = -\frac{a_0}{16} - \frac{a_1}{4} x + k x^2 + a_3 x^3 + x^4$) and allows $a_0 = 0$ when $q$ has a zero root:
  1. $p(x) = x^4 - x^3$ has $a_2 = 0$ and $a_0 = 0$, and is almost-nonnegative rooted ($k = 0$ gives $q(x) = x^3(x - 1)$ with roots $0, 0, 0, 1 \ge 0$), yet cannot arise from nonsingular $D$ since $a_0 = 0$.
  2. $p(x) = x^4 - x^3 + x^2 + \frac{1}{4} x - \frac{1}{16}$ has $a_0 = -\frac{1}{16} < 0$ and $a_2 = 1 \ne 0$, and is almost-nonnegative rooted ($k = \frac{3}{8}$ gives $q(x) = (x - \frac{1}{4})^4$), yet cannot equal the characteristic polynomial of $D G(4,2) D$ since $a_2 \ne 0$.
- **Compiled Lean counterexamples** (`Papers/arxiv_2012_04031/QuarticS42.lean`):
  - `Papers.arxiv_2012_04031.counterexample_almost_nonnegative_roots_zero`
  - `Papers.arxiv_2012_04031.counterexample_almost_nonnegative_roots_coeff2`
- **Repaired Lean theorem** (`Papers/arxiv_2012_04031/QuarticS42.lean`):
  - `Papers.arxiv_2012_04031.lem_almost_nonnegative_roots_iff` (under `p.Monic`, `p.natDegree = 4`, `p.coeff 2 = 0`, and `p.coeff 0 ≠ 0`).

---

### 3. Section 8 Lemma `lem:good_implies_almost_nonnegative` (`revision.tex`, lines 1198–1200): Converse Requires $a_2 = 0$ and $a_0 \ne 0$

- **Compiled source statement** (`revision.tex`, lines 1198–1200, `arXiv:2012.04031`):
  > *A polynomial $p$ has good roots if and only if it is almost-nonnegative rooted.*
- **Note**: The forward implication `HasGoodRoots p → IsAlmostNonnegativeRooted p` holds unconditionally (`hasGoodRoots_imp_isAlmostNonnegativeRooted`). For the converse, `HasGoodRoots p` (`revision.tex`, line 1184) requires $a_0 < 0$ and $a_2 = 0$, whereas `IsAlmostNonnegativeRooted p` is independent of $a_2$ and allows $a_0 = 0$; the same polynomials $p(x) = x^4 - x^3$ and $p(x) = x^4 - x^3 + x^2 + \frac{1}{4} x - \frac{1}{16}$ are almost-nonnegative rooted without having good roots.
- **Compiled Lean counterexamples** (`Papers/arxiv_2012_04031/QuarticS42.lean`):
  - `Papers.arxiv_2012_04031.counterexample_good_iff_almost_zero`
  - `Papers.arxiv_2012_04031.counterexample_good_iff_almost_coeff2`
- **Repaired Lean theorems** (`Papers/arxiv_2012_04031/QuarticS42.lean`):
  - `Papers.arxiv_2012_04031.hasGoodRoots_imp_isAlmostNonnegativeRooted` (unconditional forward implication)
  - `Papers.arxiv_2012_04031.lem_good_iff_almost_nonnegative` (equivalence under `p.Monic`, `p.natDegree = 4`, `p.coeff 2 = 0`, and `p.coeff 0 ≠ 0`).

---

### 4. Appendix A Lemma `lmma:good_inequalities` (`revision.tex`, lines 1285–1290): Sign Flip $a_1 \mapsto -a_1$ in Quartic Discriminant

- **Compiled source statement** (`revision.tex`, lines 1285–1290, `arXiv:2012.04031`):
  > *$p = a_0 + a_1 x - x^3 + x^4$ has good roots if and only if $a_0 < 0$, and $-4 a_1^3 - 27 a_1^4 - 6 a_1^2 a_0 - 27 a_0^2 - 192 a_1 a_0^2 + 256 a_0^3 \ge 0$.*
- **Note**: The polynomial discriminant of $p(x) = a_0 + a_1 x - x^3 + x^4$ is
  $$
  \Delta(p) = +4 a_1^3 - 27 a_1^4 - 6 a_1^2 a_0 - 27 a_0^2 + 192 a_1 a_0^2 + 256 a_0^3,
  $$
  whereas the expression printed in `revision.tex` has $-4 a_1^3$ and $-192 a_1 a_0^2$ (the discriminant of $a_0 - a_1 x - x^3 + x^4$). Specifically:
  - At $(a_0, a_1) = (-\frac{1}{16}, \frac{1}{4})$, $p(x) = (x + \frac{1}{2})(x - \frac{1}{2})^3$ has good roots, yet the printed expression evaluates to $-\frac{1}{2} < 0$.
  - At $(a_0, a_1) = (-\frac{1}{16}, -\frac{1}{4})$, $a_0 < 0$ and the printed expression evaluates to $0 \ge 0$, yet $p(x) = -\frac{1}{16} - \frac{1}{4} x - x^3 + x^4$ has nonreal roots and does not split over $\mathbb{R}$.
- **Compiled Lean counterexamples** (`Papers/arxiv_2012_04031/QuarticInequalities.lean`):
  - `Papers.arxiv_2012_04031.counterexample_good_inequalities_fwd`
  - `Papers.arxiv_2012_04031.counterexample_good_inequalities_bwd`
- **Repaired Lean theorem** (`Papers/arxiv_2012_04031/QuarticInequalities.lean`):
  - `Papers.arxiv_2012_04031.lmma_good_inequalities_iff`

---

### 5. Appendix A Lemma `lmma:almost_inequalities` (`revision.tex`, lines 1307–1330): Sign Flip $a_1 \mapsto -a_1$ and Boundary Case $a_0 = 0$

- **Compiled source statement** (`revision.tex`, lines 1307–1330, `arXiv:2012.04031`):
  > *$p = a_0 + a_1 x - x^3 + x^4$ has almost-nonnegative roots if and only if $a_0 < 0$, $a_1 < 0$, and there is $k > 0$, so that the following 4 inequalities are satisfied: [...]*
- **Note**: For $p(x) = a_0 + a_1 x - x^3 + x^4$, the auxiliary polynomial (`revision.tex`, line 1190) is $q(x) = -\frac{a_0}{16} - \frac{a_1}{4} x + k x^2 - x^3 + x^4$. When $q(x) = \prod_{i=1}^4 (x - r_i)$ has strictly positive real roots ($a_0 < 0$), Vieta's formulas give $e_3(r) = \frac{a_1}{4} > 0$, so **`0 < a₁`** (rather than $a_1 < 0$), and the four coefficients of $\det(t I - M)$ for the Hermite matrix $M_{ij} = \sum_{r} r^{i+j}$ have the opposite sign on all odd powers of $a_1$ (the same consistent $a_1 \mapsto -a_1$ convention as Item 4). In addition, when $a_0 = 0$ (e.g. $a_0 = a_1 = 0$, $p(x) = x^4 - x^3$), $q(x) = x^3(x - 1)$ at $k = 0$ has nonnegative real roots with weak inequalities $a_0 \le 0$, $a_1 \ge 0$, $k \ge 0$.
  - At $(a_0, a_1) = (-\frac{1}{16}, \frac{1}{4})$, $q(x) = (x - \frac{1}{4})^4$ at $k = \frac{3}{8}$ has nonnegative real roots, yet $a_1 = \frac{1}{4} \not< 0$.
  - At $(a_0, a_1) = (-\frac{1}{16}, -\frac{1}{4})$ and $k = \frac{3}{8}$, $a_0 < 0$, $a_1 < 0$, and all four printed inequalities hold ($0 \ge 0$, $0 \le 0$, $0 \ge 0$, $-\frac{4369}{1024} \le 0$), yet $p$ is not almost-nonnegative rooted.
  - At $(a_0, a_1) = (0, 0)$, $p(x) = x^4 - x^3$ is almost-nonnegative rooted ($k = 0$), violating $a_0 < 0$.
- **Compiled Lean counterexamples** (`Papers/arxiv_2012_04031/QuarticInequalities.lean`):
  - `Papers.arxiv_2012_04031.counterexample_almost_inequalities_fwd`
  - `Papers.arxiv_2012_04031.counterexample_almost_inequalities_bwd`
  - `Papers.arxiv_2012_04031.counterexample_almost_inequalities_zero`
- **Repaired Lean theorems** (`Papers/arxiv_2012_04031/QuarticInequalities.lean`):
  - `Papers.arxiv_2012_04031.lmma_almost_inequalities_iff` (general case with $a_0 \le 0$, $0 \le a_1$, $0 \le k$)
  - `Papers.arxiv_2012_04031.lmma_almost_inequalities_iff_of_ne_zero` ($a_0 \ne 0$ case with strict inequalities $a_0 < 0$, $0 < a_1$, $0 < k$).

## Source & Attribution

- **Title**: *Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices*
- **Author(s)**: Grigoriy Blekherman, Santanu S. Dey, Kevin Shu, Shengding Sun
- **Copyright**: Copyright © 2022 Grigoriy Blekherman, Santanu S. Dey, Kevin Shu, Shengding Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.04031 (`arXiv:2012.04031`); DOI: https://doi.org/10.1137/20m1387407; *SIAM Journal on Optimization* 32(2), 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`revision.tex`). Five minor statement discrepancies in auxiliary and boundary lemmas are documented with Lean counterexamples and repaired statements in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, observation, lemma, theorem, and corollary in `revision.tex` is formalized in `namespace Papers.arxiv_2012_04031` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported external megatheorems and zero unproven hypotheses:

- **Open Conjecture (Section 8)**: The general boundary-realizability conjecture for arbitrary $(n, k)$ is recorded solely as a standalone `Prop` definition (`BoundaryRealizabilityConjecture` in `Defs.lean`) and is never assumed by any theorem.
- **Constructive Algebraic Replacement for Quantifier Elimination (Section 8)**: In `revision.tex`, Lemma `lem:good_implies_almost_nonnegative` is verified via Mathematica quantifier elimination on the polynomial inequalities of Appendix A. In `QuarticS42.lean`, `hasGoodRoots_imp_isAlmostNonnegativeRooted` proves this implication unconditionally in Lean via an explicit closed-form factorization of `almostNonnegAuxPoly p k` with a double root at half the middle positive root of $p$, while `QuarticInequalities.lean` also proves the repaired Appendix A discriminant and Hermite–Sylvester characterizations (`lmma_good_inequalities_iff`, `lmma_almost_inequalities_iff`).
- **Statement Discrepancies (`## Formalization Notes`)**: Where five lemmas in Sections 2.3, 8, and Appendix A omit boundary conditions ($v_i \ne 0$, $a_2 = 0$, $a_0 \ne 0$, monic degree $4$) or flip $a_1 \mapsto -a_1$ in explicit quartic formulas, both the compiling counterexamples to the literal statements and the sharp amended theorems are proved; all main theorems (`thm:min_eigen`, `cor:improve`, `thm:k=n-1`, `thm:struc`, `thm:kn-2`, `thm:k3`, `thm:eigenvalues_s42`) hold exactly as stated.

## Section-to-Module Mapping

| Paper Section (`revision.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1.1–1.3, 2.1–2.2, 4.1–4.2, 7.1, 8 (Core definitions & preliminaries) | `Papers/arxiv_2012_04031/Defs.lean` | `isKLocallyPosSemidef`, `genMat`, `IsDiagonallyCongruent`, `hyperbolicConeMat`, `hyperbolicConeEsymm`, `IsEigenvalueVec`, `minEigenvalue`, `IsAdmissibleObjective`, `normalizedGenMat`, `IsLocallySingular`, `IsNLS`, `schurComp`, `linePoly`, `IsHyperbolicPoly`, `hyperbolicityCone`, `HasGoodRoots`, `almostNonnegAuxPoly`, `IsAlmostNonnegativeRooted`, `BoundaryRealizabilityConjecture`, `cauchy_interlacing`, `jacobi_complementary_minors` |
| Section 1.3 & Section 7.2 (Properties of $G(n,k)$ and $\tilde{G}(n,k)$) | `Papers/arxiv_2012_04031/ExtremalMatrix.lean` | `charpoly_genMat`, `det_genMat`, `isKLocallyPosSemidef_genMat`, `isEigenvalueVec_genMat`, `minEigenvalue_genMat`, `isLocallySingular_genMat`, `isNLS_genMat`, `genMat_two_inv`, `isDiagonallyCongruent_genMat_two_inv` |
| Sections 1.2, 2.2, 4.1 (Hyperbolicity cones, boundary, and Rolle bounds) | `Papers/arxiv_2012_04031/HyperbolicCone.lean` | `isKLocallyPosSemidef_subset_hyperbolicConeMat`, `isEigenvalueVec_mem_hyperbolicConeMat_iff`, `hyperbolicityCone_convex`, `frontier_hyperbolicityCone`, `isHyperbolicPoly_esymm`, `hyperbolicConeEsymm_eq_hyperbolicityCone`, `mem_frontier_hyperbolicConeEsymm_iff`, `isLocallySingular_iff_eigenvalueVec_mem_frontier`, `card_neg_le_of_mem_hyperbolicConeEsymm`, `mem_hyperbolicConeEsymm_neg_witness` |
| Section 2.1 & Section 5 (Minimum-eigenvalue & Frobenius-distance bounds) | `Papers/arxiv_2012_04031/EigenvalueBounds.lean` | `min_le_of_mem_hyperbolicConeEsymm`, `thm_min_eigen_hyperbolicConeMat`, `thm_min_eigen`, `thm_min_eigen_tight`, `cor_min_eigen_trace`, `frobenius_norm_sq_genMat`, `cor_improve_pointwise`, `cor_improve_sInf`, `cor_improve`, `cor_improve_hyperbolicConeMat` |
| Sections 2.2, 4.2 & Section 6 (Real Schur–Horn & exactness for $k \in \{1, n-1, n\}$) | `Papers/arxiv_2012_04031/Exactness.lean` | `schurHorn_forward`, `schurHorn_converse`, `schurHorn_iff`, `pos_of_ne_of_neg_mem_hyperbolicConeEsymm`, `thm_exactness_one`, `thm_exactness_n_sub_one`, `thm_exactness_self`, `thm_k_n_1`, `cor_eigenvalueVec_s_n_sub_one_convex` |
| Sections 7.1–7.2 (Schur complements & structure theorem for $k = n - 2$) | `Papers/arxiv_2012_04031/StructureNMinusTwo.lean` | `diag_pos_of_isNLS`, `posSemidef_iff_schurComp_posSemidef`, `det_eq_mul_det_schurComp`, `schurComp_submatrix`, `isNLS_iff_forall_schurComp`, `isNLS_four_two_congr`, `lem_three_cond`, `thm_kn_2` |
| Section 7.3 (Structure theorem for $k = 3$) | `Papers/arxiv_2012_04031/StructureThree.lean` | `exists_ne_zero_principalMinor_sub_one_or_two`, `not_isNLS_three_six_of_all_five_minors_zero`, `step_of_submatrix_n_sub_one`, `step_of_submatrix_n_sub_two`, `thm_k3` |
| Section 2.2 & Section 7.4 (General NLS structure theorem & strict containment) | `Papers/arxiv_2012_04031/StructureGeneral.lean` | `thm_nls_general`, `thm_struc`, `cor_eigenvalueVec_strict_subset` |
| Section 2.3 & Section 8 (Boundary eigenvalues in $\mathcal{S}^{4,2}$) | `Papers/arxiv_2012_04031/QuarticS42.lean` | `lem_good_roots_iff_vec`, `lem_good_roots_iff`, `charpoly_diag_mul_genMat_four_two`, `lem_almost_nonnegative_roots_iff`, `hasGoodRoots_imp_isAlmostNonnegativeRooted`, `lem_good_iff_almost_nonnegative`, `thm_eigenvalues_s42`, `lem_boundary_four_two_congr` |
| Appendix A (Quartic discriminant & Hermite–Sylvester inequalities) | `Papers/arxiv_2012_04031/QuarticInequalities.lean` | `stdQuartic`, `stdQuarticDisc`, `lmma_good_inequalities_iff`, `hermiteMatrix`, `hermite_sylvester_deg4`, `charpoly_hermiteMatrix_coeffs`, `lmma_almost_inequalities_iff`, `lmma_almost_inequalities_iff_of_ne_zero` |
