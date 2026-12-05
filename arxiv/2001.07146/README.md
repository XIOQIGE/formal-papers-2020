# `arxiv-2001.07146` — Solving Interval Linear Least Squares Problems by PPS-Methods

## Formalization Notes

Source: `SharyMoradi-IntervalLSQ-PPS.tex` (*Solving interval linear least squares problems by PPS-methods*, Sergey P. Shary and Behnam Moradi, `arXiv:2001.07146`).

All four items below refer exclusively to compiled LaTeX statements inside `arXiv:2001.07146` (before `\end{document}`). Each is accompanied by a compiling Lean counterexample on canonical carriers satisfying the paper's assumptions and a proved amended formulation.

---

### 1. Parenthesization in Theorem 1 (, Equation `\eqref{fullrank1}`)

1. **Exact source location**: `SharyMoradi-IntervalLSQ-PPS.tex`, Section 1.1, lines 316–326 (, eq. `\eqref{fullrank1}`):
   > Let an interval $m \times n$-matrix $\mathbf{A}$ be such that $m \ge n$, the midpoint matrix $\mathrm{mid}\,\mathbf{A}$ be full-rank, and
   > $$\rho\bigl(|\mathrm{mid}\,\mathbf{A}|^+ \cdot \mathrm{rad}\,\mathbf{A}\bigr) < 1,$$
   > then $\mathbf{A}$ has full rank.

2. **Note**: Placing the pseudoinverse superscript ${}^+$ outside the absolute-value bars gives $(|\mathrm{mid}\,\mathbf{A}|)^+ \cdot \mathrm{rad}\,\mathbf{A}$ rather than $|(\mathrm{mid}\,\mathbf{A})^+| \cdot \mathrm{rad}\,\mathbf{A}$. Subsequent computations in the paper itself (Example 5, line 2136, giving $4/11 \approx 0.3636$, and Example 6, line 2263) use $|(\mathrm{mid}\,\mathbf{A})^+| \cdot \mathrm{rad}\,\mathbf{A}$. The literal expression $(|\mathrm{mid}\,\mathbf{A}|)^+ \cdot \mathrm{rad}\,\mathbf{A}$ is not sufficient for full rank.

3. **Lean counterexample**: `Papers.arxiv_2001_07146.exists_counterexample_literal_criteria1` in [`IntervalMatrix.lean`](Papers/arxiv_2001_07146/IntervalMatrix.lean) constructs the $2 \times 2$ interval matrix $\mathbf{A}$ with $\mathrm{mid}\,\mathbf{A} = \begin{pmatrix}-1 & -3 \\ -5 & -3\end{pmatrix}$ and $\mathrm{rad}\,\mathbf{A} = \begin{pmatrix}2 & 0 \\ 2 & 0\end{pmatrix}$. Here $\mathrm{mid}\,\mathbf{A}$ is nonsingular ($\det = -12$), $(|\mathrm{mid}\,\mathbf{A}|)^+ \cdot \mathrm{rad}\,\mathbf{A} = \begin{pmatrix}0 & 0 \\ 2/3 & 0\end{pmatrix}$ is nilpotent of spectral radius $0 < 1$, yet $\begin{pmatrix}-3 & -3 \\ -3 & -3\end{pmatrix} \in \mathbf{A}$ is singular.

4. **Formalized statement**: `Papers.arxiv_2001_07146.hasFullRank_of_spectralRadius_abs_pinv_midMatrix_mul_radMatrix_lt_one` in [`IntervalMatrix.lean`](Papers/arxiv_2001_07146/IntervalMatrix.lean) proves full rank under $\rho(|(\mathrm{mid}\,\mathbf{A})^+| \cdot \mathrm{rad}\,\mathbf{A}) < 1$.

---

### 2. Loop Condition and Assignment Typos in Tables 1 and 2 (`ppsSimpleRun`, `ppsModRun`)

1. **Exact source locations**:
   - Table 1 (Section 3.2.4), line 1143, and Table 2 (Section 4.4, ), line 1710:
     > `DO WHILE ( (maximum width of the elements from Q and r) ≤ ε )`
   - Table 1 (Section 3.2.4), line 1168:
     > `put the records (Q', r', υ') and (Q'', r'', υ') into the working list L`
   - Table 2 (Section 4.4), line 1750:
     > `Y' ⊇ (Q')⁻¹ and Y' ⊇ (Q')⁻¹`

2. **Discrepancies**:
   - **Inverted loop guard**: Continuing `DO WHILE (max_width ≤ ε)` terminates at iteration $0$ whenever the initial box has maximum width exceeding $\epsilon > 0$, instead of continuing while `max_width > ε`.
   - **Table 1 record lower-bound typo**: Assigning $\upsilon'$ (computed on the left descendant $\mathbf{Q}', \mathbf{r}'$) to the right descendant $(\mathbf{Q}'', \mathbf{r}'')$ violates lower-bound soundness whenever $\min\{x_\nu \mid x \in \Xi_{\mathrm{sym}}(\mathbf{Q}'', \mathbf{r}'')\} < \upsilon'$.
   - **Table 2 inverse-enclosure typo**: Computing $\mathbf{Y}' \supseteq (\mathbf{Q}')^{-1}$ twice rather than $\mathbf{Y}'' \supseteq (\mathbf{Q}'')^{-1}$ yields an enclosure $\mathbf{Y}'$ that need not enclose $(\mathbf{Q}'')^{-1}$ for subsequent sensitivity steps on the second descendant.

3. **Lean counterexamples** (all in [`PPSAlgorithm.lean`](Papers/arxiv_2001_07146/PPSAlgorithm.lean)):
   - `Papers.arxiv_2001_07146.exists_counterexample_do_while_le_eps`: symmetric regular $1 \times 1$ system $[1, 2]\,x = [1, 1]$ with $\epsilon = 1/4$ satisfies `maxWidthSystem Q r = 1 > 1/4`, so `maxWidthSystem Q r ≤ ε` is false.
   - `Papers.arxiv_2001_07146.exists_counterexample_ppsSimple_typo_upsilon_prime`: splitting $[1, 2]\,x = [1, 1]$ into $\mathbf{Q}' = [1, 3/2]$ and $\mathbf{Q}'' = [3/2, 2]$ yields $\upsilon' = 2/3 > 1/2 = \min \Xi_{\mathrm{sym}}(\mathbf{Q}'', \mathbf{r})$.
   - `Papers.arxiv_2001_07146.exists_counterexample_table2_repeated_invEncl`: splitting $\mathbf{Q} = [1, 3]$ into $\mathbf{Q}' = [1, 2]$ and $\mathbf{Q}'' = [2, 3]$ gives exact hull enclosure $\mathbf{Y}' = [[1/2, 1]]$, which does not contain $(3)^{-1} = 1/3$ from $\mathbf{Q}''$, whereas $\mathbf{Y}'' = [[1/3, 1/2]]$ does.

4. **Amended definitions and invariant theorems**: `ppsSimpleStep`, `ppsSimpleRun`, `ppsSimpleRun_invariant`, `ppsModStep`, `ppsModRun`, `ppsModRun_invariant`, and `ilsqPpsRun_sound_for_lsqSolSet` in [`PPSAlgorithm.lean`](Papers/arxiv_2001_07146/PPSAlgorithm.lean) use `ε < maxWidthSystem`, `(Q'', r'', υ'')`, and `invMatrixEncl E descR.1`. (Minor typographical phrasing in lines 1153 and 1736, writing `for (i, j) ≠ (k, l) or (i, j) ≠ (l, k)` in place of `and`, is likewise resolved in `halveSymLeft` and `halveSymRight`.)

---

### 3. Section 4.1: Sign of RHS Derivative Enclosure, Diagonal Derivative Factor, and Symmetric Squeezing

1. **Exact source locations**:
   - Equation `\eqref{IntervalDeriv}`, lines 1429–1435:
     $$\frac{\partial x_\nu(\mathbf{Q}, \mathbf{r})}{\partial q_{kl}} = -\mathbf{y}_{\nu k} \mathbf{x}_l - \mathbf{y}_{\nu l} \mathbf{x}_k, \qquad \frac{\partial \mathbf{x}_\nu(\mathbf{Q}, \mathbf{r})}{\partial r_k} = -\mathbf{y}_{\nu k}.$$
   - Equations `\eqref{QSqueeze}`–`\eqref{rSqueeze}`, lines 1289–1318, which squeeze $\tilde{\mathbf{q}}_{ij}$ entrywise from $\partial x_\nu(\mathbf{Q}, \mathbf{r}) / \partial q_{ij}$ and $\tilde{\mathbf{r}}_i$ from $\partial x_\nu(\mathbf{Q}, \mathbf{r}) / \partial r_i$.
   - Line 1386 (writing $\partial x / \partial q_{kl} = -y_{\nu k} x_l - y_{\nu l} x_k$ without subscript $\nu$ on the left and without distinguishing $k = l$) and line 1395 (writing $\sum_{j=1}^n q_{ij} \frac{\partial x_j}{\partial r_k} + x_l = 1$ with an extra $+ x_l$ term).

2. **Discrepancies**:
   - **Negated RHS derivative enclosure**: Since $x(Q, r) = Q^{-1} r$, the exact partial derivative is $\partial x_\nu / \partial r_k = y_{\nu k}$ (correctly derived on line 1417), not $-y_{\nu k}$. Using $-\mathbf{y}_{\nu k}$ in `\eqref{IntervalDeriv}` excludes the true derivative whenever $0 \notin \mathbf{y}_{\nu k}$ and reverses the monotonicity squeeze endpoint in `\eqref{rSqueeze}`.
   - **Diagonal symmetric derivative factor**: Perturbing a symmetric matrix $Q$ at a single diagonal position $(k, k)$ affects only one entry $q_{kk}$ rather than two off-diagonal entries $(k, l)$ and $(l, k)$, so $\partial x_\nu / \partial q_{kk} = -y_{\nu k} x_k$ rather than $-2 y_{\nu k} x_k$; likewise on the diagonal $k = l$, $-\mathbf{y}_{\nu k} \mathbf{x}_k - \mathbf{y}_{\nu k} \mathbf{x}_k$ fails to enclose $-y_{\nu k} x_k$ when $0 \notin \mathbf{y}_{\nu k} \mathbf{x}_k$.
   - **Unsymmetric matrix squeezing**: Although the text around line 1285 specifies $\tilde{\mathbf{Q}}$ as symmetric, `\eqref{QSqueeze}` states per-entry squeeze rules without pairing $(i, j)$ and $(j, i)$; an asymmetric sound derivative enclosure matrix $D$ can squeeze $\tilde{\mathbf{q}}_{ij}$ and $\tilde{\mathbf{q}}_{ji}$ to opposite endpoints and empty $\Xi_{\mathrm{sym}}(\tilde{\mathbf{Q}}, \tilde{\mathbf{r}})$.

3. **Lean counterexamples** (in [`Sensitivity.lean`](Papers/arxiv_2001_07146/Sensitivity.lean)):
   - `Papers.arxiv_2001_07146.exists_counterexample_neg_rhs_deriv_enclosure`: on the $1 \times 1$ identity system $1 \cdot x_1 = [0, 1]$ with $\mathbf{Y} = [[1, 1]]$, `rhsPartialDeriv Q 0 0 = 1 ∉ [-1, -1]`, and squeezing to the upper endpoint yields $1 \neq 0 = \min \Xi_{\mathrm{sym}}$.
   - `Papers.arxiv_2001_07146.exists_counterexample_diag_sym_deriv_enclosure`: on the $1 \times 1$ point system $1 \cdot x_1 = 1$ with $\mathbf{Y} = [[1, 1]]$ and $\mathbf{X} = [[1, 1]]$, `symMatrixPartialDeriv Q r 0 0 0 = -1`, which is outside the duplicated enclosure $-\mathbf{Y}_{00}\mathbf{X}_0 - \mathbf{Y}_{00}\mathbf{X}_0 = [-2, -2]$.
   - `Papers.arxiv_2001_07146.exists_counterexample_asymmetric_squeeze`: on the regular symmetric $3 \times 3$ block-diagonal system $\mathrm{diag}\!\left(\begin{pmatrix}2 & [-1,1] \\ [-1,1] & 2\end{pmatrix}, 1\right) x = (0, 0, 1)^\top$ at $\nu = 2$, the asymmetric matrix $D$ with $D_{01} = [0, 1]$, $D_{10} = [-1, 0]$, $D_{22} = [-1, -1]$, and $0$ elsewhere soundly encloses both `symMatrixPartialDeriv` and entrywise partial derivatives over all symmetric $M \in \mathbf{A}$ and $v \in \mathbf{b}$, yet entrywise squeezing sets $\tilde{\mathbf{q}}_{01} = [-1, -1]$ and $\tilde{\mathbf{q}}_{10} = [1, 1]$, making `symSolSet` empty.

4. **Amended definitions and theorems** (in [`Sensitivity.lean`](Papers/arxiv_2001_07146/Sensitivity.lean)):
   `hasDerivAt_inv_mulVec_symPerturb_coord`, `hasDerivAt_inv_mulVec_rhs_coord`, `symMatrixPartialDeriv`, `rhsPartialDeriv`, `symDerivMatrixEnclosure` (using $-\mathbf{y}_{\nu k}\mathbf{x}_k$ when $k = l$), `derivRhsEnclosure` (using $+\mathbf{y}_{\nu k}$), `mem_symDerivMatrixEnclosure`, `mem_derivRhsEnclosure`, `squeezeSymMatrix`, `squeezeRhs`, and `isLeast_symSolSet_squeeze`.

---

### 4. Section 4.2, Equation `\eqref{val1}`: Width vs Radius Factor in Matrix Halving

1. **Exact source location**: `SharyMoradi-IntervalLSQ-PPS.tex`, Section 4.2, lines 1565–1570:
   $$\min\{x_\nu \mid x \in \Xi(\hat{\mathbf{Q}}, \mathbf{r})\} - \min\{x_\nu \mid x \in \Xi(\check{\mathbf{Q}}, \mathbf{r})\} = \frac{\partial x_\nu(\acute{Q}, \acute{r})}{\partial q_{kl}} \cdot \mathrm{wid}\,\mathbf{q}_{kl}.$$

2. **Note**: Halving $\mathbf{q}_{kl} = [\underline{\mathbf{q}}_{kl}, \overline{\mathbf{q}}_{kl}]$ into $\check{\mathbf{q}}_{kl} = [\underline{\mathbf{q}}_{kl}, \mathrm{mid}\,\mathbf{q}_{kl}]$ and $\hat{\mathbf{q}}_{kl} = [\mathrm{mid}\,\mathbf{q}_{kl}, \overline{\mathbf{q}}_{kl}]$ shifts the $(k, l)$-coordinate across the two subintervals by $\mathrm{rad}\,\mathbf{q}_{kl} = \frac{1}{2}\mathrm{wid}\,\mathbf{q}_{kl}$, not $\mathrm{wid}\,\mathbf{q}_{kl}$.

3. **Lean counterexample**: `Papers.arxiv_2001_07146.exists_counterexample_val1_wid_multiplier` in [`MeanValueBounds.lean`](Papers/arxiv_2001_07146/MeanValueBounds.lean) examines the regular symmetric $1 \times 1$ system $[1, 3]\,x = [2, 2]$. Here $\min \Xi([2, 3], [2, 2]) - \min \Xi([1, 2], [2, 2]) = 2/3 - 1 = -1/3$, whereas for every $q \in [1, 3]$,
   $$\frac{\partial x_1(q, 2)}{\partial q_{11}} \cdot \mathrm{wid}([1, 3]) = \left(-\frac{2}{q^2}\right) \cdot 2 = -\frac{4}{q^2} \le -\frac{4}{9} < -\frac{1}{3}.$$

4. **Amended theorems**: `Papers.arxiv_2001_07146.isLeast_halveSymRight_sub_halveSymLeft` and `Papers.arxiv_2001_07146.isLeast_halveSymRight_sub_halveSymLeft_wid_div_two` in [`MeanValueBounds.lean`](Papers/arxiv_2001_07146/MeanValueBounds.lean) establish the exact identity with multiplier $\mathrm{rad}\,\mathbf{q}_{kl} = \frac{1}{2}\mathrm{wid}\,\mathbf{q}_{kl}$.

## Source & Attribution

- **Title**: *Solving interval linear least squares problems by PPS-methods*
- **Author(s)**: Sergey P. Shary, Behnam Moradi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2001.07146 (`arXiv:2001.07146`); arXiv math.NA (2020-01-20)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

This directory presents a `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the theoretical results, branch-and-bound PPS algorithms, and numerical test systems of Shary and Moradi (`SharyMoradi-IntervalLSQ-PPS.tex`, `arXiv:2001.07146`, lines 1–2453).

**Exact formalization boundary**:
- All definitions, full-rank criteria (Theorems 1–2), parameter-dependence formalization (Definitions 1–2), extended symmetric least-squares equivalences, corner/RHS extremum theorems (Theorems 3–4), descendant enclosure bounds, symmetric sensitivity derivatives and monotonicity squeezing, Lagrange mean-value and optimal-value difference formulas, list cleaning, and Table 1–2 PPS/`ILSQ-PPS` algorithms are formalized on canonical Mathlib/interval carriers.
- Iterative branch-and-bound execution (`ppsSimpleRun`, `ppsModRun`, `ilsqPpsRun`) is modeled with explicit finite iteration fuel (`fuel : ℕ`) and proved to preserve soundness, monotonicity, and minimizer coverage invariants; asymptotic convergence as $\epsilon \to 0$ and empirical Octave floating-point benchmark runtimes, iteration counts, approximate outer-box tables (Tables 3–4), and graphical plots (Figures 1–4) are outside formal scope.
- In Section 5 (Examples 1–6), each test system is formalized with exact full-rank verification, exact algebraic/rational solution witnesses (including the complete parametric curve and coordinate extrema for Example 1, Bentbib/Rohn overdetermined inclusions for Example 3, Moore–Penrose pseudoinverse and singular-value/spectral-radius bounds for Example 5, and a general $m \times n$ Toft-type full-rank theorem specializing to Example 6).

All paper-specific definitions, lemmas, theorems, and instances reside inside `namespace Papers.arxiv_2001_07146`.

## Section-to-Module Mapping

| Source Section (`SharyMoradi-IntervalLSQ-PPS.tex`) | Lean Module | Key Results & Declarations |
|:--- |:--- |:--- |
| Section 1 (`\S 1.1`–`1.2`): Preliminaries, Theorems 1–2, Definitions 1–2, Extended Symmetric System (`\eqref{SymSys}`–`\eqref{SampleILS}`) | [`IntervalMatrix.lean`](Papers/arxiv_2001_07146/IntervalMatrix.lean) | `IntervalVec`, `IntervalMatrix`, `HasFullRank`, `hasFullRank_of_spectralRadius_abs_pinv_midMatrix_mul_radMatrix_lt_one`, `exists_counterexample_literal_criteria1`, `hasFullRank_of_opNorm_radMatrix_lt_minSingularValue_midMatrix`, `IntervalQuantity`, `AreIndependent`, `AreDependent`, `exists_areDependent_normalEquation_fin_two_one`, `lsqSolSet_eq_normalSolSet`, `lsqSolSet_eq_extendedSolSet`, `sampleILSMatrix` |
| Section 2 & Section 3.1: Beeck–Nickel Theorem 3, Symmetric RHS Corner Theorem 4 (`\eqref{CramerFrac}`), `\eqref{GlOptReform}` | [`CornerExtrema.lean`](Papers/arxiv_2001_07146/CornerExtrema.lean) | `unitedSolSet`, `symSolSet`, `isCompact_unitedSolSet`, `isCompact_symSolSet`, `exists_corner_extrema_unitedSolSet`, `exists_rhs_corner_extrema_symSolSet`, `not_forall_corner_attained_symSolSet`, `symEx_united_vs_sym_benchmark` |
| Section 3.2.1–3.2.3 (`\S 3.2`): Basic Enclosure Methods (`(C1)`–`(C2)`), Symmetric Halving & RHS Splitting Bounds (`\eqref{StartIneq11}`–`\eqref{LastIneq22}`) | [`BasicEnclosure.lean`](Papers/arxiv_2001_07146/BasicEnclosure.lean) | `halveSymLeft`, `halveSymRight`, `splitRhsLeft`, `splitRhsRight`, `BasicEnclosureMethod`, `cramerEnclosureMethod`, `symHullEnclosureMethod`, `halveSym_descendant_bound`, `splitRhs_descendant_bound` |
| Section 4.1: Symmetric & RHS Derivatives, Derivative Enclosures (`\eqref{IntervalDeriv}`), Monotonicity Squeezing (`\eqref{QSqueeze}`–`\eqref{rSqueeze}`) | [`Sensitivity.lean`](Papers/arxiv_2001_07146/Sensitivity.lean) | `symMatrixPartialDeriv`, `rhsPartialDeriv`, `hasDerivAt_inv_mulVec_symPerturb_coord`, `hasDerivAt_inv_mulVec_rhs_coord`, `symDerivMatrixEnclosure`, `derivRhsEnclosure`, `exists_counterexample_neg_rhs_deriv_enclosure`, `exists_counterexample_diag_sym_deriv_enclosure`, `squeezeSymMatrix`, `squeezeRhs`, `isLeast_symSolSet_squeeze`, `exists_counterexample_asymmetric_squeeze` |
| Section 4.2: Lagrange Mean-Value Formulas (`\eqref{Lag1}`–`\eqref{Lag2}`), Optimal-Value Differences (`\eqref{val1}`–`\eqref{val2}`), Derivative Subdivision Scores | [`MeanValueBounds.lean`](Papers/arxiv_2001_07146/MeanValueBounds.lean) | `lagrange_symMatrix_diff`, `lagrange_rhs_diff`, `isLeast_halveSymRight_sub_halveSymLeft`, `exists_counterexample_val1_wid_multiplier`, `isLeast_splitRhsRight_sub_splitRhsLeft`, `SubdivTarget`, `subdivDerivScore`, `applySubdiv_descendant_bound` |
| Sections 3.2.4, 4.3, 4.4: Simplest PPS (Table 1, `\eqref{Triple}`), List Cleaning (`\eqref{UnpromisIneq}`), Modified PPS & `ILSQ-PPS` (Table 2, ) | [`PPSAlgorithm.lean`](Papers/arxiv_2001_07146/PPSAlgorithm.lean) | `PPSSimpleRecord`, `ppsSimpleStep`, `ppsSimpleRun`, `ppsSimpleRun_invariant`, `exists_counterexample_do_while_le_eps`, `exists_counterexample_ppsSimple_typo_upsilon_prime`, `invMatrixEncl`, `PPSModRecord`, `cleanWorklist`, `ppsModStep`, `ppsModRun`, `ppsModRun_invariant`, `exists_counterexample_table2_repeated_invEncl`, `ilsqPpsRun`, `ilsqPpsRun_sound_for_lsqSolSet`, `ilsqPpsRun_symHull_sound` |
| Section 5: Numerical Test Examples 1–6 | [`NumericalTests.lean`](Papers/arxiv_2001_07146/NumericalTests.lean) | `ex1_hasFullRank`, `ex1_lsqSolSet_eq_range`, `ex1_exactMin_coords`, `ex2_hasFullRank`, `ex2_midSol_mem`, `overdeterminedUnitedSolSet_subset_lsqSolSet`, `ex3_hasFullRank`, `ex4_hasFullRank`, `ex4_corner_sol_mem`, `sampleILS_midMatrix_pinv`, `sampleILS_spectralRadius_lt_one`, `sampleILS_singularValue_bounds`, `toftExtendedMatrix_hasFullRank`, `ex6_hasFullRank` |
| Top-level umbrella export | [`../arxiv-2001.07146.lean`](Papers/arxiv_2001_07146/) | Re-exports all seven modules above |

## Foundational Reuse

The formalization builds on standard canonical types and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:
- Real intervals and componentwise interval operations: `PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval` (`NumericalAnalysis.RealInterval`).
- Moore–Penrose pseudoinverse identities: `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` (`pinv_eq_of_hasFullRankReal`, `hasFullRankReal_iff_isUnit_transpose_mul_self`, etc.).
- Linear least squares normal-equation characterization and full-rank singular-value criteria: `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`, `PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching`, `PaperLib.NumericalAnalysis.LinearAlgebra.Splitting`, and `TauCeti.Analysis.InnerProductSpace.SingularValues`.
- Matrix norms, determinants, Cramer's rule, topological compactness, and calculus derivatives from `Mathlib`.
