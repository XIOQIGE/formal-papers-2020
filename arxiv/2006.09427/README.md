# Digit Stability Inference for Iterative Methods Using Redundant Number Representation

Lean 4 formalization of the mathematical definitions, error bounds, digit stability inference theorems, conditioning comparisons, and two-dimensional Jacobi benchmark analysis from He Li, Ian McInerney, James J. Davis, and George A. Constantinides, *Digit Stability Inference for Iterative Methods Using Redundant Number Representation* (`arXiv:2006.09427v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of `arXiv:2006.09427v1`.

### 1. Strict Inequality in Lemma 2 at $\|\boldsymbol{G}\|_\infty = 0$

- **Source location**: Section 4, Lemma 2 (lines 411–419 and Equation (6) on line 480 of `main.tex`).
- **Note**: Lemma 2 states that under the standing assumption $\|\boldsymbol{G}\|_\infty < 1$, if consecutive approximants $\boldsymbol{x}^{(k)}$ and $\boldsymbol{x}^{(k+1)}$ share a minimum of $D$ identical MSDs, then
  $$\|\boldsymbol{s}^{(k+1)}\|_\infty < \frac{2\|\boldsymbol{G}\|_\infty}{1 - \|\boldsymbol{G}\|_\infty} r^{-D}.$$
  In the proof (line 471), the inequality $\|\boldsymbol{s}^{(k+1)}\|_\infty \le \|\boldsymbol{G}\|_\infty \|\boldsymbol{s}^{(k)}\|_\infty$ is multiplied into the strict bound $\|\boldsymbol{x}^{(k)} - \boldsymbol{x}^{(k+1)}\|_\infty < 2r^{-D}$. When $\|\boldsymbol{G}\|_\infty = 0$ (i.e. $\boldsymbol{G} = \boldsymbol{0}$, direct solve $\boldsymbol{M} = \boldsymbol{A}, \boldsymbol{N} = \boldsymbol{0}$), both sides equal $0$ and the strict inequality $0 < 0$ does not hold.
- **Lean counterexample**: `Papers.arxiv_2006_09427.counterexample_lemma2_strict_zero_G` in [`Papers/arxiv_2006_09427/JacobiBenchmark.lean`](Papers/arxiv_2006_09427/JacobiBenchmark.lean), taking $\boldsymbol{A} = \boldsymbol{A}_0 = \boldsymbol{I}_2$, $\boldsymbol{M} = \boldsymbol{I}_2$, $\boldsymbol{N} = \boldsymbol{0}$, $\boldsymbol{b} = \boldsymbol{0}$, $r = 2$, $D = 1$, $\boldsymbol{x}^{(0)} = [1/4, 1/4]^T$, and $\boldsymbol{x}^{(1)} = [0, 0]^T$.
- **Amended formalization**:
  - `norm_residue_succ_le_of_agreeing_msds` proves the non-strict inequality $\le$ for all $0 \le \|\boldsymbol{G}\|_\infty < 1$.
  - `norm_residue_succ_lt_of_agreeing_msds` proves the strict inequality $<$ under the additional hypothesis $0 < \|\boldsymbol{G}\|_\infty$.

### 2. Trailing-Digit Precision Bound for Consistency in Lemma 3

- **Source location**: Section 4, Lemma 3 (lines 488–498 and Equation (7) on line 492 of `main.tex`).
- **Note**: Lemma 3 states that if $\|\boldsymbol{s}^{(\hat{k})}\|_\infty < r^{-D}$, then $x_j^*$ is consistent with the $D - 1$ MSDs of $x_j^{(k)}$ for all $k \ge \hat{k}$ and all $j$, i.e., $x_j^* \in \bigl(\sum_{i=1}^{D-1} x_{ji}^{(k)} r^{-i} - r^{-(D-1)},\, \sum_{i=1}^{D-1} x_{ji}^{(k)} r^{-i} + r^{-(D-1)}\bigr)$. When $x_j^{(\hat{k})}$ is a $D$-digit number, its $D$-th digit contributes at most $(r - 1)r^{-D} = r^{-(D-1)} - r^{-D}$, so adding $|s_j^{(\hat{k})}| < r^{-D}$ yields $|x_j^* - \sum_{i=1}^{D-1} x_{ji}^{(\hat{k})} r^{-i}| < r^{-(D-1)}$. However, if $x_j^{(\hat{k})}$ contains $L > D$ signed digits, its tail $\sum_{i=D}^L x_{ji}^{(\hat{k})} r^{-i}$ can approach $r^{-(D-1)}$ arbitrarily closely, allowing $x_j^*$ to exit the $(D-1)$-MSD consistency interval.
- **Lean counterexample**: `Papers.arxiv_2006_09427.counterexample_lemma3_consistency` in [`Papers/arxiv_2006_09427/JacobiBenchmark.lean`](Papers/arxiv_2006_09427/JacobiBenchmark.lean), taking $r = 2$, $D = 3$, $L = 4$, $x_j^{(\hat{k})} = (0, 1, 1, 1)_2 = 7/16$, and $x_j^* = 43/80$: $|7/16 - 43/80| = 1/10 < 1/8 = 2^{-3}$, while the $(D - 1) = 2$ MSD prefix is $(0, 1)_2 = 1/4$ with consistency interval $(0, 1/2) \not\ni 43/80$.
- **Amended formalization**:
  - `consistent_exact_of_norm_residue_lt_of_len_le` proves that when $x_j^{(\hat{k})}$ has word length $L_j \le D$ and $\|\boldsymbol{s}^{(\hat{k})}\|_\infty < r^{-D}$, $x_j^*$ is strictly consistent with the $D - 1$ MSDs of $x_j^{(\hat{k})}$.
  - `stableDigits_consistency_inference` combines this with Theorem 1's exponential residue bound $\|\boldsymbol{s}^{(k)}\|_\infty < r^{-(\psi^{(k)} + 1)}$ (for $\psi^{(k)} \ge 0$) under word lengths $L_k(j) \le \psi^{(k)} + 1$ to certify consistency of $x_j^*$ with the first $\psi^{(k)}$ MSDs of $x_j^{(k)}$.

### 3. Online MSD Freezing Requirement for Permanent Digit Stability in Lemma 3 and Theorem 1

- **Source location**: Section 4, Lemma 3 (lines 488–548, Equations (7)–(9)) and Theorem 1 (lines 553–575 of `main.tex`).
- **Note**: In the maximally redundant signed-digit set $\{-(r - 1), \dots, r - 1\}$, adjacent $(D - 1)$-digit prefixes have consistency intervals overlapping on an open interval of width $r^{-(D-1)}$ (for instance, in radix $2$, $(0, 1)_2$ has consistency interval $(0, 1/2)$ and $(1, 0)_2$ has consistency interval $(1/4, 3/4)$). Consequently, a sequence of stationary iterates whose real values converge to $x_j^*$ inside the overlap can switch between distinct redundant encodings across $k > \hat{k}$ unless the certified MSDs are frozen (as implemented in Section 5, where generation of the first $\psi^{(k)}$ MSDs is skipped).
- **Lean counterexample**: `Papers.arxiv_2006_09427.counterexample_lemma3_stability` in [`Papers/arxiv_2006_09427/JacobiBenchmark.lean`](Papers/arxiv_2006_09427/JacobiBenchmark.lean), constructing a $1 \times 1$ stationary iteration ($\boldsymbol{A} = 1$, $\boldsymbol{M} = 2$, $\boldsymbol{N} = 1$, $\boldsymbol{G} = 1/2$) with $\|\boldsymbol{G}\|_\infty = 1/2 < 1$, $r = 2$, $D = 3$, $x_0^* = 130/256$, $x_0^{(0)} = (0, 1, 1, 0, 0, 1)_2 = 100/256$ ($\|\boldsymbol{s}^{(0)}\|_\infty = 30/256 < 2^{-3}$), and $x_0^{(1)} = (1, 0, 0, 0, -1, -1, 0, -1)_2 = 115/256$, where the first $D - 1 = 2$ MSDs change from $(0, 1)$ to $(1, 0)$.
- **Amended formalization**:
  - `exists_stable_frozen_approximants` proves that when $\|\boldsymbol{s}^{(\hat{k})}\|_\infty < \frac{1}{2} r^{-D}$ and word lengths satisfy $L_{\hat{k}}(j) \le D$, freezing the first $D - 1$ MSDs of $\boldsymbol{x}^{(\hat{k})}$ produces valid redundant representations of all subsequent iterates $\boldsymbol{x}^{(n)}$ ($n > \hat{k}$) of any target precision $L_n(j) \ge D - 1$ whose first $D - 1$ MSDs are permanently stable (`IsVecDigitStable`).
  - `stableDigits_frozen_elision_inference` proves that under Theorem 1's exponential residue bound $\|\boldsymbol{s}^{(k)}\|_\infty < r^{-(\psi^{(k)} + 1)}$ (when $\psi^{(k)} \ge 0$), under the strictly tighter word-length bound $L_k(j) \le \psi^{(k)}$ (distinct from $L_k(j) \le \psi^{(k)} + 1$ in `stableDigits_consistency_inference`), freezing the first $\psi^{(k)}$ MSDs of $\boldsymbol{x}^{(k)}$ yields valid redundant representations of all subsequent iterates $\boldsymbol{x}^{(n)}$ ($n > k$) of any target precision $L_n(j) \ge \psi^{(k)}$ whose first $\psi^{(k)}$ MSDs are permanently stable (`IsVecDigitStable`).

## Source & Attribution

- **Title**: *Digit Stability Inference for Iterative Methods Using Redundant Number Representation*
- **Author(s)**: He Li, Ian McInerney, James J. Davis, George A. Constantinides
- **Copyright**: Copyright © 2020 He Li, Ian McInerney, James J. Davis, George A. Constantinides (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.09427 (`arXiv:2006.09427v1`); DOI: https://doi.org/10.1109/TC.2020.3003529; arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**:
  - Symmetric and maximally redundant radix-$r$ signed-digit sets, fixed-point signed-digit words (`SignedDigitWord`), digit consistency (Definition 2), the representation interval lemma (Lemma 1), the two-word difference bound (Equation (4)), and representation completeness / frozen-prefix extension on $(-1, 1)$ (Sections 2.1, 3, and 4).
  - Stationary iterative method error recurrences via Neumann series on canonical `Matrix.IsMatrixSplitting` splittings (Equations (1)–(3), (5), (8)) and the successive-MSD residue bound (Lemma 2, Equation (6); Section 2.4 and Section 4).
  - Permanent MSD stability (Definition 1), interval disjointness and frozen-prefix stability realization (Lemma 3, Equations (7) and (9)), the main digit stability inference theorem (Theorem 1), the linear hardware recurrence $\psi^{(k)} = D + \lfloor \alpha - (k - \hat{k} + 1)\beta \rfloor - 1$ (Equation (10)), and matrix-conditioning comparisons against the E-method (Sections 4, 5, and 6.1, Table I).
  - The $2 \times 2$ parameterized Jacobi benchmark family $\boldsymbol{A}_m$ (Equation (11)), exact $L^\infty$ operator norm evaluations, specializations at $m = 0, 1, 3$, a joint intended-domain non-vacuity witness, and compiling counterexamples for the boundary conditions documented in `## Formalization Notes` (Sections 5 and 6.2).
- **Out of scope**: Empirical FPGA resource counts (LUTs, flip-flops, memory blocks), clock-frequency measurements, and runtime/cycle-count curves in Section 6.2 (Table II, Figs. 4–5) are experimental hardware evaluation measurements and are not formalized.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2.1, 3, 4 (Def. 2, Lem. 1, Eq. (4)) | [`Papers/arxiv_2006_09427/SignedDigit.lean`](Papers/arxiv_2006_09427/SignedDigit.lean) | `isSymmetricSignedDigit`, `isMaxRedundantDigit`, `SignedDigitWord`, `IsDigitConsistent`, `SignedDigitWord.isDigitConsistent_prefixVal_val`, `SignedDigitWord.abs_val_sub_lt_two_mul_zpow`, `exists_signedDigitWord_approx`, `exists_signedDigitWord_with_prefix` |
| Sections 2.4, 4 (Eqs. (1)–(3), (5)–(6), (8), Lem. 2) | [`Papers/arxiv_2006_09427/StationaryResidue.lean`](Papers/arxiv_2006_09427/StationaryResidue.lean) | `splittingStep_eq_iff_mulVec_eq`, `inv_one_sub_eq_tsum_pow`, `linfty_opNorm_inv_one_sub_le`, `norm_residue_succ_le_mul`, `norm_residue_add_le_pow_mul`, `norm_residue_le_of_step_sub`, `norm_residue_succ_le_of_agreeing_msds`, `norm_residue_succ_lt_of_agreeing_msds` |
| Sections 4, 5, 6.1 (Def. 1, Lem. 3, Thm. 1, Eqs. (7), (9)–(10), Table I) | [`Papers/arxiv_2006_09427/DigitStability.lean`](Papers/arxiv_2006_09427/DigitStability.lean) | `IsScalarDigitStable`, `IsVecDigitStable`, `disjoint_shifted_residue_interval`, `consistent_exact_of_norm_residue_lt_of_len_le`, `exists_stable_frozen_approximants`, `stableDigitCount`, `linearStableDigitCount`, `stableDigitCount_eq_linearStableDigitCount`, `norm_residue_lt_rpow_neg_exponent`, `stableDigits_consistency_inference`, `stableDigits_frozen_elision_inference`, `stableDigitCount_at_kHat_eq_of_eq_inv`, `stableDigitCount_succ_of_eq_inv`, `tendsto_stableDigitCount_atTop` |
| Sections 5, 6.2 (Eq. (11), $m = 1, 3$) | [`Papers/arxiv_2006_09427/JacobiBenchmark.lean`](Papers/arxiv_2006_09427/JacobiBenchmark.lean) | `benchmarkMatrix`, `jacobiMatrix_benchmarkMatrix`, `linfty_opNorm_jacobiMatrix_benchmarkMatrix_eq`, `stableDigitCount_benchmarkMatrix_one`, `linfty_opNorm_jacobiMatrix_benchmarkMatrix_three`, `exists_nonvacuous_jacobi_digit_stability_witness` |
