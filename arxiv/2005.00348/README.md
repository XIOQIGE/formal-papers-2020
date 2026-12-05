# Formalization of *A new mathematical symbol : the termirial* (`arXiv:2005.00348v1`)

This directory contains a Lean 4 formalization of Claude-Alexandre Simonetti's preprint *A new mathematical symbol : the termirial* (`arXiv:2005.00348v1`, compiled source `Termirial_v4.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All definitions, algebraic and binomial identities, inductive proofs, nested-loop complexity bounds, and the grey-square surface-area ratio limit $\lim_{p \to \infty} S_{p-1}/S_p = 4$ in Sections I–III are proved in full; the closing Hausdorff-dimension remark in Section III.B ($D \to 2$ from $2^D = 4$) is formally refuted (proving instead that the limiting similarity, box-counting, and Hausdorff dimensions equal $0$), as detailed in `## Formalization Notes`.

## Formalization Notes

The notes below record one statement refutation and two typographical/algebraic adjustments identified in the compiled LaTeX source `Termirial_v4.tex` of Claude-Alexandre Simonetti, *A new mathematical symbol : the termirial* (`arXiv:2005.00348v1`), together with their Lean 4 proofs, counterexamples, and amended statements in `Papers/arxiv_2005_00348/`.

### 1. Section III.B (Lines 302 and 319): Limiting Hausdorff Dimension $D = 2$ vs. $D = 0$

- **Source location**: `Termirial_v4.tex` (`arXiv:2005.00348v1`), Section III.B (*Pseudo-fractal aspect*), lines 302 and 319.
- **Printed statement**: From the surface-area ratio limit $\lim_{p \to \infty} S_{p-1}/S_p = 4$ (line 317), the preprint states that the Hausdorff dimension $D$ is not constant and converges to $2$ as $p \to \infty$, writing $2^D = 4$ (lines 302 and 319).
- **Note**: At each increment of $p$, the side length of each square is halved ($a_{p-1} = 2a_p$, reducing individual square area by $4 = 2^2$), while the number of grey squares is $N_p = n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \binom{n+p}{n-1}$. Consequently, for all $a \neq 0$, $n \ge 1$, and $p \ge 1$, the surface-area ratio and tile-count ratio satisfy
  $$\frac{S_{p-1}}{S_p} \cdot \frac{N_p}{N_{p-1}} = 4, \qquad \frac{N_p}{N_{p-1}} = \frac{p + n}{p + 1} \xrightarrow[p \to \infty]{} 1.$$
  Defining the step-$p$ similarity dimension by $2^{D_p} = N_p / N_{p-1}$ yields
  $$D_p = \log_2\!\left(\frac{N_p}{N_{p-1}}\right) = 2 - \log_2\!\left(\frac{S_{p-1}}{S_p}\right), \qquad \frac{S_{p-1}}{S_p} = 2^{2 - D_p}$$
  (rather than $2^{D_p}$). Thus $\lim_{p \to \infty} S_{p-1}/S_p = 4$ implies $2 - D_p \to 2$, i.e., $D_p \to 0$ rather than $2$. Moreover, because $N_p = \binom{n+p}{n-1}$ grows polynomially in $p$ while the inverse side length $2^p$ grows exponentially, both the cumulative box-counting ratio $(\log_2 N_p)/p$ and the Hausdorff dimension $\dim_H(s)$ of any subset $s$ covered at stage $p$ by $N_p$ sets of diameter at most $C \cdot 2^{-p}$ equal $0$ (not $2$). The paper's qualitative closing observation that the construction does not yield a constant positive fractal dimension remains consistent with $D = 0$.
- **Lean 4 formalization**:
  - Count-ratio and step similarity dimension refutation: `Papers.arxiv_2005_00348.iteratedTermirial_div_prev`, `Papers.arxiv_2005_00348.tendsto_iteratedTermirial_div_prev`, `Papers.arxiv_2005_00348.prevGreySurfaceArea_div_mul_count_ratio`, `Papers.arxiv_2005_00348.step_similarity_dim_eq_two_sub_logb`, and `Papers.arxiv_2005_00348.tendsto_step_similarity_dim_zero` in [`Papers/arxiv_2005_00348/Applications.lean`](Papers/arxiv_2005_00348/Applications.lean).
  - Box-counting and Hausdorff dimension refutation (with infinite planar witness at $n = 4$): `Papers.arxiv_2005_00348.tendsto_box_dim_zero`, `Papers.arxiv_2005_00348.dimH_eq_zero_of_termirial_cover`, and `Papers.arxiv_2005_00348.termirial_cover_nonempty_witness` in [`Papers/arxiv_2005_00348/Applications.lean`](Papers/arxiv_2005_00348/Applications.lean).

### 2. Section III.B (Lines 309 and 313): Surface-Area Ratio $S_{p-1}/S_p$

- **Source location**: `Termirial_v4.tex` (`arXiv:2005.00348v1`), Section III.B (*Pseudo-fractal aspect*), unnumbered display equations on lines 309 and 313.
- **Printed statement**: Defining $S_p = a^2 \cdot n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = a^2 \cdot \frac{1}{(p+1)!} \prod_{i=0}^p (n+i)$ (line 305) and doubling the side length at order $p - 1$, the source writes
  $$S_{p-1} = 4a^2 \cdot n\overset{(p-1)}{\overset{|}{\scriptstyle{+}}} = 4a^2 \cdot \frac{1}{(1)!} \prod_{i=0}^{p-1} (n+i)$$
  (line 309) and deduces for $p > 0$ that
  $$\frac{S_{p-1}}{S_p} = 4 \cdot \frac{p+n}{p+1} = 4 \cdot \frac{1 + n/p}{1 + 1/p}$$
  (line 313).
- **Note**: In line 309, the denominator factor is printed as $(1)!$ rather than $p!$. When dividing $S_{p-1} = 4a^2 \cdot \frac{1}{p!} \prod_{i=0}^{p-1} (n+i)$ by $S_p = a^2 \cdot \frac{1}{(p+1)!} \prod_{i=0}^p (n+i)$, the common product $\prod_{i=0}^{p-1}(n+i)$ cancels and the remaining factors invert to
  $$\frac{S_{p-1}}{S_p} = 4 \cdot \frac{(p+1)!}{p!} \cdot \frac{1}{n+p} = 4 \cdot \frac{p+1}{p+n} = 4 \cdot \frac{1 + 1/p}{1 + n/p}.$$
  For $a = 1$, $n = 2$, and $p = 1$ (satisfying $a > 0$ and $n, p \in \mathbb{N}^*$), $S_0 = 4 \cdot 2\overset{(0)}{\overset{|}{\scriptstyle{+}}} = 8$ and $S_1 = 1 \cdot 2\overset{(1)}{\overset{|}{\scriptstyle{+}}} = 3$, so $S_0/S_1 = 8/3$, whereas $4 \cdot \frac{1+2}{1+1} = 6$. The subsequent surface-area ratio limit $\lim_{p \to \infty} S_{p-1}/S_p = 4$ (line 317) holds as stated; see Note 1 above for the limiting-dimension inference on lines 302 and 319.
- **Lean 4 formalization**:
  - Counterexample: `Papers.arxiv_2005_00348.erratum_surface_ratio_counterexample` in [`Papers/arxiv_2005_00348/Applications.lean`](Papers/arxiv_2005_00348/Applications.lean).
  - Amended statements: `prevGreySurfaceArea_eq_prod`, `prevGreySurfaceArea_div_greySurfaceArea`, `prevGreySurfaceArea_div_greySurfaceArea_normalized`, and `tendsto_prevGreySurfaceArea_div_greySurfaceArea` in [`Papers/arxiv_2005_00348/Applications.lean`](Papers/arxiv_2005_00348/Applications.lean).

### 3. Section II.A, Equation `(16)` (Line 217): Product Upper Index in Inductive Hypothesis

- **Source location**: `Termirial_v4.tex` (`arXiv:2005.00348v1`), Section II.A (*The $p^{\text{th}}$ termirial*), Equation `(16)` (line 217).
- **Printed statement**: In the inductive proof of Equation `(13)` (line 202), the inductive hypothesis $P(n)$ in Equation `(16)` is printed with upper product index $p$ on the left-hand side:
  $$\sum_{k=1}^n \frac{1}{p!} \prod_{i=0}^p (k+i) = \frac{1}{(p+1)!} \prod_{i=0}^p (n+i).$$
- **Note**: The upper limit of the product inside the sum is printed as $p$ rather than $p - 1$; the base-case and inductive-step lines immediately below (lines 221 and 226) use the intended upper limit $p - 1$. For $n = 1$ and $p = 1$, the printed left-hand side evaluates to $\frac{1}{1!}(1)(2) = 2$ while the right-hand side evaluates to $\frac{1}{2!}(1)(2) = 1$. (For reference on compiled numbering, the unlabeled second line of the base-case display on line 222 compiles as Equation `(17)`, so the inductive conclusion on line 229 compiles as Equation `(18)` and Newton's binomial theorem on line 250 compiles as Equation `(19)`.)
- **Lean 4 formalization**:
  - Counterexample: `Papers.arxiv_2005_00348.erratum_eq_termirielle11_counterexample` in [`Papers/arxiv_2005_00348/Applications.lean`](Papers/arxiv_2005_00348/Applications.lean).
  - Amended statements: `factorial_mul_iteratedTermirial_eq_sum` and `iteratedTermirial_eq_real_sum_prod` in [`Papers/arxiv_2005_00348/Identities.lean`](Papers/arxiv_2005_00348/Identities.lean).

## Source & Attribution

- **Title**: *A new mathematical symbol : the termirial*
- **Author(s)**: Claude-Alexandre Simonetti
- **Copyright**: Copyright © 2020 Claude-Alexandre Simonetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.00348 (`arXiv:2005.00348v1`); DOI: https://doi.org/10.13140/RG.2.2.11756.31363; arXiv math.GM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

All compiled mathematical definitions, algebraic and binomial identities, inductive proofs, nested-loop combinatorial and asymptotic complexity bounds, and grey-square surface-area ratio limits in `Termirial_v4.tex` (`arXiv:2005.00348v1`) are formalized in `namespace Papers.arxiv_2005_00348` on canonical `Mathlib` types (`ℕ`, `ℤ`, `ℚ`, `ℝ`, `Nat.choose`, `Nat.factorial`, `Nat.ascFactorial`, `Nat.multichoose`, `Finset.Icc`, `Asymptotics.IsTheta`, `Filter.Tendsto`, `Real.logb`, `dimH`).

One closing statement discrepancy in Section III.B—the limiting Hausdorff dimension $D = 2$ deduced from $2^D = 4$ (lines 302 and 319), which instead converges to $0$—is formally refuted in Lean 4, and two minor algebraic/typographical discrepancies—the inverted fraction in the finite-order surface-area ratio $S_{p-1}/S_p$ in Section III.B (lines 309 and 313, whose $p \to \infty$ limit remains $4$) and the product upper-index typo in Equation `(16)` in Section II.A (line 217)—are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

| Module / File | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2005_00348/Basic.lean`](Papers/arxiv_2005_00348/Basic.lean) | Section I (I.A–I.E) & Section II.A base | Factorial and binomial reminders; definitions and closed forms for the 1st termirial $n\overset{|}{\scriptstyle{+}} = \binom{n+1}{2}$ (triangular numbers) and 2nd termirial $n\overset{(2)}{\overset{|}{\scriptstyle{+}}} = \binom{n+2}{3}$ (tetrahedral numbers); additive identities for 1st and 2nd termirials (Equations `(5)` and `(11)`); worked examples $\binom{5}{2} = 4\overset{|}{\scriptstyle{+}} = 10$ and $\binom{5}{3} = 10$; general recursive definition of the $p$-th iterated termirial $n\overset{(p)}{\overset{|}{\scriptstyle{+}}}$ for $p \in \{-1\} \cup \mathbb{N}$. |
| [`Papers/arxiv_2005_00348/Identities.lean`](Papers/arxiv_2005_00348/Identities.lean) | Section II (II.A–II.C) & Section I.D | General binomial closed form $n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \binom{n+p}{p+1} = \binom{n+p}{n-1}$, binomial-to-termirial decomposition $\binom{n}{p} = (n-p+1)\overset{(p-1)}{\overset{|}{\scriptstyle{+}}}$, connection to `Nat.multichoose`, rising-factorial product formula $\frac{1}{(p+1)!}\prod_{i=0}^p (n+i)$, recursive rising-factorial sum formula (amending Equation `(16)`), boundary cases $p \in \{-1, 0\}$, Pascal's rule for termirials, and Newton's binomial theorem (Equation `(19)`) $(n+m)\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \sum_{i=-1}^p n\overset{(i)}{\overset{|}{\scriptstyle{+}}} \cdot m\overset{(p-i-1)}{\overset{|}{\scriptstyle{+}}}$. |
| [`Papers/arxiv_2005_00348/Applications.lean`](Papers/arxiv_2005_00348/Applications.lean) | Section III (III.A–III.B) & Formalization notes | Exact cardinality $n\overset{(p-1)}{\overset{|}{\scriptstyle{+}}}$ of $p$ nested loops, numerical evaluation $100\overset{(3)}{\overset{|}{\scriptstyle{+}}} = \binom{103}{4} = 4\,421\,275$, asymptotic complexity $n\overset{(p-1)}{\overset{|}{\scriptstyle{+}}} = \Theta(n^p)$, pseudo-fractal grey-square counts for $n = 4$, corrected surface-area ratio $S_{p-1}/S_p = 4\frac{p+1}{p+n}$, limit $\lim_{p\to\infty} S_{p-1}/S_p = 4$, formal refutation of the limiting Hausdorff dimension $D = 2$ claim (proving count ratio $N_p/N_{p-1} \to 1$, step similarity dimension $D_p = 2 - \log_2(S_{p-1}/S_p) \to 0$, box-counting ratio $(\log_2 N_p)/p \to 0$, and Mathlib `dimH s = 0 ≠ 2` with an infinite planar witness at $n = 4$), and compiling counterexamples for Equation `(16)` and Section III.B line 313. |
