# Formulas for Sums of Powers of Integers and Their Reciprocals (`arXiv:2006.01132v1`)

Lean 4 formalization of Levent Kargın, Ayhan Dil, and Mümün Can, *"Formulas for sums of powers of integers and their reciprocals"* (`arXiv:2006.01132v1`).

## Formalization Notes

The notes below record two typographical index discrepancies in the compiled LaTeX source `main.tex` (`arXiv:2006.01132v1`) of Levent Kargın, Ayhan Dil, and Mümün Can, *"Formulas for sums of powers of integers and their reciprocals"*, together with their compiling counterexamples and amended theorems in [Papers/arxiv_2006_01132/Errata.lean](Papers/arxiv_2006_01132/Errata.lean).

### 1. Lower Summation Index in the Poly-Bernoulli Exponential Generating Series

- **Source location**: `main.tex` (`arXiv:2006.01132v1`), Section 1, Equation (6), lines 176–178.
- **Note**: The compiled source prints the defining exponential generating series of the poly-Bernoulli numbers $B_k^{(p)}$ as
  $$\sum_{k=1}^{\infty} B_k^{(p)} \frac{t^k}{k!} = \frac{\mathrm{Li}_p(1 - e^{-t})}{1 - e^{-t}},$$
  beginning the summation at $k = 1$ rather than $k = 0$ and thereby omitting the constant term $B_0^{(p)} \frac{t^0}{0!} = 1$. In Section 2.1 (lines 254–270 of `main.tex`), the authors correctly include the $k = 0$ term when equating coefficients of $t^n$.
- **Counterexamples**:
  - `Papers.arxiv_2006_01132.erratum_pb_formal_counterexample`: in $\mathbb{Q}\llbracket X \rrbracket$, for every integer order $p \in \mathbb{Z}$, multiplying the $1$-indexed series $\sum_{k=1}^\infty B_k^{(p)} \frac{X^k}{k!}$ by $1 - e^{-X}$ produces linear coefficient $0$, whereas $\mathrm{Li}_p(1 - e^{-X})$ has linear coefficient $1$.
  - `Papers.arxiv_2006_01132.erratum_pb_real_counterexample`: at $p = 0$ and $t = 1$ (where $B_k^{(0)} = 1$ for all $k \ge 0$ and $|1 - e^{-1}| < 1$), the $1$-indexed series $\sum_{k=1}^\infty B_k^{(0)} \frac{1^k}{k!}$ converges to $e - 1$, whereas $\frac{\mathrm{Li}_0(1 - e^{-1})}{1 - e^{-1}} = e$.
- **Amended statements**:
  - `Papers.arxiv_2006_01132.erratum_pb_repaired_formal`: in $\mathbb{Q}\llbracket X \rrbracket$, for every $p \in \mathbb{Z}$,
    $$\mathrm{Li}_p(1 - e^{-X}) = (1 - e^{-X}) \sum_{k=0}^{\infty} B_k^{(p)} \frac{X^k}{k!}.$$
  - `Papers.arxiv_2006_01132.erratum_pb_repaired_real_mul` and `Papers.arxiv_2006_01132.erratum_pb_repaired_real`: for every $p \in \mathbb{Z}$ and $|t| < \log 2$, the $0$-indexed series $\sum_{k=0}^\infty B_k^{(p)} \frac{t^k}{k!}$ satisfies $\sum_{k=0}^\infty (1 - e^{-t}) B_k^{(p)} \frac{t^k}{k!} = \mathrm{Li}_p(1 - e^{-t})$, and for $0 < |t| < \log 2$ it converges to $\frac{\mathrm{Li}_p(1 - e^{-t})}{1 - e^{-t}}$.

### 2. Binomial Lower Index in Gould's Second Power-Sum Formula

- **Source location**: `main.tex` (`arXiv:2006.01132v1`), Section 1, lines 96–101.
- **Note**: In recalling Gould's explicit power-sum identities for integers $p > 0$, the second equality of the unnumbered display in Section 1 is printed as
  $$\sum_{k=1}^{n} k^p = \sum_{j=0}^{p} (-1)^{p+j} j!\, \genfrac{\{}{\}}{0pt}{}{p}{j} \binom{n+j}{j},$$
  with $\binom{n+j}{j}$ in place of $\binom{n+j}{j+1}$. (Note that for $p > 0$, the $j = 0$ summand vanishes since $\genfrac{\{}{\}}{0pt}{}{p}{0} = 0$, while for $j \ge 1$ the lower argument must be $j + 1$.)
- **Counterexample**:
  - `Papers.arxiv_2006_01132.erratum_gould_second_counterexample`: at $p = 1$ and $n = 1$ (satisfying all standing assumptions $p > 0, n \ge 1$ of Section 1), the left-hand side is $\sum_{k=1}^1 k^1 = 1$, while the printed right-hand side evaluates to $\sum_{j=0}^1 (-1)^{1+j} j!\, \genfrac{\{}{\}}{0pt}{}{1}{j} \binom{1+j}{j} = 0 + (-1)^2 \cdot 1! \cdot 1 \cdot \binom{2}{1} = 2$.
- **Formalized statement**:
  - `Papers.arxiv_2006_01132.erratum_gould_second_repaired` (over $\mathbb{Z}$) and `Papers.arxiv_2006_01132.erratum_gould_second_repaired_ring` (over any ring $R$): for all $n \in \mathbb{N}$ and all $p > 0$,
    $$\sum_{k=1}^{n} k^p = \sum_{j=0}^{p} (-1)^{p+j} j!\, \genfrac{\{}{\}}{0pt}{}{p}{j} \binom{n+j}{j+1}.$$

## Source & Attribution

- **Title**: *Formulas for sums of powers of integers and their reciprocals*
- **Author(s)**: Levent Kargın, Ayhan Dil, Mümün Can
- **Copyright**: Copyright © 2020 Levent Kargın, Ayhan Dil, Mümün Can (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.01132 (`arXiv:2006.01132v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, theorems, corollaries, and proofs in the compiled source `main.tex` (`arXiv:2006.01132v1`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms. All paper-specific declarations reside in `namespace Papers.arxiv_2006_01132`.

Two typographical index discrepancies present in the compiled source text of `arXiv:2006.01132v1` (the lower summation index in Equation (6) and the binomial lower argument in Gould's second power-sum identity) are documented with compiling counterexamples and amended statements in `## Formalization Notes` and [Papers/arxiv_2006_01132/Errata.lean](Papers/arxiv_2006_01132/Errata.lean).

## Overview of Mathematical Results

1. **Generalized Harmonic Numbers and Poly-Bernoulli Numbers (Theorem 1)**:
   For every integer $p \in \mathbb{Z}$ and non-negative integer $n \in \mathbb{N}$, the generalized harmonic number $H_{n+1}^{(p)} = \sum_{k=1}^{n+1} \frac{1}{k^p}$ satisfies
   $$H_{n+1}^{(p)} = \frac{1}{n!} \sum_{j=0}^{n} \genfrac{[}{]}{0pt}{}{n+1}{j+1} B_j^{(p)},$$
   where $\genfrac{[}{]}{0pt}{}{n+1}{j+1}$ denotes the unsigned Stirling number of the first kind and $B_j^{(p)}$ denotes Kaneko's poly-Bernoulli number of integer order $p$. At $p = 1$, $B_k^{(1)} = (-1)^k B_k$, recovering Equation (4) (the Cheon–El-Mikkawy formula for classical harmonic numbers $H_{n+1}$).
2. **Non-Alternating Stirling Power-Sum Formula (Corollary 2)**:
   For all non-negative integers $n, p \in \mathbb{N}$,
   $$\sum_{k=1}^{n} k^p = \sum_{j=0}^{p} j!\, \genfrac{\{}{\}}{0pt}{}{p+1}{j+1} \binom{n}{j+1},$$
   proved by substituting the Arakawa–Kaneko formula for $B_k^{(-p)}$ into the $p \mapsto -p$ specialization of Theorem 1 (Equation (5)) and evaluating the resulting inner sum via the Nyul–Rácz Stirling–Lah identity.
3. **Alternating Stirling Power-Sum Formula (Theorem 3)**:
   For all positive integers $n$ and $p$ (and indeed for all $n \ge 0$ and $p \ge 1$),
   $$\sum_{k=1}^{n} k^p = \sum_{j=0}^{p} (-1)^{p+j} j!\, \genfrac{\{}{\}}{0pt}{}{p+1}{j+1} \binom{n+j+1}{j+1},$$
   proved via the ordinary generating function $\sum_{n=0}^{\infty} \bigl(\sum_{k=1}^n k^p\bigr) X^n = \frac{\mathrm{Li}_{-p}(X)}{1 - X}$ (Equation (7)) and Wood's representation of negative-order polylogarithms $\mathrm{Li}_{-p}$.

## Module Organization

| Module | Source correspondence (`main.tex`) | Key declarations (`Papers.arxiv_2006_01132`) |
|:--- |:--- |:--- |
| [GeneralizedHarmonic.lean](Papers/arxiv_2006_01132/GeneralizedHarmonic.lean) | Section 1 (Equations (3)–(5), Theorem 1) and Section 2.1 (Equation (7), Stirling transform) | `genHarmonicRat`, `genHarmonicSeries`, `one_sub_X_mul_genHarmonicSeries`, `polylogReal`, `hasSum_genHarmonic_mul_pow`, `intPolyBernoulli_eq_sum_stirlingSecond_genHarmonic`, `stirling_transform_iff`, `genHarmonicRat_succ_eq`, `genHarmonic_succ_eq`, `genHarmonic_succ_eq_field`, `intPolyBernoulli_one_eq_neg_one_pow_mul_bernoulli`, `harmonic_succ_eq`, `genHarmonic_succ_witness`, `harmonic_succ_witness` |
| [PowerSums.lean](Papers/arxiv_2006_01132/PowerSums.lean) | Section 1 (Faulhaber and Gould formulas, Corollary 2, Theorem 3), Section 2.2 (Arakawa–Kaneko, Nyul–Rácz), and Section 2.3 (Wood's $\mathrm{Li}_{-p}$ formula) | `arakawa_kaneko_polyBernoulli_neg`, `nyul_racz_factorial_mul_sum_stirling`, `nyul_racz_sum_stirling`, `sum_Icc_succ_pow_eq_double_sum`, `sum_Icc_pow_eq_sum_stirlingSecond`, `sum_Icc_pow_eq_sum_stirlingSecond_semiring`, `one_sub_X_mul_sum_pow_series`, `polylogSeries_neg_nat_eq`, `polylogReal_neg_nat_eq`, `sum_Icc_pow_eq_sum_alternating_stirlingSecond`, `sum_Icc_zpow_eq_sum_alternating_stirlingSecond`, `sum_Icc_pow_eq_sum_alternating_stirlingSecond_ring`, `faulhaber_sum_pow`, `gould_sum_pow_first`, `corollary_cor_witness`, `theorem_teo2_witness` |
| [Errata.lean](Papers/arxiv_2006_01132/Errata.lean) | Section 1, lines 96–101 (Gould's second formula) and Section 1, Equation (6), lines 176–178 | `erratum_pb_formal_counterexample`, `erratum_pb_real_counterexample`, `erratum_pb_repaired_formal`, `erratum_pb_repaired_real_mul`, `erratum_pb_repaired_real`, `erratum_gould_second_counterexample`, `erratum_gould_second_repaired`, `erratum_gould_second_repaired_ring` |
