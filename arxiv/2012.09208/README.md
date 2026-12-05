# Implementation of Computation Formulas for Certain Classes of Apostol-Type Polynomials (`arXiv:2012.09208v1`)

Lean 4 formalization of Irem Kucukoglu, *"Implementation of computation formulas for certain classes of Apostol-type polynomials and some properties associated with these polynomials"*, `arXiv:2012.09208v1`.

## Formalization Notes

Source inspected: `Arxiv2020Kucukoglu.tex` (`arXiv:2012.09208v1`, Irem Kucukoglu, *"Implementation of computation formulas for certain classes of Apostol-type polynomials and some properties associated with these polynomials"*).

### 1. Section 1, Displayed Degree-2 Formula for $Q_2(x; \lambda, k)$ (`Arxiv2020Kucukoglu.tex`, lines 244–248, `arXiv:2012.09208v1`)

- **Compiled statement**: In the unnumbered display following Eq. `(1.10)`, the degree-$2$ negative higher-order Simsek polynomial is written as
  $$Q_2(x; \lambda, k) = 2^{-k}(\lambda - 1)^k \lambda^2 x^2 + \bigl(-2^{-k}(\lambda - 1)^k \lambda^2 + 2^{-k+1} k \lambda^3 (\lambda - 1)^{k-1}\bigr) x + 2^{-k} k(k - 1) \lambda^4 (\lambda - 1)^{k-1}.$$
- **Note**: In the $j = 2$ summand of Eq. `(1.10)`, $Y_2^{(-k)}(\lambda) = 2^{-k} 2! \binom{k}{2} \lambda^4 (\lambda - 1)^{k-2} = 2^{-k} k(k - 1) \lambda^4 (\lambda - 1)^{k-2}$ for $k \ge 2$ (as stated on line 223), so the exponent on $(\lambda - 1)$ in the constant term is $k - 2$ rather than $k - 1$. At $(x, \lambda, k) = (0, 3, 2)$ ($\lambda = 3 > 0$, $\lambda \neq 1$, $k = 2 \in \mathbb{N}_0$), $Q_2(0; 3, 2) = \frac{81}{2}$, whereas the printed expression with $(\lambda - 1)^{k-1}$ evaluates to $81$.
- **Lean counterexample and amended statement** (`Papers/arxiv_2012_09208/Preliminaries.lean`):
  - Counterexample: `Papers.arxiv_2012_09208.negHigherSimsekPolyFun_two_printed_counterexample`
  - Amended statement: `Papers.arxiv_2012_09208.negHigherSimsekPolyFun_two`

### 2. Section 2, Theorem 1 (, lines 385–396) and Corollary 1 (, lines 399–406) (`arXiv:2012.09208v1`)

- **Compiled statements**: For $m \in \mathbb{N} \setminus \{0, 1\}$, Theorem 1 states
  $$\binom{x + y}{m} = \frac{\lambda^{4-m}}{(\log \lambda)^2} m(m - 1) A(m - 2) + \frac{2\lambda^{2-m}(\lambda - 1)}{(\log \lambda)^2} m A(m - 1) + \frac{\lambda^{-m}(\lambda - 1)^2}{(\log \lambda)^2} A(m),$$
  and Corollary 1 states the same right-hand side for $\sum_{k=0}^m \binom{m}{k} (x)_k (y)_{m-k}$, where line 394 defines
  $$A(m) = \sum_{k=0}^m \sum_{n=0}^k \sum_{j=0}^{m-k} \binom{m}{k} \binom{-2}{n} \binom{m - k}{j} \frac{n!\, S_1(k, n)\, \mathfrak{D}_j(x; \lambda)\, \mathfrak{D}_{m - k - j}(y; \lambda)}{(\log \lambda)^n}.$$
- **Discrepancies**:
  1. In passing from $(\log(1 + \lambda t))^n / n!$ on line 366 to the Stirling series on line 373 via Eq. `(1.15)`, substituting $t \mapsto \lambda t$ produces $\frac{(\log(1 + \lambda t))^n}{n!} = \sum_{k=n}^\infty \lambda^k S_1(k, n) \frac{t^k}{k!}$; omitting the rescaling factor $\lambda^k$ drops $\lambda^k$ from the summand of $A(m)$ in both Theorem 1 and Corollary 1. At $\lambda = e$ ($\lambda > 0$, $\lambda \neq 1$, $\log \lambda = 1$), $x = 0$, $y = 0$, and $m = 2$, both left-hand sides vanish whereas the unadjusted right-hand side evaluates to $-\frac{8(e - 1)}{e^2} \neq 0$.
  2. On line 378, the left-hand side is $\sum_{m=0}^\infty \binom{x + y}{m} \lambda^m t^m = \sum_{m=0}^\infty m! \binom{x + y}{m} \lambda^m \frac{t^m}{m!}$, while the right-hand side is expanded in $\frac{t^m}{m!}$. Comparing coefficients of $\frac{t^m}{m!}$ and dividing by $\lambda^m$ gives $m! \binom{x + y}{m}$ on the left-hand side, so $\binom{x + y}{m}$ in Theorem 1 carries an additional factor of $(m!)^{-1}$ on the right-hand side (witnessed at $\lambda = e$, $x = 1$, $y = 1$, $m = 2$, where $\binom{2}{2} = 1 \neq 2$). In Corollary 1, multiplying $\binom{x + y}{m}$ by $m!$ via the Chu–Vandermonde identity Eq. `(1.21)` cancels $(m!)^{-1}$, so Corollary 1 holds directly once $\lambda^k$ is included in $A(m)$.
- **Lean counterexamples and amended statements** (`Papers/arxiv_2012_09208/ApostolIdentities.lean`):
  - Counterexamples: `Papers.arxiv_2012_09208.theorem1_unadjusted_counterexample`, `Papers.arxiv_2012_09208.theorem1_factorial_only_counterexample`, `Papers.arxiv_2012_09208.corollary1_unadjusted_counterexample`, and `Papers.arxiv_2012_09208.theorem1_missing_factorial_counterexample`
  - Amended statements: `Papers.arxiv_2012_09208.choose_add_eq_apostolStirlingSumA` (and `Papers.arxiv_2012_09208.factorial_mul_choose_add_eq_apostolStirlingSumA`) for Theorem 1, and `Papers.arxiv_2012_09208.sum_choose_descPochhammer_eq_apostolStirlingSumA` for Corollary 1.

## Source & Attribution

- **Title**: *Implementation of computation formulas for certain classes of Apostol-type polynomials and some properties associated with these polynomials*
- **Author(s)**: Irem Kucukoglu
- **Copyright**: Copyright © 2020 Irem Kucukoglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.09208 (`arXiv:2012.09208v1`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, theorems, corollaries, remarks, computational implementations, and qualitative curve properties from Sections 1–4 of `arXiv:2012.09208v1` are formalized inside `namespace Papers.arxiv_2012_09208` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or unproven conjectures.

Routine real-domain conditions for logarithms and rational denominators ($\lambda > 0$ when $\log \lambda$ appears, $\lambda \neq 1$ when dividing by $\lambda - 1$ or $\log \lambda$) are stated explicitly in theorem signatures. On the open interval $|\lambda - 1| < 1$ ($\lambda \in (0, 2)$), the $\lambda$-Apostol–Daehee generating series extends continuously through $\lambda = 1$ to the classical Daehee generating series ($\mathfrak{D}_n(1) = D_n$), allowing the infinite series representation in Section 2 to hold across all $|\lambda - 1| < 1$ including $\lambda = 1$. Two typographical discrepancies in the source preprint (in the displayed expansion of $Q_2(x; \lambda, k)$ in Section 1 and in Theorem 1 / Corollary 1 of Section 2) are documented in `## Formalization Notes` together with both sharp amended statements and concrete counterexamples.

## Section-to-Module Mapping

| Paper section (`Arxiv2020Kucukoglu.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1: Introduction (lines 112–340) | `Papers/arxiv_2012_09208/Preliminaries.lean` | Falling Pochhammer Stirling expansion and Chu–Vandermonde identity (`chu_vandermonde`); Simsek numbers $Y_n(\lambda)$ and polynomials $Y_n(x; \lambda)$, explicit closed forms, and convergent Taylor series; negative higher-order Simsek numbers $Y_n^{(-k)}(\lambda)$ and polynomials $Q_n(x; \lambda, k)$, low-degree expansions, and Bernstein basis relations (`hasSum_bernsteinPolynomial_div_factorial`, `negHigherSimsekNumber_eq_bernstein`); Cauchy numbers $b_n(0)$, Stirling formula, and generating series $t / \log(t + 1)$; $\lambda$-Apostol–Daehee numbers $\mathfrak{D}_n(\lambda)$ and polynomials $\mathfrak{D}_n(x; \lambda)$, functional equations, recurrence, low-index values $\mathfrak{D}_0, \dots, \mathfrak{D}_3(\lambda)$, and convergent real Taylor series. |
| Section 2: Identities containing Apostol-type numbers and polynomials (lines 341–495) | `Papers/arxiv_2012_09208/ApostolIdentities.lean` | Repaired binomial and Chu–Vandermonde convolution identities for $\binom{x + y}{m}$ and $\sum_{k=0}^m \binom{m}{k}(x)_k(y)_{m-k}$ (`choose_add_eq_apostolStirlingSumA`, `sum_choose_descPochhammer_eq_apostolStirlingSumA`) plus counterexamples at $\lambda = e$; generating factorization (`apostolDaeheeSeries_eq_mul_simsekSeries`), finite-sum computation formulas in terms of Simsek polynomials, Simsek numbers, and Daehee numbers (`apostolDaeheePolyFun_eq_simsekPolyFun_daehee`, `apostolDaeheePolyFun_eq_simsekPolyFun_sum`, `apostolDaeheeNumber_eq_simsekNumber_sum`, `apostolDaeheeNumber_closed_form`, `sum_div_pow_div_sub_one_eq_apostolDaeheeNumber`); infinite series representation $\mathfrak{D}_m(x; \lambda) = \sum_{n=0}^\infty (-1)^n \frac{2^n Q_m(x; \lambda, n)}{n + 1}$ for $|\lambda - 1| < 1$ (`hasSum_negHigherSimsekPolyFun_apostolDaeheePolyFun`, `apostolDaeheePolyFun_eq_tsum_negHigherSimsekPolyFun`). |
| Section 3: Further identities derived from integral formulas and Cauchy numbers (lines 496–568) | `Papers/arxiv_2012_09208/IntegralCauchy.lean` | Definite integral functional equations for $G_{\mathfrak{D}}(t, x; \lambda)$ on $[0, 1]$ and $[0, z]$; unit-interval Cauchy-number convolution identity (`integral_zero_one_apostolDaeheePolyFun`), Choi's normalized coefficients $p_m = b_m(0) / m!$ (`choiCoeff`, `factorial_mul_choiCoeff`), and variable-endpoint integral identity on $[0, z]$ (`integral_zero_apostolDaeheePolyFun`). |
| Section 4: Implementation of computation formulas & Section 5: Conclusion (lines 569–664) | `Papers/arxiv_2012_09208/IntegralCauchy.lean` | Computational definitions `yNumImpl`, `yPolyImpl`, and `dPolyImpl` matching Implementations 1–3 and equivalence proofs (`yNumImpl_eq_simsekNumber`, `yPolyImpl_eq_simsekPolyFun`, `dPolyImpl_eq_apostolDaeheePolyFun`); explicit formulas for $\mathfrak{D}_0, \mathfrak{D}_1, \mathfrak{D}_2, \mathfrak{D}_3(x; \lambda)$; continuity on $\lambda \in [3/2, 7/2]$, exact polynomial degree $n$ and positive leading coefficient for $\lambda > 0$, strict monotonicity of $\mathfrak{D}_1(x; \lambda)$, strict convexity of $\mathfrak{D}_2(x; \lambda)$, and specializations at $\lambda \in \{e, e^2\}$ corresponding to Figures 1–4. |
| Paper umbrella | `Papers/arxiv_2012_09208.lean` | Public re-export of all paper modules. |
