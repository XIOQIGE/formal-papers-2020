# On Natural Densities of Sets of Some Type Integers (`arXiv:2011.13617`)

## Source & Attribution

- **Title**: *On natural densities of sets of some type integers*
- **Author(s)**: Dmitry I. Khomovsky
- **Source**: https://arxiv.org/abs/2011.13617
- **Source Paper License**: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/)
- **Copyright**: Copyright © 2020 Dmitry I. Khomovsky (retained under CC-BY-4.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source Paper Attribution

Adapted (AI-generated Lean 4 formalization) from:

- **Author:** Dmitry I. Khomovsky
- **Title:** *On natural densities of sets of some type integers*
- **Source:** `arXiv:2011.13617v1` (2020), <https://arxiv.org/abs/2011.13617>
- **Copyright:** Copyright (c) 2020 the author(s)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Modifications:** Mathematical definitions, theorems, proof steps, examples, and shared-carrier counterexamples for intermediate display discrepancies have been translated and formalized in Lean 4; no endorsement by the original authors is implied.

## Overview

This directory contains a complete, self-contained Lean 4 formalization of Dmitry I. Khomovsky's paper *On natural densities of sets of some type integers* (`arXiv:2011.13617v1`). Every theorem, corollary, proof step, remark, and worked example in `main.tex` (Equations (1)–(23)) is formalized in its full mathematical generality using `Mathlib` and `PaperLib` analytic number theory infrastructure (multiplicative arithmetic functions, Wintner's mean-value theorem, Euler products, `riemannZeta`, and `ProbabilityTheory.HasAsymptoticDensity`) under standard Lean axioms with zero megatheorems.

## Module Structure

- `Papers/arxiv_2011_13617/Defs.lean` — Core prime-exponent additive functions (`primeExponentSum`, `exponentSum`, `renyiTuranDelta`), indicator and counting functions (`exponentIndicator`, `countExponentSet`, `countZeroPrimeExponentSum`), ordered interval unions (`intervalUnion`, `IsOrderedIntervalSeq`, together with unconditional concrete witnesses `isOrderedIntervalSeq_one_one` and `isOrderedIntervalSeq_two_intervals`), and Dirichlet generating series (`dirichletGenTerm`, `dirichletGenSeries`).
- `Papers/arxiv_2011_13617/Section1.lean` — Section 1 (`main.tex:70-92`): Theorem 2 (Euler product for absolutely convergent multiplicative series), Corollary 1 (Dirichlet-series Euler product for $z^{g(n)} / n^s$), Theorem 1 (Rényi–Turán level-set natural densities $d_k$ for $\Delta(u) = \sum (\alpha_i - 1)$ and generating function identity on $|z| < 2$), and the squarefree specialization $d_0 = \prod_p (1 - 1/p^2) = 6 / \pi^2$.
- `Papers/arxiv_2011_13617/Section2Main.lean` — Section 2 main results (`main.tex:93-120, 134-148`): Theorem 4 (Eq. (15), natural density of $\{n \ge 1 \mid \sum_{p \mid n} h(v_p(n), p) = 0\}$ for arbitrary $h : \mathbb{N} \times \mathbb{N} \to \{0, 1\}$, covering both convergent and divergent Euler products), Theorem 3 (Eq. (4), natural density $Q(x; \bigcup_{j=1}^n [a_j, b_j]) / x$ as a telescoping Euler product), Eq. (8), Eq. (7) mean-value Euler product, and repaired Dirichlet-series factorizations Eqs. (6) and (16).
- `Papers/arxiv_2011_13617/Section2GeneratingSeries.lean` — Level-set natural densities $d_k$ (`exponentSetLevelDensity`), unconditional existence of $d_k$ for every $I \subseteq \mathbb{N}$ and $k \in \mathbb{N}$ (`tendsto_count_exponentSum_eq_div`, `hasAsymptoticDensity_exponentSum_eq`), Eqs. (8)–(9) (`exponentSetLevelDensity_zero_eq_tprod`, `tendsto_countExponentSet_div_eq_levelDensity_zero`), and the complete three-way generating-series identity Eq. (7) (`eq7_triple_identity_of_one_mem`, `eq7_triple_identity_of_norm_lt_one`).
- `Papers/arxiv_2011_13617/Section2Examples.lean` — All five worked examples of Theorem 3 in Eqs. (10)–(14) (`main.tex:122-131`, including $(k+1)$-free numbers, infinite-tail exponent unions, arithmetic-progression exponents $\ell j + 1$, and exponentially odd numbers OEIS A065463) and all three worked examples of Theorem 4 in Examples 1–3, Eqs. (18)–(23) (`main.tex:151-179`).
- `Papers/arxiv_2011_13617/Counterexamples.lean` — Compiled shared-carrier counterexample theorems refuting the literal unexponentiated factor $(1 - 1/p)$ in proof displays Eqs. (6) and (16) and the unrestricted boundary evaluation $z = 1$ when $1 \notin I$ in proof display Eq. (7).

## TeX-to-Lean Correspondence Map

| Paper Location (`main.tex`) | Mathematical Statement / Object | Lean 4 Declaration(s) (`Papers.arxiv_2011_13617`) |
| :--- | :--- | :--- |
| `main.tex:72-79`, Theorem 1, Eq. (1) | Rényi–Turán function $\Delta(u)$, existence of natural densities $d_k$ of $\{y \ge 1 \mid \Delta(y) = k\}$, and $\sum_{k=0}^\infty d_k z^k = \prod_p (1 - 1/p)(1 + 1/(p - z))$ for $\|z\| < 2$ | `renyiTuranDelta`, `renyiTuranDensity`, `hasAsymptoticDensity_renyiTuranDelta`, `tendsto_count_renyiTuranDelta_div`, `tsum_renyiTuranDensity_mul_pow_eq_tprod`, `exists_hasSum_and_hasProd_renyiTuranDensity`, `renyiTuran_theorem` |
| `main.tex:80` | Remark at $z = 0$: $\Delta(u) = 0 \iff u$ is squarefree, and $d_0 = \prod_p (1 - 1/p^2) = 6 / \pi^2$ | `renyiTuranDelta_eq_zero_iff_squarefree`, `renyiTuranDensity_zero_eq_tprod`, `renyiTuranDensity_zero_eq_six_div_pi_sq` |
| `main.tex:84-87`, Theorem 2, Eq. (2) | Multiplicative Euler product $\sum_{n=1}^\infty f(n) = \prod_p (1 + \sum_{i=1}^\infty f(p^i))$ under absolute convergence | `hasProd_one_add_tsum_prime_pow`, `tsum_eq_tprod_one_add_tsum_prime_pow` |
| `main.tex:88-91`, Corollary 1, Eq. (3) | $\sum_{n=1}^\infty z^{g(n)} / n^s = \prod_p (1 + \sum_{i=1}^\infty z^{h(i)} / (p^s)^i)$ for $g(u) = \sum h(\alpha_i)$ | `exponentSum`, `dirichletGenTerm`, `dirichletGenSeries`, `hasProd_dirichletGenTerm`, `dirichletGenSeries_eq_tprod`, `corollary1_dirichletGenSeries_eq_tprod` |
| `main.tex:63-66, 97-101`, Abstract & Theorem 3, Eq. (4) | $\lim_{x \to \infty} Q(x; \bigcup_{j=1}^n [a_j, b_j]) / x = \prod_p \sum_{i=0}^n (1/p^{a_i} - 1/p^{b_i+1})$ | `intervalUnion`, `IsOrderedIntervalSeq`, `countExponentSet`, `exists_hasProd_and_tendsto_countExponentSet_intervalUnion_div`, `tendsto_countExponentSet_intervalUnion_div`, `hasAsymptoticDensity_intervalUnion` |
| `main.tex:104-110`, Eqs. (5)–(6) | $\delta(s, z)$ definition and repaired $\zeta(s)$ factorization with $(1 - 1/p^s)$ | `dirichletGenSeries_def`, `dirichletGenSeries_exponentIndicator_eq_riemannZeta_mul_tprod`, `counterexample_eq_T2_unexponentiated_factor` |
| `main.tex:113-116`, Eq. (7) | Existence of level densities $d_k$ of $\{y \ge 1 \mid g(y) = k\}$ and three-way mean / generating-series / Euler-product identity | `exponentSetLevelDensity`, `tendsto_count_exponentSum_eq_div`, `hasAsymptoticDensity_exponentSum_eq`, `tendsto_mean_zpow_exponentSum_exponentIndicator`, `eq7_triple_identity_of_one_mem`, `eq7_triple_identity_of_norm_lt_one`, `counterexample_eq7_generating_series_at_one` |
| `main.tex:117-119`, Eqs. (8)–(9) | Telescoping Euler factor for $d_0$ and $\lim_{x \to \infty} Q(x; I)/x = d_0$ | `one_sub_inv_mul_one_add_tsum_intervalUnion`, `primeExponentEulerFactor_intervalUnion`, `exponentSetLevelDensity_zero_eq_tprod`, `tendsto_countExponentSet_div_eq_levelDensity_zero` |
| `main.tex:123`, Eq. (10) | $\lim_{x \to \infty} Q(x; [1, k]) / x = \prod_p (1 - 1/p^{k+1}) = 1/\zeta(k+1)$ | `tendsto_countExponentSet_Icc_one` |
| `main.tex:124`, Eq. (11) | $\lim_{x \to \infty} Q(x; [1, 1] \cup [k, \infty)) / x = \prod_p (1 - 1/p^2 + 1/p^k)$ | `tendsto_countExponentSet_singleton_one_union_Ici` |
| `main.tex:125`, Eq. (12) | $\lim_{x \to \infty} Q(x; [1, k-1] \cup [k+1, \infty)) / x = \prod_p (1 - 1/p^k + 1/p^{k+1})$ | `tendsto_countExponentSet_Icc_union_Ici_compl_singleton` |
| `main.tex:126-127, 131`, Eq. (13) | Exponentially odd numbers (OEIS A065463): $\lim_{x \to \infty} Q(x; \bigcup_{j=0}^\infty [2j+1, 2j+1]) / x = \prod_p (1 - 1/(p(p+1)))$ | `iUnion_two_mul_add_one_eq_odd`, `tendsto_countExponentSet_exponentiallyOdd`, `hasAsymptoticDensity_exponentiallyOdd` |
| `main.tex:129`, Eq. (14) | $\lim_{x \to \infty} Q(x; \bigcup_{j=0}^\infty [\ell j+1, \ell j+1]) / x = \prod_p (1 - (p^{\ell-1}-1)/(p(p^\ell-1)))$ for $\ell \ge 1$ | `tendsto_countExponentSet_arithProgOne` |
| `main.tex:135-139`, Theorem 4, Eq. (15) | $\lim_{x \to \infty} Q(x; h) / x = \prod_p (1 - \frac{p-1}{p} \sum_{i=1}^\infty h(i, p)/p^i)$ for arbitrary $h : \mathbb{Z}_+ \times \mathbb{P} \to \{0, 1\}$ | `primeExponentSum`, `countZeroPrimeExponentSum`, `primeExponentEulerFactor`, `exists_hasProd_and_tendsto_countZeroPrimeExponentSum_div`, `tendsto_countZeroPrimeExponentSum_div`, `theorem4_tendsto_count_eq_zero_div`, `hasAsymptoticDensity_primeExponentSum_zero` |
| `main.tex:142-147`, Eqs. (16)–(17) | Repaired $\delta(s, z)$ factorization with $(1 - 1/p^s)$, $z \to 0$ limit $z^{h(i, p)} \to 1 - h(i, p)$, and local factor identity | `dirichletGenSeries_primeExponentSum_eq_riemannZeta_mul_tprod`, `tendsto_zpow_primeExponent_nhds_zero`, `primeExponentEulerFactor_eq_one_sub_inv_mul`, `counterexample_eq_P1_unexponentiated_factor` |
| `main.tex:151-160`, Example 1, Eqs. (18)–(19) | $k$th-power-free integers coprime to $q\#$: density $\frac{\prod_{p \le q} (1 - 1/p)}{\zeta(k) \prod_{p \le q} (1 - 1/p^k)}$ | `kFreeCoprimePrimorialH`, `primeExponentSum_kFreeCoprimePrimorialH_eq_zero_iff`, `tendsto_example1_kFreeCoprimePrimorial` |
| `main.tex:161-171`, Example 2, Eqs. (20)–(21) | $k$th-power-free integers coprime to $S$: density $\frac{1}{\zeta(k)} \prod_{q \in S} \frac{q^k - q^{k-1}}{q^k - 1}$ | `kFreeCoprimeFinsetH`, `primeExponentSum_kFreeCoprimeFinsetH_eq_zero_iff`, `tendsto_example2_kFreeCoprimeFinset` |
| `main.tex:172-179`, Example 3, Eqs. (22)–(23) | Single-prime unrestricted density $\rho_p = \frac{1}{\zeta(k)} \frac{p^k}{p^k - 1}$ and at-most-one-heavy-prime density $\rho = \frac{1}{\zeta(k)} (1 + \sum_p \frac{1}{p^k - 1})$ | `kFreeExceptPrimeH`, `rhoPrime`, `tendsto_example3_rhoPrime`, `IsAtMostOnePowerGe`, `isAtMostOnePowerGe_iff_exists`, `countAtMostOnePowerGe`, `summable_one_div_prime_pow_and_sub_one`, `tendsto_example3_atMostOnePowerGe`, `hasAsymptoticDensity_atMostOnePowerGe` |

## Formalization Notes

### Unexponentiated Euler Factor in Proof Displays Eqs. (6) and (16) (`main.tex:109`, `main.tex:143`)

In the proof of Theorem 3 (`main.tex:109`, Eq. (6)) and the proof of Theorem 4 (`main.tex:143`, Eq. (16)), factoring $\zeta(s) = \prod_p (1 - 1/p^s)^{-1}$ out of the Dirichlet series $\delta(s, z) = \sum_{n=1}^\infty z^{g(n)} / n^s$ is written with the unexponentiated factor $(1 - 1/p)$ instead of $(1 - 1/p^s)$:
$$\delta(s, z) = \zeta(s) \prod_p \left(1 - \frac{1}{p}\right)\left(1 + \sum_{i=1}^\infty \frac{z^{h(i, p)}}{(p^s)^i}\right).$$
For $\mathrm{Re}(s) > 1$, the factor $(1 - 1/p)$ causes the infinite product on the right-hand side to diverge to $0$: for instance, at $s = 2$, $z = 1$, and $h \equiv 0$ (or $I = [1, 1]$ in Eq. (6)), $\delta(2, 1) = \zeta(2) \ne 0$, while $\prod_p (1 - 1/p)(1 + \sum_{i=1}^\infty 1/p^{2i}) = \prod_p (1 - 1/(p + 1)) = 0$. Replacing $(1 - 1/p)$ with $(1 - 1/p^s)$ restores exact equality (and coincides with $(1 - 1/p)$ after passing to the residue at $s = 1$, so the statements of Theorem 3 and Theorem 4 themselves hold verbatim).

- **Repaired theorems (`Section2Main.lean`):** `dirichletGenSeries_exponentIndicator_eq_riemannZeta_mul_tprod` (Eq. (6)) and `dirichletGenSeries_primeExponentSum_eq_riemannZeta_mul_tprod` (Eq. (16)).
- **Shared-carrier counterexamples (`Counterexamples.lean`):** `counterexample_eq_T2_unexponentiated_factor` and `counterexample_eq_P1_unexponentiated_factor`.

### Boundary Behavior of Generating Series Eq. (7) at $z = 1$ When $1 \notin I$ (`main.tex:114`)

In the proof of Theorem 3, `main.tex:98` assumes $0 < a_1 \le b_1 < a_2 \le \dots \le b_n$, and `main.tex:114` (Eq. (7)) states the three-way identity
$$\lim_{m \to \infty} \frac{1}{m} \sum_{n=1}^m z^{g(n)} = \sum_{k=0}^\infty d_k z^k = \prod_p \left(1 - \frac{1}{p}\right)\left(1 + \sum_{i \in I} \frac{1}{p^i} + \sum_{i \notin I} \frac{z}{p^i}\right), \quad |z| \le 1.$$
When $1 \in I$ (i.e., $a_1 = 1$), all three expressions agree on the entire closed unit disk $\|z\| \le 1$. When $a_1 \ge 2$ (so $1 \notin I$, e.g. $n = 1, a_1 = b_1 = 2$, giving $I = \{2\}$), every level set $\{y \ge 1 \mid g(y) = k\}$ has natural density $d_k = 0$ (`exponentSetLevelDensity_of_one_notMem`). On the open disk $\|z\| < 1$ (including $z = 0$, which is the evaluation used to deduce Eqs. (8)–(9) and Theorem 3), all three expressions still agree and equal $0$. At the boundary point $z = 1$, however, $\sum_{k=0}^\infty d_k \cdot 1^k = 0$ while $\lim_{m \to \infty} \frac{1}{m} \sum_{n=1}^m 1^{g(n)} = 1$ and the Euler product equals $1$ (mass escapes to $g(n) \to \infty$ along integers with $\omega(n) \sim \log \log n$).

- **Repaired theorems (`Section2GeneratingSeries.lean`):** `eq7_triple_identity_of_one_mem` (valid for $1 \in I$ and all $\|z\| \le 1$) and `eq7_triple_identity_of_norm_lt_one` (valid for all $I = \bigcup_{j=1}^n [a_j, b_j]$ and all $\|z\| < 1$).
- **Shared-carrier counterexamples (`Counterexamples.lean`):** `counterexample_eq7_generating_series_at_one` and `counterexample_eq7_any_level_density_at_one`.

### Standard Parameter Domains in Examples (`main.tex:123-129`, `main.tex:151-179`)

In the worked examples of Section 2, standard parameter conditions ensuring non-degenerate intervals and convergent zeta/Euler factors are made explicit in Lean binders:

- **Eq. (10) (`main.tex:123`, `tendsto_countExponentSet_Icc_one`):** $1 \le k$, so that $[1, k]$ is nonempty and $\zeta(k + 1)$ is evaluated at $k + 1 \ge 2$.
- **Eqs. (11)–(14) (`main.tex:124-129`, `tendsto_countExponentSet_singleton_one_union_Ici`, `tendsto_countExponentSet_Icc_union_Ici_compl_singleton`, `tendsto_countExponentSet_exponentiallyOdd`, `tendsto_countExponentSet_arithProgOne`):** $2 \le k$ in Eq. (11) (so that $[1, 1]$ and $[k, \infty)$ are disjoint), $1 \le k$ in Eq. (12), and $1 \le \ell$ in Eq. (14) (matching $\ell \in \mathbb{Z}_+$ in `main.tex:129`, with Eq. (13) proved as the $\ell = 2$ specialization). The paper's notation $[k, \infty]$ for unbounded integer exponent intervals is formalized on $\mathbb{N}$ as `Set.Ici k`. Because Theorem 3 is stated for finite unions of bounded intervals, Eqs. (11)–(14) are proved directly as specializations of Theorem 4 (`exists_hasProd_and_tendsto_countZeroPrimeExponentSum_div`) via exact local Euler-factor evaluations (a finite telescoping sum in Eq. (11), a single-term sum in Eq. (12), and a geometric series in Eqs. (13)–(14)).
- **Examples 1–3 (`main.tex:151-179`, `tendsto_example1_kFreeCoprimePrimorial`, `tendsto_example2_kFreeCoprimeFinset`, `tendsto_example3_rhoPrime`, `tendsto_example3_atMostOnePowerGe`):** $2 \le k$, so that $\zeta(k)$ and $\sum_p 1/(p^k - 1)$ converge; in Example 1, `tendsto_example1_kFreeCoprimePrimorial` holds for any $q \in \mathbb{N}$ (specializing directly to prime $q$ as written in `main.tex:151`), and Example 3 justifies countable additivity of the union density via prime-power tail bounds.
