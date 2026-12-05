# More Fibonacci–Bernoulli Relations With and Without Balancing Polynomials (`arXiv:2007.14618v1`)

## Formalization Notes

- **Denominator guards**: In Eq. (1) (`main.tex`, line 94), $B_n^*(L_{2m}/6) = F_{2mn}/F_{2m}$ requires $m \ge 1$ so that $F_{2m} \ne 0$ (at $m = 0, n = 2$, $B_2^*(L_0/6) = 2$ while $F_0 = 0$); `aeval_lucas_two_mul_div_six_balancingPolyZ` makes `(hm : 1 ≤ m)` explicit, while `aeval_lucas_two_mul_div_six_lucasBalancingPolyZ` holds for all $m \in \mathbb{N}$. Similarly, in Lemma 1 (`main.tex`, lines 127–147) and Theorem 11's proof (`main.tex`, lines 324–333), divided generating-function identities for $b_1, b_2, b$ assume `9 * x ^ 2 ≠ 1`, while cleared-denominator identities hold for all $x \in \mathbb{C}$.
- **Bilateral extensions and $n = 0$ conventions**: Two-sided sequences (`balancingPolyZ`, `lucasBalancingPolyZ`, `balancingNum`, `lucasBalancingNum`, `Int.fib`, `Int.lucas`) extend standard recurrences to $\mathbb{Z}$, and integer exponents `((n : ℤ) - 1)` handle the $n = 0$ vanishing terms uniformly alongside `1 ≤ n` natural-exponent forms.
- **Minor proof-text slips in the source**:
  - In Corollary 10's proof sketch (`main.tex`, line 294), $(L_{2m}^4 + 4 L_{2m}^2)^k$ is a subscript typo for $(L_{2m+1}^4 + 4 L_{2m+1}^2)^k$.
  - In the prose following Corollary 14 (`main.tex`, line 409), the text pairs `j = 2` and `j = 4` with Eq. (9) and Eq. (10) in reverse order (`j = 2` yields Eq. (10) and `j = 4` yields Eq. (9)).
  - In Corollary 17's proof (`main.tex`, line 475), the parenthetical Faulhaber expression writes $\frac{1}{N+1}$ instead of $\frac{1}{n+1}$; `integral_bernoulli_range` proves the integral identity directly from $\int_0^{N+1} (n+1) B_n(x)\,\mathrm{d}x = B_{n+1}(N+1) - B_{n+1}(0)$.

All references below are to Robert Frontczak and Taras Goy, *More Fibonacci-Bernoulli relations with and without balancing polynomials*, `arXiv:2007.14618v1` (submitted 2020-07-29; staged single-version source `v1` in `main.tex`), using the compiled shared theorem/lemma/corollary/remark counter (1–17) and compiled equation numbers (1)–(18).

### Sign Discrepancy in Corollary 12 (`main.tex`, lines 334–342)

- **Compiled source statement**: For all $n \ge 0$ and $j \ge 1$, Corollary 12 states
  $$
  \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (5 F_j^2)^k F_{j(n-2k)} B_{2k}
  = (-1)^{nj} \frac{n}{L_j^{n-1}} \sum_{k=0}^{n-1} \binom{n-1}{k} (-1)^{kj} F_{j(2k+1)}
    - \frac{n}{2} F_{j(n-1)} L_j
  $$
  and
  $$
  \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} (4^k - 1)(5 F_j^2)^k L_{j(n-2k)} B_{2k}
  = (-1)^{nj} \frac{n}{L_j^{n-1}} \sum_{k=0}^{n-1} \binom{n-1}{k} (-1)^{kj} L_{j(2k+1)}
    - \frac{n}{2} L_{j(n-1)} L_j.
  $$
- **Analysis**: Substituting $x = \frac{i}{6} L_j$ for odd $j = 2m + 1$ into Theorem 11 (Eqs. (13) and (14)) multiplies $(6x)^{n-1} = (i L_j)^{n-1}$ against $B_{n-2k}^*(x) = i^{n-2k-1} F_{j(n-2k)} / F_j$ and $C_{n-2k}(x) = i^{n-2k} L_{j(n-2k)} / 2$ on the left-hand side, while the right-hand side carries $B_{2k+1}^*(x) = (-1)^k F_{j(2k+1)} / F_j$ and $C_{2k+1}(x) = i (-1)^k L_{j(2k+1)} / 2$. Solving for the left-hand sum introduces $(-1)^{(n-1)j}$, not $(-1)^{nj}$. Consequently, both displayed identities fail for every odd $j \ge 1$ and every $n \ge 1$, because $(-1)^{nj}$ differs from $(-1)^{(n-1)j}$ by a factor of $-1$ while the first sum on the right-hand side is nonzero for $n \ge 1$ and odd $j \ge 1$.
- **Lean counterexamples (`BernoulliBalancing.lean`)**:
  - [`not_forall_bernoulli_fib_sum_published_sign`](Papers/arxiv_2007_14618/BernoulliBalancing.lean) disproves the universal published Fibonacci–Bernoulli statement at $n = 1, j = 1$ (left-hand side $1$, right-hand side $-1$).
  - [`not_forall_bernoulli_lucas_sum_published_sign`](Papers/arxiv_2007_14618/BernoulliBalancing.lean) disproves the universal published Lucas–Bernoulli statement at $n = 1, j = 1$ (left-hand side $0$, right-hand side $-2$).
- **Amended statements (`BernoulliBalancing.lean`)**: Replacing the outer prefactor $(-1)^{nj}$ with $(-1)^{(n-1)j}$ makes both identities hold for every $n \in \mathbb{N}$ and every integer $j \ge 1$, proved unconditionally in [`bernoulli_two_mul_fib_sum`](Papers/arxiv_2007_14618/BernoulliBalancing.lean) and [`bernoulli_two_mul_lucas_sum`](Papers/arxiv_2007_14618/BernoulliBalancing.lean).

## Source & Attribution

- **Title**: *More Fibonacci-Bernoulli relations with and without balancing polynomials*
- **Author(s)**: Robert Frontczak, Taras Goy
- **Copyright**: Copyright © 2020 Robert Frontczak, Taras Goy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.14618v1 (`arXiv:2007.14618v1`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This is a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Robert Frontczak and Taras Goy, *More Fibonacci-Bernoulli relations with and without balancing polynomials* (`arXiv:2007.14618v1`, submitted 2020-07-29; staged single-version source `v1` in `main.tex`), organized into the modules `Papers.arxiv_2007_14618.Balancing` ([`Balancing.lean`](Papers/arxiv_2007_14618/Balancing.lean)), `Papers.arxiv_2007_14618.BernoulliBalancing` ([`BernoulliBalancing.lean`](Papers/arxiv_2007_14618/BernoulliBalancing.lean)), and `Papers.arxiv_2007_14618.ArithmeticProgression` ([`ArithmeticProgression.lean`](Papers/arxiv_2007_14618/ArithmeticProgression.lean)). All definitions and theorems live in `namespace Papers.arxiv_2007_14618` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero unproved gaps or external axiom imports.

Every numbered theorem, lemma, corollary, and displayed remark across Sections 1–3 of `main.tex` is formalized. Corollary 12 (`main.tex`, lines 334–342) contains a sign discrepancy in both published formulas ($(-1)^{nj}$ in place of $(-1)^{(n-1)j}$); the published universal forms are shown not to hold as stated via explicit counterexamples at $n = 1, j = 1$, and both amended statements are proved unconditionally for all $n \ge 0$ and $j \ge 1$ (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Location (`main.tex`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1 (lines 75–92) | Balancing & Lucas-balancing polynomials $B_n^*(x), C_n(x)$, bilateral extensions, integer values $B_n^*, C_n$ | [`Balancing.lean`](Papers/arxiv_2007_14618/Balancing.lean): `balancingPoly`, `lucasBalancingPoly`, `balancingPolyZ`, `lucasBalancingPolyZ`, `balancingNum`, `lucasBalancingNum`, `aeval_balancingPoly_eq_lucasU`, `two_mul_aeval_lucasBalancingPoly_eq_lucasV` |
| Section 1, Eqs. (1)–(2) (lines 94–101) | Fibonacci and Lucas evaluations at $x = L_{2m}/6$ ($m \ge 1$) and $x = i L_{2m+1}/6$ | [`Balancing.lean`](Papers/arxiv_2007_14618/Balancing.lean): `aeval_lucas_two_mul_div_six_balancingPolyZ`, `aeval_lucas_two_mul_div_six_lucasBalancingPolyZ`, `aeval_I_div_six_mul_lucas_two_mul_add_one_balancingPolyZ`, `aeval_I_div_six_mul_lucas_two_mul_add_one_lucasBalancingPolyZ`, `sqrt_nine_mul_sq_sub_one_lucas_two_mul`, `sqrt_nine_mul_sq_sub_one_I_mul_lucas_two_mul_add_one` |
| Section 1, Eqs. (3)–(4) (lines 103–117) | Frontczak's even-parity sum, Goubi's full sum, and their explicit equivalence | [`Balancing.lean`](Papers/arxiv_2007_14618/Balancing.lean): `goubi_balancing_sum`, `goubi_sum_eq_frontczak_sum_sub`, `frontczak_balancing_sum_even`, `goubi_balancing_sum_iff_frontczak_balancing_sum_even` |
| Section 2, Lemma 1 (lines 127–147) & Theorem 11 EGFs (lines 324–333) | Formal `PowerSeries ℂ` and convergent complex `HasSum` EGFs for $b_1, b_2, c_1, c_2, b, c$ | [`Balancing.lean`](Papers/arxiv_2007_14618/Balancing.lean): `balancingOddEGF`, `balancingEvenEGF`, `lucasBalancingOddEGF`, `lucasBalancingEvenEGF`, `balancingEGF`, `lucasBalancingEGF`, `C_sqrt_mul_*`, `balancing*EGF_eq`, `hasSum_*` |
| Section 2, Theorem 2 (Eq. (5)), Corollaries 3–4 (Eq. (6), eq. (22) of Frontczak (2019)), Remark 5 (Eq. (7)) (lines 150–205) | Even-index Bernoulli–balancing relation, $x = 1$ integer specialization, Fibonacci–Bernoulli $F_{2kj}$ specialization, $j = 1$, and reindexed `n / 2` sum | [`BernoulliBalancing.lean`](Papers/arxiv_2007_14618/BernoulliBalancing.lean): `bernoulli_balancing_even_sum`, `bernoulli_balancingNum_even_sum`, `bernoulli_fib_two_mul_sum`, `bernoulli_fib_two_mul_sum_one`, `bernoulli_two_mul_balancing_even_sum` |
| Section 2, Theorem 6 (Eq. (8)), Corollary 7 (Eq. (9)), $x = -1/2$ remarks (lines 208–256) | Polynomial $B_{n-k}(x) B_{2k}^*(x)$ sum, $x = 1/2$ identity, and three $x = -1/2$ weighted Fibonacci sums | [`BernoulliBalancing.lean`](Papers/arxiv_2007_14618/BernoulliBalancing.lean): `bernoulliPoly_balancing_even_sum`, `bernoulli_fib_four_mul_half_sum`, `bernoulli_fib_four_mul_neg_half_sum`, `choose_sub_fib_four_mul_sum`, `choose_mul_fib_four_mul_sum` |
| Section 2, Theorem 8 (Eq. (11)), Remark 9 (Eq. (12) & dual), Corollary 10 ($j = 1, 2$) (lines 257–308) | $(4^k - 1)$ Bernoulli–Lucas-balancing identity, companion-difference forms, and $L_{2j(n-2k)}$ specializations | [`BernoulliBalancing.lean`](Papers/arxiv_2007_14618/BernoulliBalancing.lean): `bernoulli_two_mul_lucasBalancing_even_sum`, `bernoulli_two_mul_balancing_even_sum_eq_diff`, `bernoulli_two_mul_lucasBalancing_even_sum_eq_diff`, `bernoulli_two_mul_lucas_two_mul_sum`, `bernoulli_two_mul_lucas_two_mul_sum_one`, `bernoulli_two_mul_lucas_four_mul_sum_two` |
| Section 2, Theorem 11 (Eqs. (13)–(14)) & Corollary 12 (lines 311–345) | Odd-index partial-sum Bernoulli–balancing/Lucas-balancing identities, Corollary 12 counterexamples, and amended Corollary 12 | [`BernoulliBalancing.lean`](Papers/arxiv_2007_14618/BernoulliBalancing.lean): `bernoulli_two_mul_balancing_sum`, `bernoulli_two_mul_lucasBalancing_sum`, `not_forall_bernoulli_fib_sum_published_sign`, `not_forall_bernoulli_lucas_sum_published_sign`, `bernoulli_two_mul_fib_sum`, `bernoulli_two_mul_lucas_sum` |
| Section 3, Theorem 13 (Eqs. (15)–(16)) & $x = 0$ displays (lines 351–399) | Arithmetic-progression Fibonacci–Bernoulli polynomial identities and $x = 0$ specializations to $\psi, \varphi, L_{j(n-1)}$ | [`ArithmeticProgression.lean`](Papers/arxiv_2007_14618/ArithmeticProgression.lean): `fib_bernoulli_sum_eq`, `fib_bernoulli_sum_eq_of_one_le`, `fib_neg_bernoulli_sum_eq`, `fib_neg_bernoulli_sum_eq_of_one_le`, `fib_bernoulli_sum_zero_*`, `fib_neg_bernoulli_sum_zero_*`, `fib_bernoulli_sum_zero_add_neg_eq_lucas` |
| Section 3, Corollary 14 (Eq. (17); Eq. (10), $j = 2, 4, 3$) (lines 400–412) | $x = 1/2$ arithmetic-progression sum and $j = 2, 4, 3$ specializations | [`ArithmeticProgression.lean`](Papers/arxiv_2007_14618/ArithmeticProgression.lean): `fib_bernoulli_half_sum_eq`, `fib_bernoulli_half_sum_two_eq`, `fib_bernoulli_half_sum_four_eq`, `fib_bernoulli_half_sum_three_eq` |
| Section 3, Corollary 15 (Eq. (18), $q = 3$) (lines 413–439) | Raabe multiplication Fibonacci–Bernoulli sum and $q = 3$ specialization | [`ArithmeticProgression.lean`](Papers/arxiv_2007_14618/ArithmeticProgression.lean): `fib_bernoulli_mul_sum_eq`, `fib_bernoulli_three_mul_sum_eq` |
| Section 3, Corollary 16 (lines 440–456) | $m$-fold $x$-differentiated falling-factorial identities | [`ArithmeticProgression.lean`](Papers/arxiv_2007_14618/ArithmeticProgression.lean): `fib_bernoulli_descFactorial_sum_eq`, `fib_neg_bernoulli_descFactorial_sum_eq` |
| Section 3, Corollary 17 (lines 457–488) | Faulhaber Bernoulli polynomial integral and telescoping golden-power sums | [`ArithmeticProgression.lean`](Papers/arxiv_2007_14618/ArithmeticProgression.lean): `integral_bernoulli_range`, `sum_goldenRatio_add_sqrt_five_fib_pow_sub`, `sum_goldenConj_sub_sqrt_five_fib_pow_sub` |
