# Euler Sums of Generalized Harmonic Numbers and Connected Extensions

Lean 4 formalization of **Mümün Can, Levent Kargın, Ayhan Dil, and Gültekin Soylu**,
*"Euler sums of generalized harmonic numbers and connected extensions"*, `arXiv:2006.00620v2`.

## Formalization Notes

The notes below record minor typographical and arithmetic discrepancies, together with clarified
domain hypotheses, encountered while formalizing the compiled LaTeX source `main.tex` of
Mümün Can, Levent Kargın, Ayhan Dil, and Gültekin Soylu, *"Euler sums of generalized harmonic
numbers and connected extensions"*, `arXiv:2006.00620v2` (revised March 17, 2021). Each item below
is accompanied by a compiling Lean 4 counterexample or divergence witness on the paper's canonical
real/combinatorial carriers satisfying all standing hypotheses, together with the proved amended or
extended statement (all inside `namespace Papers.arxiv_2006_00620`).

### 1. Introductory Special Cases for $\zeta_{H^{(p, 2)}}(r)$ and $2\zeta_{H^{(p, 3)}}(r)$ (`arXiv:2006.00620v2`, Section 1, `main.tex` lines 239–247)

- **Source statement**: Quoting low-order special cases from Dil, Mező, and Cenkci (`[21]`), the
  unnumbered display in Section 1 (`main.tex` lines 239–247) writes
  $$\zeta_{H^{(p, 2)}}(r) = \zeta_{H^{(r - 1)}}(p) - \zeta_{H^{(r)}}(p - 1) + \zeta_{H^{(r)}}(p)$$
  and
  $$2\zeta_{H^{(p, 3)}}(r) = 2\zeta_{H^{(r)}}(p) + 3\zeta_{H^{(r - 1)}}(p) + \zeta_{H^{(r - 2)}}(p) - 3\zeta_{H^{(r)}}(p - 1) + \zeta_{H^{(r)}}(p - 2) - 2\zeta_{H^{(r - 1)}}(p - 1).$$
- **Note**: Under Eq. `(2)` ($\zeta_{H^{(p)}}(m) = \sum_{n=1}^\infty H_n^{(p)} / n^m$),
  every $\zeta_{H^{(\cdot)}}(\cdot)$ term on the right-hand side has its harmonic order and
  denominator exponent interchanged (reflecting a reversed argument convention in `[21]`). Even when
  both $p$ and $r$ are large enough for every series on both sides to converge absolutely—such as
  $(p, r) = (3, 5)$ for $q = 2$ and $(p, r) = (4, 5)$ for $q = 3$—the printed right-hand sides take
  strictly different values ($\approx 0.7575$ vs. $\approx 1.0884$, and $\approx 2.1359$ vs.
  $\approx 2.2923$).
- **Counterexamples & amended theorems** (`Papers/arxiv_2006_00620/EulerSum.lean`):
  - Counterexamples: `genHyperharmonicEulerSum_two_ne_swapped` and
    `two_mul_genHyperharmonicEulerSum_three_ne_swapped`.
  - Amended statements (specializing Theorem 3): `genHyperharmonicEulerSum_two`
    ($\zeta_{H^{(p, 2)}}(r) = \zeta_{H^{(p)}}(r - 1) - \zeta_{H^{(p - 1)}}(r) + \zeta_{H^{(p)}}(r)$)
    and `two_mul_genHyperharmonicEulerSum_three`.

### 2. Worked Demonstration $2\zeta_{H^{(6, 4 + 1)}}(6)$ (`arXiv:2006.00620v2`, Section 1, `main.tex` lines 275–285)

- **Source statement**: As an illustration of Theorem 3 and Corollary 4 at $p = 6$, $q = 4$,
  $r = 6$, the unnumbered display in Section 1 (`main.tex` lines 275–285) prints
  $$\begin{aligned}
  2\zeta_{H^{(6, 4 + 1)}}(6) &= -1925\zeta(11) + \left(175\pi^2 - \frac{905}{4} - \frac{3937\pi^8}{544320}\right)\zeta(9) \\
  &\quad + \left(\frac{245\pi^2}{12} + \frac{35\pi^4}{18} + \frac{31\pi^{10}}{46656}\right)\zeta(7) + \left(\frac{\pi^4}{4} + \frac{5\pi^6}{1134} + \frac{31\pi^{12}}{6123600}\right)\zeta(5) \\
  &\quad - \frac{35}{12}\zeta^2(5) - \frac{1}{3}\zeta(3)\zeta(5) + \frac{\pi^6}{1134}\zeta(3) + \frac{\pi^{10}}{29160} + \frac{1406\pi^{12}}{638512875}.
  \end{aligned}$$
- **Note**: Evaluating Corollary 4 at $(p, q, r) = (6, 4, 6)$ using the values in Remark 5
  shows that several rational coefficients and higher-weight factors ($\pi^8\zeta(9)$,
  $\pi^{10}\zeta(7)$, $\pi^{12}\zeta(5)$) were misgrouped during manual expansion; numerically,
  $2\zeta_{H^{(6, 5)}}(6) \approx 2.2499$, whereas the printed right-hand side is $\approx 3.3574$.
- **Counterexample & amended theorem** (`Papers/arxiv_2006_00620/EulerSumEvaluations.lean`):
  - Counterexample: `two_mul_genHyperharmonicEulerSum_six_five_six_ne_paper_rhs`.
  - Amended statement: `two_mul_genHyperharmonicEulerSum_six_five_six`, proving
    $$\begin{aligned}
    2\zeta_{H^{(6, 5)}}(6) &= -1925\zeta(11) + (175\pi^2 - 385)\zeta(9) + \left(35\pi^2 + \frac{35\pi^4}{18}\right)\zeta(7) \\
    &\quad + \left(\frac{13\pi^4}{36} + \frac{5\pi^6}{1134}\right)\zeta(5) - \frac{35}{12}\zeta(5)^2 - \frac{1}{3}\zeta(3)\zeta(5) \\
    &\quad + \frac{\pi^6}{1134}\zeta(3) + \frac{31\pi^8}{680400} + \frac{\pi^{10}}{29160} + \frac{1406\pi^{12}}{638512875}.
    \end{aligned}$$

### 3. Sign Exponent in Vieta's Identity (`arXiv:2006.00620v2`, Section 2, Eq. `(15)`, `main.tex` lines 417–420)

- **Source statement**: Eq. `(15)` (`main.tex` lines 417–420) writes
  $$\prod_{j=1}^q (x - X_j) = \sum_{j=0}^q (-1)^{r - j} e_{q - j}(X_1, \dots, X_q)\,x^j.$$
- **Note**: The product upper index is $q$, whereas the sign exponent prints $(-1)^{r - j}$
  with an unbound variable $r$. At $q = 1$, $r = 0$, $X_1 = 1$, and $x = 0$, the left-hand side is
  $-1$ while the right-hand side with $(-1)^{0 - j}$ evaluates to $+1$. (The subsequent step
  Eq. `(16)` on line 424 uses the intended exponent $q - j$.)
- **Counterexample & amended theorem** (`Papers/arxiv_2006_00620/Stirling.lean`):
  - Counterexample: `vieta_r_exponent_counterexample`.
  - Amended statement: `prod_sub_eq_sum_esymm` (with $(-1)^{q - j}$).

### 4. Concrete Evaluations of $\zeta_{H^{(1, 4)}}(5)$ and $\zeta_{H^{(4, 4)}}(5)$ (`arXiv:2006.00620v2`, Section 2, `main.tex` lines 574–577 and 590–596)

- **Source statements**: Among the five bulleted evaluations of $\zeta_{H^{(p, 4)}}(5)$ in Section 2
  (`main.tex` lines 574–604), bullets $p = 2$, $p = 3$, and $p = 5$ hold as printed, while:
  1. For $p = 1$ (lines 574–577), the coefficient of $\zeta(3)$ is printed as
     $-\bigl(1 - \frac{11}{36}\pi^2\bigr)\zeta(3)$ instead of
     $-\bigl(1 + \frac{11}{36}\pi^2\bigr)\zeta(3)$ (a sign slip when factoring out $-1$, shifting
     the value by $+\frac{11}{18}\pi^2\zeta(3) \approx 7.2501$).
  2. For $p = 4$ (lines 590–596), the expansion omits $+\frac{1}{6}\zeta(3)^2$ and prints
     $-\frac{\pi^6}{1944}$ instead of $-\frac{\pi^6}{4860}$ (differing by
     $\frac{1}{6}\zeta(3)^2 + \frac{\pi^6}{3240} > 0$, making the printed right-hand side
     $\approx 0.7048 < 1 < \zeta_{H^{(4, 4)}}(5)$).
- **Counterexamples & amended theorems** (`Papers/arxiv_2006_00620/EulerSumEvaluations.lean`):
  - Counterexamples: `genHyperharmonicEulerSum_one_four_five_ne_paper_rhs` and
    `genHyperharmonicEulerSum_four_four_five_ne_paper_rhs`.
  - Amended statements: `genHyperharmonicEulerSum_one_four_five` and
    `genHyperharmonicEulerSum_four_four_five` (alongside the verbatim evaluations
    `genHyperharmonicEulerSum_two_four_five`, `genHyperharmonicEulerSum_three_four_five`, and
    `genHyperharmonicEulerSum_five_four_five`).

### 5. Free Summation Index $n$ in Corollary 7 and its $p = q = 1$ Specialization (`arXiv:2006.00620v2`, Section 3, `main.tex` lines 875–876 and 888–889)

- **Source statements**:
  1. In Corollary 7 (`main.tex` lines 875–876), the first formula prints
     $$\sum_{n=1}^\infty \frac{h_n^{(q)}}{(n + m)\binom{n + m + l}{l}} = \frac{H_{m + l - q} - H_{l - q}}{m\binom{n + m + l - q}{l - q}},$$
     retaining the dummy summation variable $n$ inside $\binom{n + m + l - q}{l - q}$ when
     substituting $(n, m) \mapsto (m, l - q)$ into Chu's identity (lines 861–862). At $q = 1$,
     $l = 2$, $m = 1$, the left-hand side equals $\frac{1}{4}$, whereas the printed right-hand side
     equals $\frac{1}{2(n + 2)} \le \frac{1}{6} < \frac{1}{4}$ for every integer $n \ge 1$.
  2. Immediately below (`main.tex` lines 888–889), the specialization $p = q = 1$, $l = q$ prints
     $$\sum_{n=1}^\infty \frac{H_n}{(n + m)\binom{n + m + q}{q}} = \frac{H_{n + q - 1} - H_{q - 1}}{n\binom{n + q - 1}{q - 1}},$$
     writing $n$ in place of $m$ throughout the right-hand side. At $q = 2$, $m = 1$, the series
     equals $\frac{1}{4}$, whereas the printed right-hand side differs from $\frac{1}{4}$ for every
     integer $n \ge 2$.
- **Counterexamples & amended theorems** (`Papers/arxiv_2006_00620/HarmonicBinomial.lean`):
  - Counterexamples: `tsum_hyperharmonic_div_add_mul_choose_ne_paper_rhs` and
    `tsum_harmonic_div_add_mul_choose_ne_paper_rhs`.
  - Amended statements: `tsum_hyperharmonic_div_add_mul_choose` (with
    $\binom{m + l - q}{l - q}$) and `tsum_harmonic_div_add_mul_choose` (with $m$ on the
    right-hand side).

### 6. Domain Hypotheses and $p = 1$ Continuation in Corollary 9 (`arXiv:2006.00620v2`, Section 3, `main.tex` lines 984–994)

- **Source statement**: Corollary 9 (`main.tex` lines 984–994) states only `Let l > 1 be an integer`
  and writes
  $$\sum_{n=1}^\infty \frac{n H_n^{(p)}}{(n + m)\binom{n + m + l}{l}} = \mu(p - 1, m) + \sum_{j=1}^{l - 1} (-1)^j \left\{\binom{l - 1}{j} \mu(p - 1, m + j) - \binom{l - 2}{j - 1} \mu(p, m + j)\right\},$$
  where $\mu(r, j)$ is given by Eq. `(7)` (`main.tex` lines 190–194).
- **Note**: The displayed hypotheses omit the positivity conditions $m \ge 1$ and $p \ge 1$
  inherited from Theorem 6 and Corollary 8. Furthermore, at the boundary $p = 1$, the infinite
  series definition $\mu(0, k) = \sum_{n=1}^\infty \frac{1}{n^0(n + k)} = \sum_{n=1}^\infty \frac{1}{n + k}$
  is a tail of the harmonic series and diverges for every $k \in \mathbb{N}$
  (`not_summable_shiftedHarmonicSeries_zero`), so interpreting $\mu(p - 1, m + j)$ directly as a
  convergent infinite series (`shiftedHarmonicSeries`) requires $p \ge 2$, $m \ge 1$, and $l > 1$.
  Substituting the finite closed-form expression on the right-hand side of Eq. `(7)` with its
  natural $r = 0$ continuation `shiftedHarmonicClosed 0 k = -H_k` (`shiftedHarmonicClosed_zero`)
  extends Corollary 9 verbatim to all $p \ge 1$, $m \ge 1$, and $l > 1$, matching the $p = 1$,
  $l = 2$ specialization at `main.tex` lines 1009–1011.
- **Divergence witness & formalized theorems** (`Papers/arxiv_2006_00620/ClassicalEvaluations.lean`,
  `Papers/arxiv_2006_00620/OrderTwoBinomial.lean`):
  - Boundary divergence and continuation: `not_summable_shiftedHarmonicSeries_zero` and
    `shiftedHarmonicClosed_zero`.
  - Convergent series form ($p \ge 2$, $m \ge 1$, $l > 1$):
    `tsum_mul_genHarmonic_div_add_mul_choose_series`.
  - Closed-form continuation ($p \ge 1$, $m \ge 1$, $l > 1$):
    `tsum_mul_genHarmonic_div_add_mul_choose` (and the $p = 1$, $l = 2$ specialization
    `tsum_mul_harmonic_div_prod_three`).

## Source & Attribution

- **Title**: Euler sums of generalized harmonic numbers and connected extensions
- **Authors**: Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu (Department of Mathematics,
  Akdeniz University, Antalya, Turkey)
- **Copyright**: Copyright © 2020–2021 Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu
  (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2006.00620 (`arXiv:2006.00620v2`, revised March 17, 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as
  set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0
  legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2006_00620/` together
  with `README.md` constitute an AI-generated formalization adapted from `arXiv:2006.00620v2`,
  translating and proving its mathematical definitions, lemmas, theorems, corollaries, and concrete
  evaluations in Lean 4 (with formal repairs, divergence witnesses, and counterexamples for minor
  typographical, domain, and arithmetic slips documented in `## Formalization Notes`). No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, lemmas, theorems, corollaries, tabulated classical evaluations, and
concrete infinite-series evaluations in `arXiv:2006.00620v2` are proved unconditionally in Lean
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external `megatheorem`
axioms and no open-conjecture hypotheses are used. All declarations live inside
`namespace Papers.arxiv_2006_00620`.

The formalization builds on canonical real and complex analytic number theory and combinatorics
infrastructure, including `Harmonic.genHarmonic`, `Harmonic.linearEulerSum`, `riemannZeta`,
`TauCeti.Polylog.polylog`, `Nat.stirlingFirst`, `MvPolynomial.esymm`, and Bochner interval
integrals `intervalIntegral`.

## Module Overview & Section Mapping

- **`Papers/arxiv_2006_00620/Stirling.lean`** (Section 2: unsigned $r$-Stirling numbers of the
  first kind, Vieta's identity, and the Nyul–Rácz identity)
  - Defines unsigned $r$-Stirling numbers of the first kind `rStirlingFirst`, proving their
    horizontal generating function (`prod_add_eq_sum_rStirlingFirst`, Eq. `(14)`), Vieta's
    elementary symmetric polynomial expansion (`prod_sub_eq_sum_esymm`, repaired Eq. `(15)`),
    Merris's specialization (`esymm_nat_add_one_eq_rStirlingFirst`, Eq. `(16)`), and the
    Nyul–Rácz expansion (`rStirlingFirst_succ_eq_sum_stirlingFirst`, used in the proof of
    Theorem 3).

- **`Papers/arxiv_2006_00620/Hyperharmonic.lean`** (Section 1: generalized hyperharmonic and
  Conway–Guy hyperharmonic numbers)
  - Defines generalized hyperharmonic numbers `genHyperharmonic` ($H_n^{(p, q)}$ for all
    $p, q \in \mathbb{Z}$, Eq. `(8)`) and Conway–Guy hyperharmonic numbers `hyperharmonic`
    ($h_n^{(r)}$), establishing Conway–Guy's closed formula (`hyperharmonic_eq_choose_mul_sub`),
    stars-and-bars summation, positivity, and the binomial-harmonic upper bound.

- **`Papers/arxiv_2006_00620/PolylogGenerating.lean`** (Section 2 through Lemma 1: polylogarithm
  generating functions and order-reduction relation)
  - Proves complex ($\|t\| < 1$) and real ($|t| < 1$) polylogarithm ordinary generating functions
    via `TauCeti.Polylog.polylog` (`hasSum_genHyperharmonic_mul_cpow`,
    `hasSum_genHyperharmonic_mul_pow`, Eq. `(9)`), generating polynomial series
    (`hasSum_eval_genHyperharmonicPoly_mul_cpow`, `hasSum_eval_genHyperharmonicPoly_mul_pow`,
    Eq. `(11)`), derivative identities Eqs. `(12)` and `(13)`, and Lemma 1
    (`genHyperharmonic_reduction`, Eq. `(10)`).

- **`Papers/arxiv_2006_00620/HyperharmonicReduction.lean`** (Section 2, Theorem 2: elementary
  symmetric reduction and Stirling representation for $H_n^{(p, q + 1)}$)
  - Proves the inductive partial elementary-symmetric reduction
    (`descFactorial_mul_genHyperharmonic_succ`, Eq. `(18)`), Theorem 2
    (`factorial_mul_genHyperharmonic_succ`, Eq. `(17)`), and the expanded ordinary-Stirling formula
    (`genHyperharmonic_succ_eq_sum_stirlingFirst`).

- **`Papers/arxiv_2006_00620/ClassicalEvaluations.lean`** (Section 1: classical linear Euler sums
  and shifted reciprocal series)
  - Defines integer-order linear Euler sums `intLinearEulerSum` ($\zeta_{H^{(p)}}(r)$, Eq. `(2)`),
    proving summability for $r \ge 2$, $r + p > 2$, Faulhaber zeta evaluations for
    $p \in \{0, -1, -2, -3\}$, Euler's identity for all $r \ge 2$ (`two_mul_linearEulerSum_one`,
    Eq. `(1)`), the Huard–Williams–Zhang odd-weight formula
    (`linearEulerSum_odd_weight_huard`, Eq. `(3)`), the reflection formula
    (`intLinearEulerSum_reflection`, Eq. `(4)`), and the partial-fraction closed form of
    $\mu(r, j) = \sum_{n=1}^\infty \frac{1}{n^r(n + j)}$ (`shiftedHarmonicSeries_eq_closed`,
    Eq. `(7)`).

- **`Papers/arxiv_2006_00620/TabulatedEvaluations.lean`** (Section 2, Remark 5: even zeta values
  and tabulated linear Euler sums)
  - Evaluates $\mathrm{Re}\,\zeta(10)$, $\mathrm{Re}\,\zeta(12)$, $\zeta_{H^{(2)}}(4)$,
    $\zeta_{H^{(4)}}(2)$, and all $22$ entries of Remark 5.

- **`Papers/arxiv_2006_00620/EulerSum.lean`** (Sections 1–2: Euler sums of generalized
  hyperharmonic numbers and Theorem 3)
  - Defines `genHyperharmonicEulerSum` ($\zeta_{H^{(p, q)}}(r)$) and `hyperharmonicEulerSum`
    ($\zeta_{h^{(q)}}(r)$, Eq. `(5)`), proving summability, positivity, the
    Dil–Boyadzhiev identity (`hyperharmonicEulerSum_eq_stirling_sum`, Eq. `(6)`), Theorem 3
    (`genHyperharmonicEulerSum_succ`), and explicit expansions for $q + 1 \in \{2, 3, 4\}$.

- **`Papers/arxiv_2006_00620/EulerSumEvaluations.lean`** (Sections 1–2: Corollary 4 reflection
  formulas and explicit generalized hyperharmonic Euler sums)
  - Evaluates $\zeta_{H^{(p, 4)}}(5)$ for all $1 \le p \le 5$, proves Corollary 4
    (`genHyperharmonicEulerSum_reflection` and its even-weight pure-zeta reduction
    `genHyperharmonicEulerSum_reflection_even`), and evaluates the introductory demonstration
    $2\zeta_{H^{(6, 5)}}(6)$ (`two_mul_genHyperharmonicEulerSum_six_five_six`).

- **`Papers/arxiv_2006_00620/ReciprocalBinomial.lean`** (Section 3: Beta-integral representation,
  Theorem 6, and $q = l$ diagonal series)
  - Proves the Beta integral identity $\int_0^1 t^{k-1}(1 - t)^l\,dt = \frac{1}{k\binom{k+l}{l}}$
    (`intervalIntegral_pow_mul_one_sub_pow`), Theorem 6 (`tsum_genHyperharmonic_div_add_mul_choose`,
    Eq. `(19)`, and `tsum_genHyperharmonic_div_mul_choose`, Eq. `(20)`), and the $q = l$ diagonal
    identities Eqs. `(21)` and `(22)`.

- **`Papers/arxiv_2006_00620/HarmonicBinomial.lean`** (Section 3: Chu's and Boyadzhiev's sums,
  Corollary 7, Sofo's identity, and Corollary 8)
  - Proves Chu's and Boyadzhiev's alternating harmonic binomial identities, Corollary 7
    (`tsum_hyperharmonic_div_add_mul_choose`, `tsum_hyperharmonic_div_mul_choose`), Sofo's
    identity (`tsum_genHarmonic_div_mul_choose`, Eq. `(23)`), Corollary 8
    (`tsum_genHarmonic_div_add_mul_choose`, Eq. `(24)`), Eq. `(25)` and its
    $(p, m, l) = (2, 6, 3)$ rational specialization.

- **`Papers/arxiv_2006_00620/OrderTwoBinomial.lean`** (Section 3: $q = 2$ Stirling decompositions,
  Corollary 9, and $l = 2$ specializations)
  - Proves the $q = 2$ Stirling decompositions, Corollary 9
    (`tsum_mul_genHarmonic_div_add_mul_choose`, `tsum_mul_genHarmonic_div_add_mul_choose_series`),
    and the $l = 2$ triple-factor expansions for $p \in \{1, 2, 3\}$
    (`tsum_mul_genHarmonic_div_prod_three`).
