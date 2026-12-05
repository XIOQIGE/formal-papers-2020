# Construction of a Generalization of the Leibnitz Numbers and Their Properties

Lean 4 formalization of **Yilmaz Simsek**, *"Construction of a generalization of the Leibnitz
numbers and their properties"*, `arXiv:2011.13701v1` (*Advanced Studies in Contemporary Mathematics
(Kyungshang)*, Vol. 31, No. 1, 2021).

---

## Formalization Notes

The notes below record localized typographical and domain discrepancies identified in the compiled LaTeX
source (`Simsek.ASCM.2020.tex`) of Yilmaz Simsek, *"Construction of a generalization of the Leibnitz
numbers and their properties"*, `arXiv:2011.13701v1` (*Advanced Studies in Contemporary
Mathematics (Kyungshang)*, Vol. 31, No. 1, 2021), together with compiling counterexamples satisfying
all standing assumptions of the paper and the amended identities proved in Lean 4.

---

### 1. Exponent Offset in Equation (12) and Theorem 2.1 (Equation (13))

- **Compiled source location (`arXiv:2011.13701v1`)**: `Simsek.ASCM.2020.tex`, Section 2,
  unlabelled generating-series display Equation (12) (lines 237–241) and Theorem 2.1
  (Equation (13), lines 245–251).
- **Printed statements**:
  $$\sum_{n=0}^{\infty} \sum_{k=0}^{n} \boldsymbol{l}(n, k) t^k u^n = \frac{1}{t + 1} \sum_{n=0}^{\infty} \sum_{k=0}^{n} \frac{1}{n - k + 1} \left(\frac{t}{t + 1}\right)^k \left(1 + t^{n - k}\right) u^n,$$
  $$\sum_{k=0}^{n} \boldsymbol{l}(n, k) t^k = \frac{1}{t + 1} \sum_{k=0}^{n} \frac{1}{n - k + 1} \left(\frac{t}{t + 1}\right)^k \left(1 + t^{n - k}\right).$$
- **Mathematical note**: In Corollary 2.4 (Equation (17), lines 300–306), the paper establishes the
  exact identity
  $$\sum_{k=0}^{n} \boldsymbol{l}(n, k) t^k = \frac{1}{1 + t} \sum_{j=0}^{n} \frac{1}{j + 1} \left(\frac{t}{1 + t}\right)^{n - j} \left(1 + t^{j + 1}\right),$$
  and notes on lines 308–309 that Equation (17) is equivalent to Equation (13). Under the index
  reversal $j = n - k$, the factor $1 + t^{j + 1}$ transforms into $1 + t^{n - k + 1}$ rather than
  $1 + t^{n - k}$. (At $t = 1$, $1 + 1^{n - k} = 2 = 1 + 1^{n - k + 1}$, so Corollary 2.2 is
  unaffected.)
- **Counterexamples (`CombinatorialIdentities.lean`)**: At $n = 0$ and $t = 2$ (with $t + 1 = 3 \neq 0$
  and $t > 0$), the left-hand side of Theorem 2.1 equals $\boldsymbol{l}(0, 0) \cdot 2^0 = 1$,
  whereas the printed right-hand side equals $\frac{1}{3} \cdot 1 \cdot 1 \cdot (1 + 2^0) =
  \frac{2}{3} \neq 1$; at $n = 1$ and $t = 2$, the left-hand side equals $\frac{3}{2}$ while the
  printed right-hand side equals $\frac{17}{18}$ (`printed_rev_inv_succ_counterexample_zero`,
  `printed_rev_inv_succ_counterexample_one`, `not_forall_printed_rev_inv_succ_real`). For the
  double-series display Equation (12), at the interior point $(t, u) = (2, \frac{1}{4})$ (with
  $u \neq 0$, $\lvert u \rvert = \frac{1}{4} < 1$, $\lvert u t \rvert = \frac{1}{2} < 1$,
  $t + 1 = 3 \neq 0$, and $(1 - u)(1 - t u) = \frac{3}{8} \neq 1$), both series converge yet the
  printed double series strictly underestimates the left-hand side (`printed_tsum_rev_inv_succ_counterexample`,
  `not_forall_printed_tsum_rev_inv_succ`).
- **Amended statements (`CombinatorialIdentities.lean`)**: Replacing $1 + t^{n - k}$ by
  $1 + t^{n - k + 1}$ restores the exact finite and generating-series identities:
  $$\sum_{k=0}^{n} \boldsymbol{l}(n, k) t^k = \frac{1}{t + 1} \sum_{k=0}^{n} \frac{1}{n - k + 1} \left(\frac{t}{t + 1}\right)^k \left(1 + t^{n - k + 1}\right),$$
  proved in `sum_leibnizNumber_mul_pow_eq_rev_inv_succ`, `rev_inv_succ_rhs_eq_inv_succ_rhs`, and
  `tsum_sum_leibnizNumber_eq_tsum_rev_inv_succ`.

---

### 2. Reciprocal Factor in Theorem 2.7 (Equation (20)) and Corollary 2.8

- **Compiled source location (`arXiv:2011.13701v1`)**: `Simsek.ASCM.2020.tex`, Section 2,
  Theorem 2.7 (Equation (20), lines 336–342) and Corollary 2.8 (lines 347–353).
- **Printed statements**:
  $$\sum_{k=0}^{n} \frac{1}{(n + 1)\binom{n}{k}} = \sum_{j=0}^{n} \frac{(-1)^{n - j} (n - j)!}{(j + 1) Ch_{n - j}} = -\sum_{j=0}^{n} \frac{(n - j)!}{(j + 1) Y_{n - j}(-1)}.$$
- **Mathematical note**: Both identities are obtained by substituting $Ch_m = (-1)^m \frac{m!}{2^m}$
  (Equation (8), line 198) and $Ch_m = (-1)^{m + 1} Y_m(-1)$ (Equation (11), line 218) into
  Corollary 2.6 (Equation (19), line 326),
  $$\sum_{k=0}^{n} \frac{1}{(n + 1)\binom{n}{k}} = \sum_{j=0}^{n} \frac{2^{j - n}}{j + 1}.$$
  Since $2^{j - n} = (2^{n - j})^{-1} = \frac{(-1)^{n - j} Ch_{n - j}}{(n - j)!} = -\frac{Y_{n - j}(-1)}{(n - j)!}$
  whereas $2^{n - j} = \frac{(-1)^{n - j} (n - j)!}{Ch_{n - j}}$, the printed formulas substitute
  $2^{n - j}$ in place of $2^{j - n}$.
- **Counterexample (`CombinatorialIdentities.lean`)**: At $n = 1$, the left-hand side is
  $\frac{1}{2\binom{1}{0}} + \frac{1}{2\binom{1}{1}} = 1$, whereas with $Ch_0 = 1$,
  $Ch_1 = -\frac{1}{2}$, $Y_0(-1) = -1$, and $Y_1(-1) = -\frac{1}{2}$, both printed right-hand sums
  evaluate to $2 + \frac{1}{2} = \frac{5}{2} \neq 1$. Verified in
  `printed_inv_changhee_counterexample_one`, `not_forall_printed_inv_changhee`,
  `printed_inv_simsekY_counterexample_one`, and `not_forall_printed_inv_simsekY`.
- **Amended statements (`CombinatorialIdentities.lean`)**: Using
  $2^{j - n} = \frac{(-1)^{n - j} Ch_{n - j}}{(n - j)!} = -\frac{Y_{n - j}(-1)}{(n - j)!}$ gives,
  for every $n \in \mathbb{N}$,
  $$\sum_{k=0}^{n} \frac{1}{(n + 1)\binom{n}{k}} = \sum_{j=0}^{n} \frac{(-1)^{n - j} Ch_{n - j}}{(j + 1)(n - j)!} = -\sum_{j=0}^{n} \frac{Y_{n - j}(-1)}{(j + 1)(n - j)!},$$
  proved in `sum_inv_succ_mul_choose_eq_sum_changhee` and
  `sum_inv_succ_mul_choose_eq_neg_sum_simsekY`.

---

### 3. Interval-Length Exponent in the Modified Bernstein Integral and Equation (24)

- **Compiled source location (`arXiv:2011.13701v1`)**: `Simsek.ASCM.2020.tex`, Section 3,
  unnumbered modified Bernstein integral display (lines 448–451) and Equation (24)
  (lines 454–458).
- **Printed statements**: For $a < b$ and $0 \le k \le n$,
  $$\int_a^b B_k^n(x; a, b)\,dx = \binom{n}{k} \sum_{j=0}^{k} \sum_{l=0}^{n - k} (-1)^{n - j - l} \binom{k}{j} \binom{n - k}{l} \frac{a^{k - j} b^{n + j - k + 1} - a^{n - l + 1} b^l}{n + j - k - l + 1},$$
  and
  $$\mathcal{L}(n, k; a, b) = \sum_{j=0}^{k} \sum_{v=0}^{n - k} (-1)^{n - j - v} \binom{k}{j} \binom{n - k}{v} \frac{a^{k - j} b^{n + j - k + 1} - a^{n - v + 1} b^v}{n + j - k - v + 1} = (b - a)\,B(k + 1, n - k + 1).$$
- **Mathematical note**: Because $B_k^n(x; a, b) = \binom{n}{k} \left(\frac{x - a}{b - a}\right)^k \left(\frac{b - x}{b - a}\right)^{n - k}$
  carries a denominator of $(b - a)^n$, the binomial double sum $\mathcal{L}(n, k; a, b)$ in
  Definition 3.1 (Equation (25), lines 469–472) equals the unnormalized Beta integral
  $\int_a^b (x - a)^k (b - x)^{n - k}\,dx = (b - a)^{n + 1} B(k + 1, n - k + 1)$ from Equation (23)
  (line 432), whereas $\int_a^b B_k^n(x; a, b)\,dx$ carries an additional factor of $(b - a)^{-n}$.
  (When $b - a = 1$, such as $a = 0, b = 1$ in Remark 2 and Section 4, $(b - a)^{n + 1} = b - a = 1$,
  so Definition 3.1, Remark 2, and the specialization $\mathcal{L}(n, k; 0, 1) = \boldsymbol{l}(n, k)$
  are unaffected.)
- **Counterexample (`GeneralizedLeibniz.lean`)**: For $a = 1$, $b = 3$ ($0 \le a < b$, $a \neq b$),
  $n = 1$, and $k = 0$ ($0 \le k \le n$), Definition 3.1 gives $\mathcal{L}(1, 0; 1, 3) = 2$,
  whereas $(b - a) B(1, 2) = 2 \cdot \frac{1}{2} = 1 \neq 2$, and
  $\int_1^3 B_0^1(x; 1, 3)\,dx = 1 \neq \binom{1}{0} \mathcal{L}(1, 0; 1, 3) = 2$. Verified in
  `printed_glnum_counterexample` and `printed_intervalBernstein_integral_counterexample`.
- **Amended statements (`GeneralizedLeibniz.lean`)**: Including the $(b - a)^{-n}$ normalization in
  the modified Bernstein integral and the $(b - a)^{n + 1}$ scaling in Equation (24) yields, for
  all $a < b$ and $0 \le k \le n$,
  $$\int_a^b B_k^n(x; a, b)\,dx = \frac{\binom{n}{k}}{(b - a)^n}\,\mathcal{L}(n, k; a, b) = \frac{b - a}{n + 1}, \qquad \mathcal{L}(n, k; a, b) = (b - a)^{n + 1}\,B(k + 1, n - k + 1),$$
  proved in `integral_intervalBernstein_eq_generalizedLeibniz`,
  `integral_intervalBernstein_eq_sub_div_succ`, `generalizedLeibniz_eq_sub_pow_mul_beta`, and
  algebraically over arbitrary commutative $\mathbb{Q}$-algebras in
  `generalizedLeibniz_eq_sub_pow_mul_leibnizNumber`.

---

### 4. $p$-Adic Convergence Radius and Translation Point in Equation (28)

- **Compiled source location (`arXiv:2011.13701v1`)**: `Simsek.ASCM.2020.tex`, Section 5,
  lines 629–650 (including Equation (28)).
- **Printed statements**: Line 629–632 sets $f(x, u; t) = (1 - u)^x (1 - t u)^x$ for
  $u, x \in \mathbb{Z}_p$, line 638 writes the Volkenborn shift equation as
  $\int_{\mathbb{Z}_p} f(x + 1)\,d\mu_1(x) = \int_{\mathbb{Z}_p} f(x)\,d\mu_1(x) + f'(k)$, and
  Equation (28) (lines 642–650) evaluates the integral as
  $\frac{\log[(1 - u)(1 - t u)]}{(1 - u)(1 - t u) - 1}$.
- **Mathematical note**: For $x \in \mathbb{Z}_p$, the Mahler binomial series
  $(1 - u)^x = \sum_{n=0}^{\infty} \binom{x}{n} (-u)^n$ and $(1 - t u)^x$ converge on $\mathbb{Z}_p$
  and define elements of $C^1(\mathbb{Z}_p \to K)$ when $\lVert u \rVert < 1$ and
  $\lVert t u \rVert < 1$ (e.g., $u \in p\mathbb{Z}_p$ and $t \in \mathbb{Z}_p$), rather than for
  arbitrary units $u \in \mathbb{Z}_p^\times$; moreover, the Volkenborn shift jump in Schikhof's
  translation formula is $f'(0)$ rather than $f'(k)$. Note that Theorems 5.1 and 5.2 and
  Corollary 5.3 are finite polynomial identities in $t$ and hold unconditionally for all
  $n \in \mathbb{N}$ and all $t$.
- **Counterexamples**: At $p = 3$, $u = -1 \in \mathbb{Z}_3$ ($\lvert u \rvert_3 = 1$), and
  $x = -1 \in \mathbb{Z}_3$, the Mahler binomial series $\sum_{n=0}^{\infty} \binom{-1}{n} (-u)^n =
  \sum_{n=0}^{\infty} (-1)^n$ does not converge in $\mathbb{Q}_3$, verified in
  `PadicInt.not_summable_mahlerBinomialPow_term_one_padic_three`. Furthermore, for the active
  $C^1(\mathbb{Z}_3 \to \mathbb{Q}_3)$ integrand $f(x) = (1 - 3)^x (1 - 2 \cdot 3)^x$ ($u = 3$,
  $t = 2$, $\lvert u \rvert_3 = \lvert t u \rvert_3 = \frac{1}{3} < 1$) and $k = 1 \in \mathbb{Z}_3$,
  $\int_{\mathbb{Z}_3} f(x + 1)\,d\mu_1(x) \neq \int_{\mathbb{Z}_3} f(x)\,d\mu_1(x) + f'(1)$,
  verified in `printed_leibnizVolkenbornIntegrand_shift_counterexample`.
- **Amended statements (`VolkenbornRepresentations.lean`)**: Under $\lVert u \rVert < 1$ and
  $\lVert t u \rVert < 1$ (and $(1 - u)(1 - t u) \neq 1$ when dividing), $x \mapsto (1 - u)^x
  (1 - t u)^x$ belongs to $C^1(\mathbb{Z}_p \to K)$, satisfies the shift equation with $f'(0)$, and
  integrates to $\frac{\log_p((1 - u)(1 - t u))}{(1 - u)(1 - t u) - 1} = \sum_{n=0}^{\infty}
  \left(\sum_{k=0}^{n} \boldsymbol{l}(n, k) t^k\right) u^n$, proved in
  `contDiffOne_leibnizVolkenbornIntegrand`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_shift_one`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_eq_degLog_div`,
  `volkenbornIntegral_leibnizVolkenbornIntegrand_padicInt_eq_log_div`, and
  `hasSum_leibnizPolyEval_volkenbornIntegral`.

## Source & Attribution

- **Title**: *Construction of a generalization of the Leibnitz numbers and their properties*
- **Author / Creator**: Yilmaz Simsek (Department of Mathematics, Faculty of Science, University of
  Akdeniz, Antalya, Turkey)
- **Source**: `arXiv:2011.13701v1` (submitted 2020-11-27) — https://arxiv.org/abs/2011.13701v1
- **Journal Reference**: *Advanced Studies in Contemporary Mathematics (Kyungshang)*, Volume 31,
  No. 1, 2021
- **Copyright**: Copyright © 2020 Yilmaz Simsek (retained under the source license; the original
  preprint notes support from the *Scientific Research Project Administration of Akdeniz
  University*)
- **Source License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is licensed on an "as-is" basis without warranties
  of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  CC BY 4.0.
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv-2011.13701.lean` and
  `Papers/arxiv-2011.13701/*.lean`) and the companion markdown file (`README.md`) are an
  AI-generated formalization adapted and modified from the mathematical definitions, statements,
  and proofs of `arXiv:2011.13701v1`, including explicit domain guards and repaired statements for
  localized typographical discrepancies documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by
  the original author or licensor.

---

## Mathematical Scope & Foundations

- **Axiomatic foundation**: Proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) only, with zero `sorry`s, zero custom axioms, and zero external megatheorem or
  open-conjecture hypotheses.
- **Coverage of `arXiv:2011.13701v1`**: Covers all mathematical definitions, generating-function
  identities, theorems, corollaries, and remarks across Sections 1–5 of `Simsek.ASCM.2020.tex`:
  - Routine non-vanishing denominator conditions (such as $1 + t \neq 0$ when dividing by $1 + t$,
    $\lambda \neq 1$ in $Y_n(\lambda)$, and $(1 - u)(1 - t u) \neq 1$ at the removable singularity
    of $\mathcal{G}_l(t, u)$) and analytic convergence bounds ($\lvert u \rvert < 1$,
    $\lvert u t \rvert < 1$ on $\mathbb{R}$) are stated explicitly alongside unconditional formal
    power-series and cleared-denominator polynomial counterparts.
  - Note on Section 3's open problems and Section 4's table images: the two open research questions
    posed informally at the end of Section 3 (lines 495–503) are open questions rather than claims,
    and the four `.png` screenshot files referenced via `\includegraphics` in Section 4 (Tables 1–4)
    are not included in the arXiv `.tex` source bundle; `GeneralizedLeibniz.lean` proves the exact
    closed-form symbolic and rational evaluations across the specified index ranges of Tables 1–4.

---

## Section-to-Module Mapping

| Source Section (`arXiv:2011.13701v1`) | Lean Module | Mathematical Highlights |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2011.13701.lean` | Public re-export of all formalized modules for `arXiv:2011.13701v1`. |
| Section 1.2 (Definitions & Notations) | `Papers/arxiv-2011.13701/Defs.lean` | Leibnitz numbers $\boldsymbol{l}(n, k)$ (`leibnizNumber`), recurrence and alternating harmonic sum, Leibnitz polynomials $L_n(t)$ (`leibnizPoly`, `leibnizPolyEval`), formal and convergent real generating functions $\mathcal{G}_l(t, u)$ (`leibnizGenSeries`, `leibnizGenFun`), Daehee/Changhee series bridges, and Simsek's numbers $Y_n(\lambda)$ (`simsekYNumber`). |
| Section 2 (Combinatorial Identities) | `Papers/arxiv-2011.13701/CombinatorialIdentities.lean` | Functional equations and finite-sum identities linking Leibnitz polynomials and row sums to Daehee numbers, harmonic shifted sums, powers of $2$, Changhee numbers, and $Y_n(-1)$ (Theorems 2.1, 2.3, 2.7, 2.9, 2.10; Corollaries 2.2, 2.4, 2.5, 2.6, 2.8; Remark 1). |
| Sections 3 & 4 (Generalized Leibnitz Numbers & Tables) | `Papers/arxiv-2011.13701/GeneralizedLeibniz.lean` | Complex and real shifted Euler Beta integrals on $[a, b]$ (`integral_sub_cpow_mul_sub_cpow_eq_betaIntegral`, `integral_sub_rpow_mul_sub_rpow_eq_beta`), modified Bernstein basis $B_k^n(x; a, b)$ (`Polynomial.intervalBernstein`, `intervalBernstein_eq_choose_mul_pow`), generalized Leibnitz numbers $\mathcal{L}(n, k; a, b)$ (`generalizedLeibniz`), closed-form evaluation $(b - a)^{n + 1}\boldsymbol{l}(n, k)$, Beta integral identities, Remark 2, and explicit evaluations for Tables 1–4. |
| Section 5 ($p$-Adic Volkenborn Integral Representations) | `Papers/arxiv-2011.13701/VolkenbornRepresentations.lean` | Mahler-series Volkenborn integration on $\mathbb{Z}_p$, $C^1(\mathbb{Z}_p \to K)$ regularity and Volkenborn generating function of $(1 - u)^x (1 - t u)^x$ over complete ultrametric extensions $K / \mathbb{Q}_p$ (including $\mathbb{Q}_p$ and $\mathbb{C}_p$) for all primes $p$, falling-factorial product moments, Theorem 5.1, Theorem 5.2, and Corollary 5.3. |

---
