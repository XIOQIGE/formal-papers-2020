# Formalization of `arXiv:2012.12655v1`

## Formalization Notes

All items below refer to the compiled LaTeX source `generalization_01.tex` of `arXiv:2012.12655v1` (Yasushi Ieno, *"A newly-generalized problem from a problem for the Mathematical Olympiad and the methods to solve it"*). None of the main theorems of the paper are affected; each discrepancy occurs in an intermediate estimate or numerical threshold and is paired below with its compiling Lean counterexample and amended statement.

### 1. Threshold for $E(n) \ge 2$ in Problem 1 ($c = 1$)

- **Source location**: `arXiv:2012.12655v1`, Section 3 (`generalization_01.tex`, eq. (13), lines 306–309).
- **Note**: For $c = 1$ ($j = 0$), eq. (13) states
  $$E(n) = \frac{\sqrt{(n - 1)!}}{2^{n - 1}} \ge 2 \qquad \forall n \ge 10.$$
  At $n = 10$ and $n = 11$, $(E(10))^2 = \frac{9!}{4^9} = \frac{362880}{262144} < 4$ and $(E(11))^2 = \frac{10!}{4^{10}} = \frac{3628800}{1048576} < 4$, so $E(10) \approx 1.17655 < 2$ and $E(11) \approx 1.86029 < 2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2012_12655.erratum_eq13_c1_n10` (`NumericalCases.lean`): `denomLowerBound 1 10 < 2`.
  - `Papers.arxiv_2012_12655.erratum_eq13_c1_n11` (`NumericalCases.lean`): `denomLowerBound 1 11 < 2`.
- **Amended statements**:
  - `Papers.arxiv_2012_12655.one_lt_denomLowerBound_one_of_ten_le` (`NumericalCases.lean`): $1 < E(1, n)$ for all $n \ge 10$, which suffices for $D_n \ge 2$ since $D_n \in \mathbb{N}$ (`problemOne_not_int_of_ten_le` in `SecondSolution.lean`).
  - `Papers.arxiv_2012_12655.two_le_denomLowerBound_one_of_twelve_le` (`NumericalCases.lean`): $2 \le E(1, n)$ for all $n \ge 12$.

### 2. Numerical Evaluation of $(E(30))^2$ and Asymptotic Threshold in Case $c = 3$

- **Source location**: `arXiv:2012.12655v1`, Section 3, case $c = 3$ (`generalization_01.tex`, eqs. (21)–(22) and lines 413–421).
- **Note**: For $c = 3$ ($j = 1, p_1 = 3$), where
  $$E(n) = \frac{\sqrt{(n - 1)!}}{2^{n - 1} (\sqrt{3})^{n - 2} (2n - 3)^{1/2}},$$
  eq. (21) writes $(E(30))^2 = \frac{\sqrt{29!}}{4^{29} \cdot 3^{28} \cdot 57} \ge \frac{1.65 \times 10^{17}}{3.90 \times 10^{17}} \ge 0.423$, and lines 419–421 deduce $(E(31))^2 > 1$ and $E(n) > 1$ for all $n \ge 31$. In fact, $(E(30))^2 = \frac{29!}{4^{29} \cdot 3^{28} \cdot 57} \approx 0.023525 < 0.03 < 0.423$, so $(E(31))^2 = \frac{30!}{4^{30} \cdot 3^{29} \cdot 59} \approx 0.056819 < 1$, and $E(n) < 1$ for all $31 \le n \le 34$ (with $(E(34))^2 \approx 0.97704 < 1$). Moreover, the simplified geometric lower bound $\frac{a_{15} \cdot 3^{n - 16}}{2^{n - 1} (\sqrt{3})^{n - 2} \sqrt{2n - 3}}$ used for $16 \le n \le 30$ also drops below $1$ at $n = 31$.
- **Lean counterexamples**:
  - `Papers.arxiv_2012_12655.erratum_eq21_c3_n30` (`NumericalCases.lean`): `(denomLowerBound 3 30) ^ 2 < 0.03`.
  - `Papers.arxiv_2012_12655.erratum_eq22_c3_n31` (`NumericalCases.lean`): `denomLowerBound 3 31 < 1`.
  - `Papers.arxiv_2012_12655.erratum_eq22_c3_n34` (`NumericalCases.lean`): `denomLowerBound 3 34 < 1`.
- **Amended statements**:
  - `Papers.arxiv_2012_12655.one_lt_denomLowerBound_three_of_thirtyfive_le` (`NumericalCases.lean`): $1 < E(3, n)$ for all $n \ge 35$.
  - `Papers.arxiv_2012_12655.four_mul_seqA_three_le_succ` and `Papers.arxiv_2012_12655.seqA_three_mid_range_gt_denom` (`NumericalCases.lean`): using $4 a_{k - 1} \le a_k$ for $k \ge 5$, the intermediate range $16 \le n \le 34$ satisfies $2^{n - 1} (\sqrt{3})^{n - 2} \sqrt{2n - 3} < a_{n - 1}$, completing the proof that $1 < D_n$ for all $n \ge 2$ when $c = 3$ (`one_lt_reducedDenom_three` in `SecondSolution.lean`).

### 3. Auxiliary Inequalities in the First Proof of Lemma 1

- **Source location**: `arXiv:2012.12655v1`, Section 2, proof of Lemma 1 (`generalization_01.tex`, lines 102 and 114–116).
- **Note**:
  1. Line 102 states $\frac{c + \sqrt{4 + c^2}}{2} < c < \frac{c + \sqrt{8 + c^2}}{2}$ for the induction basis; however, $\frac{c + \sqrt{4 + c^2}}{2} > c$ for every $c \ge 1$ (and for $n = 4$, the base case of Lemma 1 is $y_3 < x_4 < y_4$, whereas $y_1 < x_2 < y_2$ is the $n = 2$ case).
  2. Lines 114–116 state $\sqrt{1 + x} \ge 1 + \frac{x}{2}$ for all $x > 0$; by concavity of the square root, the strict reverse inequality $\sqrt{1 + x} < 1 + \frac{x}{2}$ holds for every $x > 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2012_12655.erratum_lemma1_base` (`Sequence.lean`): `∀ {c : ℕ}, 1 ≤ c → (c : ℝ) < fixedPt c 1`.
  - `Papers.arxiv_2012_12655.erratum_lemma1_sqrt` (`Sequence.lean`): `∀ {x : ℝ}, 0 < x → Real.sqrt (1 + x) < 1 + x / 2`.
- **Amended statements**:
  - `Papers.arxiv_2012_12655.nat_sub_one_lt_sq_sub_mul_lt`, `Papers.arxiv_2012_12655.fixedPt_lt_seqX_lt_fixedPt_of_two_le`, and `Papers.arxiv_2012_12655.fixedPt_lt_seqX_lt_fixedPt` (`Sequence.lean`): Lemma 1 ($y_{n - 1} < x_n < y_n$) holds for all $c \ge 2$ and all $n \ge 2$ (in particular $n \ge 4$).

### 4. Congruence in the Proof of Corollary 4

- **Source location**: `arXiv:2012.12655v1`, Section 3, proof of Corollary 4 (`generalization_01.tex`, line 225).
- **Note**: The proof evaluates $a_n$ at $n = pm$ for an odd prime $p \nmid c$ and writes "$a_{pm} \equiv 1 \pmod{p}$ by Lemma 3". Lemma 3 yields $a_{pm} \equiv c^{pm} \pmod{p}$, which need not be $\equiv 1 \pmod{p}$ (for example, when $c = 2, p = 3, m = 1$, $a_3 = 14 \equiv 2 \not\equiv 1 \pmod{3}$).
- **Lean counterexample**:
  - `Papers.arxiv_2012_12655.erratum_cor4_proof_mod` (`GeneratingFunction.lean`): `¬ (seqA 2 3 ≡ 1 [MOD 3])`.
- **Formalized statement**:
  - `Papers.arxiv_2012_12655.prime_dvd_seqGcd_imp` (`GeneratingFunction.lean`): Corollary 4 holds as stated because $p \nmid c$ implies $c^{pm} \not\equiv 0 \pmod{p}$ (or evaluating at $n = p(p - 1)m \ge m$ gives $a_n \equiv 1 \pmod{p}$), contradicting $p \mid a_{pm}$.

## Source & Attribution

- **Title**: *A newly-generalized problem from a problem for the Mathematical Olympiad and the methods to solve it*
- **Author(s)**: Yasushi Ieno
- **Copyright**: Copyright © 2020 Yasushi Ieno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.12655 (`arXiv:2012.12655v1`); arXiv math.GM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of Yasushi Ieno's preprint `arXiv:2012.12655v1`.

Given a positive integer $c$, consider the sequence $(x_n)_{n \ge 0}$ defined by
$$x_0 = 1, \qquad x_{n+1} = c + \frac{n}{x_n} \quad (n \ge 0).$$
The paper studies which indices $n$ yield an integer value $x_n \in \mathbb{Z}$, treating both the original Olympiad case $c = 1$ (where $x_n \in \mathbb{Z} \iff n \in \{0, 1, 2, 3\}$) and the generalized family $c \ge 2$ (where $x_n \in \mathbb{Z} \iff n \in \{0, 1\}$) via two independent methods:

1. **First Solution (Section 2, $c \ge 2$)**: Viewing $x_{n+1} = f_n(x_n)$ for $f_n(x) = c + n / x$ with positive fixed point $y_n = \frac{c + \sqrt{4n + c^2}}{2}$, induction establishes the quadratic interval $n - 1 < x_n^2 - c x_n < n$ and fixed-point bracketing $y_{n-1} < x_n < y_n$ for all $n \ge 2$. Since no integer can satisfy $n - 1 < k^2 - c k < n$ (equivalently $4(n - 1) + c^2 < (2k - c)^2 < 4n + c^2$), $x_n \notin \mathbb{Z}$ for all $n \ge 2$.
2. **Second Solution (Section 3, $c = 1$ and $c \ge 2$)**: Writing $x_n = a_n / a_{n-1}$ for the integer recurrence $a_0 = 1$, $a_1 = c$, $a_{n+2} = c a_{n+1} + (n+1) a_n$:
   - The exponential generating function $F(x) = \sum_{n=0}^{\infty} \frac{a_n}{n!} x^n$ solves the formal Cauchy problem $F(0) = 1$, $F'(0) = c$, $F''(x) = (c + x) F'(x) + F(x)$, giving $F(x) = \exp(cx + x^2 / 2)$ and
     $$a_n = \sum_{2s \le n} c^{n - 2s} \binom{n}{2s} (2s - 1)!!.$$
   - For any odd prime $p \mid n$, $a_n \equiv c^n \pmod p$. Combined with $d_{n+1} \mid d_{n+2}$ where $d_n = \gcd(a_n, a_{n-1})$, every prime divisor of $d_n$ divides $2c$.
   - Extracting the coefficient of $x^{2n}$ in $F(x) F(-x) = \exp(x^2)$ yields $d_{n+1} \mid 2^n (2n - 1)!!$. Bounding the $p$-adic valuations of $(2n - 1)!!$ gives
     $$d_n \le 2^{n-1} \left(\prod_{p \mid c,\, p > 2} p^{\frac{1}{p-1}}\right)^{n-2} (2n - 3)^{j/2} \quad (n \ge 2),$$
     where $j$ is the number of distinct odd prime factors of $c$.
   - Together with $a_n \ge \sqrt{n!}$, the reduced denominator $D_n = a_{n-1} / d_n$ satisfies $D_n \ge E(c, n) \to \infty$, proving eventual non-integrality for every $c \ge 1$, completing the classification for $c = 1$, and establishing $D_n > 1$ for all $n \ge 2$ and $c \ge 2$ via a complete case analysis ($2 \mid c$, smallest prime factor $\ge 5$, $9 \mid c$, $3 \parallel c$ with $j \ge 2$, and $c = 3$).

## Module Structure

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| [`Sequence.lean`](Papers/arxiv_2012_12655/Sequence.lean) | Sections 1–2, Section 3 setup | `seqX`, `problemOneSeq`, `seqA`, `seqGcd`, `reducedDenom`, `stepMap`, `fixedPt`, `nat_sub_one_lt_sq_sub_mul_lt`, `fixedPt_lt_seqX_lt_fixedPt`, `first_solution_iff`, `erratum_lemma1_base`, `erratum_lemma1_sqrt` |
| [`PrimeValuationBounds.lean`](Papers/arxiv_2012_12655/PrimeValuationBounds.lean) | Section 3 valuation, asymptotic, and exponent bounds | `oddPrimes`, `primeBaseConst`, `padicValNat_doubleFactorial_two_mul_sub_one`, `nat_le_two_pow_mul_prod_oddPrimes_bound`, `tendsto_sqrt_factorial_div_exp_poly`, `boundEven`, `boundGeFive`, `boundThreeMul` |
| [`GeneratingFunction.lean`](Papers/arxiv_2012_12655/GeneratingFunction.lean) | Section 3 (Remark 2, Lemma 2, EGF, Lemma 3, Corollary 4) | `seqGcd_dvd_seqGcd_succ`, `factorial_le_seqA_sq`, `egfSeqA`, `derivative_derivative_egfSeqA`, `egfSeqA_eq_exp`, `seqA_eq_sum_doubleFactorial`, `seqA_modEq_pow_of_dvd`, `prime_dvd_seqGcd_imp`, `erratum_cor4_proof_mod` |
| [`NumericalCases.lean`](Papers/arxiv_2012_12655/NumericalCases.lean) | Section 3 ($c = 1$ evaluation, $c = 3$ table and thresholds) | `denomLowerBound`, `one_lt_denomLowerBound_one_of_ten_le`, `two_le_denomLowerBound_one_of_twelve_le`, `problemOne_small_values`, `zenka_table_seqA`, `zenka_table_seqGcd`, `one_lt_denomLowerBound_three_of_thirtyfive_le`, `seqA_three_mid_range_gt_denom`, `erratum_eq13_c1_n10`, `erratum_eq21_c3_n30`, `erratum_eq22_c3_n31` |
| [`SecondSolution.lean`](Papers/arxiv_2012_12655/SecondSolution.lean) | Section 3 (Proposition 5, $c = 1$ & $c \ge 2$ solutions) | `egfSeqA_mul_subst_neg_X`, `sum_signed_mul_choose_seqA`, `seqGcd_le_bound`, `denomLowerBound_le_reducedDenom`, `tendsto_denomLowerBound_atTop`, `problemOne_solution_iff`, `denomLowerBoundPow`, `denomLowerBoundPow_lt_reducedDenom`, `one_lt_reducedDenom`, `second_solution_iff` |

## Statement & Proof Notes

Four minor computational and auxiliary-inequality discrepancies in the compiled text of `arXiv:2012.12655v1` were identified and repaired during formalization, with compiling Lean counterexamples and amended statements documented in `## Formalization Notes`:
- In the proof of Lemma 1 (Section 2), the base inequality `(c + √(4 + c^2)) / 2 < c` and square-root bound `√(1 + x) ≥ 1 + x / 2` (`x > 0`) appear with reversed inequality signs (`erratum_lemma1_base`, `erratum_lemma1_sqrt`); Lemma 1 itself holds for all `n ≥ 2`.
- In the proof of Corollary 4 (Section 3), `a_{pm} ≡ 1 (mod p)` does not hold in general when `p ∤ c` (e.g. `a_3 = 14 ≡ 2 (mod 3)` for `c = 2, p = 3, m = 1`, `erratum_cor4_proof_mod`), though `a_{pm} ≡ c^{pm} ≢ 0 (mod p)` suffices for the contradiction.
- For `c = 1` (Section 3, eq. (13)), `E(1, n) ≥ 2` fails at `n = 10` (`E(1, 10) ≈ 1.1765`, `erratum_eq13_c1_n10`) and `n = 11` (`E(1, 11) ≈ 1.8603`, `erratum_eq13_c1_n11`); however, `E(1, n) > 1` holds for all `n ≥ 10` (which suffices for `D_n ≥ 2`) and `E(1, n) ≥ 2` holds for all `n ≥ 12`.
- For `c = 3` (Section 3, eqs. (21)–(22)), `(E(3, 30))^2` is evaluated with `√(29!)` in place of `29!`, yielding a claimed value `≥ 0.423` and concluding `E(3, n) > 1` for `n ≥ 31`. In fact `(E(3, 30))^2 < 0.03` (`erratum_eq21_c3_n30`) and `E(3, n) < 1` for `31 ≤ n ≤ 34` (`erratum_eq22_c3_n31`, `erratum_eq22_c3_n34`); `E(3, n) > 1` holds for all `n ≥ 35`, and the intermediate range `16 ≤ n ≤ 34` is closed via `a_k ≥ 4 a_{k-1}` (`k ≥ 5`).
