# Formalization of *A Couple of Transcendental Prime-Representing Constants* (`arXiv:2012.11750v2`)

## Formalization Notes

All references below are to the compiled manuscript `main.tex` (`arXiv:2012.11750v2`). None of the items below affects the two main theorems (Theorem 1 and Theorem 2); in each case the Lean formalization provides a concrete counterexample to the intermediate statement as written and proves the sharp amended statement.

### 1. Boundary Condition in the Second Hardy–Wright Recurrence (Eq. (2), `main.tex` lines 122–127)

- **Compiled source claim**: For any positive integer $r$ satisfying $p_n \le r^n$ for all $n \ge 1$ (in particular $r = 2$, and more elementarily $r = 4$) and $\beta = \sum_{k=1}^{\infty} p_k / r^{k^2}$, Eq. (2) states
  $$p_n = \lfloor r^{n^2} \beta \rfloor - r^{2n-1} \lfloor r^{(n-1)^2} \beta \rfloor$$
  without explicitly specifying $n \ge 2$ (or $r \ge 3$).
- **Note**: When $r = 2$ and $n = 1$, $\beta = 2/2 + 3/2^4 + 5/2^9 + \dots \in [1, 3/2)$, so $\lfloor 2^0 \beta \rfloor = 1$ and $\lfloor 2^1 \beta \rfloor = 2$, making the right-hand side $\lfloor 2 \beta \rfloor - 2^1 \lfloor \beta \rfloor = 2 - 2 \cdot 1 = 0 \neq 2 = p_1$. (By contrast, Hardy and Wright state this formula for $r = 10$ or with the initial case $p_1 = \lfloor r \beta \rfloor$ handled separately.)
- **Lean counterexample**: `Papers.arxiv_2012_11750.hardyWrightConstTwo_two_n_one_ne` (`Papers/arxiv_2012_11750/PrimeSeries.lean`) proves
  `⌊(2 : ℝ) ^ (1 ^ 2) * hardyWrightConstTwo 2⌋ - (2 : ℤ) ^ (2 * 1 - 1) * ⌊(2 : ℝ) ^ ((1 - 1) ^ 2) * hardyWrightConstTwo 2⌋ ≠ (Nat.nth Nat.Prime (1 - 1) : ℤ)`.
- **Amended statements**:
  - `Papers.arxiv_2012_11750.hardyWrightConstTwo_floor_one`: $p_1 = \lfloor r \beta \rfloor$ for all $r \ge 2$.
  - `Papers.arxiv_2012_11750.hardyWrightConstTwo_prime_recurrence`: Eq. (2) for all $r \ge 2$ and $n \ge 2$.
  - `Papers.arxiv_2012_11750.hardyWrightConstTwo_prime_recurrence_of_three_le`: Eq. (2) for all $r \ge 3$ and $n \ge 1$.

### 2. Intermediate Tail-Term Inequality in the Preliminary Lemma Proof (`main.tex` lines 224–231)

- **Compiled source claim**: Under the hypotheses $f(k) \ge 2^{k+1} f(k-1)$ and $f(k-1) \mid f(k)$ ($k \ge 2$), the proof of the Preliminary Lemma writes for $k > n + 1$:
  $$\frac{f(n)}{f(k)} p_k \le 2^{-n-2} \cdot 2^{-n-3} \cdots 2^{-k-2} \cdot 2^{-k-1} \cdot 2^k \le 2^{-k-3}$$
  and sums these bounds to $\frac{1}{2} + \sum_{k=n+2}^{\infty} 2^{-k-3} = \frac{1}{2} + \frac{1}{2^{n+4}} < 1$.
- **Note**: When $k = n + 2$, the middle product has only two exponential factors from the denominator ($2^{-n-2} \cdot 2^{-n-3} = 2^{-(k+1)} \cdot 2^{-k}$) multiplied by $2^k$, yielding $2^{-(k+1)}$ rather than $2^{-k-3}$ (for $n = 1, k = 3$, the product of the factors $2^{-n-2} \cdots 2^{-k-1}$ equals $2^{-3} \cdot 2^{-4} = 2^{-7}$, and $2^{-7} \cdot 2^3 = 2^{-4} = 1/16 > 1/64 = 2^{-3-3}$). With the minimal admissible function $f(1) = 1$, $f(k) = 2^{3 + 4 + \dots + (k+1)}$ (`main.tex` line 249), at $n = 1$ and $k = 3$ we have $f(3) = 2^{3+4} = 128$ and $p_3 = 5$, so $\frac{f(1)}{f(3)} p_3 = \frac{5}{128} > \frac{1}{64} = 2^{-3-3}$. (For $k \ge n + 3$ the product does satisfy $\le 2^{-k-3}$, because $2^{-(k+1)} \cdot 2^{-k} \cdots \le 2^{-(2k+1)}$ leaves $2^{-(k+1)}$ after multiplying by $2^k$, and at $k \ge n+3 \ge 4$ the additional factor $2^{-(n+2)} \le 2^{-3}$ makes the bound even sharper; only $k = n + 2$ exceeds $2^{-k-3}$.)
- **Lean counterexample**: `Papers.arxiv_2012_11750.minimalPrimeScale_tail_term_three_gt` (`Papers/arxiv_2012_11750/PrimeSeries.lean`) proves `minimalPrimeScale` satisfies all hypotheses of the Preliminary Lemma (`minimalPrimeScale_pos`, `minimalPrimeScale_growth`, `minimalPrimeScale_dvd`) and yet
  `1 / (2 : ℝ) ^ (3 + 3) < (minimalPrimeScale 1 : ℝ) / (minimalPrimeScale 3 : ℝ) * (Nat.nth Nat.Prime 2 : ℝ)`.
- **Amended statements**: `Papers.arxiv_2012_11750.primeSeries_tail_term_le` proves the sharp bound $\frac{f(n)}{f(k)} p_k \le 2^{-(k+1)}$ for all $k \ge n + 2$, and `Papers.arxiv_2012_11750.primeSeries_tail_le` / `Papers.arxiv_2012_11750.primeSeries_tail_lt_one` sum the tail to $\frac{1}{2} + \frac{1}{2^{n+2}} < 1$, confirming that the Preliminary Lemma statement (`Papers.arxiv_2012_11750.preliminary_lemma`) holds verbatim.

### 3. Growth Hypothesis for $f(k) = r^k a^{k!}$ at $k = 2$, $r = a = 2$ (`main.tex` lines 251–255 and 317)

- **Compiled source claim**: In Section 2 (`main.tex` lines 251–255), the text remarks that $f(k) = r^k a^{k!}$ satisfies the hypotheses of the Preliminary Lemma for all $r, a \ge 2$, and the proof of Theorem 1 (`main.tex` line 317) derives Eq. (3) directly from the Preliminary Lemma with $r = a \ge 2$, $f(k) = a^{k + k!}$.
- **Note**: At $k = 2$, the growth inequality $f(2) \ge 2^3 f(1)$ reads $r^2 a^2 \ge 8 r a$, which is equivalent (for $r, a \ge 1$) to $r a \ge 8$. When $r = a = 2$ (and likewise for $(r, a) \in \{(2, 2), (2, 3), (3, 2)\}$), $2^3 f(1) = 32 > 16 = f(2)$, so the $k = 2$ growth hypothesis of the Preliminary Lemma is not satisfied at $a = 2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2012_11750.powMulPowFactorial_growth_iff_at_two` (`Papers/arxiv_2012_11750/PrimeSeries.lean`): proves `2 ^ 3 * (r ^ 1 * a ^ Nat.factorial 1) ≤ r ^ 2 * a ^ Nat.factorial 2 ↔ 8 ≤ r * a` for $r, a \ge 1$.
  - `Papers.arxiv_2012_11750.liouvillePrimeConst_scale_growth_two_false` (`Papers/arxiv_2012_11750/LiouvilleConstant.lean`): proves `¬ (2 ^ (2 + 1) * 2 ^ (1 + Nat.factorial 1) ≤ 2 ^ (2 + Nat.factorial 2))`.
- **Amended statements**:
  - `Papers.arxiv_2012_11750.powMulPowFactorial_growth_of_three_le`: the Preliminary Lemma growth inequality holds for all $k \ge 3$ and all $r, a \ge 2$ (and for all $k \ge 2$ whenever $r a \ge 8$, `Papers.arxiv_2012_11750.powMulPowFactorial_growth_of_eight_le`).
  - `Papers.arxiv_2012_11750.liouvillePrimeConst_floor_one` and `Papers.arxiv_2012_11750.liouvillePrimeConst_prime_recurrence`: Theorem 1 (Eq. (3) and $p_1 = \lfloor a^2 \mu \rfloor$) remains valid for all $a \ge 2$ (including $a = 2$), because at $n = 1$ the $k = 2$ term contributes $p_2 / a^2 = 3 / a^2 \le 3 / 4$ and the remaining tail ($k \ge 3$) is at most $\frac{1}{4}(1/2 + 1/16) = 9/64$, giving scaled tail $\le 3/4 + 9/64 = 57/64 < 1$.

### 4. Intermediate Exponent Inequality in the Proof of Theorem 2 (`main.tex` line 344)

- **Compiled source claim**: In the proof of Theorem 2 (`main.tex` line 344), with $s_j = a^{j + m^j}$ ($a \ge 2$, $m \ge 3$), the proof writes:
  > "Moreover, observe that $(s_j / a^j)^m \ge s_j^{m - 1/2}$ if and only if $s_j \ge a^{2jm}$, and this inequality holds for $j \ge 2$ because $j + m^j \ge 2jm$ (recall that $m \ge 3$)."
- **Note**: At $m = 3$ and $j = 2$, $j + m^j = 2 + 3^2 = 11 < 12 = 2 \cdot 2 \cdot 3 = 2jm$, so $s_2 = a^{11} < a^{12} = a^{2jm}$ and consequently $(s_2 / a^2)^3 = a^{27} < a^{55/2} = s_2^{3 - 1/2}$ for every $a \ge 2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2012_11750.roth_proof_exponent_two_three_lt` (`Papers/arxiv_2012_11750/RothConstant.lean`): proves `(2 + 3 ^ 2 : ℕ) < 2 * 2 * 3`.
  - `Papers.arxiv_2012_11750.roth_proof_step_two_three_false` (`Papers/arxiv_2012_11750/RothConstant.lean`): proves `((a : ℝ) ^ (3 ^ 2)) ^ 3 < ((a : ℝ) ^ (2 + 3 ^ 2)) ^ ((3 : ℝ) - 1 / 2)` for every $a \ge 2$.
- **Amended statements**:
  - `Papers.arxiv_2012_11750.roth_proof_exponent_le`: $2 j m \le j + m^j$ holds for all $m \ge 3$ and $j \ge 3$ (and from $j \ge 2$ whenever $m \ge 4$, `Papers.arxiv_2012_11750.roth_proof_exponent_le_of_four_le`).
  - `Papers.arxiv_2012_11750.rothPrimeConst_approx_bound` and `Papers.arxiv_2012_11750.transcendental_rat_rothPrimeConst`: applying the estimate for $j \ge 3$ still produces infinitely many rational approximations satisfying $|\nu - r_j / s_j| < s_j^{-(2 + 1/4)}$, so Theorem 2 holds verbatim for all $a \ge 2, m \ge 3$.

## Source & Attribution

- **Title**: *A Couple of Transcendental Prime-Representing Constants*
- **Author**: Juan Luis Varona (Departamento de Matemáticas y Computación, Universidad de La Rioja)
- **Copyright**: Copyright © 2020 Juan Luis Varona (retained under the Creative Commons license; no separate copyright notice is embedded in the LaTeX source file).
- **Source**: `https://arxiv.org/abs/2012.11750` (`arXiv:2012.11750v2`, compiled manuscript `main.tex`; published in *Amer. Math. Monthly* **128** (2021), no. 10, 922–928; DOI: `10.1080/00029890.2021.1977885`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source preprint is licensed as-is without warranties, as set out in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2012_11750.lean`, `Papers/arxiv_2012_11750/*.lean`, and `Papers/arxiv_2012_11750/README.md`) is an AI-generated adapted work translating the definitions, theorems, lemmas, and proofs of the source article into Lean 4 (`v4.36.0`), with formal repairs and counterexamples for four minor statement/proof-step discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original author or publisher is implied.

## Overview & Scope

This directory formalizes in Lean 4 (`v4.36.0`, `module` system) the main results and supporting machinery of Juan Luis Varona's *A Couple of Transcendental Prime-Representing Constants* (`arXiv:2012.11750v2`).

- **Scope**: Formalizes all formal mathematical statements in the compiled manuscript `main.tex`, covering the Hardy–Wright prime-representing series (Eq. (1), Eq. (2)), algebraic degree and transcendence criteria, the Preliminary Lemma, the minimal admissible scale function and Section 2 remark scales, Liouville's and Roth's theorems in rational-approximation form, and both main theorems (Theorem 1 / Eq. (3) and Theorem 2 / Eq. (4)). Narrative/historical discussion in Section 1 concerning Mills' constant, Wright's constant, the Buenos Aires constant, and Hermite's theorem for `e` is not formalized here.

## Section-to-Module Map

| Source section / result | Module | Key declarations (`namespace Papers.arxiv_2012_11750`) |
|:--- |:--- |:--- |
| Section 1, Hardy–Wright Eq. (1) | [PrimeSeries.lean](Papers/arxiv_2012_11750/PrimeSeries.lean) | `hardyWrightConstOne`, `hardyWrightConstOne_prime_recurrence` |
| Section 1, Hardy–Wright Eq. (2) | [PrimeSeries.lean](Papers/arxiv_2012_11750/PrimeSeries.lean) | `hardyWrightConstTwo`, `hardyWrightConstTwo_floor_one`, `hardyWrightConstTwo_prime_recurrence`, `hardyWrightConstTwo_prime_recurrence_of_three_le`, `hardyWrightConstTwo_two_n_one_ne` |
| Section 1, Algebraic degree & transcendence (`ℚ` vs `ℤ`) | [ApproximationTheorems.lean](Papers/arxiv_2012_11750/ApproximationTheorems.lean) | `transcendental_rat_iff_int`, `isAlgebraic_natDegree_eq_iff_exists_irreducible_int`, `transcendental_int_iff_forall_irreducible_int_ne_zero`, `irrational_of_isAlgebraic_two_le_natDegree` |
| Section 1, Theorem 1 (Eq. (3)) | [LiouvilleConstant.lean](Papers/arxiv_2012_11750/LiouvilleConstant.lean) | `liouvillePrimeConst`, `liouvillePrimeConst_floor_one`, `liouvillePrimeConst_prime_recurrence`, `theorem_one`, `theorem_one_int` |
| Section 1, Theorem 2 (Eq. (4)) | [RothConstant.lean](Papers/arxiv_2012_11750/RothConstant.lean) | `rothPrimeConst`, `rothPrimeConst_floor_one`, `rothPrimeConst_prime_recurrence`, `theorem_two`, `theorem_two_int` |
| Section 2, Bertrand bound & Preliminary Lemma | [PrimeSeries.lean](Papers/arxiv_2012_11750/PrimeSeries.lean) | `nth_prime_le_two_pow`, `primeSeries`, `primeSeries_tail_le`, `primeSeries_tail_lt_one`, `irrational_primeSeries_of_tail_lt`, `floor_mul_primeSeries_eq_sum`, `prime_eq_floor_sub_mul_floor_of_eq_sum`, `primeSeries_floor_one`, `primeSeries_recurrence`, `preliminary_lemma` |
| Section 2, Minimal scale & remark scales | [PrimeSeries.lean](Papers/arxiv_2012_11750/PrimeSeries.lean) | `minimalPrimeScale`, `minimalPrimeScale_le_of_admissible`, `minimalPrimeScale_tail_term_three_gt`, `powMulPowPow_growth`, `powMulPowPow_dvd`, `powMulPowFactorial_growth_iff_at_two`, `powMulPowFactorial_growth_of_three_le`, `powMulPowFactorial_growth_of_eight_le`, `powMulPowFactorial_dvd` |
| Section 3, Liouville's & Roth's theorems | [ApproximationTheorems.lean](Papers/arxiv_2012_11750/ApproximationTheorems.lean) | `liouville_theorem_pairs`, `liouville_theorem_rat`, `roth_theorem_pairs`, `roth_theorem_rat` |
| Section 3, Proof of Theorem 1 | [LiouvilleConstant.lean](Papers/arxiv_2012_11750/LiouvilleConstant.lean) | `irrational_liouvillePrimeConst`, `liouvillePrimeConst_rational_approx`, `transcendental_rat_liouvillePrimeConst`, `transcendental_int_liouvillePrimeConst`, `liouvillePrimeConst_scale_growth_two_false` |
| Section 3, Proof of Theorem 2 | [RothConstant.lean](Papers/arxiv_2012_11750/RothConstant.lean) | `irrational_rothPrimeConst`, `rothPrimeConst_tail_approx`, `roth_proof_exponent_two_three_lt`, `roth_proof_step_two_three_false`, `roth_proof_exponent_le`, `rothPrimeConst_approx_bound`, `transcendental_rat_rothPrimeConst`, `transcendental_int_rothPrimeConst` |
| Umbrella export | [../arxiv_2012_11750.lean](Papers/arxiv_2012_11750/) | Re-exports all four modules |
| Statement discrepancies & repairs | `## Formalization Notes` | Counterexamples and sharp amended hypotheses |
