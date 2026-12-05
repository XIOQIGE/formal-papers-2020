# Lower-Bounds on the Growth of Power-Free Languages over Large Alphabets

Formalization in Lean 4 of **Matthieu Rosenfeld**, *"Lower-bounds on the growth of power-free languages over large alphabets"*, `arXiv:2008.05192v1` (submitted 2020-08-12).

## Formalization Notes

The notes below record two minor local discrepancies in the compiled source `main.tex` (`arXiv:2008.05192v1`, 2020-08-12), together with their formal counterexamples and amended Lean statements.

### 1. Monotonicity direction of $\alpha(k, x)$ on the extended threshold order

- **Location**: `main.tex`, Section 1 (*Introduction*), line 84 (`arXiv:2008.05192v1`).
- **Source statement**: After extending the strict order $<$ of $\mathbb{R}$ to numbers of the form $x^+$ via $x < y^+ \iff x \le y$ and $x^+ < y \iff x < y$, the text states:
  > *"With this definition $\alpha(k,x)$ is a decreasing function of $x$."*
- **Explanation**: Raising the forbidden-power threshold from $x$ to $y$ (with $x \le y$ in the extended order) relaxes the avoidance condition: every word avoiding powers $\ge x$ (respectively $> x$) also avoids powers $\ge y$ (respectively $> y$). Consequently, the growth rate $\alpha(k, x)$ is **non-decreasing** (`Monotone`), rather than decreasing, in the extended threshold $x$.
- **Lean formalization and counterexample**:
  - Repaired monotonicity theorem: `Papers.arxiv_2008_05192.alphaExt_monotone` (`Papers/arxiv_2008_05192/RatioBounds.lean`).
  - Counterexample under all standing assumptions ($k = 6$, thresholds $6/5 < 3/2$ in $(1, 2)$):
    - `Papers.arxiv_2008_05192.alphaExt_six_six_fifths_le_one` establishes $\alpha(6, 6/5) \le 1$ (from window-distinctness `Language.powerFreeGrowthRate_le_sub`).
    - `Papers.arxiv_2008_05192.two_le_alphaExt_six_three_halves` establishes $2 \le \alpha(6, 3/2)$ (from Lemma 1 with $x = 2$).
    - `Papers.arxiv_2008_05192.not_antitone_alphaExt_six` and `Papers.arxiv_2008_05192.not_strictAnti_alphaExt_six` deduce $\neg \mathrm{Antitone}(\alpha(6, \cdot))$ and $\neg \mathrm{StrictAnti}(\alpha(6, \cdot))$.

### 2. Missing superscript `$^+$` in Lemma 4 (Subsection 2.2)

- **Location**: `main.tex`, Subsection 2.2 (*The second lower bound*), Lemma 4 (unlabelled `lemma` at lines 220–223, `arXiv:2008.05192v1`).
- **Source statement**:
  > *"For any fixed integer $n$ and arbitrarily large integer $k$ the following holds*
  > $$\alpha\left(k,\frac{n}{n-1}\right)\ge k+2-n-\frac{n-1}{k}+O\left(\frac{1}{k^2}\right)\,.$$*"*
- **Explanation**: Lemma 4 omits both the superscript `$^+$` on $\frac{n}{n-1}$ and the standing condition $n \ge 2$ from Theorem 1. Both Lemma 3 (Subsection 2.2) immediately preceding Lemma 4 and eq. `(6)` of Theorem 1 treat $\left(\frac{n}{n-1}^+\right)$-free words, for which the lower bound has constant term $k + 2 - n$. For non-strict $\left(\frac{n}{n-1}\right)$-free words, window distinctness across blocks of length $n - 1$ gives the unconditional upper bound $\alpha\left(k, \frac{n}{n-1}\right) \le k + 1 - n$ for all $k \ge n \ge 2$ (`Language.powerFreeGrowthRate_le_sub`), which contradicts $k + 2 - n - \frac{n-1}{k} + O(1/k^2)$ as $k \to \infty$.
- **Lean formalization and counterexample**:
  - Disproof of the literal un-strictified statement for every integer $n \ge 2$: `Papers.arxiv_2008_05192.not_powerFreeGrowthRate_ge_add_two` (`Papers/arxiv_2008_05192/RadicalAsymptotics.lean`), proved via `Language.powerFreeGrowthRate_le_sub`.
  - Concrete case $n = 3$ ($\beta = 3/2 \in [9/8, 2)$): `Papers.arxiv_2008_05192.not_powerFreeGrowthRate_ge_add_two_three`.
  - Amended theorem with `Language.strictPowerFreeGrowthRate` ($\alpha\left(k, \frac{n}{n-1}^+\right)$) under $2 \le n$: `Papers.arxiv_2008_05192.taylorexpansion_strict` (`Papers/arxiv_2008_05192/MainResults.lean`).

## Source & Attribution

- **Title**: *Lower-bounds on the growth of power-free languages over large alphabets*
- **Author(s)**: Matthieu Rosenfeld
- **Copyright**: Copyright © 2020 Matthieu Rosenfeld (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.05192 (`arXiv:2008.05192v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no additional axioms.

- **Unconditionally proved results**:
  - Fractional powers (`List.IsFractionalPower`), period equivalence (`List.isFractionalPower_iff_hasBoundedPeriod`), $\beta$-free and $\beta^+$-free words (`List.IsPowerFreeWord`, `List.IsStrictPowerFreeWord`), $t$-tail-bounded avoidance (`List.IsBoundedTailPowerFreeWord`, `List.IsBoundedTailStrictPowerFreeWord`), factorial languages, and Fekete's convergence theorem (`Language.IsFactorial.tendsto_growthRate`).
  - Alphabet invariance over any $k$-letter finite type including `{1, ..., k}` (`↥(Finset.Icc 1 k)` via `Language.powerFree_growthRate_Icc` and `Language.strictPowerFree_growthRate_Icc`), the window-distinctness upper bound `α(k, n / (n - 1)) ≤ k + 1 - n` (`Language.powerFreeGrowthRate_le_sub`), and extended threshold order monotonicity (`alphaExt_monotone`).
  - Step-ratio induction bounds (Lemma 1 and Lemma 3), automatic deduction of $n < k$ from the quadratic step-ratio inequalities (`lt_of_first_quad_ineq`, `lt_of_second_quad_ineq`), closed-form radical lower bounds (`firstRadicalBound_le_powerFreeGrowthRate`, `secondRadicalBound_le_strictPowerFreeGrowthRate`, `secondRadicalBound_le_strictPowerFreeGrowthRate_of_succ_le`), Taylor expansions at $0$ (`taylorProfile_isBigO_cube`), Lemma 2 (`taylorexpansion`), the repaired Lemma 4 (`taylorexpansion_strict`), Theorem 1 (`mainth`, `mainth_Icc`), explicit-constant $C / k^2$ forms, and concrete numeric benchmarks.
- **Explicitly conditional results and external citations**:
  - Shur's conjecture (`Language.ShurPowerFreeGrowthConjecture`) and Rosenfeld's 2-tail-bounded conjecture (`Language.RosenfeldBoundedTailGrowthConjecture`) are formalized as `Prop` predicates and assumed only as explicit hypotheses on the paper's conditional statements: `small variation` (`small_variation_of_shurConjecture`), `big jump` (`big_jump_of_shurConjecture`), `Conjecture 2 → Conjecture 1` (`shurConjecture_of_rosenfeldBoundedTailConjecture`), and $O(1 / k^2)$-tightness of the radical lower bounds under either conjecture.
  - Shur's external upper-bound theorem (Shur, 2014) for $n \le 9$ — cited in the abstract and introduction to conclude that Conjecture 1 holds for $\frac{9}{8} \le \beta < 2$ — is an external literature citation and is not formalized here.

## Module Structure & Source Mapping

| Source Location (`main.tex`) | Module | Key Lean Declarations |
| --- | --- | --- |
| Abstract & Sec. 1 (square-free words, fractional powers, Fekete growth rate) | `PaperLib.Combinatorics.Words.FractionalPower` | `List.IsFractionalPower`, `List.IsPowerFreeWord`, `List.IsStrictPowerFreeWord`, `List.isPowerFreeWord_two_iff_isSquareFree`, `List.isStrictPowerFreeWord_two_iff_isOverlapFreeWord`, `Language.IsFactorial.tendsto_growthRate`, `Language.powerFreeGrowthRate`, `Language.strictPowerFreeGrowthRate`, `Language.powerFreeGrowthRate_le_sub` |
| Sec. 1, Conjecture 1 (eqs. `(1)`–`(2)`) | `PaperLib.Combinatorics.Words.FractionalPower` | `Language.ShurPowerFreeGrowthConjecture` |
| Sec. 1, extended threshold order (`x`, `x^+`, lines 79–84) | `Papers/arxiv_2008_05192/RatioBounds.lean` | `PowerThreshold`, `alphaExt`, `alphaExt_monotone`, `not_antitone_alphaExt_six` |
| Sec. 1, eqs. `(3)`–`(4)` (lines 85–90) | `Papers/arxiv_2008_05192/RatioBounds.lean` | `small_variation_of_shurConjecture`, `small_variation_of_shurConjecture_sub_one`, `big_jump_of_shurConjecture` |
| Sec. 2.1, Lemma 1 (proof uses eq. `(7)`) | `Papers/arxiv_2008_05192/RatioBounds.lean` | `lt_of_first_quad_ineq`, `countOfLength_powerFree_succ_ge`, `lowboundlemma`, `lowboundlemma_Icc`, `le_powerFreeGrowthRate_of_quad` |
| Sec. 2.2, Lemma 3 (proof uses eq. `(9)`) | `Papers/arxiv_2008_05192/RatioBounds.lean` | `lt_of_second_quad_ineq`, `countOfLength_strictPowerFree_succ_ge`, `lowboundlemma2`, `lowboundlemma2_Icc`, `le_strictPowerFreeGrowthRate_of_quad` |
| Sec. 2.1–2.2, eq. `(8)` & Taylor profile `f(y)` | `Papers/arxiv_2008_05192/RadicalAsymptotics.lean` | `firstRadicalBound`, `secondRadicalBound`, `secondRadicalBound_eq_firstRadicalBound_succ`, `taylorProfile`, `isGreatest_quad_firstRadicalBound`, `isGreatest_quad_secondRadicalBound`, `taylorProfile_isBigO_cube`, `firstRadicalBound_sub_isBigO`, `secondRadicalBound_sub_isBigO` |
| Sec. 2.2, Lemma 4 disproof (lines 220–223) | `Papers/arxiv_2008_05192/RadicalAsymptotics.lean` | `not_powerFreeGrowthRate_ge_add_two`, `not_powerFreeGrowthRate_ge_add_two_three` |
| Sec. 2, Theorem 1 (eqs. `(5)`–`(6)`), Lemma 2, repaired Lemma 4 | `Papers/arxiv_2008_05192/MainResults.lean` | `firstRadicalBound_le_powerFreeGrowthRate`, `secondRadicalBound_le_strictPowerFreeGrowthRate`, `taylorexpansion`, `taylorexpansion_strict`, `mainth`, `mainth_Icc`, `exists_const_powerFreeGrowthRate_ge`, `exists_const_strictPowerFreeGrowthRate_ge` |
| Sec. 3, Conclusion & Conjecture 2 (eqs. `(10)`–`(11)`, lines 231–245) | `PaperLib.Combinatorics.Words.FractionalPower` & `Papers/arxiv_2008_05192/MainResults.lean` | `Language.RosenfeldBoundedTailGrowthConjecture`, `alphaPrime`, `alphaPrimePlus`, `alphaPrimeExt`, `alphaExt_le_alphaPrimeExt`, `shurConjecture_of_rosenfeldBoundedTailConjecture`, `powerFreeGrowthRate_sub_firstRadicalBound_isBigO_of_shurConjecture`, `strictPowerFreeGrowthRate_sub_secondRadicalBound_isBigO_of_shurConjecture`, `powerFreeGrowthRate_sub_firstRadicalBound_isBigO_of_rosenfeldConjecture`, `strictPowerFreeGrowthRate_sub_secondRadicalBound_isBigO_of_rosenfeldConjecture` |
