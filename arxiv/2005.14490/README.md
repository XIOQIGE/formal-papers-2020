# Binomial Coefficients in a Row of Pascal's Triangle from Extension of Power of Eleven: Newton's Unfinished Work

Lean 4 formalization of all definitions, inequalities, intermediate lemmas, propositions, corollaries, main theorem, and concrete worked examples from `arXiv:2005.14490v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Binomial Coefficients in a Row of Pascal's Triangle from Extension of Power of Eleven: Newton's Unfinished Work*
- **Author(s)**: Md. Shariful Islam, Md. Robiul Islam, Md. Shorif Hossan, Md. Hasan Kibria
- **Copyright**: Copyright © 2020 Md. Shariful Islam, Md. Robiul Islam, Md. Shorif Hossan, Md. Hasan Kibria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.14490 (`arXiv:2005.14490v1`); arXiv math.HO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For any $n \in \mathbb{N}$, let $\Theta(n) = \lfloor \log_{10} \binom{n}{\lfloor n/2 \rfloor} \rfloor$ be the number of zeros inserted between $1$ and $1$ in $11$ to form the extended base
$$1\Theta 1 = 10^{\Theta(n) + 1} + 1.$$
Because every entry $\binom{n}{r}$ in row $n$ of Pascal's triangle is bounded by the central binomial coefficient $\binom{n}{\lfloor n/2 \rfloor} \le 10^{\Theta(n) + 1} - 1$, each entry fits cleanly inside a block of $\Theta(n) + 1$ decimal digits without carry overflow across block boundaries. Partitioning the decimal expansion of $(1\Theta 1)^n$ from the right into blocks of width $\Theta(n) + 1$ yields the entire $(n+1)$-th row $\binom{n}{0}, \binom{n}{1}, \dots, \binom{n}{n}$ of Pascal's triangle.

All results are proved under standard Lean axioms without external axioms or conjectures.

## Source-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (, lines 143–256) | `Papers/arxiv_2005_14490/Basic.lean`, `Examples.lean` | `pascalEntry`, `pascalRow`, `elevenWithZeros`, `digitBlock`, `example_pascalRows_zero_to_six`, `example_powers_of_eleven`, `example_powers_of_101`, `example_1001_pow_nine`, `example_1001_pow_ten` |
| Section III, Equations `(1)`–`(3)` (lines 257–365) | `Papers/arxiv_2005_14490/Basic.lean` | `zeroCount`, `zeroCount_eq_natLog`, `zeroCount_eq_floor`, `extendedElevenBase`, `choose_le_centralBinom`, `ten_pow_le_centralBinom`, `centralBinom_lt_ten_pow`, `centralBinom_le_ten_pow_sub_one`, `partialBinomSum` |
| Section III, Lemma 1 (, lines 367–392) | `Papers/arxiv_2005_14490/MainTheorem.lean` | `lemma1_partialBinomSum_lt` |
| Section III, Proposition 1 (, lines 394–420) | `Papers/arxiv_2005_14490/MainTheorem.lean` | `proposition1_pow_mod_eq` |
| Section III, Corollary 1 (, lines 422–429) | `Papers/arxiv_2005_14490/MainTheorem.lean` | `corollary1_partialBinomSum_lt`, `corollary1_digits_length_le` |
| Section III, Corollary 2 (, lines 431–456) | `Papers/arxiv_2005_14490/MainTheorem.lean` | `corollary2_leftmost_digits`, `corollary2_leftmost_digits_ofDigits` |
| Section III, Theorem 1 & `n = 15, 16, 51` (lines 270–350, 458–463) | `Papers/arxiv_2005_14490/MainTheorem.lean`, `Examples.lean` | `theorem1_digitBlock_eq_choose`, `theorem1_digitBlock_ofDigits_eq_choose`, `theorem1_pascalRow_eq_digitBlocks`, `example_10001_pow_fifteen`, `example_100001_pow_sixteen`, `example_row_fifty_one_central` |
