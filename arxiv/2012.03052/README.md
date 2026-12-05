# Formalization of `arXiv:2012.03052v3` — *Sequence elimination function and the formulas of prime numbers*

- **Paper**: Ahmed Diab, *Sequence elimination function and the formulas of prime numbers*
  ([arXiv:2012.03052v3](https://arxiv.org/abs/2012.03052v3), DOI `10.17654/ME021010007`)
- **Root module**: `Papers/arxiv_2012_03052.lean` (`Papers.«arxiv_2012_03052»`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
  `sorry` or custom axioms.

## Formalization Notes

No substantive divergences were identified during the formalization of Ahmed Diab,
*Sequence elimination function and the formulas of prime numbers*
([arXiv:2012.03052v3](https://arxiv.org/abs/2012.03052v3), DOI `10.17654/ME021010007`). Routine
standing assumptions from the text—such as `0 < y` for the count of integers between consecutive
terms of the eliminated progression and `1 ≤ x₁` for its initial term in the positive integers—are
made explicit in the Lean theorem signatures.

## Source & Attribution

- **Title**: *Sequence elimination function and the formulas of prime numbers*
- **Author(s)**: Ahmed Diab
- **Source**: [https://arxiv.org/abs/2012.03052v3](https://arxiv.org/abs/2012.03052v3) (`arXiv:2012.03052v3`,
  submitted `2020-12-05`, updated `2021-02-12`, DOI `10.17654/ME021010007`)
- **Copyright**: Copyright © 2020 Ahmed Diab (retained by the original author(s) /
  copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2012_03052.lean` and
  `Papers/arxiv_2012_03052/**/*.lean`) and accompanying `README.md` files are a
  modified, adapted work generated autonomously by AI from the source preprint: informal
  definitions, derivations, and interval claims were translated into Lean 4 declarations with
  machine-checked proofs (see `## Formalization Notes` for formalization notes). Original paper source files are not
  redistributed here. Nothing in this formalization implies endorsement by, or affiliation with,
  the original authors or copyright holders.

## Overview

1. **Sequence Elimination Function (SEF), Inverse (ISEF), and Sequential Elimination
   (`Elimination.lean`)**:
   - Formalizes `sef y c n = ⌊((y + 1) * n + c) / y⌋` (Eqs. `(2.1)`–`(2.6)`), the additive form
     `n + ⌊(n + c) / y⌋ = sef y c n`, the difference-parameterized form with `y = x₂ - x₁ - 1`,
     the calculation of the shift constant `c = y - x₁` (`sef_const_eq_iff`, `sef_at_first`),
     sharpness of the condition `x₁ ≤ y + 1` (`sef_one_le_zero_sharp`), and the bijection from
     `{n : ℤ | 1 ≤ n}` onto `{p : ℤ | 1 ≤ p ∧ ¬ (y + 1 ∣ p - x₁)}` (`sef_pos_image_eq`,
     `sef_pos_image_eq_exists`).
   - Formalizes `isef y c p = ⌈(y * p - c) / (y + 1)⌉` (Eqs. `(2.8)`–`(2.13)`), the subtractive form
     `⌈p - (p + c) / (y + 1)⌉`, left-inverse cancellation `isef y c (sef y c n) = n` for all
     `0 < y` and `n : ℤ`, right-inverse cancellation away from the eliminated progression,
     repetition `isef y c p = isef y c (p + 1)` along the eliminated sequence, and Examples (1)–(2).
   - Develops `elimList` and `elimListInv` for composing SEFs and ISEFs sequentially over any
     strictly increasing finite list of residues modulo `M`, proving strict monotonicity,
     quasi-periodicity, exact sifted image characterization, and two-sided inverse bijections.
2. **Explicit Formulas for Primes `2`, `3`, `5`, and `7` (`SmallPrimes.lean`)**:
   - Formalizes every explicit equation `(3.1)`–`(3.9)` (`formulaEq14`, `formulaEq15`,
     `stepEq16`, `formulaEq17`, `stepEq18`, `formulaEq19`, `stepEq20`, `formulaEq21`, `kEq22`,
     `bEq22`, `formulaEq22`) together with their explicit `isef`-based inverses (`invFormulaEq15`,
     `invFormulaEq17`, `invFormulaEq19`, `invFormulaEq21`, `invFormulaEq22`).
   - Proves exact prime-interval generation on `]2, 3^2[`, `]3, 5^2[`, `]5, 5^2[` (intermediate
     stage `(3.6)` with `formulaEq19 7 = 25`), `]5, 7^2[`, and `]7, 11^2[`.
3. **General Open-Interval Theorem and Inductive Construction (`IntervalTheorem.lean`,
   `Generalization.lean`)**:
   - Proves the Section 3.5 open-interval theorem `siftedSet_inter_Ioo_eq_primes` for every stage
     `j : ℕ`: the integers `m > 1` coprime to `primorialUpTo j = ∏ i ≤ j, P_i` in `]P_j, P_{j+1}^2[`
     are precisely all primes in `]P_j, P_{j+1}^2[`.
   - Constructs `generalPrimeFormula j` (`A(P_j)^M`), `generalPrimeFormulaInv j` (`A^{-1}(P_j)^M`),
     `stageCount j` (`M`), and the partial-stage variants `generalPrimeFormulaStage` /
     `generalPrimeFormulaStageInv`, proving for all `j : ℕ` that `generalPrimeFormula j` maps
     `{n : ℤ | 1 ≤ n}` strictly increasingly and bijectively onto `siftedSet j` (`generalPrimeFormula_interval`)
     with exact inverse `generalPrimeFormulaInv j`.
   - Identifies `A(2)^1`, `A(3)^2`, `A(5)^3`, `A(5)^4`, and `A(7)^{12}` literally with
     `formulaEq15`, `formulaEq17`, `formulaEq19`, `formulaEq21`, and `formulaEq22`, together with
     concrete evaluation witnesses across each open interval and at the square upper endpoints.

## Paper-to-Lean Correspondence

| Paper Item (`Sequence_elimination_function_and_the_formulas_of_prime_numbers.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Eqs. `(2.1)`–`(2.7)` | `Elimination.lean` | `sef`, `sef_eq_add_floor`, `sef_seq_eq`, `sef_const_eq_iff`, `sef_at_first`, `sef_strictMono`, `sef_one_le_zero_sharp`, `sef_pos_image_eq`, `sef_pos_image_eq_exists` |
| Sec. 2.1, Example (1) | `Elimination.lean` | `example1_const`, `example1_sef_values` |
| Sec. 2.2, Eqs. `(2.8)`–`(2.13)` | `Elimination.lean` | `isef`, `isef_eq_sub_ceil`, `isef_seq_eq`, `isef_sef`, `sef_isef_of_not_dvd`, `isef_eq_succ_iff`, `sef_pos_bijOn`, `isef_pos_bijOn` |
| Sec. 2.2, Example (2) & `1, 2 ↦ 1` note | `Elimination.lean` | `example2_isef_sef`, `example2_isef_values`, `example_isef_one_two` |
| Sec. 3.1, Prime 2, Eqs. `(3.1)`–`(3.2)` | `SmallPrimes.lean`, `Generalization.lean` | `formulaEq14`, `formulaEq15`, `formulaEq15_pos_image_eq`, `formulaEq15_interval`, `invFormulaEq15`, `formulaEq15_values_interval` |
| Sec. 3.2, Prime 3, Eqs. `(3.3)`–`(3.4)` | `SmallPrimes.lean`, `Generalization.lean` | `stepEq16`, `formulaEq17`, `formulaEq17_pos_image_eq`, `formulaEq17_interval`, `invFormulaEq17`, `formulaEq17_values_interval` |
| Sec. 3.3, Prime 5, Eqs. `(3.5)`–`(3.8)` | `SmallPrimes.lean`, `Generalization.lean` | `stepEq18`, `formulaEq19`, `formulaEq19_interval`, `formulaEq19_at_seven`, `invFormulaEq19`, `stepEq20`, `formulaEq21`, `formulaEq21_interval`, `invFormulaEq21`, `formulaEq21_values_interval` |
| Sec. 3.4, Prime 7, Eq. `(3.9)` | `SmallPrimes.lean`, `Generalization.lean` | `kEq22`, `bEq22`, `formulaEq22`, `formulaEq22_pos_image_eq`, `formulaEq22_interval`, `invFormulaEq22`, `formulaEq22_witnesses` |
| Sec. 3.5, Open-Interval Theorem | `IntervalTheorem.lean` | `primorialUpTo`, `totientUpTo`, `totient_primorialUpTo`, `siftedSet`, `siftedSet_inter_Ioo_eq_primes` |
| Sec. 3.6, Eqs. `(3.10)`–`(3.11)` | `IntervalTheorem.lean`, `Generalization.lean` | `generalPrimeFormula`, `generalPrimeFormulaResidues`, `generalPrimeFormulaInv`, `stageCount`, `generalPrimeFormula_interval`, `generalPrimeFormulaStage`, `generalPrimeFormula_zero_eq_formulaEq15`–`generalPrimeFormula_three_eq_formulaEq22`, `generalPrimeFormulaInv_zero_eq_invFormulaEq15`–`generalPrimeFormulaInv_three_eq_invFormulaEq22` |

## Building

```bash
lake build
```

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2012_03052/Elimination.lean` | 817 |
| `Papers/arxiv_2012_03052/SmallPrimes.lean` | 923 |
| `Papers/arxiv_2012_03052/IntervalTheorem.lean` | 941 |
| `Papers/arxiv_2012_03052/Generalization.lean` | 594 |
| `Papers/arxiv_2012_03052.lean` | 98 |
| **Total (`Papers/arxiv_2012_03052*`)** | **3,373** |
