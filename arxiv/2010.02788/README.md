# Counting the Parts Divisible by $k$ in Multiplicity-Restricted Partitions (`arXiv:2010.02788v1`)

Lean 4 formalization of *Counting the parts divisible by $k$ in all the partitions of $n$ whose parts have multiplicity less than $k$*, proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external pillar axioms.

## Formalization Notes

None.

All formalizable compiled definitions, theorems, and remarks in `main.tex` (`arXiv:2010.02788v1`) hold as stated and are formalized without statement modifications.

## Source & Attribution

- **Title**: *Counting the parts divisible by k in all the partitions of n whose parts have multiplicity less than k*
- **Author(s)**: Daniel Herden, Mark R. Sepanski, Jonathan Stanfill, Cordell C. Hammon, Joel Henningsen, Henry Ickes, Jorge Marchena Menendez, Taylor Poe, Indalecio Ruiz, Edward L. Smith
- **Copyright**: Copyright © 2020 Daniel Herden, Mark R. Sepanski, Jonathan Stanfill, Cordell C. Hammon, Joel Henningsen, Henry Ickes, Jorge Marchena Menendez, Taylor Poe, Indalecio Ruiz, Edward L. Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.02788 (`arXiv:2010.02788v1`); INTEGERS 22 (2022), Article A49
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled definition, theorem, proposition, and mathematical remark in `main.tex` (`arXiv:2010.02788v1`) is formalized inside `namespace Papers.arxiv_2010_02788` and built on canonical shared carriers (`Nat.Partition`, `Nat.Partition.countRestricted`, `Nat.Partition.distincts`, `Nat.Partition.oddDistincts`, `Nat.Partition.genFun`, `PowerSeries.pentagonalSeries`, `Nat.Partition.partitionSeries`, `Nat.Partition.oddDistinctsSeries`, `PowerSeries.ramanujanPhi`, `PowerSeries.signedTriangularSeries`).

- **Scope note on Concluding Remarks (Section 7)**: the general divisibility vanishing for `(-q^m; q^m)_∞` (`m ∣ k`), the equivalence between the two square-power recurrences for even `k`, and the `k = 2` missing-monomial characterization are formalized directly. The experimental Mathematica tables for `n ≤ 500` and the open questions in Section 7 are non-theorem remarks and are not stated as theorems.

## Module Structure

| Module | Source sections | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2010_02788/Definitions.lean` | Sections 2, 3.1, 5 (Remark 5.1) | `divisiblePartCount` ($a_k(n)$), `oneDivisibleBaseMultDiv` ($b_{k,0}(n)$), `oneDivisibleBaseMultNotDiv` ($b_{k,1}(n)$), `oneHighMultBaseDiv` ($c_{k,0}(n)$), `oneHighMultBaseNotDiv` ($c_{k,1}(n)$), `divisiblePartTriples` ($A_k(n)$), `highMultDivisibleTriples` ($A'_k(n)$), small-value formulas for $a_k(n)$ |
| `Papers/arxiv_2010_02788/GlaisherMap.lean` | Section 3.2 (multiset maps) | `glaisherForward`, `glaisherBackward`, sum/positivity/bound/non-divisibility invariants, mutual inverse identities |
| `Papers/arxiv_2010_02788/CombinatorialIdentities.lean` | Section 3.2 (, Remark 3.5) | `oneDivisibleBaseEquivOneHighMult`, `oneDivisibleBaseMultDivEquiv` ($B_{k,0}(n) \simeq C_{k,0}(n)$), `oneDivisibleBaseMultNotDivEquiv` ($B_{k,1}(n) \simeq C_{k,1}(n)$), `card_oneEvenBase_eq_card_oneRepeatedBase` |
| `Papers/arxiv_2010_02788/MainTheorem.lean` | Sections 2, 3.3, 3.4 | `divisibleTriplesEquivOneHighMult` ($A_k(n) \cup A'_k(n) \simeq C_{k,0}(n) \cup C_{k,1}(n)$), `main_theorem`, `divisiblePartCount_eq_sub_int`, `example_three_nine` |
| `Papers/arxiv_2010_02788/FranklinAndAndrewsMerca.lean` | Sections 1 & 4 | `evenBaseCount`, `repeatedBaseCount`, `franklin_theorem`, `euler_partition_identity_of_franklin`, `andrews_merca_correlations`, `amEvenLenOneEvenBase_eq_oneRep`, `amOddLenOneEvenBase_eq_oneRep`, `amDistinctEvenCount_eq_sub_oneRep`, `amDistinctEvenCount_eq_sub_int` |
| `Papers/arxiv_2010_02788/GeneratingFunction.lean` | Section 5 | `divisiblePartSeries`, `divisiblePartWeightSeries`, `divisiblePartSeries_eq_countRestricted_mul_weightSeries`, `divisiblePartSeries_eq_tprod_mul_weightSeries`, `pentagonalSeries_mul_divisiblePartSeries` |
| `Papers/arxiv_2010_02788/Recurrences.lean` | Sections 6 & 7 (–, ) | `divisiblePartCount_pentagonal_recurrence`, `divisiblePartCount_triangular_recurrence`, `divisiblePartCount_square_recurrence`, `divisiblePartCount_square_identity_of_even`, `partition_cks_identity_of_even`, `partition_square_identity_of_even_rat`, `coeff_pentagonal_mul_neg_expand_mul_divisiblePartSeries_eq_zero`, `divisiblePartCount_square_recurrence_iff`, `coeff_pentagonal_mul_weight_two_eq_zero_iff` |

## Verification

Built and checked with:
```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2010_02788'
lake exe axioms --module 'Papers.arxiv_2010_02788'
```
