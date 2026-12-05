# A Bijection Between Two Different Classes of Partitions Enumerated by $p_\nu(n)$

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms) of A. S. Andersen, *A Bijection Between Two Different Classes of Partitions Enumerated by $p_\nu(n)$* (`arXiv:2007.09794v1`).

## Formalization Notes

1. **Section 3 (`main.tex`, line 56, `arXiv:2007.09794v1`): missing hook-pairing condition in $\mathcal{DO}_{4n+1}$**

   - **Compiled statement**: Section 3 defines $\mathcal{DO}_{4n+1}$ as the set of partitions of $4n + 1$ into an odd number of distinct odd parts such that, when ordered from largest to smallest, the parts alternate between the residue classes $4k + 1$ and $4k + 3$ ($k \in \mathbb{N}$), and states that the classical bijection between self-conjugate partitions and partitions into distinct odd parts yields a bijection between $\mathcal{S}_{4n+1}$ and $\mathcal{DO}_{4n+1}$ (and hence an induced bijection between $\mathcal{D}_{2n+1}$ and $\mathcal{DO}_{4n+1}$).
   - **Note**: Without the additional condition that each adjacent $(4k + 3, 4k + 1)$ pair shares the same parameter $k$ (equivalently, that the descending parts satisfy $\ell_{2j+1} = \ell_{2j+2} + 2$ for every $j$), the bijection onto $\mathcal{DO}_{4n+1}$ is injective onto a proper subset for every $n \ge 4$. Equality $|\mathcal{S}_{4n+1}| = |\mathcal{DO}_{4n+1}|$ holds for $n \le 3$, but fails for all $n \ge 4$, starting at $n = 4$ ($4n + 1 = 17$) where $9 + 7 + 1 \in \mathcal{DO}_{17}$ corresponds under main-diagonal hook decomposition to the self-conjugate partition $5 + 5 + 3 + 2 + 2$, which contains even parts. More generally, $(4n - 7) + 7 + 1 \in \mathcal{DO}_{4n+1}$ corresponds to a self-conjugate partition whose fourth row has even length $2$ for every $n \ge 4$.
   - **Lean counterexample (`Papers/arxiv_2007_09794/DistinctBijections.lean`)**:
     - `exampleNineSevenOne` ($9 + 7 + 1 \in \mathcal{DO}_{17}$), `card_selfConjOddParts_seventeen` ($|\mathcal{S}_{17}| = 2$), `card_distinctAlternatingOddParts_seventeen` ($|\mathcal{DO}_{17}| = 3$), `card_selfConjOddParts_ne_card_distinctAlternatingOddParts_four` ($|\mathcal{S}_{17}| \neq |\mathcal{DO}_{17}|$).
     - `unpairedCounterexample hn` ($(4n - 7) + 7 + 1 \in \mathcal{DO}_{4n+1}$ for $n \ge 4$), `rowLen_three_unpaired` (its corresponding self-conjugate diagram has `rowLen 3 = 2`), and `selfConjOddParts_card_lt_distinctAlternatingOddParts` ($|\mathcal{S}_{4n+1}| < |\mathcal{DO}_{4n+1}|$ for all $n \ge 4$).
   - **Agreement range and repaired bijection (`Papers/arxiv_2007_09794/DistinctBijections.lean`)**:
     - `card_selfConjOddParts_eq_card_distinctAlternatingOddParts_of_le_three` proves $|\mathcal{S}_{4n+1}| = |\mathcal{DO}_{4n+1}|$ for $n \le 3$.
     - `distinctPairedOddParts` ($\mathcal{DO}^{\mathrm{paired}}_{4n+1}$) adds the pairing law `l[2 * k + 1] = l[2 * k + 2] + 2` in descending order, restoring `distinctPairedOddEquiv : selfConjOddParts (4 * n + 1) ≃ distinctPairedOddParts (4 * n + 1)` and the induced bijection `inducedDistinctBij : distinctOddEvenParts (2 * n + 1) ≃ distinctPairedOddParts (4 * n + 1)` (`o ↦ 2 * o - 1`, `e ↦ {e + 1, e - 1}`) for all $n \in \mathbb{N}$.

## Source & Attribution

- **Title**: *A Bijection Between Two Different Classes of Partitions Enumerated by $p_\nu(n)$*
- **Author(s)**: A. S. Andersen
- **Copyright**: Copyright © 2020 A. S. Andersen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.09794 (`arXiv:2007.09794v1`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, equations, theorem statements, worked examples, and Section 3 remarks in `main.tex` (`arXiv:2007.09794v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or `sorry`:

1. **Section 1**: Watson's third-order mock theta function $\nu(q)$ (Equations (1)–(2)), convergence on the open unit disk $\|q\| < 1$, the formal power series $\nu(-X)$ and partition function $p_\nu(n)$, the analytic generating-function identity $\sum_{n=0}^\infty p_\nu(n) q^n = \nu(-q)$ for $\|q\| < 1$, odd Ferrers graphs ($\mathcal{O}_{2n+1}$ and $\mathcal{O}$), self-conjugate partitions into odd parts ($\mathcal{S}_{4n+1}$ and $\mathcal{S}$), the combinatorial equality $p_\nu(n) = |\mathcal{O}_{2n+1}|$, and the worked examples $7 + 7 + 3 + 1$ and $3 + 5 + 3 \in \mathcal{O}_{11}$.
2. **Section 2**: Andersen's hook-splitting bijection $\phi : \mathcal{O}_{2n+1} \simeq \mathcal{S}_{4n+1}$, Theorem 1 ($|\mathcal{O}_{2n+1}| = |\mathcal{S}_{4n+1}|$ for all $n \in \mathbb{N}$), the induced bijection $\mathcal{O} \simeq \mathcal{S}$, and the worked example $\lambda = 3 + 5 + 3 \in \mathcal{O}_{11} \mapsto \mu = 5 + 5 + 5 + 3 + 3 \in \mathcal{S}_{21}$.
3. **Section 3**: The classical bijection between self-conjugate partitions and partitions into distinct odd parts, the class $\mathcal{D}_{2n+1}$ and bijection $\mathcal{O}_{2n+1} \simeq \mathcal{D}_{2n+1}$, formal analysis of the literal class $\mathcal{DO}_{4n+1}$ (agreement with $\mathcal{S}_{4n+1}$ for $n \le 3$ and strict inequality $|\mathcal{S}_{4n+1}| < |\mathcal{DO}_{4n+1}|$ for all $n \ge 4$), the paired refinement $\mathcal{DO}^{\mathrm{paired}}_{4n+1}$ restoring $\mathcal{S}_{4n+1} \simeq \mathcal{DO}^{\mathrm{paired}}_{4n+1}$ and the induced bijection $\mathcal{D}_{2n+1} \simeq \mathcal{DO}^{\mathrm{paired}}_{4n+1}$, and the $n = 5$ worked evaluations. See `## Formalization Notes` for the Section 3 pairing refinement.

## Module Mapping

| Preprint Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root umbrella | [`Papers/arxiv_2007_09794.lean`](Papers/arxiv_2007_09794/) | Re-exports all four paper modules |
| Section 1 (odd Ferrers graphs, $\mathcal{O}_{2n+1}$, $\mathcal{S}_{4n+1}$, examples) | [`Defs.lean`](Papers/arxiv_2007_09794/Defs.lean) | `oddFerrersCellWeight`, `principalHookCells`, `oddFerrersWeight`, `oddFerrersHookWeight`, `oddFerrersInteriorWeight`, `selfConjOddFerrers`, `selfConjOddParts`, `selfConjOddFerrersUnion`, `selfConjOddPartsUnion`, `exampleSevenSevenThreeOne`, `exampleThreeFiveThree` |
| Section 1 (Equations (1)–(2), $\nu(q)$, $\nu(-q)$, $p_\nu(n) = \|\mathcal{O}_{2n+1}\|$) | [`MockTheta.lean`](Papers/arxiv_2007_09794/MockTheta.lean) | `watsonNu`, `summable_watsonNu_term`, `hasSum_watsonNu`, `watsonNuNegSeries`, `partitionNu`, `hasSum_partitionNu_mul_pow`, `partitionNu_eq_card_selfConjOddFerrers`, `partitionNu_zero`–`partitionNu_five` |
| Section 1 (Theorem 1) & Section 2 (bijection $\phi$, example) | [`Bijection.lean`](Papers/arxiv_2007_09794/Bijection.lean) | `andersenTargetHook`, `andersenDiagram`, `card_andersenDiagram`, `odd_rowLen_andersenDiagram`, `andersenInvDiagram`, `andersenBij`, `card_selfConjOddFerrers_eq_card_selfConjOddParts`, `andersenUnionBij`, `parts_andersenBij_exampleThreeFiveThree` |
| Section 3 (distinct-part classes, $\mathcal{DO}_{4n+1}$ counterexample, $\mathcal{DO}^{\mathrm{paired}}_{4n+1}$) | [`DistinctBijections.lean`](Papers/arxiv_2007_09794/DistinctBijections.lean) | `selfConjEquivOddDistincts`, `distinctOddEvenParts`, `distinctOddEvenEquiv`, `distinctAlternatingOddParts`, `exampleNineSevenOne`, `unpairedCounterexample`, `selfConjOddParts_card_lt_distinctAlternatingOddParts`, `distinctPairedOddParts`, `distinctPairedOddEquiv`, `inducedDistinctBij`, `parts_inducedDistinctBij`, `partitionNu_eq_all_classes` |
