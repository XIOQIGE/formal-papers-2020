# The Tree Search Game for Two Players (`arXiv:2008.11543`)

Lean 4 formalization of Ravi B. Boppana and Joel Brewster Lewis, *"The tree search game for two
players"*, `arXiv:2008.11543` (*Australasian Journal of Combinatorics*, Volume 82(2) (2022),
pages 119–145).

## Formalization Notes

**Paper**: Ravi B. Boppana and Joel Brewster Lewis, *"The tree search game for two players"*,
`arXiv:2008.11543` (*Australasian Journal of Combinatorics* 82(2) (2022), 119–145).

None.

## Source & Attribution

- **Title**: *The tree search game for two players*
- **Author(s)**: Ravi B. Boppana, Joel Brewster Lewis
- **Copyright**: Copyright © 2020 Ravi B. Boppana, Joel Brewster Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.11543 (`arXiv:2008.11543`); Australasian J. of Combinatorics. Volume 82(2) (2022), pages 119-145
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proved definitions, lemmas, theorems, corollaries, mathematical remarks, numerical tables, and
tree constructions in `arXiv:2008.11543` are formalized inside `namespace Papers.arxiv_2008_11543`
and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero external or custom axioms:

- **Canonical carriers**: Trees are represented directly as finite graphs `T : SimpleGraph V`
  equipped with `T.IsTree` from `Mathlib`, paths as `SimpleGraph.pathGraph n`, and stars via both
  `SimpleGraph.starGraph` and `starTree n` on `Fin n`.
- **Extensive-form game model**: Rather than defining win probabilities solely via recurrence
  formulas, `GameDefs.lean` formalizes history-dependent deterministic strategies `Strategy V`,
  subtree candidate restriction after incorrect guesses, pure-strategy saddle-point equilibrium in
  the optimal-versus-optimal game (`exists_saddlePoint_optOpt`), universal optimal deterministic
  strategies against a uniform-random opponent (`exists_optimalStrategy_optRand`), and the exact
  Bellman optimality and averaging equations for all game regimes.
- **Open conjectures & exploratory questions**: Conjecture 4.9 (`OptRandExtremaConjecture`),
  Conjecture 5.3 (`RandRandExtremaConjecture`), and the Section 6.4 fixed-target question
  (`FixedTargetHalfConjecture`) are open problems in the source paper; they are formalized as
  explicit `Prop` definitions together with their conditional consequences and unconditional proofs
  for all finite trees of order `n ≤ 5` (the paper additionally notes computer checks up to
  `n ≤ 20`, and Section 6 discusses open variants such as edge-guessing, general-graph search,
  misère search, continuous search, stopping-time distributions, and limb polytopes). Within
  Section 6, the proved mathematical claims — leaf fairness in the fixed-target random game
  (Section 6.4), the general `4k`-vertex odd-versus-even limb inequality (Section 6.6), and the
  Figure 7 construction realizing arbitrary positive pairs `(ℓ₂(T), ℓ₃(T)) = (a, b)` (Section 6.6)
  — are all proved unconditionally under standard Lean axioms.

## Module Overview

- `Papers/arxiv_2008_11543.lean`: Umbrella module re-exporting all submodules.
- `Papers/arxiv_2008_11543/Limbs.lean`: Background tree properties, `starTree n`, uniqueness of
  trees of order at most `3`, leaf predicate `IsLeafVertex`, limb sets `limbSet` ($L_k(T)$) and
  limb numbers `limbNumber` ($\ell_k(T)$), Lemma 2.1(a)–(f) (`limbNumber_one_eq_ncard_leaves`,
  `two_le_limbNumber_one`, `limbNumber_sub`, `tsum_limbNumber`, `tsum_mul_limbNumber`,
  `limbNumber_le_limbNumber_one`), and the general Section 6.6 inequality
  `sum_even_limbNumber_le_sum_odd` ($\sum_{i=1}^k \ell_{2i}(T) \le \sum_{i=1}^k \ell_{2i-1}(T)$
  for $|V| \ge 4k$).
- `Papers/arxiv_2008_11543/Spiders.lean`: Abstract spiders (`IsSpider`) and concrete leg-indexed
  spiders (`spiderGraph`), Lemma 2.2(a)–(e) (`nonempty_iso_pathGraph_of_limbNumber_one_eq_two`,
  `limbNumber_pathGraph`, `isSpider_of_limbNumber_one_eq_three`, `limbNumber_spiderGraph`,
  `limbNumber_eq_three_three_zero_iff` characterizing $S_{2, 2, 2}$ in Figure 5), and Lemma 2.1(g)
  (`limbNumber_two_add_four_le_one_add_three` and `limbNumber_two_add_four_gt_one_add_three_iff`
  characterizing Figure 1's $S_{2, 2, 1}$ as the unique counterexample).
- `Papers/arxiv_2008_11543/SmallTrees.lean`: Star limb formulas (`limbNumber_starTree`), exhaustive
  isomorphism classifications of trees on `4`, `5`, and `6` vertices (`iso_of_isTree_card_eq_four`,
  `iso_of_isTree_card_eq_five`, `iso_of_isTree_card_eq_six`, Figure 3 limb tuples), and the
  Figure 7 construction (`fig6Graph`, `exists_isTree_limbNumber_two_three`).
- `Papers/arxiv_2008_11543/GameDefs.lean`: Extensive-form game states, `Strategy`,
  `targetCompFinset`, value functions (`optOptWinProb`, `optRandFirstWinProb`,
  `optRandSecondWinProb`, `randRandWinProb`, `fixedTargetRandWinProb`), isomorphism invariance,
  Bellman recurrences, leaf reductions, `exists_saddlePoint_optOpt`, and
  `exists_optimalStrategy_optRand`.
- `Papers/arxiv_2008_11543/OptimalGame.lean`: Section 3 Theorem 3.1 (`optOptWinProb_eq`), optimal
  first-move characterization on trees and binary search on paths
  (`optOptMoveWinProb_eq_optOptWinProb_iff`, `IsLeafVertex.optOptMoveWinProb_eq`,
  `optOptMoveWinProb_pathGraph_of_even`, `optOptMoveWinProb_pathGraph_eq_iff_of_odd`), and
  Section 6.4 leaf fairness (`IsLeafVertex.fixedTargetRandWinProb_eq_half`).
- `Papers/arxiv_2008_11543/PathSequences.lean`: Section 4.2 closed-form sequences `pathOptFirstSeq`
  ($p_n$) and `pathOptSecondSeq` ($q_n$), convergence to $(1 + e^{-2}) / 2$, Table 1 values
  ($1 \le n \le 7$), Lemmas 4.3–4.7 (`pathOptFirstSeq_eq_endpoint`, `pathOptSecondSeq_eq_avg_Icc`,
  `mul_pathOptSecondSeq_bounds_of_three_le`, `superadditive_mul_pathOptSecondSeq`,
  `pathOptFirstSeq_eq_sup'_Icc`), and strict monotonicity for $n \ge 3$.
- `Papers/arxiv_2008_11543/SemiRandomStarsPaths.lean`: Section 4.1 Theorem 4.1 and Corollary 4.2 on
  stars (`optRandFirstWinProb_starTree`, `optRandSecondWinProb_starTree`,
  `tendsto_optRandFirstWinProb_starTree`, `tendsto_optRandSecondWinProb_starTree`), Section 4.2
  Theorem 4.8 on paths (`optRandFirstWinProb_pathGraph`, `optRandSecondWinProb_pathGraph`), and
  Section 4.3 Lemma 4.11 (`superadditive_mul_optRandSecondWinProb_starTree`).
- `Papers/arxiv_2008_11543/SemiRandomSuboptimalLeaves.lean`: Exact semi-random win probabilities on
  $S_{m, 1, 1}$ ($2 \le m \le 5$) and the Section 4.3 Remark / Figure 6 nine-vertex tree `fig5Tree`
  for which every leaf is strictly suboptimal (`exists_isTree_forall_isLeafVertex_suboptimal`).
- `Papers/arxiv_2008_11543/SemiRandomTrees.lean`: Conjecture 4.9 (`OptRandExtremaConjecture`) and
  its $n \le 5$ verification, Theorem 4.10 (`optRandWinProb_le_starTree`), and Theorem 4.12
  (`optRandWinProb_refined_lower_bounds`, `optRandWinProb_lower_bounds`).
- `Papers/arxiv_2008_11543/RandomGame.lean`: Section 5 Theorem 5.1 (`randRandWinProb_starTree`),
  Theorem 5.2 (`randRandWinProb_pathGraph`), Conjecture 5.3 (`RandRandExtremaConjecture`,
  conditional corollaries, and $n \le 5$ verification), Theorem 5.4 (`randRandWinProb_refined_bounds`,
  `randRandWinProb_gt_and_lt`, `secondPlayer_randRandWinProb_gt_and_lt`), and Section 6.4
  (`FixedTargetHalfConjecture` and $n \le 5$ verification).
