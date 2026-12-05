# Formalization of `arXiv:2011.15019v1`: A $3-2/b(G)$-Approximation Algorithm for the Graph Burning Problem

## Source & Attribution

- **Title**: *A $3-2/b(G)$-approximation algorithm for the graph burning problem*
- **Author(s)**: Jesús García Díaz
- **Copyright**: Copyright © 2020 Jesús García Díaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.15019v1 (`arXiv:2011.15019v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This package formalizes every mathematical definition, observation, algorithm, theorem, running-time analysis, and tight example in `main.tex` (`arXiv:2011.15019v1`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization builds directly on canonical shared carriers across `Mathlib`, `PaperLib`, and `CslibFrontier`:

- **Graph burning (`PaperLib.Combinatorics.SimpleGraph.GraphBurning`, `PaperLib.Combinatorics.SimpleGraph.MetricBall`)**: `SimpleGraph.closedBallFinset`, `SimpleGraph.burnedFinset`, `SimpleGraph.IsBurningSeq`, `SimpleGraph.burningNumber`, `SimpleGraph.burningNumber_pathGraph`, and `SimpleGraph.edistToSet`.
- **Farthest-first traversal (`CslibFrontier.Algorithms.Lean.KCenter.Basic`, `CslibFrontier.Algorithms.Lean.KCenter.Gonzalez`)**: `Cslib.Algorithms.Lean.KCenter.centerDist`, `Cslib.Algorithms.Lean.KCenter.IsFarthestFirst`, `Cslib.Algorithms.Lean.KCenter.farthestStep`, `Cslib.Algorithms.Lean.KCenter.gonzalez`, and the 2-approximation covering bound `Cslib.Algorithms.Lean.KCenter.IsFarthestFirst.centerDist_le_two_mul`.
- **All-pairs shortest paths (`CslibFrontier.Algorithms.ShortestPaths.FloydWarshall`, `CslibFrontier.Algorithms.Lean.Query.Arith.FloydWarshall`)**: `Cslib.Algorithms.ShortestPaths.fwStep`, `Cslib.Algorithms.ShortestPaths.isShortestDistances_foldl_fwStep`, `Cslib.Query.floydWarshall`, `Cslib.Query.isShortestDistances_floydWarshall`, and `Cslib.Query.cost_floydWarshall`.

The empirical comparison table on external network datasets in Section 3.3 (`main.tex` Table 2, lines 418–450) consists of Python benchmark measurements rather than formal mathematical claims and is outside the scope of the Lean proofs.

## Module Structure

- [Papers/arxiv_2011_15019.lean](Papers/arxiv_2011_15019/) — root export module.
- [Defs.lean](Papers/arxiv_2011_15019/Defs.lean) — Definitions 1–7, Equations (1)–(3), dynamic-vs-static burning equivalence, Figure 1 (`P_9`), Observations 1–2 (including Figure 2 on `P_5` and strict separation on `emptyGraph (Fin 2)`), and Floyd–Warshall shortest-distance correctness against `SimpleGraph.edist`.
- [Algorithms.lean](Papers/arxiv_2011_15019/Algorithms.lean) — Algorithm 1 (`IsAlg1Output`, `alg1Exec`, `alg1GonzalezExec`, Figure 3), Algorithm 2 / BGP (`BgpBurnState`, `bgpBurnStep`, `bgpBurnTrace`, `IsBgpOutput`, `bgpExec`), BGP+ (`bgpPlusExec`), Theorem 1 (`theorem_1`, `theorem_1_exec`), and Theorem 2 (`theorem_2`, `theorem_2_exec`, `bgpPlusExec_spec`).
- [Complexity.lean](Papers/arxiv_2011_15019/Complexity.lean) — Section 3.1 running-time analysis: `Cslib.Query.floydWarshall` query cost `2 * n ^ 3`, incremental `O(n)` distance-vector maintenance (`incCenterDist`), pairwise-disjoint frontier exploration (`bgpFrontier_pairwiseDisjoint`, `O(n^2)`), and cubic `O(n^3)` operation-count and `Asymptotics.IsBigO` bounds for Algorithm 1, BGP, and BGP+.
- [TightExample.lean](Papers/arxiv_2011_15019/TightExample.lean) — Section 3.2 connected-component lower bound, the exact 14-vertex tight example graph (`tightGraph`, Figures 4–6, Table 1, Equation (8)), optimality improvement of BGP+ starting from `C`, and joint non-vacuity witnesses.

## Source-to-Lean Correspondence

| Compiled source (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2011_15019.*`) |
| :--- | :--- |
| Introduction steps 1–2 (L85–88) | `burnStep`, `burnRoundSet`, `dynamic_burning_eq_static` |
| Figure 1 (`fig:1`, L92–97) | `figure_1_pathGraph_nine` |
| Definition 1 (`def:1`, L108–111) | `graphDist` (`SimpleGraph.edist`) |
| Definition 2 (`def:2`, L113–116) | `openNeighborhood`, `notMem_openNeighborhood_self` |
| Definition 3 (`def:3`, L118–121) | `closedNeighborhood`, `closedNeighborhood_eq_insert_neighborFinset` |
| Definition 4 (`def:4`, L123–126) | `closedKthNeighborhood`, `closedKthNeighborhood_zero_and_one` |
| Equation (1) (`eq:1`, L133–136) | `isBurningSeq_iff_eq_one` |
| Observation 1 & Figure 2 (`obs:1`, `fig:0`, L138–154) | `exists_injective_isBurningSeq_burningNumber`, `observation_1_burningNumber_eq_sInf_injective`, `observation_1_le_of_repeated`, `observation_1_equal_length_witness`, `observation_1_strict_ineq_witness` |
| Algorithm 1 & Figure 3 (`alg:1`, `fig:2`, L169–214) | `IsAlg1Output`, `farthestFirstFrom`, `alg1Exec`, `alg1GonzalezExec`, `isAlg1Output_alg1Exec`, `isAlg1Output_alg1GonzalezExec` |
| Algorithm 2 / BGP (`alg:2`, L216–247) | `BgpBurnState`, `openNeighborUnion`, `bgpBurnInit`, `bgpBurnStep`, `bgpBurnTrace`, `bgpBurnTrace_invariant`, `IsBgpOutput`, `IsBgpOutput.nodup`, `bgpLoop`, `bgpExec`, `isBgpOutput_bgpExec` |
| Definition 5 (`def:5`, L251–254) | `minPos`, `coveringRadius`, `burnedFinset_eq_biUnion_coveringRadius` |
| Definition 6 & Eqs. (2)–(3) (`def:6`, `eq:2`–`eq:3`, L256–269) | `distToSet`, `distToSet_eq_coe_edistToSet`, `definition_6_distToSet_le_burningNumber_sub_one` |
| Definition 7 (`def:7`, L271–274) | `IsFarthestFirstTraversal`, `IsDef7Seq`, `isDef7Seq_iff` |
| Observation 2 (`obs:2`, L276–287) | `observation_2_edist_metric`, `adjWeightMatrix`, `fwDist`, `fwDist_eq_edist` |
| Theorem 1 & Eqs. (4)–(7) (`theo:1`, L290–331) | `farthestFirst_exists_edist_le_two_mul_sub_one`, `eq_6_radius_bound`, `isBurningSeq_of_farthestFirst_prefix`, `eq_7_approx_factor`, `theorem_1`, `theorem_1_exec` |
| Theorem 2 (`theo:2`, L333–341) | `theorem_2`, `theorem_2_exec` |
| Section 3.1 Running time & BGP+ (L343–350) | `eval_floydWarshall_adjWeightMatrix`, `cost_floydWarshall_adjWeightMatrix`, `incCenterDist_eq_distToSet`, `bgpFrontier_pairwiseDisjoint`, `sum_card_bgpFrontier_le_card`, `sum_degree_bgpFrontier_le_card_sq`, `sum_scan_bgpFrontier_le_card_sq`, `alg1OpCount_le_cubic`, `bgpOpCount_le_cubic`, `bgpPlusOpCount_le_cubic`, `isBigO_cubic_of_le_nine_mul_cube`, `bgpPlusExec`, `bgpPlusExec_spec` |
| Section 3.2 Tight example (Figures 4–6, `fig:3`–`fig:5`, `tab:1`, `eq:8`, L351–417) | `le_burningNumber_of_pairwise_not_reachable`, `natCard_connectedComponent_le_burningNumber`, `tightGraph`, `tightGraph_edist_eq`, `isBurningSeq_tightGraph_optimal`, `burningNumber_tightGraph`, `isBgpOutput_tightGraph_worst`, `tight_example_approximation_factor`, `isBgpOutput_tightGraph_optimal`, `bgpPlusExec_tightGraph_optimal`, `nonvacuity_main_theorems` |

## Formalization Notes

- **Extended distances on disconnected graphs**: In `main.tex`, the graph burning algorithms apply to general (possibly disconnected) simple graphs — as explicitly illustrated by the three-component graph in Section 3.2 and the `∞` entries in Table 1 (`main.tex:397–402`). Accordingly, Definition 1 (`def:1`) and Observation 2 (`obs:2`) are formalized using Mathlib's extended graph distance `SimpleGraph.edist : V → V → ℕ∞` (which returns `⊤` for unreachable pairs and satisfies symmetry and the triangle inequality on all simple graphs) together with `Cslib.Algorithms.Lean.KCenter.centerDist` over `WithTop ℕ∞`.
- **Clarification in the proof of Theorem 1 (`main.tex:313`)**: In the informal case split where `u^*_i = u^*_j` for some `j < i`, the prose of `main.tex:313` states that all vertices in `V` are covered by the single vertex `s_j`. Strictly speaking, since `s'_i` maximizes distance to the prefix set `{s_1, …, s_{i-1}}`, the inequality `d(v, {s_1, …, s_{i-1}}) ≤ d(s'_i, {s_1, …, s_{i-1}}) ≤ d(s'_i, s_j) ≤ 2(b(G) - 1)` guarantees that every vertex `v ∈ V` is covered within radius `2(b(G) - 1)` by the prefix set `{s_1, …, s_{i-1}} ⊆ S'`, rather than by `s_j` alone. This suffices for Theorem 1, and our formal proof establishes the exact covering property via `Cslib.Algorithms.Lean.KCenter.IsFarthestFirst.centerDist_le_two_mul`.
- **Distinctness in Algorithm 2 (BGP)**: While Algorithm 1's padding phase (lines 10–14) may repeat vertices (`|S| ≤ 3 b(G) - 2`), every iteration of Algorithm 2's `while` loop executes only when some vertex is unburned and hence outside `S`, so the chosen farthest vertex always has positive distance to `S` and is strictly new. Thus every valid BGP execution produces pairwise distinct vertices (`IsBgpOutput.nodup`), giving `|S| = L.length` and justifying the output domain `{1, …, |S|} → S` in Algorithm 2 (`main.tex:221`).
- **Preprint version pinned to `v1`**: This formalization is pinned to `arXiv:2011.15019v1` (`main.tex`, single-author 2020 preprint *A $3-2/b(G)$-approximation algorithm for the graph burning problem* by Jesús García Díaz). A subsequent four-author revision was published in IEEE Access (2022, DOI: `10.1109/ACCESS.2022.3159695`) under the title *Burning graphs through farthest-first traversal*.
