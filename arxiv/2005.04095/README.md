# A Heuristic Based on Randomized Greedy Algorithms for the Clustered Shortest-Path Tree Problem

Lean 4 formalization of the mathematical formulation, structural theory, and Randomized Greedy
Algorithm (NRGA / RGA) for the Clustered Shortest-Path Tree Problem (CluSPT) from
`arXiv:2005.04095v1`.

## Source & Attribution

- **Title**: *A Heuristic Based on Randomized Greedy Algorithms for the Clustered Shortest-Path Tree Problem*
- **Author(s)**: Pham Dinh Thanh, Huynh Thi Thanh Binh, Do Dinh Dac, Nguyen Binh Long, Le Minh Hai Phong
- **Copyright**: Copyright © 2020 Pham Dinh Thanh, Huynh Thi Thanh Binh, Do Dinh Dac, Nguyen Binh Long, Le Minh Hai Phong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.04095 (`arXiv:2005.04095v1`); DOI: https://doi.org/10.1109/CEC.2019.8790070
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, algorithmic specification, and provable
structural, probabilistic, and optimality properties of the paper under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (CluSPT Formulation & Structural Theory):** cluster partitions, induced weights,
  shortest-path tree existence (`Find_Shortest_Path_Tree`), cluster SPT cost (`CostSPT`), feasible
  and globally optimal CluSPT solutions, unique local roots `root[i]`, exact path-length and
  objective decompositions, bridge tree gluing, and exact feasibility/existence characterizations.
- **Section 4 (NRGA & RGA Algorithm):** the RGA edge-scoring function `f(u, v)`, power-law
  selection distribution `p(u, v)` as a `PMF`, uniformity at `γ = 0`, monotonicity in score and
  `γ`, deterministic greedy limit as `γ → -∞`, deterministic and exact Markov-chain `PMF` semantics
  of Algorithm 1, loop invariant, guaranteed termination in `k - 1` iterations, and deterministic
  and probability-1 CluSPT feasibility.
- **Section 5.2 (Evaluation Metric):** the relative percentage improvement metric `PI(A, B)` and
  its sign/monotonicity properties. Section 5.3 empirical benchmark tables (Tables 1–4, obtained
  from C# experiments on Euclidean CluTSP instances) are computational experiments rather than
  mathematical claims and are outside the scope of this formalization.
- **Exactness & Suboptimality Regimes (Sections 4 & 6):** global optimality of NRGA for `k = 1`,
  for arbitrary graphs with singleton clusters (exact reduction to Dijkstra's algorithm), and for
  greedy `k = 2`, contrasted with a 5-vertex, 3-cluster witness where every NRGA execution yields
  cost `208` against a feasible CluSPT of cost `111` (confirming the concluding observation in
  Section 6, `main.tex:444`). An unconditional 8-vertex, 4-cluster witness jointly inhabits all
  standing hypotheses of the main theorems.

In the probabilistic `PMF` model (`nrgaTreePMF`), positive edge weights are assumed so `f(u, v)^γ`
is strictly positive for negative `γ`, and unvisited clusters with no edge from `V_cur` are skipped
(matching the sparse worked example in `main.tex:247–270`). The random multiplier written once as
`m` in `main.tex:231` and thereafter as `h` (`main.tex:231, 236, 348, 353`) is denoted `h`
throughout.

## Upstream Reuse

The formalization builds directly on canonical graph and probability libraries without duplicating
upstream abstractions:

- `Mathlib.Combinatorics.SimpleGraph.{Basic,Acyclic,Maps,Finite}` (`SimpleGraph`, `IsTree`,
  `IsAcyclic`, `induce`, `Walk`)
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree` (`SimpleGraph.IsSpanningTree`,
  `SimpleGraph.exists_isOutgoingEdge`)
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic` (`SimpleGraph.IsTree.pathTo`,
  `SimpleGraph.IsTree.parent`, `SimpleGraph.parentGraph`)
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic` (`SimpleGraph.walkLength`,
  `SimpleGraph.vertexDist`, `SimpleGraph.exists_isPath_walkLength_eq_vertexDist`)
- `Cslib.Probability.PMF` (`Cslib.Probability.PMF.uniformOfFinset`)
- `Mathlib.Probability.ProbabilityMassFunction.{Constructions,Monad}` (`PMF.ofFinset`, `PMF.bind`,
  `PMF.map`, `PMF.pure`)

## Modules & Source Mapping

All declarations live in `namespace Papers.arxiv_2005_04095` and are re-exported by
`Papers/arxiv_2005_04095.lean`.

| Source reference (`main.tex`) | Module | Key Lean declaration(s) |
| :--- | :--- | :--- |
| Sec. 2 (`128–130, 158`) | `Defs.lean` | `ClusterPartition`, `inducedWeight`, `ClusterPartition.ofDisjointFamily` |
| Sec. 2 & 4 (`146, 206, 239, 340, 376`) | `Defs.lean` | `IsShortestPathTree`, `exists_isShortestPathTree`, `costSPT`, `costSPT_eq_sum_spt`, `costSPT_le_sum_spanningTree` |
| Sec. 2 (`148–169`) | `Defs.lean` | `IsCluSPTSolution`, `cluSPTCost`, `IsOptimalCluSPT` |
| Sec. 2 (`134–146, 165`) | `Structure.lean` | `IsLocalRoot`, `existsUnique_isLocalRoot`, `localRoot`, `vertexDist_eq_localRoot_add_induce`, `cluSPTCost_decomp`, `cluSPTCost_lower_bound_costSPT`, `cluSPTCost_eq_of_forall_spt` |
| Sec. 2 & 4 (`128–169, 367–368`) | `Structure.lean` | `embedInduced`, `glueTrees`, `glueTrees_isTree_union`, `glueTrees_vertexDist_left`, `glueTrees_vertexDist_cross`, `exists_isCluSPTSolution_iff`, `exists_isOptimalCluSPT` |
| Sec. 4.2 (`231–245, 348–356`) | `Reward.lean` | `interClusterEdges`, `rgaWeightRange`, `rgaScore`, `rgaProb`, `sum_rgaProb_eq_one`, `rgaPMF`, `rgaPMF_zero_eq_uniform` |
| Sec. 4.2 & 5.3.1 (`244, 420–424, 465`) | `Reward.lean` | `rgaProb_strictAnti_of_neg`, `rgaProb_strictMono_of_pos`, `rgaProb_pos_gamma_disfavors_min`, `rgaProb_anti_gamma_on_min`, `tendsto_rgaProb_atBot_min`, `tendsto_rgaProb_atBot_not_min` |
| Sec. 5.2 (`402–407`) | `Reward.lean` | `percentageImprovement`, `percentageImprovement_pos_iff`, `percentageImprovement_le_hundred`, `percentageImprovement_anti_left` |
| Alg. 1 (`331–374`, Sec. 4.1) | `Algorithm.lean` | `NRGAStage`, `IsClusterSPTOracle`, `defaultClusterSPT`, `nrgaInit`, `nrgaRelax`, `nrgaExtend`, `nrgaStep`, `nrgaRun`, `NRGAInv`, `nrgaRun_isCluSPTSolution` |
| Alg. 1 & Sec. 4.2 (`229–245, 343–374`) | `Algorithm.lean` | `nrgaChooseEdgePMF`, `nrgaStepPMF`, `nrgaIteratePMF`, `nrgaTreePMF`, `nrgaTreePMF_support_isCluSPTSolution`, `nrgaTreePMF_prob_isCluSPTSolution` |
| Sec. 4 & 6 (`201–245, 444`) | `Optimality.lean` | `nrgaRun_optimal_single_cluster`, `nrgaRun_optimal_singleton_clusters`, `nrgaRun_greedy_optimal_two_clusters`, `nrga_suboptimal_three_clusters`, `nrga_nondegenerate_four_cluster_witness` |

## Formalization Notes

- **Sign convention for the greediness parameter `γ` (Section 4.2 `main.tex:244` vs. Section 5.3.1 `main.tex:421–423`, Table 1 `main.tex:465`, `arXiv:2005.04095v1`):**
  In Section 4.2 (`main.tex:242–244`), the edge selection probability is defined as
  `p(u, v) = f(u, v)^γ / ∑_{(u', v') ∈ E'} f(u', v')^γ` with `γ ≤ 0`. In Section 5.3.1
  (`main.tex:421–423`) and Table 1 (`main.tex:465`), the parameter study tabulates positive values
  `γ ∈ {1, 5, 10, 20, 30, 40, 50}` and states that larger values of `γ` make the algorithm greedier
  (selecting smaller-score edges with higher probability). Under the literal power-law formula,
  smaller scores receive strictly higher probability if and only if `γ < 0`
  (`Papers.arxiv_2005_04095.rgaProb_strictAnti_of_neg`), with deterministic greedy concentration
  on the argmin set as `γ → -∞` (`Papers.arxiv_2005_04095.tendsto_rgaProb_atBot_min`), whereas
  any `γ > 0` strictly favors *larger* scores
  (`Papers.arxiv_2005_04095.rgaProb_strictMono_of_pos`). The compiling witness
  `Papers.arxiv_2005_04095.rgaProb_pos_gamma_disfavors_min` demonstrates this directly on two
  candidate edges with scores `1 < 2`: substituting `γ = 50` gives `rgaProb E' f 50 0 < rgaProb E' f 50 1`,
  whereas `γ = -50` gives `rgaProb E' f (-50) 1 < rgaProb E' f (-50) 0`. Thus the positive values
  reported in Section 5.3.1 and Table 1 correspond to `|γ|` (exponent `-γ`) in the formula of
  Section 4.2.
