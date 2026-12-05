# Enhancing Balanced Graph Edge Partition with Effective Local Search (`arXiv:2012.09451`)

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, local-search algorithms (`RA(C)`, `LS-G`, `MF(C)`, `LS-F`), structural lemmas, approximation ratio bounds, and tightness constructions from *Enhancing Balanced Graph Edge Partition with Effective Local Search*.

## Source & Attribution

- **Title**: *Enhancing Balanced Graph Edge Partition with Effective Local Search*
- **Author(s)**: Zhenyu Guo, Mingyu Xiao, Yi Zhou, Dongxiang Zhang, Kian-Lee Tan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2012.09451 (`arXiv:2012.09451`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a finite simple graph `G = (V, E)`, number of parts `k`, and balance factor `α ≥ 1`, an `α`-balanced `k`-edge partition assigns every edge to one of `k` parts `E_0, …, E_{k-1}` with `|E_i| ≤ ⌈α |E| / k⌉`, minimizing the replication factor `RF(P) = (1 / |V|) ∑_i |V(E_i)|`.

The formalization covers Sections 2–6 of `main.tex`:
- **Section 2 (Preliminaries)**: balanced `k`-edge partitions, replication factor `RF(P)`, average degree `d̃`, optimal replication factor `OPT`, and basic lower/upper bounds.
- **Section 3 (Adjustable Edges and Blocks)**: reachability (Definition 3.1), adjustable edges (Definition 3.2), blocks and vertex blocks (Definition 3.3), and replication-factor decrease under adjustable-edge and block movement.
- **Section 4 (`LS-G`)**: Algorithm 1 (`RA(C)`), Algorithm 2 (`LS-G`) with well-founded termination, exact characterization and sharp repairs of Lemma 4.1 (`lem_one`), and balance/monotonicity guarantees.
- **Section 5 (`LS-F`)**: independent block sets (Definition 5.1), the directed max-flow network `H`, constructive integral maximum-flow computation via Edmonds–Karp (`CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp`), simultaneous adjustment `MF(C)`, and Algorithm `LS-F`.
- **Section 6 (Approximation Ratio)**: Lemma 6.1 (`d_average`), Lemma 6.2 (`noAE`) in both `SimpleGraph.indepNum` and explicit maximum-independent-set forms, and both tightness constructions (disjoint cliques and disjoint complete bipartite graphs `K_{k^2,k}`).

## Upstream Library Reuse

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.Subgraph.Connected`, `SimpleGraph.ConnectedComponent`, `SimpleGraph.edist`, `SimpleGraph.IsIndepSet`, `SimpleGraph.indepNum`, `SimpleGraph.degree`, `SimpleGraph.sum_degrees_eq_twice_card_edges`.
- **`CslibFrontier`**: `Cslib.Algorithms.Lean.MaxFlow.Network`, `Network.Flow`, `Network.exists_maxFlow_eq_minCut`, `Network.reindex`, `Network.Flow.ofReindex`, `Network.Flow.isMaxFlow_ofReindex` (`CslibFrontier.Algorithms.Lean.MaxFlow.Basic`), and `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`, `edmondsKarpDense_correct` (`CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp`).

## Module Structure

- `Papers/arxiv_2012_09451.lean`: top-level re-export umbrella.
- `Papers/arxiv_2012_09451/Defs.lean`: core definitions and semantic API for Sections 2, 3, and 5.
- `Papers/arxiv_2012_09451/Blocks.lean`: adjustable-edge moves, block moves, exact characterization and sharp repairs of Lemma 4.1, and boundary counterexamples.
- `Papers/arxiv_2012_09451/GreedySearch.lean`: Algorithm 1 (`RA(C)`) and Algorithm 2 (`LS-G`) with termination, balance, and replication-factor guarantees.
- `Papers/arxiv_2012_09451/MaxFlowSearch.lean`: independent block-set properties, `lsfNetwork` on `Cslib.Algorithms.Lean.MaxFlow.Network`, Edmonds–Karp solver `lsfEdmondsKarpFlow`, `MF(C)` (`mfAdjust`), and Algorithm `LS-F` (`lsF`).
- `Papers/arxiv_2012_09451/Approximation.lean`: Lemma 6.1 (`d_average`), Lemma 6.2 (`noAE`), and both Section 6 tightness constructions.
- `Papers/arxiv_2012_09451/Witnesses.lean`: concrete, non-degenerate joint-hypothesis non-vacuity witnesses for all headline structures and theorems.

## Theorem Map

All declarations live under namespace `Papers.arxiv_2012_09451`.

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| `k`-edge partition, `α`-balance, `RF(P)`, `OPT`, `d̃` | `main.tex:208-231` | `EdgePartition`, `EdgePartition.IsAlphaBalanced`, `EdgePartition.replicationFactor`, `EdgePartition.optimalRF`, `EdgePartition.averageDegree` |
| Definition 3.1 (Reachability) | `main.tex:244-246` | `EdgePartition.Reachable` |
| Definition 3.2 (Adjustable Edge) | `main.tex:248-250` | `EdgePartition.IsAdjustable` |
| Adjustable-edge move never increases `RF` | `main.tex:252-256` | `EdgePartition.replicationFactor_moveEdge_le_of_reachable`, `EdgePartition.replicationFactor_moveEdge_lt_iff` |
| Definition 3.3 (Block & Vertex Block) | `main.tex:258-262` | `EdgePartition.blockSubgraph`, `EdgePartition.IsBlock`, `EdgePartition.IsVertexBlock` |
| Block movement `RF` decrease | `main.tex:264-289,297-304` | `EdgePartition.blockMove_totalVertexCopies_le`, `EdgePartition.blockMove_rf_decrease`, `EdgePartition.vertexBlockMove_totalVertexCopies_le` |
| Algorithm 1 (`RA(C)`) | `main.tex:306-326` | `greedyBlockAdjust`, `greedyBlockAdjust_isAlphaBalanced`, `greedyBlockAdjust_totalVertexCopies_lt`, `greedyBlockAdjust_rf_lt` |
| Algorithm 2 (`LS-G`) | `main.tex:333-356` | `lsG`, `lsG_isAlphaBalanced`, `lsG_rf_le` |
| Lemma 4.1 (`lem_one`, repaired & exact) | `main.tex:364-376` | `EdgePartition.isBlock_moveEdge_iff`, `EdgePartition.lem_one_of_disjoint_verts`, `EdgePartition.lem_one_of_reachable`, `EdgePartition.lem_one_after_block_move` |
| Definition 5.1 (Independent Block Set) | `main.tex:402-406` | `EdgePartition.LocatedBlock`, `EdgePartition.AreIndepBlocks`, `EdgePartition.IsIndepBlockSet` |
| Independent block disjointness properties | `main.tex:408-410` | `EdgePartition.AreIndepBlocks.edist_ge_two_of_ne_part`, `EdgePartition.AreIndepBlocks.disjoint_adjEdgesIncident_of_ne_part`, `EdgePartition.AreIndepBlocks.not_incident_of_ne_part` |
| Max-flow network `H` & integral max flow | `main.tex:424-445` | `LSFVertex`, `lsfNetwork`, `exists_lsf_maxFlow`, `lsfEdmondsKarpFlow`, `lsfEdmondsKarpFlow_isMaxFlow`, `existsUnique_flow_target` |
| Simultaneous adjustment `MF(C)` | `main.tex:445-458` | `blockFlowIndicator`, `acceptedBlocks`, `flowAdjTarget`, `mfAdjust`, `mfAdjust_isAlphaBalanced`, `mfAdjust_totalVertexCopies_le`, `mfAdjust_rf_decrease` |
| Algorithm `LS-F` | `main.tex:460-472` | `greedyIndepBlockSet`, `greedyIndepBlockSet_isIndep`, `greedyIndepBlockSet_atMostOnePerPart`, `lsF`, `lsF_isAlphaBalanced`, `lsF_rf_le` |
| Lemma 6.1 (`d_average`; ratio bounds require `[Nonempty V]` and `∀ v, ∃ w, G.Adj v w`) | `main.tex:481-497` | `EdgePartition.replicationFactor_le_min_k_averageDegree`, `EdgePartition.d_average_approxRatio`, `EdgePartition.d_average_ratio_le_of_partition` |
| Lemma 6.2 (`noAE`; requires `[Nonempty V]` and `∀ v, ∃ w, G.Adj v w`) | `main.tex:508-533` | `EdgePartition.highPartVerts_isIndepSet_of_noAdjustable`, `EdgePartition.replicationFactor_le_of_noAdjustable`, `EdgePartition.noAE_approxRatio_indepNum`, `EdgePartition.card_eq_indepNum_of_isMaxIndepSet`, `EdgePartition.noAE_approxRatio` |
| Tightness Construction 1 (`k` copies of `K_p`) | `main.tex:540-546` | `disjointCliques`, `disjointCliques_tight_d_average`, `disjointCliques_avgDeg_ne_half` |
| Tightness Construction 2 (`k` copies of `K_{k^2,k}`) | `main.tex:565-573` | `disjointCompleteBipartite`, `disjointCompleteBipartite_tight_k` |
| Joint non-vacuity witnesses | `main.tex:208-590` | `witness_localSearch_and_maxFlow`, `witness_lemma61_and_tight_cliques`, `witness_lemma62_star`, `witness_tight_completeBipartite` |

## Formalization Notes

During formalization of `arXiv:2012.09451` (`main.tex`), the following boundary conditions, implicit hypotheses, and minor typographical discrepancies in the source text were verified against the definitions and resolved via sharp repairs with compiling Lean witnesses:

1. **Boundary conditions of Lemma 4.1 (`main.tex:364-376`)**:
   - The literal statement ("move an arbitrary edge `e ∈ E_i \ E(C)` to any `E_j ≠ E_i`, then `C` remains a block in `E'_i`") admits two boundary counterexamples when the move is unconstrained or removes the sole incident edge of a vertex block:
     - `Papers.arxiv_2012_09451.lem_one_literal_false_nonvertex` (4-vertex, 3-part graph): if `e` shares an endpoint with a non-vertex block `C` and is moved to a non-reachable part `E_j` that already contains the other endpoint of some edge `f ∈ E(C)`, then `f` becomes newly adjustable and `C` splits.
     - `Papers.arxiv_2012_09451.lem_one_literal_false_vertex_reachable` (`K_3`, 2-part graph): even when `E_j` is reachable for `e`, if `C = {v}` is a vertex block and `e` is the unique edge of `E_i` incident on `v`, moving `e` removes `v` from `V(E'_i)` so `C` is no longer a subgraph of `E'_i`.
   - In addition, the proof text at `main.tex:371` writes `E(C) ∩ E'_i` where the set of adjustable edges in `E'_i` (`E^* ∩ E'_i`) is intended, and `main.tex:374` reverses the inclusion direction (`V(E'_{i_0}) ⊆ V(E_{i_0})` instead of `V(E_{i_0}) ⊆ V(E'_{i_0})`).
   - We formalize both the exact necessary-and-sufficient characterization (`EdgePartition.isBlock_moveEdge_iff`) and three sharp repairs covering every use in Algorithm 2 (`LS-G`): moving an edge disjoint from `V(C)` (`EdgePartition.lem_one_of_disjoint_verts`), moving an edge to a reachable part while preserving `V(C) ⊆ V(E'_i)` (`EdgePartition.lem_one_of_reachable`), and preserving every remaining block in other parts after a block movement (`EdgePartition.lem_one_after_block_move`).

2. **Chord adjustable edges in `A(C)` (`main.tex:298`)**:
   - While the prose at `main.tex:264,297` defines `A(C)` as all adjustable edges in `E_i` incident on `C` (i.e., `|{a,b} ∩ V(C)| ≥ 1`, formalized as `EdgePartition.adjEdgesIncident`), the displayed formula at `main.tex:298` writes `|{a,b} ∩ V(C)| = 1` (`EdgePartition.adjEdgesCrossing`), which omits chord adjustable edges with both endpoints in `V(C)`.
   - `Papers.arxiv_2012_09451.chord_adjustable_edge_counterexample` exhibits a 4-vertex, 2-part graph in which leaving a chord adjustable edge in `E_i` leaves both of its endpoints in `V(E'_i)` and prevents the claimed `|V(C) ∩ V(E_j)| / |V|` replication-factor decrease. Using the prose definition `adjEdgesIncident` makes `EdgePartition.blockMove_rf_decrease` and `mfAdjust_rf_decrease` hold unconditionally.

3. **Pseudocode typography in Algorithm 1 (`RA(C)`, `main.tex:309,311,318`)**:
   - Line 309 tests `|E_j| ≤ ⌈α |E| / k⌉ - |V(C)|` instead of `- |E(C)|` (which does not guarantee `α`-balance when `C` contains cycles so `|E(C)| > |V(C)|`), and lines 311 and 318 write `∩` in place of `∪` when inserting moved edges into `E_{j'}` and `E_j`. Algorithm 1 (`greedyBlockAdjust`) is formalized with `|E(C)|` and `∪`, under which `greedyBlockAdjust_isAlphaBalanced` and `greedyBlockAdjust_rf_lt` hold.

4. **Same-part independent blocks (`main.tex:403,408`)**:
   - Definition 5.1 (`main.tex:403`) defines any two blocks in the same part to be independent, while `main.tex:408` states that independent blocks have disjoint incident adjustable edge sets `A(C_1) ∩ A(C_2) = ∅`.
   - `Papers.arxiv_2012_09451.same_part_indep_blocks_share_adjEdge` shows on `K_3` that two distinct vertex blocks in the same part can share an incident adjustable edge. Distinct-part independent blocks always satisfy `A(C_1) ∩ A(C_2) = ∅` (`EdgePartition.AreIndepBlocks.disjoint_adjEdgesIncident_of_ne_part`), and Algorithm `LS-F` selects at most one block per part (`main.tex:466`, `greedyIndepBlockSet_atMostOnePerPart`). Moreover, because `lsfNetwork` takes the set union `⋃_{B ∈ Cset} A_inc(B)`, `mfAdjust_totalVertexCopies_le` and `mfAdjust_rf_decrease` hold for every independent block set.

5. **Section 6 tightness arithmetic and label typos (`main.tex:545,571`)**:
   - At `main.tex:545`, for `k = p(p - 1)/2` disjoint copies of `K_p`, the text writes `(p - 1)/2 = d̃`; every vertex has degree `p - 1`, so the true average degree, replication factor, and approximation ratio equal `p - 1 = d̃` (`disjointCliques_tight_d_average` and `disjointCliques_avgDeg_ne_half`, e.g., `d̃ = 2` for `p = 3, k = 3`).
   - At `main.tex:571`, the prose swaps `V^i` and `U^i` ("each vertex in `V^i` appears in `k` parts while each vertex in `U^i` appears in `1` part"); with `|U^i| = k^2` and `|V^i| = k`, each vertex in `U^i` appears in `k` parts and each vertex in `V^i` appears in `1` part, yielding the exact stated replication factor `(k^2 + 1) / (k + 1)` (`disjointCompleteBipartite_tight_k`).

6. **Implicit nonempty-vertex-set and no-isolated-vertices hypotheses in Lemmas 6.1 and 6.2 (`main.tex:481-533`)**:
   - Both `RF(P)` and `d̃` divide by `|V|`, and the approximation-ratio bounds in Lemmas 6.1 and 6.2 rely on `OPT ≥ 1` (stated in the proof of Lemma 6.1 at `main.tex:494` as "the optimal replication factor can be `1`"). If `G` contains an isolated vertex `v`, then `v` belongs to no edge and therefore to no `V(E_i)`, so `OPT < 1` and `RF(P) / OPT` can exceed `min(k, d̃)` (and `t (|I_t| / |V| + 1)`).
   - Accordingly, while `EdgePartition.replicationFactor_le_min_k_averageDegree` (`RF(P) ≤ min(k, d̃)`) holds unconditionally, the approximation-ratio statements `EdgePartition.d_average_approxRatio`, `EdgePartition.d_average_ratio_le_of_partition`, `EdgePartition.noAE_approxRatio_indepNum`, `EdgePartition.noAE_approxRatio`, and `EdgePartition.replicationFactor_le_of_noAdjustable` explicitly include `[Nonempty V]` and `∀ v, ∃ w, G.Adj v w` (no isolated vertices).
