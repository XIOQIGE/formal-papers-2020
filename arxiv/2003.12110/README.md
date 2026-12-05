# Advanced Flow-Based Multilevel Hypergraph Partitioning (`arXiv:2003.12110`)

Lean 4 formalization of the mathematical foundations and algorithmic correctness theorems from Lars Gottesbüren, Michael Hamann, Sebastian Schlag, and Dorothea Wagner, *Advanced Flow-Based Multilevel Hypergraph Partitioning* (`arXiv:2003.12110`, SEA 2020).

All declarations live in `namespace Papers.arxiv_2003_12110`, exported via `Papers/arxiv_2003_12110.lean`, and are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Advanced Flow-Based Multilevel Hypergraph Partitioning*
- **Author(s)**: Lars Gottesbüren, Michael Hamann, Sebastian Schlag, Dorothea Wagner
- **Copyright**: \Copyright{Lars Gottesbüren, Michael Hamann, Sebastian Schlag and Dorothea Wagner}
- **Source**: https://arxiv.org/abs/2003.12110 (`arXiv:2003.12110`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `PaperLib.Combinatorics.Hypergraph.MultiHypergraph`: `MultiHypergraph`, `MultiHypergraph.leviGraph` (recalled 1:1 as `starExpansion`).
- `PaperLib.Combinatorics.Hypergraph.Cut`: `MultiHypergraph.cutEdges`, `MultiHypergraph.cutVal`, `MultiHypergraph.IsTerminalCut`, `MultiHypergraph.IsMinTerminalCut`, `MultiHypergraph.IsKPartition`, `MultiHypergraph.deleteEdges`.
- `TauCeti.Combinatorics.Network.{SetFlow, MinimumCut.Basic, MinimumCut.Residual, Residual, Excess}`: `TauCeti.SetFlow`, `TauCeti.SetFlow.IsMaximum`, `TauCeti.TerminalCut.IsMinimum`, `TauCeti.residualCapacity`, `TauCeti.PositiveReachable`, `TauCeti.arrowSum`, `TauCeti.excessAt`.

## Module Structure & Coverage Map

Because the source paper presents its mathematical claims in algorithmic prose across Sections 2–4 (with Section 5 and Appendices A–B devoted to empirical benchmarks and implementation engineering), the formalization covers every mathematical definition, structural invariant, and correctness claim in Sections 2–4:

| Module | Source (`main.tex`) | Formalized Definitions & Main Theorems (`Papers.arxiv_2003_12110.*`) |
| --- | --- | --- |
| `Defs.lean` | §2 (`L165–196`) | `starExpansion`, `restrictHypergraph`, `setWeight`, `IsBalancedPartition`, `connectedBlocks`, `hyperedgeConnectivity`, `connectivityMetric`, `connectivityMetric_two_eq_cutVal`, `sourceReachable`, `targetReachable`, `HasAugmentingPath`, `setFlow_isMaximum_iff_not_hasAugmentingPath`, `setFlow_maxFlow_eq_minCut`, `isMinimum_cut_iff_val_eq`, `isMinimum_cut_iff_residualClosed`, `isLeast_sourceReachable`, `isGreatest_compl_targetReachable`, `targetSideCut_reversed_counterexample`, `exists_unreached_vertex_in_maxFlow` |
| `LawlerNetwork.lean` | §2 (`L198–206`) | `LawlerNode`, `LawlerHom`, `extCap`, `lawlerCap`, `lawlerVertSet`, `lawlerFlow_sum_extIn_eq_bridge`, `lawlerFlow_sum_extOut_eq_bridge`, `lawlerFlow_extIn_lt_cap`, `lawlerFlow_extOut_lt_cap`, `liftCutToLawler`, `projCutFromLawler`, `arrowSum_lawlerCap_liftCut`, `lawler_no_ext_cross_of_lt_extCap`, `lawler_minCut_bridge_only`, `lawler_maxFlow_eq_hypergraph_minCut`, `isMinimum_liftCutToLawler` |
| `HyperFlowCutter.lean` | §3 (`L248–306`), §4 (`L386`) | `expandTerminals`, `val_expandTerminals`, `maxFlowVal_le_of_subset`, `isMaximum_expand_sourceReachable`, `isMaximum_expand_targetReachable`, `pierceSource_hasAugmentingPath_iff`, `pierceSource_isMaximum_iff`, `pierceTarget_hasAugmentingPath_iff`, `pierceSource_strict_ssubset`, `mem_sourceReachable_pierceSource_iff`, `mem_targetReachable_pierceTarget_iff`, `IsBalancedCut`, `IsHFCStep`, `HFCTerminates`, `hfc_unweighted_terminates_balanced`, `bothTerminalEdges`, `cutVal_deleteEdges_bothTerminalEdges`, `isMinTerminalCut_deleteEdges_bothTerminalEdges_iff`, `blockPairCutEdges`, `blockPairCutVal`, `refineBlockPair`, `isKPartition_refineBlockPair`, `connectivityMetric_sub_refineBlockPair`, `connectivity_decrease_eq_remainingOrigCut_sub_flow`, `InSameResidualSCC`, `minCut_mem_iff_of_inSameResidualSCC`, `isMinCut_of_between_cutsides_residualClosed`, `keepPiercing_preserves_minCut` |
| `IsolatedVertices.lean` | §3.3 (`L307–325`) | `IsIsolated`, `isIsolated_mono_terminals`, `cutEdges_reassign_isolated`, `cutVal_reassign_isolated`, `isolated_zero_flow_and_not_reachable`, `subsetSumStep`, `subsetSumDP`, `mem_subsetSumDP_iff`, `SummableRange`, `rangeListMem`, `IsCanonicalRanges`, `insertIntoRanges`, `insertIntoRanges_merge`, `isCanonicalRanges_insertIntoRanges`, `rangeListMem_insertIntoRanges_iff`, `range_intersects_Icc_iff` |
| `HypergraphFlow.lean` | §4 (`L331–385`) | `posPart`, `negPart`, `HypergraphFlow`, `HypergraphFlow.edgeFlow`, `HypergraphFlow.edgeFlow_eq_sum_negPart`, `HypergraphFlow.unweighted_card_pos_pinFlow_le_one`, `HypergraphFlow.unweighted_card_neg_pinFlow_le_one`, `IsCanonicalLawlerFlow`, `HypergraphFlow.toLawlerFlow`, `ofLawlerFlow`, `val_toLawlerFlow`, `val_ofLawlerFlow`, `ofLawlerFlow_toLawlerFlow`, `toLawlerFlow_ofLawlerFlow`, `hypergraphFlow_maxFlow_eq_minCut`, `pushCap`, `pushPinFlow_feasible_iff`, `edgeFlow_update_pins_eq`, `pushCap_pos_of_saturated_nonneg_iff`, `pushCap_pos_iff_unrestricted_or_restricted`, `HyperResStep`, `pushCap_pos_iff_lawler_four_paths`, `hyperResReachable_iff_lawler_positiveReachable`, `RoutingState`, `routeStep1`–`routeStep4`, `routeFlow`, `routeFlow_fu`, `routeFlow_fv`, `routeFlow_fe`, `routeFlow_preserves_invariant`, `routeFlow_lawler_steps_valid`, `routeFlowLiteral_counterexample`, `routeFlow_order_matters_witness` |
| `Witnesses.lean` | Intended-domain witnesses | `witness_kWay_refinement_joint`, `witness_directFlow_and_isolated_joint`, `witness_hfc_and_keepPiercing_joint`, `witness_subsetSum_ranges_and_routing_joint` |

## Formalization Notes

During formal verification against `main.tex` (`arXiv:2003.12110`), two localized sign/orientation discrepancies in the source prose were identified, witnessed with compiling counterexamples under standard Lean axioms, and repaired so all downstream theorems hold faithfully:

1. **Target-side cut edge orientation (`main.tex:193`, `arXiv:2003.12110`)**:
   The prose states that *"the target-side cut consists of the edges from $T_r$ to $\mathcal{V} \setminus T_r$"*. Because $S \subseteq \mathcal{V} \setminus T_r$ and $T \subseteq T_r$ for every maximum $S$-$T$ flow, the directed $S$-$T$ cut associated with the bipartition $(\mathcal{V} \setminus T_r, T_r)$ actually consists of the edges directed from $\mathcal{V} \setminus T_r$ to $T_r$ (not from $T_r$ to $\mathcal{V} \setminus T_r$).
   - Compiling counterexample to the reversed orientation: `Papers.arxiv_2003_12110.targetSideCut_reversed_counterexample` (`Defs.lean`), showing a two-vertex network with unit capacity $0 \to 1$ where the maximum flow has value $1$, $T_r = \{1\}$, the forward cut $(\mathcal{V} \setminus T_r, T_r)$ has capacity $1$, and the reversed cut $(T_r, \mathcal{V} \setminus T_r)$ has capacity $0 \ne 1$.
   - Repaired theorem: `Papers.arxiv_2003_12110.isGreatest_compl_targetReachable` (`Defs.lean`), proving that $\mathcal{V} \setminus T_r$ is the unique inclusion-greatest minimum $S$-$T$ cut with forward capacity equal to `f.val`.

2. **Bridge-flow update sign in Step 4 of four-step hyperedge routing (`main.tex:372`, `arXiv:2003.12110`)**:
   In the four-step routing procedure (`main.tex:364–375`), Step 1 pushes along $p_1 = (u, e_o, e_i, v)$ backward across the bridge and updates $f(e) := f(e) - \Delta'$, while Step 4 pushes the remaining $\Delta$ forward across the bridge along $p_4 = (u, e_i, e_o, v)$. The prose at `main.tex:372` writes *"update $f(e), \widetilde{f}(u, e), \widetilde{f}(v, e)$, and $\Delta$ as for $p_1$"*, which would decrement $f(e) := f(e) - \Delta$ instead of incrementing $f(e) := f(e) + \Delta$.
   - Compiling counterexample to the literal decrement: `Papers.arxiv_2003_12110.routeFlowLiteral_counterexample` (`HypergraphFlow.lean`), using the exact parameters of Figure 2 (`main.tex:338`: 3-pin hyperedge of capacity $20$, initial pin flows $(-4, 6, -2)$, $f(e) = 6$, and $\Delta = 19 \le 24$). The literal Step 4 update yields $f'(e) = -11 < 0 \ne 15 = \sum_{w \in e} \widetilde{f}'(w, e)^+$, whereas the repaired increment yields $f'(e) = 15 = \sum_{w \in e} \widetilde{f}'(w, e)^+ \le 20$.
   - Repaired theorems: `Papers.arxiv_2003_12110.routeFlow_fe`, `Papers.arxiv_2003_12110.routeFlow_preserves_invariant`, and `Papers.arxiv_2003_12110.routeFlow_lawler_steps_valid` (`HypergraphFlow.lean`).

### Modeling Notes

- **Finite capacity threshold for Lawler external arcs (`main.tex:202`)**: Infinite capacity on external arcs $(v, e_i)$ and $(e_o, v)$ is modeled in `LawlerNetwork.lean` by the exact finite threshold `extCap H ω = 1 + ∑ e ∈ H.edges, (ω e : ℤ)`. As proved in `lawlerFlow_extIn_lt_cap`, `lawlerFlow_extOut_lt_cap`, `lawler_no_ext_cross_of_lt_extCap`, and `lawler_minCut_bridge_only`, every feasible flow carries strictly less than `extCap H ω` on every external arc (preserving exact forward residual positivity), and no minimum cut crosses any external arc, so all finite flows, residual graphs, and minimum cuts coincide identically with the $\infty$-capacity Lawler network.
- **Existence of an $\varepsilon$-balanced bipartition in unweighted HFC (`main.tex:253–259`)**: Theorem `hfc_unweighted_terminates_balanced` states the explicit feasibility precondition `⌈|V|/2⌉ ≤ (1 + ε) · (|V|/2)` required for an $\varepsilon$-balanced bipartition of an unweighted vertex set $V$ to exist (for example, when $|V|$ is odd and $\varepsilon = 0$, no $0$-balanced bipartition exists).
