# Some new Features and Algorithms for the Study of DFA

Lean 4 formalization of Avraham N. Trahtman, *"Some new Features and Algorithms for the Study of
DFA"* (`arXiv:2011.05575`). All results are proved unconditionally under standard Lean axioms with
zero `sorry`s.

## Source & Attribution

- **Title**: *Some new Features and Algorithms for the Study of DFA*
- **Author(s)**: Avraham N. Trahtman
- **Copyright**: Copyright © 2020 Avraham N. Trahtman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.05575 (`arXiv:2011.05575`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical upstream types and verified libraries:

- `Cslib.Foundations.Semantics.FLTS.Basic` (`Cslib.FLTS`, `Cslib.FLTS.mtr`): deterministic
  automata and word actions.
- `Mathlib.Computability.DFA` (`DFA`): canonical DFA equivalence (`CompleteColoring.toDFA`).
- `CslibFrontier.Foundations.Combinatorics.Multidigraph.Basic` (`Cslib.Multidigraph`): multidigraph
  reachability bridge (`Multidigraph.toDigraph`).
- `CslibFrontier.Foundations.Combinatorics.FunctionalGraph` (`transientDepth`, `cycleLength`,
  `orbit_prefix_injective`, `exists_first_visit`): functional-graph combinatorics for the road
  coloring proof.
- `CslibFrontier.Algorithms.Lean.DFS.SCC` (`sccs`, `isSCCCondensation_sccs`, `indexComponents`):
  Kosaraju strongly connected components specification.
- `CslibFrontier.Algorithms.WordRAM.DFS.Programs` (`Graph`, `encodeCSR`, `sccIndexCode`,
  `sccIndexCode_spec`) and `CslibFrontier.Computability.WordRAM.{ListOutput,Footprint}`
  (`ComputesListInTime`, `Runs.exists_footprints`): linear-time and linear-space Word-RAM execution
  for Lemma 1.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2011_05575.Defs` | Multidigraphs, strong connectivity, constant outdegree, cycle-length gcd, AGW graphs, complete colorings, synchronizing and $k$-synchronizing words, stability, congruences, quotients, and partial DFAs. |
| `Papers.arxiv_2011_05575.Stability` | Stability congruence, cyclic partition lower bound `G.cycleGcd ≤ |Γ s|`, quotient AGW preservation, recoloring lift, **Theorem 2**, and unique-maximal-root stable-pair existence. |
| `Papers.arxiv_2011_05575.FunctionalFlips` | Functional-graph flip lemmas supporting the road coloring proof. |
| `Papers.arxiv_2011_05575.RoadColoring` | **Theorem 1** (Road Coloring Theorem) and Section 3.1 **$k$-synchronizing Road Coloring Theorem**. |
| `Papers.arxiv_2011_05575.MinimalSyncWord` | Section 2.1 subset-pruning BFS algorithm for minimal-length synchronizing words on complete and partial DFAs, with soundness, minimality, and complexity bounds. |
| `Papers.arxiv_2011_05575.VisualizationLayout` | Section 4 discrete and 2D Euclidean two-level circular SCC layout specification and geometric separation theorems. |
| `Papers.arxiv_2011_05575.VisualizationLoops` | Word-RAM loop subroutines and invariants for Section 4. |
| `Papers.arxiv_2011_05575.Visualization` | Standard-basis Word-RAM program (`visualizationProgram`) and **Lemma 1** (linear time and space). |
| `Papers.arxiv_2011_05575.Examples` | Section 5 Cayley-matrix and semigroup-table formats, Examples 1 and 2, and non-degenerate joint non-vacuity witnesses for all headline theorems. |

## Correspondence with Source Paper

| Source item (`main.tex`) | Lean declaration (`namespace Papers.arxiv_2011_05575`) |
| :--- | :--- |
| Section 1 — Preliminary definitions (`L108–155`) | `Multidigraph`, `Multidigraph.IsStronglyConnected`, `Multidigraph.HasConstantOutdegree`, `Multidigraph.cycleGcd`, `Multidigraph.IsAGWGraph`, `Multidigraph.CompleteColoring`, `IsSynchronizingWord`, `PartialDFA` |
| Section 2.1 — Minimal synchronizing word BFS (`L166–235`) | `PartialDFA.transitionSemigroup`, `minimalSyncWordBFS`, `minimalSyncWordBFS_spec`, `minimalSyncWordBFS_spec_flts`, `minimalSyncWordBFS_space_bound`, `minimalSyncWordBFS_time_bound`, `minimalSyncWordBFS_quadratic_time_bound` |
| Section 3 — **Theorem 1** (, `L241–247`) | `theorem_1_road_coloring` |
| Section 3 — **Theorem 2** (, `L249–257`) | `theorem_2_stability_congruence` |
| Section 3.1 — $k$-synchronizing coloring (`L268–291`) | `hasKSynchronizingColoring_iff`, `minimal_kSynchronizing_eq_cycleGcd` |
| Section 4 — Two-level circular SCC layout (`L292–384`) | `visualizationWords`, `visOuterIdx_eq_iff`, `visCompSize_le_of_visOuterIdx_lt`, `visLocalIdx_inj_on_scc`, `visEdgeShift_strictMono_same_target`, `twoLevelCircularLayout`, `twoLevelCircularLayout_injective`, `twoLevelCircularLayout_sameSCC_sqDist_le`, `twoLevelCircularLayout_diffSCC_sqDist_gt` |
| Section 4 — **Lemma 1** (, `L385–391`) | `visualizationProgram`, `not_readsWidth_visualizationProgram`, `isRandFree_visualizationProgram`, `visualizationCode_spec`, `lemma_1_visualization_linear_complexity` |
| Section 5 — Input formats & Examples 1–2 (`L393–536`) | `CayleyMatrix`, `parseCayleyTokens`, `SemigroupTable`, `IsTransitionSemigroupTable`, `example1FLTS`, `example1SyncWord`, `example1_syncWord_valid`, `example2PartialDFA`, `example2_not_synchronizing` |
| Non-vacuity witnesses | `witness_theorem_1_positive`, `witness_kSynchronizing_bipartite4`, `witness_theorem_2_nontrivial`, `witness_minimalSyncWordBFS_cerny3`, `witness_lemma_1_examples` |
