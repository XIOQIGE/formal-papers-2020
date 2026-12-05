# On Turán-good graphs (`arXiv:2012.12646v1`)

Lean 4 formalization of Dániel Gerbner's paper *On Turán-good graphs* (`arXiv:2012.12646v1`, `main.tex`), built over `Mathlib`, `TauCeti`, and paper-independent foundations in `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Turán-good graphs*
- **Author(s)**: Dániel Gerbner
- **Copyright**: Copyright © 2020 Dániel Gerbner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.12646 (`arXiv:2012.12646v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Paper Modules (`Papers.arxiv_2012_12646`)

- `Papers/arxiv_2012_12646.lean`: Top-level module aggregator re-exporting all submodules below.
- `Papers/arxiv_2012_12646/Defs.lean`: Core paper definitions (`IsFTuranGood`, `IsKTuranGood`, `HasUniqueProperColoring`, `HasColorCriticalVertex`, `copyCountIntersectingSet`, `copyCountIntersecting`, `copyCountIntersectingSubgraph`, `IsExtremalGraph`, `cliqueExtension`, `IsOrderedCliqueExtension`, `IsCliqueExtensionSupport`) and basic isomorphism/colorability API.
- `Papers/arxiv_2012_12646/ProgressiveInduction.lean`: `progin_literal_counterexample`, repaired `progressive_induction` (Lemma 3.1), and `exists_isLittleO_generalizedExtremalNumber_le_top_paper` (Theorem 3.2).
- `Papers/arxiv_2012_12646/EdgeCriticalGood.lean`: Clique-extension machinery (Theorem 1.2 counterexample & repaired `isKTuranGood_cliqueExtension`), `isKTuranGood_orderedCliqueExtension` (Proposition 1.3), `exists_copyCount_top_sub_ge_of_isEdgeCritical_paper` (Lemma 1.4), and edge-critical extensions `isFTuranGood_cliqueExtension_of_isEdgeCritical` (Theorem 1.5, with `turgoodcrit_literal_counterexample`) and `isFTuranGood_orderedCliqueExtension_of_isEdgeCritical` (Proposition 1.6).
- `Papers/arxiv_2012_12646/EdgeCriticalCorollaries.lean`: `chromaticNumber_cycleGraph_odd`, `isEdgeCritical_cycleGraph_odd`, `chromaticNumber_bookGraph`, `isEdgeCritical_bookGraph`, `hasUniqueProperColoring_pathGraph`, and Corollaries 1.7–1.8 (`isFTuranGood_pathGraph_cycleGraph_odd`, `isFTuranGood_cycleGraph_even_cycleGraph_odd`, `isFTuranGood_pathGraph_bookGraph`).
- `Papers/arxiv_2012_12646/MultipartiteAux.lean`: Counting identities, induced subgraphs of `turanGraph n k`, multipartite partitions, and sharp stability lemmas supporting Theorem 3.3 and the Theorem 1.1 counterexample construction.
- `Papers/arxiv_2012_12646/ColorCriticalCounterexamples.lean`: Literal counterexamples (`gpl_literal_counterexample` for Theorem 1.1, `critver_literal_counterexample_edgeless`, `critver_literal_counterexample_isolated_vertex`, `critver_literal_counterexample_k1`, `critver_chi_two_counterexample`) and the forward direction `not_isFTuranGood_of_not_hasColorCriticalVertex` of Theorem 1.9.
- `Papers/arxiv_2012_12646/MultipartiteCompletionBase.lean`: First stage of the progressive induction proof of Theorem 3.3, including `compl_claim_turi` (Claim 3.4 and linear minimum degree), `compl_claim_nice` (Claim 3.5), and `compl_claim_all_but_littleO_adj` (Claim 3.6).
- `Papers/arxiv_2012_12646/MultipartiteCompletionHelpers.lean`: Degree, neighborhood-intersection, simplex-stability, and `k`-partite reduction lemmas (`compl_step_final_kPartite`).
- `Papers/arxiv_2012_12646/MultipartiteCompletion.lean`: Main proof of Theorem 3.3 (`isFTuranGood_completeMultipartite_one_const`, `isFTuranGood_completeMultipartite_two_three_witness`, including Claim 3.7) and Theorem 1.9 (`exists_isFTuranGood_of_hasColorCriticalVertex`, `exists_isFTuranGood_iff_hasColorCriticalVertex`, `exists_isFTuranGood_cycleGraph_five_witness`).

### Reusable `PaperLib` Foundations (`PaperLib.Combinatorics.ExtremalGraphTheory.*`)

- `PaperLib/Combinatorics/ExtremalGraphTheory/ZykovMultipartite.lean`: Zykov's symmetrization bound for complete multipartite subgraphs in `K_{k+1}`-free graphs (`SimpleGraph.exists_copyCount_completeMultipartiteGraph_le`, `SimpleGraph.completeMultipartiteBalancedIsoTuranGraph`).
- `PaperLib/Combinatorics/ExtremalGraphTheory/CompleteMultipartiteTuran.lean`: Turán-goodness of balanced complete multipartite graphs and cliques for `K_{k+1}` (`SimpleGraph.copyCount_completeMultipartiteGraph_le_turanGraph`, `SimpleGraph.generalizedExtremalNumber_completeMultipartiteGraph_top`, `SimpleGraph.isTuranGood_completeMultipartiteGraph`, `SimpleGraph.generalizedExtremalNumber_top_top_eq_copyCount_turanGraph`, `SimpleGraph.isTuranGood_top`).
- `PaperLib/Combinatorics/ExtremalGraphTheory/GraphRemovalTuran.lean`: Graph removal generalized Turán asymptotic bound (`SimpleGraph.exists_isLittleO_generalizedExtremalNumber_le_top`) and triangle bounds for odd cycles and books (`SimpleGraph.isLittleO_generalizedExtremalNumber_top_fin_three_bookGraph`, `SimpleGraph.isBigO_generalizedExtremalNumber_top_fin_three_cycleGraph_odd`, `SimpleGraph.isLittleO_generalizedExtremalNumber_top_fin_three_cycleGraph_odd`).
- `PaperLib/Combinatorics/ExtremalGraphTheory/EdgeCriticalClique.lean`: Stability and exactness for cliques in `F`-free graphs when `F` is edge-critical (`SimpleGraph.exists_copyCount_top_sub_ge_of_isEdgeCritical`, `SimpleGraph.eventually_generalizedExtremalNumber_top_of_isEdgeCritical`, `SimpleGraph.isTuranGood_top_of_isEdgeCritical`).

## Statement Correspondence

| Source Reference (`main.tex`, `arXiv:2012.12646v1`) | Lean Declaration(s) |
|---|---|
| `F`-Turán-good, `k`-Turán-good (`main.tex:171`) | `Papers.arxiv_2012_12646.IsFTuranGood`, `Papers.arxiv_2012_12646.IsKTuranGood` |
| Theorem 1.1 (`main.tex:173-178`) | `Papers.arxiv_2012_12646.gpl_literal_counterexample`; valid balanced multipartite cases in `SimpleGraph.isTuranGood_completeMultipartiteGraph`, `Papers.arxiv_2012_12646.generalizedExtremalNumber_completeMultipartiteGraph_sub_one_top` |
| Theorem 1.2 (`main.tex:182-186`) | `Papers.arxiv_2012_12646.turgood_literal_counterexample`, `Papers.arxiv_2012_12646.isKTuranGood_cliqueExtension` |
| Proposition 1.3 (`main.tex:194-196, 254-268`) | `Papers.arxiv_2012_12646.isKTuranGood_orderedCliqueExtension` |
| Lemma 1.4 (`main.tex:203-204`) | `Papers.arxiv_2012_12646.exists_copyCount_top_sub_ge_of_isEdgeCritical_paper` |
| Theorem 1.5 (`main.tex:208-213, 280-300`) | `Papers.arxiv_2012_12646.turgoodcrit_literal_counterexample`, `Papers.arxiv_2012_12646.isFTuranGood_cliqueExtension_of_isEdgeCritical` |
| Proposition 1.6 (`main.tex:215-217, 305-316`) | `Papers.arxiv_2012_12646.isFTuranGood_orderedCliqueExtension_of_isEdgeCritical` |
| Corollary 1.7 (`main.tex:223-225`) | `Papers.arxiv_2012_12646.isFTuranGood_pathGraph_cycleGraph_odd`, `Papers.arxiv_2012_12646.isFTuranGood_cycleGraph_even_cycleGraph_odd` |
| Corollary 1.8 (`main.tex:229-231`) | `Papers.arxiv_2012_12646.isFTuranGood_pathGraph_bookGraph` |
| Color-critical vertex (`main.tex:235`) | `Papers.arxiv_2012_12646.HasColorCriticalVertex` |
| Theorem 1.9 (`main.tex:237-239, 451-463`) | `Papers.arxiv_2012_12646.critver_literal_counterexample_*`, `Papers.arxiv_2012_12646.critver_chi_two_counterexample`, `Papers.arxiv_2012_12646.not_isFTuranGood_of_not_hasColorCriticalVertex`, `Papers.arxiv_2012_12646.exists_isFTuranGood_of_hasColorCriticalVertex`, `Papers.arxiv_2012_12646.exists_isFTuranGood_iff_hasColorCriticalVertex` |
| `N_I(H, G, G')`, extremal graph (`main.tex:326`) | `Papers.arxiv_2012_12646.copyCountIntersectingSet`, `Papers.arxiv_2012_12646.copyCountIntersecting`, `Papers.arxiv_2012_12646.copyCountIntersectingSubgraph`, `Papers.arxiv_2012_12646.IsExtremalGraph` |
| Lemma 3.1 (`main.tex:328-335`) | `Papers.arxiv_2012_12646.progin_literal_counterexample`, `Papers.arxiv_2012_12646.progressive_induction` |
| Theorem 3.2 (`main.tex:348-350`) | `Papers.arxiv_2012_12646.exists_isLittleO_generalizedExtremalNumber_le_top_paper` |
| Theorem 3.3 & Claims 3.4–3.7 (`main.tex:354-444`) | `Papers.arxiv_2012_12646.compl_claim_turi`, `Papers.arxiv_2012_12646.compl_claim_nice`, `Papers.arxiv_2012_12646.compl_claim_all_but_littleO_adj`, `Papers.arxiv_2012_12646.isFTuranGood_completeMultipartite_one_const` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2012.12646v1`), several literal hypotheses and edge cases were identified, formalized as counterexamples, and repaired with sharp conditions (all downstream theorems hold in repaired form):

1. **Theorem 1.1 (`main.tex:173-178`, `arXiv:2012.12646v1`)**: In this quoted background theorem of Győri, Pach, and Simonovits, the stated hypothesis that an `m`-vertex `(k - 1)`-partite graph `H` contains `⌊m / (k - 1)⌋` vertex-disjoint copies of `K_{k-1}` and satisfies the `(k - 1)`-clique chain condition admits surplus vertices outside the cliques. For `k = 5` (note also the `r ≥ 3` vs `k` parameter typo at `main.tex:174`), `H = K_{4,1,1,1}` (`m = 7 > 4`) contains `⌊7 / 4⌋ = 1` copy of `K_4` and has all pairs of vertices linked by `K_4`-chains sharing `3` vertices, yet is not `5`-Turán-good because unbalanced complete `4`-partite graphs beat `T_4(n)` for `n ≥ 10000` (`Papers.arxiv_2012_12646.gpl_literal_counterexample`). The exact balanced complete multipartite cases `K_{b,...,b}` and `K_{b-1,b,...,b}` needed in Theorem 3.3 (specifically Claim 3.5) hold unconditionally (`SimpleGraph.isTuranGood_completeMultipartiteGraph` and `Papers.arxiv_2012_12646.generalizedExtremalNumber_completeMultipartiteGraph_sub_one_top`).
2. **Theorem 1.2 (`main.tex:182-186`, `arXiv:2012.12646v1`)**: The literal construction allows joining a clique `X` of `H` to `K_{k-1}` without requiring the resulting graph `H'` to be `K_k`-free. For `k = 3`, `H = K_2`, and `X = V(H)` joined completely to `K_2`, `H' ≃g K_4` is not `K_3`-free and therefore not `3`-Turán-good (`Papers.arxiv_2012_12646.turgood_literal_counterexample`). Adding `(⊤ : SimpleGraph (Fin k)).Free (cliqueExtension H E)` repairs the theorem (`Papers.arxiv_2012_12646.isKTuranGood_cliqueExtension`).
3. **Lemma 1.4 (`main.tex:203-204`, `arXiv:2012.12646v1`)**: The quoted stability lemma assumes only `r < k`, which fails at `r = 1` because every `n`-vertex graph `G` satisfies `N(K_1, G) = n = ex(n, K_1, F)`, so `ex(n, K_1, F) - N(K_1, G) = 0` cannot be `Ω(n^0)`. Adding the natural non-degeneracy hypotheses `2 ≤ r` and `3 ≤ k` (satisfied in all Section 2 applications, where `r = k - 1 ≥ 2`) repairs the statement (`Papers.arxiv_2012_12646.exists_copyCount_top_sub_ge_of_isEdgeCritical_paper`).
4. **Theorem 1.5 (`main.tex:208-213, 280-284`, `arXiv:2012.12646v1`) and Proposition 1.6 (`main.tex:215-217, 305-307`, `arXiv:2012.12646v1`)**:
   - Theorem 1.5 likewise omits `K_k`-freeness of `H'`: with `F = C_5` (`k = 3`), `H = K_2`, and `H' ≃g K_4`, `N(H', T_2(n)) = 0` while `K_4` padded by isolated vertices is `C_5`-free (`Papers.arxiv_2012_12646.turgoodcrit_literal_counterexample`). Adding `(⊤ : SimpleGraph (Fin k)).Free (cliqueExtension H E)` repairs the statement (`Papers.arxiv_2012_12646.isFTuranGood_cliqueExtension_of_isEdgeCritical`).
   - In the stability conclusions at `main.tex:212, 216, 283, 306`, `"chromatic number more than m-1"` is a typographical leftover for `k - 1`.
   - The restatement of Proposition 1.6 at `main.tex:306` omits `"and k-Turán-good"` from the Section 1 statement (`main.tex:216`). `Papers.arxiv_2012_12646.isFTuranGood_orderedCliqueExtension_of_isEdgeCritical` restores the Section 1 hypothesis `IsKTuranGood H k`.
5. **Theorem 1.9 (`main.tex:237-239, 451-453`, `arXiv:2012.12646v1`)**: The literal equivalence `"There exists an F-Turán-good graph if and only if F has a color-critical vertex"` omits three edge-case hypotheses (cf. `main.tex:455-463`):
   - `H ≠ ⊥` (non-edgeless `H`): `F = K_3 ⊕g K_3` has no color-critical vertex, yet `H = K_1` is trivially `F`-Turán-good (`Papers.arxiv_2012_12646.critver_literal_counterexample_edgeless`).
   - `F` has no isolated vertices (needed in the forward direction for `F`-freeness under vertex padding in `main.tex:460`): `F = K_3 ⊕g K_3 ⊕g K_1` has no color-critical vertex, yet `H = K_3 ⊕g K_3 ≠ ⊥` is `F`-Turán-good (`Papers.arxiv_2012_12646.critver_literal_counterexample_isolated_vertex`).
   - `3 ≤ χ(F)` (i.e. `2 ≤ χ(F) - 1`, so `T_{χ(F)-1}(n)` is at least bipartite): `F = K_1` (`χ = 1`) has a color-critical vertex yet admits no `K_1`-Turán-good graph (`Papers.arxiv_2012_12646.critver_literal_counterexample_k1`), and `F = P_3` (`χ = 2`, no isolated vertices, has a color-critical vertex) admits no non-edgeless `P_3`-Turán-good graph (`Papers.arxiv_2012_12646.critver_chi_two_counterexample`).
   - Under `3 ≤ χ(F)` and no isolated vertices in `F`, the full equivalence holds for `H ≠ ⊥` (`Papers.arxiv_2012_12646.exists_isFTuranGood_iff_hasColorCriticalVertex`), while the backward direction holds without the no-isolated-vertices assumption (`Papers.arxiv_2012_12646.exists_isFTuranGood_of_hasColorCriticalVertex`).
6. **Lemma 3.1 (`main.tex:328-335`, `arXiv:2012.12646v1`)**: The stated specialized progressive induction lemma omits `1 ≤ |S|` and the hereditary deletion comparison relating `𝒢_n` to `𝒢_{n - |S|}` after removing the bounded vertex set `S` (`1 ≤ |S| ≤ n / 2`), namely `∃ G' ∈ 𝒢_{n - |S|}, N(H, G') ≤ N(H, G₀ - S₀)` for the matched `G₀ ∈ 𝒢_n` and `S₀ ⊆ V(G₀)` (with `|S₀| = |S|`). Without this hereditary comparison, taking `H = K_2`, `F = K_3`, `n₀ = 4`, and `𝒢_n` to consist of stars `K_{1, n-1}` satisfies every literal hypothesis while `N(K_2, K_{1,n-1}) = n - 1 < ⌊n^2/4⌋ = ex(n, K_2, K_3)` (`Papers.arxiv_2012_12646.progin_literal_counterexample`). Adding `1 ≤ |S|` and the hereditary bound yields `Papers.arxiv_2012_12646.progressive_induction`, which suffices directly in Theorem 3.3.
