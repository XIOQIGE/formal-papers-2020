# Structural Equivalence in Graphs and Complete Skeletons (`arXiv:2011.11839`)

Lean 4 formalization of Jonathan Higgins, *"Structural Equivalence in Graphs and Complete Skeletons"* (`arXiv:2011.11839`, 2020-11-23).

## Formalization Notes

This document records four local statement discrepancies found while formalizing Jonathan Higgins, *"Structural Equivalence in Graphs and Complete Skeletons"* (`arXiv:2011.11839`), referencing the compiled LaTeX source `Structural_equivalence_paper.tex`. All counterexamples, universal refutations, and amended statements below are formalized with zero `sorry`s strictly under standard Lean axioms.

### 1. Theorem 3.1 (, `Structural_equivalence_paper.tex:316–319`)

- **Compiled statement**: For a graph $\Gamma$ with at least two structural equivalence classes, Theorem 3.1 defines $\alpha$ and $\beta$ as *"the sizes of the largest and second smallest equivalence classes"* and states that $pq \in E(\tilde{\Gamma})$ iff $p + q \le \alpha$ or (for $p > q$) $p \le \alpha$ and $q \le \beta$.
- **Note**: In the paragraph immediately preceding Theorem 3.1 (`Structural_equivalence_paper.tex:311`) and in its proof (`Structural_equivalence_paper.tex:331–333`), $\beta$ is defined and used as the size of the **second largest** equivalence class. When a graph has at least three equivalence classes of distinct sizes, the second smallest class size can be strictly smaller than the second largest class size.
- **Counterexample & refutation**: On `erratum31Graph` ($K_5 + K_3 + K_2 + K_1$, class sizes `5, 3, 2, 1`), `largestClassSize = 5`, `secondLargestClassSize = 3`, and `secondSmallestClassSize = 2`; the primes $p = 5$ and $q = 3$ satisfy $5 + 3 > 5$ and $3 > 2$, yet $5 \cdot 3$ is realized in $S_5 \times S_3 \le \mathrm{SEP}(\Gamma)$, so $(5, 3) \in E(\tilde{\Gamma})$ (`Papers.arxiv_2011_11839.erratum31_counterexample`, `Papers.arxiv_2011_11839.not_thm31_second_smallest`).
- **Repair formalized**: `Papers.arxiv_2011_11839.tildeGraph_adj_iff_of_two_le_numEquivClasses` and `Papers.arxiv_2011_11839.tildeGraph_adj_iff_of_lt` replace `secondSmallestClassSize` with `secondLargestClassSize`.

### 2. Theorem 3.4 at $i = 1$ (, `Structural_equivalence_paper.tex:358–361`)

- **Compiled statement**: $\tilde{\Gamma}^{(i)} \subsetneq \tilde{\Gamma}^{(i-1)}$ for all $i$ such that $\tilde{\Gamma}^{(i-1)} \neq \emptyset$.
- **Note**: For every $i \ge 2$, both $\tilde{\Gamma}^{(i-1)}$ and $\tilde{\Gamma}^{(i)}$ are prime-labeled graphs and strict subgraph inclusion holds. At $i = 1$, however, $\tilde{\Gamma}^{(0)} = \Gamma$ is an arbitrary graph rather than a prime graph of a group:
  1. The vertex set of $\Gamma$ need not consist of primes at all, and even when $V(\Gamma)$ consists of primes, a prime dividing $|\mathrm{SEP}(\Gamma)|$ need not lie in $V(\Gamma)$.
  2. Even when $V(\tilde{\Gamma}^{(1)}) \subsetneq V(\Gamma)$ holds on prime vertex labels, an edge $pq \in E(\tilde{\Gamma}^{(1)})$ need not be an edge of $\Gamma$ (since edges in $\tilde{\Gamma}^{(1)}$ are governed by class sizes rather than edges of $\Gamma$).
- **Counterexamples & refutations**:
  - `Papers.arxiv_2011_11839.erratum34_vertex_not_subset_at_one`: on `erratum34GraphA = K_2` with prime vertex set `{3, 5}`, `2 ∈ sepPrimeSupport erratum34GraphA 1` yet `2 ∉ erratum34VertsA`.
  - `Papers.arxiv_2011_11839.erratum34_edge_counterexample_at_one` and `Papers.arxiv_2011_11839.not_thm34_at_one`: on `erratum34GraphB = K_3 + K_2` over `{2, 3, 5, 7, 11}`, we have `sepPrimeSupport erratum34GraphB 1 = {2, 3} ⊂ {2, 3, 5, 7, 11}` and `sepPrimeAdj erratum34GraphB 1 2 3`, yet `2` and `3` are not adjacent in `erratum34GraphB`.
- **Repair formalized**: `Papers.arxiv_2011_11839.sepPrimeSupport_ssubset` and `Papers.arxiv_2011_11839.sepPrimeAdj_of_succ` prove $\tilde{\Gamma}^{(i)} \subsetneq \tilde{\Gamma}^{(i-1)}$ for all $i \ge 2$ (and `card_sepPrimeVerts_lt` proves strict vertex-count decrease $|V(\tilde{\Gamma}^{(i)})| < |V(\tilde{\Gamma}^{(i-1)})|$ for all $i \ge 1$, which is all that Corollary 3.5 and Theorem 3.6 require).

### 3. Lemma 4.6 (, `Structural_equivalence_paper.tex:561–564`)

- **Compiled statement**: *"If the multiplicity of the $-1$ eigenvalue for a simple graph $\Gamma$ is $k$, then $|V(\Gamma)| - |V(S\Omega(\Gamma))| \ge k$."*
- **Note**: By Theorem 4.5, $\mathrm{rank}(I + A(\Gamma)) \le |V(S\Omega(\Gamma))|$. Subtracting both sides from $|V(\Gamma)|$ flips the inequality to $|V(\Gamma)| - |V(S\Omega(\Gamma))| \le k$ (the opposite direction fails whenever the rank deficit $\Lambda = |V(S\Omega(\Gamma))| - \mathrm{rank}(I + A(S\Omega(\Gamma))) > 0$, as noted immediately afterward in Equations (4)–(5)).
- **Counterexample & refutation**: `Papers.arxiv_2011_11839.pathGraph_five_not_lemma_four_six` and `Papers.arxiv_2011_11839.not_lemma46_literal` exhibit the connected 5-vertex path `pathGraph 5`, which has `-1` as an eigenvalue (eigenvector `(1, -1, 0, 1, -1)`, so $k \ge 1$) while $|V(P_5)| = |V(S\Omega(P_5))| = 5$, giving $5 - 5 = 0 < k$.
- **Repair formalized**: `Papers.arxiv_2011_11839.card_sub_card_skeletonStructure_le_eigenvalueMultiplicity_neg_one` proves $|V(\Gamma)| - |V(S\Omega(\Gamma))| \le k$ for every finite simple graph, matching Theorem 4.7 ($k = |V(\Gamma)| - |V(S\Omega(\Gamma))| + \Lambda$ with $\Lambda \ge 0$).

### 4. Theorem 5.5 and Figure 7 (, `Structural_equivalence_paper.tex:834–840, 848–937`)

- **Compiled statement**: *"Figure \ref{complete skeletons rank 5} contains all complete skeletons of five vertices. Further, if $\Omega(\Gamma)$ is one of the graphs in Figure \ref{complete skeletons rank 5}, then $\mathrm{rank}(I + A(\Gamma)) = 5$ with one exception. If $S\Omega(\Gamma) = P_5$, then $\mathrm{rank}(I + A(\Gamma)) = 4$."*
- **Note**: Among the 34 unlabeled simple graphs on 5 vertices, there are **16** isomorphism classes containing no two adjacent structurally equivalent vertices, whereas Figure 7 displays `15` graphs (`fig7Skeleton 0`–`14`). The omitted 16th 5-vertex complete skeleton structure is the **house graph** $P_5^c$ (`SimpleGraph.houseGraph`), which has degree sequence `(2, 2, 2, 3, 3)`, `rank(I + A(houseGraph)) = 5`, and $\Lambda = 0$.
- **Counterexample & refutation**: `Papers.arxiv_2011_11839.houseGraph_not_iso_fig7Skeleton`, `Papers.arxiv_2011_11839.houseGraph_counterexample_fig7`, and `Papers.arxiv_2011_11839.not_fig7_exhaustive` prove that `skeletonStructure houseGraph` has `5` vertices yet is isomorphic to none of the `15` graphs in Figure 7 (note that `fig7Skeleton 13 = K_{2,3}` shares the same degree sequence `(2, 2, 2, 3, 3)` as `houseGraph` while having no adjacent degree-3 vertices).
- **Repair formalized**: `Papers.arxiv_2011_11839.exists_fig7Skeleton_or_houseGraph_iso` classifies all 1,024 labeled simple graphs on 5 vertices into the `15` Figure 7 skeletons or `houseGraph`, and `Papers.arxiv_2011_11839.rank_one_add_adjMatrix_of_card_skeletonStructure_eq_five` proves the full Theorem 5.5 characterization for every finite graph with $|V(S\Omega(\Gamma))| = 5$.

## Source & Attribution

- **Title**: *Structural Equivalence in Graphs and Complete Skeletons*
- **Author(s)**: Jonathan Higgins
- **Copyright**: Copyright © 2020 Jonathan Higgins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.11839 (`arXiv:2011.11839`); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, lemma, construction, and counterexample in this formalization is proved with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or megatheorems imported.
- Four compiled statements in `arXiv:2011.11839` contain local statement discrepancies (see [Formalization Notes](#formalization-notes) for details):
  1. Theorem 3.1 writes "largest and second smallest" instead of "largest and second largest".
  2. Theorem 3.4 holds for all steps $i \ge 2$, whereas at $i = 1$ both vertex and edge inclusions $\tilde{\Gamma}^{(1)} \subsetneq \Gamma$ can fail.
  3. Lemma 4.6 reverses the inequality to $|V(\Gamma)| - |V(S\Omega(\Gamma))| \ge k$ instead of $\le k$.
  4. Theorem 5.5 / Figure 7 displays `15` of the `16` isomorphism classes of 5-vertex complete skeleton structures, omitting the house graph $P_5^c$.
  For all four items, the formalization proves both explicit counterexamples/universal refutations of the literal compiled wording (in `ErrataCounterexamples.lean` and `CompleteSkeleton.lean`) and the exact amended statements in full (`PrimeGraphSeries.lean`, `CompleteSkeleton.lean`, `RankFiveSkeletons.lean`), together with every downstream result in the paper.

## Module Structure

All declarations live in `namespace Papers.arxiv_2011_11839` and are exported via [`Papers/arxiv_2011_11839.lean`](Papers/arxiv_2011_11839/):

- [`StructuralEquivalence.lean`](Papers/arxiv_2011_11839/StructuralEquivalence.lean): Structural equivalence (`StructurallyEquiv`), distance-neighborhood characterization (Theorem 2.1), equivalence relation (Theorem 2.2), and pineapple graph $K_4^2$ (Figure 1).
- [`SEPGroup.lean`](Papers/arxiv_2011_11839/SEPGroup.lean): The structural equivalence permutation group `sepGroup` / `sepPermGroup`, direct-product decomposition and order formula (Theorem 2.3), hereditary cycle/subcycle property (Theorem 2.4), and Figure 2 separating example (`sspgExampleGraph`).
- [`PrimeGraphSeries.lean`](Papers/arxiv_2011_11839/PrimeGraphSeries.lean): Consecutive prime inequality $p_{n+1} \le p_n + p_{n-1}$ (`nthPrime_succ_le_add`), prime graph `tildeGraph`, amended Theorem 3.1, $k$-cliques (Theorem 3.2), completeness criterion (Corollary 3.3), and iterated SEP prime-graph series (Theorem 3.4 for $i \ge 2$, Corollary 3.5, Theorem 3.6).
- [`CompleteSkeleton.lean`](Papers/arxiv_2011_11839/CompleteSkeleton.lean): Clique/independent-set dichotomy (Theorem 4.1), true-twin partitions, clique-modular reconfigurations, conflation, complete skeletons `skeletonStructure` and `skeletonCliqueSize` (Theorem 4.2, Corollary 4.3, Theorem 4.4, Figure 3), rank bound (Theorem 4.5), amended Lemma 4.6 (`pathGraph 5` counterexample included), and exact `-1`-multiplicity characterization (Theorem 4.7, Equations (4)–(5)).
- [`RankLow.lean`](Papers/arxiv_2011_11839/RankLow.lean): Spectral rank `1, 2, 3, 4` classifications (Theorems 5.1–5.4, Theorems 5.1'–5.3', Figure 4, and the disconnected/connected witnesses of Figures 5–6).
- [`RankFiveSkeletons.lean`](Papers/arxiv_2011_11839/RankFiveSkeletons.lean): All `15` Figure 7 skeletons (`fig7Skeleton`), the omitted 16th skeleton `SimpleGraph.houseGraph`, exhaustive 5-vertex classification (`exists_fig7Skeleton_or_houseGraph_iso`), and amended Theorem 5.5.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2011_11839/ErrataCounterexamples.lean): Dedicated witnesses and universal refutation theorems for all four statement discrepancies in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Source item (`Structural_equivalence_paper.tex`) | Lean declaration(s) (`Papers.arxiv_2011_11839`) | Module |
|:--- |:--- |:--- |
| Sec. 2 Def. (L185–187) | `StructurallyEquiv`, `structurallyEquiv_iff_exists_iso`, `structurallyEquiv_iff_forall_ne` | `StructuralEquivalence.lean` |
| Theorem 2.1 (L192–195, ) | `ithNeighborhood`, `StructurallyEquiv.dist_le_two`, `structurallyEquiv_iff_forall_ithNeighborhood` | `StructuralEquivalence.lean` |
| Theorem 2.2 (L210–212) | `structurallyEquiv_equivalence`, `structuralEquivSetoid` | `StructuralEquivalence.lean` |
| Figure 1 (L218–240, ) | `pineappleGraph`, `pineappleGraph_structurallyEquiv_iff`, `card_quotient_structuralEquivSetoid_pineappleGraph` | `StructuralEquivalence.lean` |
| Sec. 2 Defs. (L242–254) | `structuralEquivClass`, `sepGroup`, `sepPermGroup`, `sepGroup_eq_closure_swap` | `StructuralEquivalence.lean`, `SEPGroup.lean` |
| Theorem 2.3 (L264–270, ) | `sepGroup_eq_iSup_classSubgroup`, `disjoint_classSubgroup`, `sepGroupMulEquivPi`, `card_sepGroup`, `card_sepGroup_eq_prod` | `SEPGroup.lean` |
| Theorem 2.4 (L277–279, Hereditary Property) | `mem_sepPermGroup_of_support_subset_cycle`, `cycleFactorsFinset_mem_sepPermGroup`, `subprod_cycleFactorsFinset_mem_sepPermGroup` | `SEPGroup.lean` |
| Figure 2 (L283–301, ) | `sspgExampleGraph`, `card_sepGroup_sspgExampleGraph`, `sspgFlipAut`, `sspgFlipAut_not_mem_sepGroup` | `SEPGroup.lean` |
| Theorem 3.1 (L316–319, ) | `tildeGraph_adj_iff_of_numEquivClasses_eq_one`, `tildeGraph_adj_iff_of_two_le_numEquivClasses`, `tildeGraph_adj_iff_of_lt` (repaired); `not_thm31_second_smallest` (refutation) | `PrimeGraphSeries.lean`, `ErrataCounterexamples.lean` |
| Theorem 3.2 (L338–341, ) | `exists_isNClique_tildeGraph_iff_of_numEquivClasses_eq_one`, `exists_isNClique_tildeGraph_iff_of_two_le_numEquivClasses` | `PrimeGraphSeries.lean` |
| Corollary 3.3 (L349–352, ) | `nthPrime_succ_le_add`, `nonempty_tildeGraph_iso_top_iff` | `PrimeGraphSeries.lean` |
| Theorem 3.4 (L358–361, ) | `card_sepPrimeVerts_lt`, `sepPrimeSupport_ssubset`, `sepPrimeAdj_of_succ` ($i \ge 2$); `erratum34_vertex_not_subset_at_one`, `not_thm34_at_one` ($i = 1$ refutation) | `PrimeGraphSeries.lean`, `ErrataCounterexamples.lean` |
| Corollary 3.5 (L376–378) | `isEmpty_iso_tildeGraph`, `isEmpty_sepPrimeGraph_iso_succ` | `PrimeGraphSeries.lean` |
| Sec. 3 Def. & Theorem 3.6 (L382–391, ) | `sepSeriesLength`, `exists_isEmpty_sepPrimeVerts_succ`, `exists_unique_sepSeriesLength`, `sepPrimeSupport_sepSeriesLength_subset` | `PrimeGraphSeries.lean` |
| Theorem 4.1 (L415–418, ) | `isClique_structuralEquivClass_of_exists_adj`, `induce_structuralEquivClass_eq_top_of_exists_adj`, `structuralEquivClass_isClique_or_isIndepSet` | `CompleteSkeleton.lean` |
| Sec. 4 Defs. (L450–452, L492–494, L522–524) | `TrueTwin`, `trueTwinPartition`, `IsCliqueModularPartition`, `CanConflate`, `conflatePartition`, `skeletonStructure`, `skeletonCliqueSize` | `CompleteSkeleton.lean` |
| Figure 3 (L454–485, ) | `fig3Graph`, `fig3SkeletonIso`, `skeletonStructure_fig3Graph_iso_cycleGraph_four`, `skeletonCliqueSize_fig3Graph` | `CompleteSkeleton.lean` |
| Theorem 4.2 (L501–504, ) | `IsCliqueModularPartition.not_canConflate_iff`, `complete_skeleton_vertex_dichotomy` | `CompleteSkeleton.lean` |
| Corollary 4.3 (L513–516, ) | `not_structurallyEquiv_of_skeletonStructure_adj` | `CompleteSkeleton.lean` |
| Theorem 4.4 (L529–532, ) | `isoSkeletonStructureSelf`, `exists_skeletonStructure_iso_iff` | `CompleteSkeleton.lean` |
| Theorem 4.5 (L541–548, ) | `rank_one_add_adjMatrix_le_card_skeletonStructure` | `CompleteSkeleton.lean` |
| Lemma 4.6 (L561–564, ) | `card_sub_card_skeletonStructure_le_eigenvalueMultiplicity_neg_one` (repaired); `pathGraph_five_not_lemma_four_six`, `not_lemma46_literal` (refutation) | `CompleteSkeleton.lean`, `ErrataCounterexamples.lean` |
| Theorem 4.7 & Eqs. (4)–(5) (L570–588, ) | `rank_one_add_adjMatrix_eq_skeletonStructure`, `skeletonDeficit`, `eigenvalueMultiplicity_neg_one_eq_iff`, `neg_one_mem_spectrumMultiset_and_eigenvalueMultiplicity_eq_iff` | `CompleteSkeleton.lean` |
| Theorems 5.1 & 5.1' (L604–607, L621–623, ) | `eq_top_of_rank_one_add_adjMatrix_eq_one`, `skeletonStructure_iso_top_one_of_rank_eq_one` | `RankLow.lean` |
| Theorems 5.2 & 5.2' (L609–612, L625–627, ) | `exists_iso_top_sum_top_of_rank_eq_two`, `skeletonStructure_iso_bot_two_of_rank_eq_two` | `RankLow.lean` |
| Theorems 5.3 & 5.3' (L614–617, L629–631, ) | `exists_iso_rank_three_of_rank_eq_three`, `skeletonStructure_iso_bot_three_or_path_three_of_rank_eq_three` | `RankLow.lean` |
| Figure 4 & Theorem 5.4 (L636–671, , ) | `IsFig4Skeleton`, `isCompleteSkeletonStructure_fin4_iff`, `rank_one_add_adjMatrix_eq_four_of_isFig4Skeleton`, `rank_and_eigenvalueMultiplicity_of_isFig4Skeleton` | `RankLow.lean` |
| Figures 5 & 6 (L678–829, , ) | `fig5Disconn1`, `fig5Disconn2`, `fig6Conn1`–`fig6Conn6` (with `_skeleton`, `_rank_and_mult`, `_connected_rank_mult`) | `RankLow.lean` |
| Theorem 5.5 & Figure 7 (L834–840, L848–937, ) | `fig7Skeleton`, `rank_one_add_adjMatrix_of_skeletonStructure_iso_fig7Skeleton`, `SimpleGraph.houseGraph`, `exists_fig7Skeleton_or_houseGraph_iso`, `rank_one_add_adjMatrix_of_card_skeletonStructure_eq_five` (repaired); `houseGraph_counterexample_fig7`, `not_fig7_exhaustive` (refutation) | `RankFiveSkeletons.lean`, `ErrataCounterexamples.lean` |

## Verification

Built cleanly with zero warnings, zero `sorry`s, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`.
