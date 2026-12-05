# Zipping Segment Trees (`arXiv:2004.03206`)

Lean 4 formalization of Lukas Barth and Dorothea Wagner, *"Zipping Segment Trees"*, covering the
mathematical definitions, static and dynamic segment tree invariants, zipping and unzipping
rebalancing algorithms, general interval-border and additive-group extensions (Appendices A and B),
and randomized expected complexity and bit-position rank generation analyses (Sections 3.3 and 3.4).
All theorems are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Zipping Segment Trees*
- **Author(s)**: Lukas Barth, Dorothea Wagner
- **Copyright**: Copyright © 2020 Lukas Barth, Dorothea Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.03206 (`arXiv:2004.03206`); DOI: https://doi.org/10.4230/LIPIcs.SEA.2020.25
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All mathematical content in Sections 2–3 and Appendices A–B of `main.tex`
is formalized inside `namespace Papers.arxiv_2004_03206` across eight modules exported by
`Papers/arxiv_2004_03206.lean`. Section 4 (`main.tex:876-1002`, experimental C++17 benchmarks) and
Appendix C (`main.tex:1079-1102`, C++ benchmark code snippets) contain empirical measurements and
implementation listings rather than mathematical claims and are outside formalization scope.

| Source Section (`main.tex`) | Mathematical Content | Lean Module & Key Declarations |
| :--- | :--- | :--- |
| §2.1 (`393–400`) | Spines, predecessor/successor endpoints, history independence | `Defs.lean`: `ZipSegTree`, `ZipSegTree.BSTOrdered`, `ZipSegTree.ZipRankValid`, `ZipSegTree.shape_unique`, `ZipSegTree.leftSpine_last_is_predecessor`, `ZipSegTree.rightSpine_last_is_successor` |
| §2.2 (`427–493`) | Elementary intervals, static segment tree, weak segment tree property, Figure 1 | `StaticSegTree.lean`: `elementaryInterval`, `elementaryInterval_pairwise_disjoint`, `iUnion_elementaryInterval`, `StaticSegTree`, `StaticSegTree.canonicalPathCount_weak_property`, `StaticSegTree.ofEndpoints_weak_property`, `staticSegTree_figure1_witness` |
| §2.2, §3 (`401–426`, `561–582`) | Edge-annotated dynamic segment tree queries and path-disjoint exact-once property | `Defs.lean`: `ZipSegTree.IsCut`, `ZipSegTree.queryFold`, `ZipSegTree.querySet`, `ZipSegTree.queryCount`, `ZipSegTree.PathDisjoint`, `ZipSegTree.PathDisjoint.queryCount_eq_one_iff`, `ZipSegTree.PathDisjoint.sum_card_queryEdgeList` |
| §3.1, Alg. 1 (`584–698`) | Unzipping and node insertion preserving BST, rank-heap, queries, and path disjointness | `Unzip.lean`: `ZipSegTree.unzipAlg`, `ZipSegTree.insertNodeAlg`, `ZipSegTree.bstOrdered_insertNodeAlg`, `ZipSegTree.zipRankValid_insertNodeAlg`, `ZipSegTree.queryFold_insertNodeAlg`, `ZipSegTree.pathDisjoint_insertNodeAlg`, `ZipSegTree.unzipPathLen_eq_spine_sum`, `ZipSegTree.alg1_literal_violates_weak_property` |
| §3.2, Alg. 2 (`700–809`) | Zipping and node deletion preserving BST, rank-heap, queries, and path disjointness | `Zip.lean`: `ZipSegTree.zipAlg`, `ZipSegTree.deleteNodeAlg`, `ZipSegTree.bstOrdered_deleteNodeAlg`, `ZipSegTree.zipRankValid_deleteNodeAlg`, `ZipSegTree.queryFold_deleteNodeAlg`, `ZipSegTree.pathDisjoint_deleteNodeAlg`, `ZipSegTree.alg2_literal_parent_edge_loss`, `ZipSegTree.alg2_literal_bottom_leaf_loss`, `ZipSegTree.alg2_smaller_rank_violates_maxHeap` |
| §2.2, §3.1–3.3 (`423`, `666–672`, `704–706`, `825–828`) | Canonical range annotation between border nodes and `deleteItem` | `RangeAnnotate.lean`: `ZipSegTree.annotateRangeAlg`, `ZipSegTree.annotateRangeCalls_le_depths`, `ZipSegTree.queryFold_annotateRangeAlg`, `ZipSegTree.pathDisjoint_annotateRangeAlg`, `ZipSegTree.deleteItem`, `ZipSegTree.querySet_deleteItem`, `ZipSegTree.pathDisjoint_deleteItem` |
| Appendix A (`1034–1055`) | Open/closed/half-open interval border ordering and full dynamic stabbing-query segment tree | `Intervals.lean`: `BorderKind`, `BorderKey`, `GenInterval`, `queryCut`, `queryCut_between_iff`, `appendixA_shared_border_example`, `SetZipSegTree`, `SetZipSegTree.stabbingQuery_correct`, `SetZipSegTree.insertSegment_valid`, `SetZipSegTree.deleteSegment_valid`, `SetZipSegTree.moveSegment_valid`, `setZipSegTree_nonvacuity_witness` |
| Appendix B (`1057–1076`) | Numeric and vector annotations over an abelian group with inverse cancellation on deletion | `Intervals.lean`: `WeightedSegment`, `NumericZipSegTree`, `NumericZipSegTree.aggregateQuery_correct`, `NumericZipSegTree.insertWeightedSegment_valid`, `NumericZipSegTree.deleteWeightedSegment_valid`, `numericZipSegTree_nonvacuity_witness` |
| §3, §3.3 (`569–576`, `812–845`) | History-independent canonical zip tree, combinatorial ancestor/spine criteria, `O(log n)` expected depth, `O(1)` expected zip/unzip spine length and union-copy calls | `CanonicalZipTree.lean` & `Complexity.lean`: `canonicalZipTree`, `dynamic_matches_canonical`, `nodeDepth_canonical_eq_card`, `leftSpineLenAt_canonical_eq_card`, `rightSpineLenAt_canonical_eq_card`, `geomHalfPMF`, `geomHalf_mean`, `expectedDepth_le_log`, `expectedLeftSpineLen_le_one`, `expectedRightSpineLen_le_one`, `expectedZipPathLen_le_two`, `expected_dynamic_deleteZipUnionCopyCalls_le`, `expected_dynamic_insertUnzipUnionCopyCalls_le`, `expected_dynamic_annotateRangeCalls_le`, `complexity_nonvacuity_witness` |
| §3.4 (`846–856`) | Bit-position rank generation matching the geometric(`1/2`) distribution | `Complexity.lean`: `firstSetBit`, `firstSetBit_eq_iff`, `card_firstSetBit_eq`, `firstSetBit_prob` |

## Upstream Library Reuse

- **`Mathlib`**: `BinaryTree` (`Mathlib.Data.Tree.Basic`), set intervals `Set.Icc`/`Set.Ico`/`Set.Ioc`/`Set.Ioo` (`Mathlib.Order.Interval.Set.Basic`), lexicographic product order `Prod.Lex` (`Mathlib.Order.Prod.Lex.Basic`), `PMF` (`Mathlib.Probability.ProbabilityMassFunction.Basic`), harmonic number logarithmic upper bound `harmonic_le_one_add_log` (`Mathlib.NumberTheory.Harmonic.Bounds`), and geometric series `ENNReal.tsum_geometric_add_one` (`Mathlib.Analysis.SpecificLimits.Basic`).
- **`CslibFrontier`**: `Cslib.DataStructure.SearchTree.elements`, `Cslib.DataStructure.SearchTree.Ordered`, and `Cslib.DataStructure.SearchTree.card_elements` (`CslibFrontier.DataStructure.SearchTree.Basic`), bridged directly to `ZipSegTree.toKeyTree`, `ZipSegTree.keys`, and `ZipSegTree.BSTOrdered` in `Defs.lean`.

## Formalization Notes

During formalization of `arXiv:2004.03206`, we noted and repaired three concrete edge-case
discrepancies in the pseudocode and accompanying prose of Algorithms 1 and 2; each discrepancy is
verified by a compiling counterexample theorem under standard Lean axioms alongside the repaired
algorithm and full downstream proofs:

1. **Algorithm 1 bottom-leaf annotation propagation and parent pointer update (`main.tex:598-648`, `arXiv:2004.03206`)**:
   In the pseudocode of Algorithm 1, Step 3 (`main.tex:632-643`) advances `n` along the search path
   without updating `parent ← n`, and after leaving the loop it does not propagate the accumulated
   `collected` annotation onto the two newly created bottom external-leaf edges adjacent to `new`
   (the former leaf split by `new`). Omitting this bottom-leaf propagation drops segments spanning
   the split leaf on queries between `new` and its adjacent keys, as verified by
   `Papers.arxiv_2004_03206.ZipSegTree.alg1_literal_violates_weak_property`. The repaired
   formulation `Papers.arxiv_2004_03206.ZipSegTree.unzipAlg` propagates the final `acc` onto both
   split external-leaf edges, preserving all Dedekind-cut queries
   (`ZipSegTree.queryFold_unzipAlg`, `ZipSegTree.queryFold_insertNodeAlg`) and path disjointness
   (`ZipSegTree.pathDisjoint_unzipAlg`, `ZipSegTree.pathDisjoint_insertNodeAlg`).
2. **Algorithm 2 initial parent-edge accumulation and final bottom-leaf annotation (`main.tex:708-756`, `806-809`, `arXiv:2004.03206`)**:
   In Algorithm 2, on the first loop iteration (`p = P(n)`), lines `722`/`725` and `738`/`742`
   clear the annotation `S(P(n) → n)` without first merging it into `collected_l` and
   `collected_r` (`ZipSegTree.alg2_literal_parent_edge_loss`), and after the loop terminates the
   pseudocode does not assign the final accumulated annotation `collected_l` (`= collected_r`) to
   the resulting bottom external-leaf edge (including the case where `n` is a leaf and the loop
   executes zero iterations, `ZipSegTree.alg2_literal_bottom_leaf_loss`). The repaired formulation
   `Papers.arxiv_2004_03206.ZipSegTree.zipAlg` and `ZipSegTree.deleteNodeAlg` preserves the incoming
   parent-edge annotation in place on the parent edge (merging the returned leaf annotation
   `res.2` into it) and seeds `zipAlg` with `n`'s child annotations `(lv, rv)` (writing the merged
   accumulator onto the final external-leaf edge), preserving all Dedekind-cut queries
   (`ZipSegTree.queryFold_deleteNodeAlg`) and path disjointness (`ZipSegTree.pathDisjoint_deleteNodeAlg`).
3. **Algorithm 2 prose vs. pseudocode rank-selection direction (`main.tex:770` vs. `main.tex:568, 719`, `arXiv:2004.03206`)**:
   The explanatory text at `main.tex:770` states *"we always select the current node with the
   smaller rank"*, whereas Algorithm 2 line `719` checks `rank(l) > rank(r)` to select the
   higher-ranked node in accordance with the max-heap rank invariant (`main.tex:568`). Selecting the
   smaller rank violates the max-heap invariant, as verified by
   `Papers.arxiv_2004_03206.ZipSegTree.alg2_smaller_rank_violates_maxHeap`. Our formalization
   follows Algorithm 2 line `719` (`rkr < rkl`), which preserves `ZipSegTree.ZipRankValid` and
   exact history independence (`ZipSegTree.shape_unique`).

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2004_03206
lake exe axioms --module Papers.arxiv_2004_03206
lake exe runLinter --no-build
```
