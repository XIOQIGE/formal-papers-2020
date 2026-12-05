# Exact Stability for Turán's Theorem (`arXiv:2004.10685`)

Lean 4 formalization of Dániel Korándi, Alexander Roberts, and Alex Scott, *Exact Stability for Turán's Theorem* (`arXiv:2004.10685`, *Advances in Combinatorics* 2021:9, 17pp).

## Source & Attribution

- **Title**: *Exact stability for Tur\'an's Theorem*
- **Author(s)**: Dániel Korándi, Alexander Roberts, Alex Scott
- **Copyright**: Copyright © 2020 Dániel Korándi, Alexander Roberts, Alex Scott (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.10685 (`arXiv:2004.10685`); DOI: https://doi.org/10.19086/aic.31079; Advances in Combinatorics, 2021:9, 17pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, and theorems—including all background results imported from `Mathlib` and `PaperLib` (Brouwer's multipartite Turán stability theorem, the Chvátal–Hanson / Korándi matching lemma, the Andrásfai–Erdős–Sós theorem, and Erdős–Győri–Simonovits blow-up symmetrization)—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or `sorry`s.

- **Main Theorem (`pentstab`, Theorem 1.2)**: Formalized unconditionally for all `r ≥ 2` and all finite graphs (`exists_pentagonalTuranGraph_stability`, with explicit threshold `weakStabilityDelta r = r ^ (-61 : ℤ)`).
- **Open Conjecture 5.1**: Formalized as the reusable `Prop` predicate `SimpleGraph.OddCycleBipartiteStabilityConjecture` in `PaperLib.Combinatorics.ExtremalGraphTheory.OddCycleStability`, together with unconditional bipartite base cases, the `δ₀ > 0` sharpness witness at `k = 3`, and an unconditional derivation of the `k = 2` case (`oddCycleBipartiteStabilityAt_two`) from Theorem 1.2 at `r = 2`. For `k ≥ 3`, the conjecture itself remains open as stated in Section 5 of the paper.

## Module Map

### `Papers/arxiv_2004_10685/`

- [`PentagonalTuran.lean`](Papers/arxiv_2004_10685/PentagonalTuran.lean): Base seed `pentagonalTuranSeed` (`L_r`), blow-ups `cprGraph`, predicates `IsCPR`, `ptgPartSize`, `IsPentagonalTuran`, `IsCPRGraph`, `IsPentagonalTuranGraph`, edge formulas, Corollary 2.6 (`partiteDist_cprGraph`), and Lemma 2.7 (`exists_cprGraph_sample`).
- [`VeryDense.lean`](Papers/arxiv_2004_10685/VeryDense.lean): Section 3 covering Lemma 3.1 (`exists_delete_vertex_colorable_of_very_dense`) and Theorem 3.2 (`exists_cprGraph_of_very_dense`).
- [`Structure.lean`](Papers/arxiv_2004_10685/Structure.lean): Section 4.1 covering Proposition 4.2 (`exists_weeding_subset`), `exists_weeding_partition`, `exists_maxCut_extension`, `internalDeg`, `maxInternalDeg`, and Claim 4.3 (`claim_Ddef`).
- [`CandidateGraph.lean`](Papers/arxiv_2004_10685/CandidateGraph.lean): `PartiteMatchingPartition`, matching-part partition (`partM`, `partA`, `partB`, `partC`, `partQ`, `partR`, `allQ`, `allR`, `κ`), candidate graph `candidateGraph` (`G*`), and `exists_partiteMatchingPartition_of_structure`.
- [`EdgeComparison.lean`](Papers/arxiv_2004_10685/EdgeComparison.lean): Section 4.2 covering Proposition 4.5 (`two_mul_candidateGraph_card_add_wanted_ge`, `candidateGraph_crossing_ge_real`) and Lemma 4.6 (`card_sdiff_completeMultipartiteOn_partQ_ge`).
- [`MissingCrossing.lean`](Papers/arxiv_2004_10685/MissingCrossing.lean): Section 4.2 covering Observation 4.8 (`obs_triangle_common_nbrs_bound`) and Lemma 4.7 (`two_mul_card_sdiff_not_bothQ_ge`, `card_sdiff_completeMultipartiteOn_not_bothQ_ge`).
- [`MainResults.lean`](Papers/arxiv_2004_10685/MainResults.lean): Lemma 2.1 (`turanNumber_eq_pred_add_ceil`, `turanNumber_eq_pred_add_floor`, `turanNumber_ge_choose`, `turanNumber_le_add_choose`), `isPentagonalTuran_iff_floor_or_ceil`, Proposition 4.4 (`candidateGraph_edgeFinset_ge_and_partiteDist_ge`), Theorem 4.1 (`exists_cprGraph_stability`), Theorem 1.2 (`exists_pentagonalTuranGraph_stability`), the `k = 2` bridge to Conjecture 5.1 (`oddCycleBipartiteStabilityAt_two`), and non-vacuity checks.

### Supporting `PaperLib` Modules

- `PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteEditDistance`: `SimpleGraph.monoEdges`, `SimpleGraph.partiteDist`, Erdős–Győri–Simonovits blow-up symmetrization (Theorem 2.5), and multi-step/quadratic Turán bounds.
- `PaperLib.Combinatorics.ExtremalGraphTheory.BrouwerStability`: `SimpleGraph.completeMultipartiteOn`, folklore missing-edge lemma (Lemma 2.3), Chvátal–Hanson / Korándi matching lemma (Lemma 2.2), Andrásfai–Erdős–Sós real-threshold wrappers (Theorem 2.4), and Brouwer's `r`-partite stability theorem (Theorem 1.1).
- `PaperLib.Combinatorics.ExtremalGraphTheory.OddCycleStability`: `SimpleGraph.OddCycleBipartiteStabilityAt`, `SimpleGraph.OddCycleBipartiteStabilityConjecture` (Conjecture 5.1), bipartite base cases, and `C₅`/`C₇` sharpness witnesses.

## Source Correspondence

| Paper item | Lean declaration(s) |
|:--- |:--- |
| Theorem 1.1 (`thm:rpartstab`) | `SimpleGraph.colorable_of_cliqueFree_of_turanNumber_sub_div_le` |
| Theorem 1.2 (`pentstab`) | `exists_pentagonalTuranGraph_stability`, `isPentagonalTuran_iff_floor_or_ceil` |
| Lemma 2.1 (`lem:turan`) | `turanNumber_eq_pred_add_ceil`, `turanNumber_eq_pred_add_floor`, `SimpleGraph.turanNumber_le_mono_add_real`, `SimpleGraph.turanNumber_mono_add_real`, `turanNumber_ge_choose`, `turanNumber_le_add_choose` |
| Lemma 2.2 (`korandi`) | `SimpleGraph.exists_hasMatchingOfSize_of_card_edgeFinset_gt` |
| Lemma 2.3 (`folklore`) | `SimpleGraph.card_sdiff_completeMultipartiteOn_ge_of_cliqueFree` |
| Theorem 2.4 (`thm:aesos`) | `SimpleGraph.colorable_of_cliqueFree_minDegree_gt_real` |
| Theorem 2.5 (EGS) | `SimpleGraph.exists_subgraph_colorable_card_edgeFinset_sub_eq_partiteDist` |
| Corollary 2.6 (`lem:ptgcount`) | `partiteDist_cprGraph` |
| Lemma 2.7 (`lem:sampleptg`) | `exists_cprGraph_sample` |
| Lemma 3.1 (`lem:almostpartite`) | `exists_delete_vertex_colorable_of_very_dense` |
| Theorem 3.2 (`thm:verydense`) | `exists_cprGraph_of_very_dense` |
| Theorem 4.1 (`thm:weakpentstab`) | `exists_cprGraph_stability` |
| Proposition 4.2 (`weeding`) | `exists_weeding_subset`, `exists_weeding_partition`, `exists_maxCut_extension` |
| Claim 4.3 (`Ddef`) | `claim_Ddef` |
| Proposition 4.4 (`prop:compare`) | `candidateGraph_edgeFinset_ge_and_partiteDist_ge` |
| Proposition 4.5 (`yaycounting`) | `two_mul_candidateGraph_card_add_wanted_ge`, `candidateGraph_crossing_ge_real` |
| Lemma 4.6 (`doubleup`) | `card_sdiff_completeMultipartiteOn_partQ_ge` |
| Lemma 4.7 (`restmissing`) | `two_mul_card_sdiff_not_bothQ_ge`, `card_sdiff_completeMultipartiteOn_not_bothQ_ge` |
| Observation 4.8 | `obs_triangle_common_nbrs_bound` |
| Conjecture 5.1 | `SimpleGraph.OddCycleBipartiteStabilityConjecture`, `oddCycleBipartiteStabilityAt_two`, `SimpleGraph.exists_cycleGraph_five_free_dense_no_blowup_cycleGraph_seven` |
