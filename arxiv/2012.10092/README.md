# The Parameterized Suffix Tray (`arXiv:2012.10092`)

A Lean 4 formalization of Noriki Fujisato, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, and
Masayuki Takeda, *"The Parameterized Suffix Tray"* (`arXiv:2012.10092`), covering all definitions
(Definitions 1–12), lemmas (Lemmas 1–8), both main theorems (Theorems 1–2), worked examples from
Section 2 and Figure 2, and an end-to-end joint non-vacuity witness — proved completely on standard
Lean axioms with explicit deterministic RAM operation counts (`CostM`).

## Source & Attribution

- **Title**: *The Parameterized Suffix Tray*
- **Author(s)**: Noriki Fujisato, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda
- **Copyright**: Copyright © 2020 Noriki Fujisato, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10092 (`arXiv:2012.10092`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on `Mathlib` and `CslibFrontier`:

- `CslibFrontier.Foundations.Data.List.CommonPrefix` (`List.lcpLen`, `List.le_lcpLen_iff`,
  `List.lcpLen_comm`) for longest common prefix computations in `SuffixArray.lean`,
  `SuffixTree.lean`, and `PsaSearch.lean`.
- `CslibFrontier.DataStructure.Dictionary.PerfectHashing.Table` and
  `CslibFrontier.DataStructure.Dictionary.PerfectHashing.Construction` (`PerfectHashTable`,
  `PerfectHashTable.lookup`, `exists_perfectHashTable`) to construct the `O(σ)`-space, `O(1)`-time
  static-character rank dictionary in `StaticDict.lean`.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2012_10092` and are re-exported by
`Papers/arxiv_2012_10092.lean`:

| Module | Contents |
| :--- | :--- |
| `Basic.lean` | Definitions 1–3: `PSym`, `HasEndMarker`, `PMatch`, `IsPPMOccurrence`, `PrevSym`, `prevEncode`, and the `prev`-encoding characterization of PPM. |
| `Spe.lean` | Definitions 4, 11, 12 (`speEncode`, `pFuncToSpe`, `firstPos`, `fArray`), Lemma 5, repaired Lemma 6 + counterexample to the literal index expression, Lemma 8, and Section 2 examples. |
| `SuffixArray.lean` | Definitions 6–7 (`IsPSA`, `psa`, `plcp`, range-minimum LCP identity), `CompactTrie` and p-node counting inequalities, and the Figure 2 `PSA`/`PLCP` example. |
| `SuffixTree.lean` | Definition 5 (`ValidPSTree`, `psTree`, correctness and `σ + π` out-degree bound). |
| `SuffixTray.lean` | Lemma 1 (branching p-node bound), caterpillar counterexample for unbranched p-nodes, Definitions 9–10 (`TrayTree`, `ValidPArray`, `ValidUniquePChild`, `PSTray`), Lemma 2 (`O(n)` space), and reference builder `buildPSTrayRef`. |
| `CostModel.lean` | Explicit step-counted deterministic RAM monad `CostM` and `LcpSegTree` (`O(n)` construction, `O(log k)` dyadic range decomposition). |
| `StaticDict.lean` | `O(σ)`-space, `O(1)`-lookup `StaticRankDict` via `CslibFrontier` perfect hashing, plus linear-time bucketed `computePrevM` and `computeSpeM`. |
| `PsaSearch.lean` | Lemma 3 (`psaRangeSearchM`, `lemma3_psa_range_search`): `O(m + log(σ + π) + occ)` PPM range search over `PSA`/`PLCP` intervals. |
| `QueryTree.lean` | Array-backed `QueryTrayTree`, edge-matching routine `matchEdgeM`, and chain-partition bounds. |
| `Query.lean` | `QueryPSTray`, `trayDescendM`, `pstrayQueryM`, and **Theorem 1** (`theorem1_pstray_query`). |
| `RadixSort.lean` | Deterministic linear-time counting/radix/pair sort and Section 5 Stage 1 (`rankAlphabetAndPrevM`). |
| `PNodeBuild.lean` | Section 5 Stage 2 (`extractPsaPlcpM`) and Stage 3 (`annotatePNodesM`, **Lemma 4** `lemma4_compute_pnodes`). |
| `PFuncBuild.lean` | Section 5 Stages 4–5 (`computePFuncsM`, **Lemma 7** `lemma7_compute_pfunc_amortized` using **Lemma 8**). |
| `Construction.lean` | Section 5 Stage 6 (`fillPArraysAuxM`), **Theorem 2** (`theorem2_pstray_construction`), Theorem 2 → Theorem 1 integration (`theorem2_build_query_pstray`), and Figure 2 end-to-end witness (`figure2_end_to_end_witness`). |

## Formalized Results (1:1 Inventory)

| Source Item (`main.tex`) | Lean 4 Declaration (`Papers.arxiv_2012_10092`) | Module |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:248`, Parameterized match) | `PMatch`, `pmatch_iff`, `pmatch_iff_perm_param` | `Basic.lean` |
| Definition 2 (`main.tex:255`, PPM problem) | `IsPPMOccurrence`, `ppmPositionSet` | `Basic.lean` |
| Definition 3 (`main.tex:263`, `prev`-encoding) | `PrevSym`, `prevEncode`, `prevEncode_eq_iff_pmatch`, `isPPMOccurrence_iff_prevEncode_prefix` | `Basic.lean` |
| Definition 4 (`main.tex:278`, `spe`-encoding) | `speEncode`, `prevEncode_eq_iff_speEncode_eq` | `Spe.lean` |
| Definition 5 (`main.tex:299`, `PSTree(T)`) | `ValidPSTree`, `psTree`, `validPSTree_psTree`, `ValidPSTree.outdeg_le_sigma_add_pi` | `SuffixTree.lean` |
| Definition 6 (`main.tex:315`, `PSA(T)`) | `IsPSA`, `psa`, `isPSA_psa` | `SuffixArray.lean` |
| Definition 7 (`main.tex:319`, `PLCP(T)`) | `plcp`, `lcpLen_psa_eq_rangeMin` | `SuffixArray.lean` |
| Definition 8 (`main.tex:360`, P-nodes & branching p-nodes) | `CompactTrie.isPNode`, `CompactTrie.isBranchingPNode`, `CompactTrie.branchingPNodeCount` | `SuffixArray.lean` |
| Definition 9 (`main.tex:383`, P-array) | `ValidPArray` | `SuffixTray.lean` |
| Definition 10 (`main.tex:404`, `PSTray(T)`) | `TrayTree`, `ValidUniquePChild`, `PSTray`, `buildPSTrayRef` | `SuffixTray.lean` |
| Definition 11 (`main.tex:493`, P-function) | `pFuncApply`, `pFuncToSpe` | `Spe.lean` |
| Definition 12 (`main.tex:505`, F-array) | `firstPos`, `fArray` | `Spe.lean` |
| Lemma 1 (`main.tex:412`, Branching p-nodes bound) | `lemma1_branchingPNodes_bound` | `SuffixTray.lean` |
| Lemma 2 (`main.tex:417`, `PSTray(T)` linear space) | `lemma2_pstray_space_linear` (`≤ 23 * T.length`) | `SuffixTray.lean` |
| Lemma 3 (`main.tex:462`, PPM in `PSA` range) | `psaRangeSearchM`, `lemma3_psa_range_search` | `PsaSearch.lean` |
| **Theorem 1** (`main.tex:476`, `PSTray` query & space) | `QueryPSTray`, `pstrayQueryM`, `theorem1_pstray_query` | `Query.lean` |
| Lemma 4 (`main.tex:518`, Computing p-nodes) | `annotatePNodesM`, `lemma4_compute_pnodes` | `PNodeBuild.lean` |
| Lemma 5 (`main.tex:553`, `spe` from `prev` distance) | `spe_last_eq_of_prev_last` | `Spe.lean` |
| Lemma 6 (`main.tex:568`, `spe` via p-function; repaired) | `spe_eq_pFuncToSpe_getElem`, `spe_next_eq_pFuncToSpe_of_prev_dist_pos`, `lemma6_literal_index_counterexample` | `Spe.lean` |
| Lemma 7 (`main.tex:580`, Amortized p-function table; repaired) | `computePFuncsM`, `lemma7_compute_pfunc_amortized`, `lemma7_all_pnodes_unbounded_ratio` | `PFuncBuild.lean`, `SuffixTray.lean` |
| Lemma 8 (`main.tex:611`, Right-to-left F-array update) | `firstPos_cons_self`, `firstPos_cons_ne`, `fArray_cons_self`, `fArray_cons_ne` | `Spe.lean` |
| **Theorem 2** (`main.tex:624`, Linear-time construction) | `buildPSTrayM`, `theorem2_pstray_construction`, `theorem2_build_query_pstray` | `Construction.lean` |
| Worked examples & joint witness (Section 2, Figure 2) | `section2_encoding_example`, `section2_ppm_example`, `figure2_psa_plcp_example`, `figure2_end_to_end_witness` | `Spe.lean`, `SuffixArray.lean`, `Construction.lean` |

## Formalization Notes

During formalization of `arXiv:2012.10092`, a few small index and scope refinements were required
to make the machine-checked proofs completely rigorous:

1. **Lemma 6 index expression (`main.tex:568-576`):**
   The preprint writes `spe(v)[|v| - k + 1] = f_{v, spe(v)}(T[i + |v| + k - 2])` for a 1-indexed
   occurrence of `v` starting at `i` with `1 ≤ k ≤ |v|`. Because the `(|v| - k + 1)`-th character
   of `T[i .. i + |v| - 1]` sits at 1-indexed position `i + |v| - k` (0-indexed `i + |v| - k`),
   the literal index `i + |v| + k - 2` steps past the occurrence and fails for `k ≥ 3`. The
   `$`-terminated witness `Papers.arxiv_2012_10092.lemma6_literal_index_counterexample`
   (`Spe.lean`) demonstrates this on `T = x y z x y $` with `v = x y z`, `i = 0`, `k = 3`. We
   prove the corrected identity (`spe_eq_pFuncToSpe_getElem` and
   `spe_next_eq_pFuncToSpe_of_prev_dist_pos`), which supplies the exact lookup index `ml + d - k`
   used in Stage 6 (`fillPArrayChildrenM` in `Construction.lean`).

2. **Lemma 7 scope — branching p-nodes vs. all p-nodes (`main.tex:580-608`):**
   Section 5 states that `f_{v, spe(v)}` can be computed for all p-nodes in `O(n)` total time by
   invoking the `O(n / (σ + π))` bound on the number of nodes. Lemma 1 (`main.tex:412`) bounds the
   number of *branching* p-nodes by `O(n / (σ + π))`, whereas the total number of (non-branching)
   p-nodes can exceed `c * (n / (σ + π))` for arbitrarily large `c`: the family
   `Papers.arxiv_2012_10092.caterpillarText` together with
   `Papers.arxiv_2012_10092.lemma7_all_pnodes_unbounded_ratio` (`SuffixTray.lean`) exhibits
   `$`-terminated texts (`caterpillarText k` with `n = 3k + 1`, `σ = 2`, `π = k`, and at least
   `k + 1` p-nodes) whose total p-node count grows as `Ω(n)` even when `σ + π = Θ(n)`.
   Because Definitions 9–10 (`PSTray(T)`) store p-arrays strictly at branching p-nodes (and
   non-branching p-nodes only store a single pointer to their unique p-node child), restricting
   Stages 4–6 (`computePFuncsM` and `fillPArraysAuxM`) to branching p-nodes resolves the gap while
   preserving Theorem 2's full `O(n)` construction time and exact `PSTray(T)` specification.

3. **Definition 9 parameter slot indexing (`main.tex:383-391`):**
   Definition 9 indexes the `π` parameter slots of a p-array by the smallest `π` elements of the
   parameter alphabet `Π` (matching the range of `spe(P)`). When the set `Π_T` of parameters
   actually occurring in `T` is not an initial segment of `Π`, `spe(v)` can output elements of
   `Π \ Π_T` (witnessed by `Papers.arxiv_2012_10092.spe_uses_param_outside_paramChars_witness`
   in `Spe.lean`). In `ValidPArray` (`SuffixTray.lean`), parameter slots `0 ≤ r < π` correspond
   directly to `nthParam r` (the `r`-th smallest element of `Π`, which equals `⟨r, _⟩` on `Fin K`),
   matching both `computeSpeM` during Theorem 1 queries and `fillPArrayChildrenM` during Theorem 2
   construction without requiring `Π_T` to be an initial segment of `Π`.

4. **Static-character dictionary and explicit RAM cost model (`CostModel.lean`, `StaticDict.lean`):**
   To verify the exact `O(m + log(σ + π) + occ)` query time of Theorem 1 and `O(n)` construction
   time of Theorem 2 without leaving complexity bounds informal, all algorithms are written in an
   explicit operation-counted RAM monad `CostM`. The `O(σ)`-space, `O(1)`-lookup static dictionary
   for `Σ_T` is instantiated deterministically via two-level perfect hashing from `CslibFrontier`
   (`exists_staticRankDict_of_nodup`), and Theorem 1's query routine explicitly restores its `O(K)`
   parameter buckets in `O(|P|)` time so repeated queries remain valid.
