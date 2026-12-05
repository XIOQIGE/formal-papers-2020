# A grammar compressor for collections of reads with applications to the construction of the BWT

Lean 4 formalization of *A grammar compressor for collections of reads with applications to the construction of the BWT* by Diego Díaz-Domínguez and Gonzalo Navarro (`arXiv:2011.07999`).

All definitions, intermediate results, and all five lemmas of the paper are proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2011_07999`, with two formalization notes documented in [`## Formalization Notes`](#formalization-notes) below (each accompanied by a compiling Lean witness/counterexample).

## Source & Attribution

- **Title**: *A grammar compressor for collections of reads with applications to the construction of the BWT*
- **Author(s)**: Diego Díaz-Domínguez, Gonzalo Navarro
- **Copyright**: Copyright © 2020 Diego Díaz-Domínguez, Gonzalo Navarro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.07999 (`arXiv:2011.07999`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- `Mathlib.InformationTheory.Coding.PrefixFree` (`InformationTheory.IsPrefixFree`) — prefix-freeness of LMS suffix type-descriptions (`isPrefixFree_lmsSuffixDescriptions`).
- `Mathlib.Computability.ContextFreeGrammar` (`ContextFreeGrammar`, `ContextFreeRule`, `Symbol`) — straight-line grammar bridge (`SLGrammar.toContextFreeGrammar`, `SLGrammar.language_toContextFreeGrammar`).
- `CslibFrontier.Algorithms.Lean.SuffixArray.Basic` (`IsSuffixArray`, `suffixArray`) — suffix array carrier and BWT bridge (`bwtLast_eq_bwtFromSuffixArray`).
- `CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic` (`bwtLast`, `bwtMatrix`) — Burrows–Wheeler transform carrier and singleton `eBWT` bridge (`ebwtLast_singleton`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2011_07999.lean` | Public umbrella re-exporting all five submodules. |
| `Papers/arxiv_2011_07999/BWT.lean` | Section 2 BWT–suffix-array equivalence (`bwtLast_eq_bwtFromSuffixArray`), extended BWT (`ebwtLast`, `ebwtLast_singleton`, `ebwtLast_perm_flatten`), and witness `witness_bwt_sa_bridge`. |
| `Papers/arxiv_2011_07999/LMS.lean` | Definitions 1–3 (`isSType`, `isLType`, `IsLMS`, `IsLMSSubstringRange`, `IsLMSSubstring`), prefix-freeness (`isPrefixFree_lmsSuffixDescriptions`), Nong–Zhang–Chan LMS order (`lmsKey`, `lmsLt`), Lemma 2 (`lemma_rank`), and witnesses `source_literal_sType_typo_witness`, `witness_lemma_rank_proper_prefix`. |
| `Papers/arxiv_2011_07999/StringIndependence.lean` | Straight-line grammars (`SLGrammar`, `SLGrammar.toContextFreeGrammar`), Definition 4 (`IsStringIndependent`), Lemma 3 (`lemma_suffs`), multi-iteration `LMSg` trace (`LMSGTrace`) and constructive partitioner (`lmsPartitionRanges`, `lmsgRun`), Lemma 1 (`lemma_gram`, `lemma_gram_lmsgRun`), and witnesses `witness_lemma_suffs`, `witness_lemma_gram_two_iterations`. |
| `Papers/arxiv_2011_07999/SPReduction.lean` | Suffix-pairing (`SP`) reduction (`spStep`, `SPReduces`, `IsSPNormalForm`, `exists_spNormalForm`, `spStep_preserves_expansion`), parse trees (`ParseTree`, `IsParseTree`), right-leaning binary stairs (`IsRightStair`), and Lemma 4 (`lemma_stair`). |
| `Papers/arxiv_2011_07999/GrammarTree.lean` | Level-homogeneous `LMSg` invariants (`LevelHomogeneous`, `ruleLevelSpec_of_spReduces`), Lemma 5 (`lemma_lmsnode`, `lemma_lmsnode_grammarTree`), `GLex` level recovery (`glex_recovers_levels`), cross-level transfer counterexample (`lemma_lmsnode_transfer_counterexample`), and dual-context witness (`witness_lemma_stair_and_lmsnode`). |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2011_07999.*`) |
| :--- | :--- |
| Section 2: BWT from suffix array (`main.tex:95-102`) | `HasUniqueMinSentinel`, `bwtFromSuffixArray`, `bwtLast_eq_bwtFromSuffixArray` |
| Section 2: Extended BWT (`main.tex:95-102`) | `ebwtRotations`, `ebwtMatrix`, `ebwtLast`, `ebwtLast_singleton`, `ebwtLast_perm_flatten` |
| Definition 1: L-type and S-type symbols (`main.tex:106-108`) | `isSTypeList`, `isSType`, `isLType`, `isSType_iff_of_lt`, `isLType_iff_of_lt` |
| Definition 2: LMS positions (`main.tex:110-112`) | `IsLMS`, `isLMS_iff` |
| Definition 3: LMS substrings (`main.tex:114-116`) | `slice`, `IsLMSSubstringRange`, `IsLMSSubstring`, `lmsKey`, `lmsLt` |
| Lemma 1 (`main.tex:132-134`) | `LMSGTrace`, `lemma_gram`, `lmsgRun`, `lemma_gram_lmsgRun` |
| Lemma 2 (`main.tex:138-144`) | `isPrefixFree_lmsSuffixDescriptions`, `lemma_rank` |
| Definition 4 (`main.tex:148-150`) | `concatReads`, `SpansAtMostOneRead`, `IsStringIndependent` |
| Lemma 3 (`main.tex:154-160`) | `IsSuffixPhrase`, `lemma_suffs` |
| Section 3.3: SP reduction (`main.tex:166-172`) | `spStep`, `spMeasure_spStep_lt`, `spStep_preserves_expansion`, `SPReduces`, `exists_spNormalForm` |
| Lemma 4 (`main.tex:183-189`) | `ParseTree`, `IsParseTree`, `IsRightStair`, `lemma_stair` |
| Lemma 5 (`main.tex:193-199`) | `LevelHomogeneous`, `SatisfiesLemma5`, `IsLMSGOccurrence`, `lemma_lmsnode`, `GrammarTree`, `lemma_lmsnode_grammarTree`, `glex_recovers_levels` |

## Formalization Notes

1. **Definition 1 (`main.tex:106-108`, `arXiv:2011.07999`) — L/S-type index typography.**
   When recalling the L/S-type classification of Nong, Zhang, and Chan (2009), `main.tex:107` prints `T[i] > T[i-1]` / `T[i] = T[i-1]` (in place of `i+1`) for L-type symbols and `T[i] < T[i]` (in place of `T[i] < T[i+1]`) for S-type symbols. The paper's own proof of Lemma 2 (`main.tex:141-144`) relies on the standard Nong–Zhang–Chan (2009) forward comparison with `i + 1`. The formalization uses the standard definition (`isSTypeList`, `isSType_iff_of_lt`, `isLType_iff_of_lt`), and `Papers.arxiv_2011_07999.source_literal_sType_typo_witness` verifies on `[1, 2, 0]` that position `0` is S-type while the literal printed formula `T[0] < T[0] ∨ (T[0] = T[1] ∧ ...)` is false.

2. **Lemma 5 (`main.tex:193-199`, `arXiv:2011.07999`) — level-homogeneity vs. cross-level symbol transfer.**
   In `main.tex:193-199`, Lemma 5 characterizes an `LMSg` node `v` created in iteration `i` by two local conditions: (1) its leftmost child lies in `L_{i-1}`, and (2) either `v` is the leftmost child of its parent or its immediate left sibling is not in `L_{i-1}`. Under **level-homogeneous `LMSg`** (no cross-level symbol transfer: every iteration-`i` rule's original right-hand side consists solely of symbols from `L_{i-1}`, with levels `L_0, ..., L_h` pairwise disjoint), this criterion is proved sharp and bidirectional even when SP reduction reuses existing length-2 `LMSg` rules in dual context (`Papers.arxiv_2011_07999.lemma_lmsnode`, `lemma_lmsnode_grammarTree`, and `glex_recovers_levels`).

   By contrast, if a terminal or lower-level symbol is transferred verbatim to a higher level as described in `main.tex:163-165` (for instance, a level-2 rule `X → [0, 2, 3]` with transferred `0 ∈ L_0` alongside `2, 3 ∈ L_1` and sibling rule `Y → [4, 2, 3]` under root `S → [X, Y]`), then a single SP reduction creates a pure-SP rule `Z → [2, 3]` and rewrites `X → [0, Z]`, yielding two counterexamples to the unqualified statement (`Papers.arxiv_2011_07999.lemma_lmsnode_transfer_counterexample`):
   - At `i = 2`, the pure-SP node `Z` (right child of `X`) has leftmost child `2 ∈ L_1` and left sibling `0 ∉ L_1`, so it satisfies Lemma 5 for `i = 2` despite `Z ∉ L_2`.
   - At `i = 1`, the level-2 node `X` (leftmost child of root `S`) has leftmost child `0 ∈ L_0` and index `0`, so it satisfies Lemma 5 for `i = 1` despite `X ∉ L_1`.

   Recording `LevelHomogeneous` explicitly in `lemma_lmsnode` yields the exact sound bidirectional characterization used to recover all `LMSg` levels in `glex_recovers_levels`.
