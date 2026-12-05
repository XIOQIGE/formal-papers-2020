# Huskysort (`arXiv:2012.00866`)

Lean 4 (`v4.36.0`) formalization of *Huskysort* by R C Hillyard, Yunlu Liaozheng, and
Sai Vineeth K R (`arXiv:2012.00866v1`). Every algorithmic specification, sorting correctness
and stability theorem, 64-bit bit-packing soundness result, combinatorial inversion and
comparison-query bound, and analytical cost/break-even formula in the paper is formalized
under `namespace Papers.arxiv_2012_00866` and proved unconditionally under standard Lean
axioms.

## Source & Attribution

- **Title**: *Huskysort*
- **Author(s)**: R C Hillyard, Yunlu Liaozheng, Sai Vineeth K R
- **Copyright**: Copyright © 2020 R C Hillyard, Yunlu Liaozheng, Sai Vineeth K R
- **Source**: https://arxiv.org/abs/2012.00866 (`arXiv:2012.00866v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Used

- **Mathlib**: `List.Perm`, `List.SortedLE`, `List.Pairwise`, `List.mergeSort`, `List.insertionSort`, `Equiv.Perm`, `Real.log`, `Real.logb`, `Real.exp`, `Filter.Tendsto`, and `Real.log_two_{gt,lt}_d9` / `Real.log_three_{gt,lt}_d9` / `Real.log_four_eq`.
- **TauCeti**: `TauCeti.Data.Finset.Inversions` (`Finset.inversions`) for combinatorial inversion counting on sequences and permutations.
- **Cslib**: `Cslib.Algorithms.Lean.Query.Sort.Insertion.{Defs,Lemmas}` (`Cslib.Query.insertionSort`, `Cslib.Query.orderedInsert`) and `Cslib.Algorithms.Lean.Query.Sort.Merge.{Defs,Lemmas}` (`Cslib.Query.mergeSort`, `Cslib.Query.mergeSort_countQueries_le`) for exact comparison-query complexity bounds.
- **CslibFrontier**: `CslibFrontier.Foundations.Data.List.Swap` (`List.map_swap`) for Liaozheng's coupled swap invariance, and `CslibFrontier.Foundations.Data.List.MergeSort` (`List.mergeSort_decide_eq_insertionSort`) for merge-sort stability.

## Module Structure

- `Papers/arxiv_2012_00866.lean`: Thin top-level module re-exporting all five submodules.
- `Papers/arxiv_2012_00866/Defs.lean`: Core records (`Coding`, `HuskyCoder`, `CharSeqCoder`), Algorithms 2 & 3 (`huskyEncode`, `huskyEncodeSeq`), lexicographic code-unit ordering (`seqLt`, `seqLe`), `ValidCodeUnits`, soundness specifications, and `IsStableBy`.
- `Papers/arxiv_2012_00866/Introsort.lean`: Coupled list/array swaps (`coupledListSwap`, `coupledArraySwap`), coupled in-place Introsort (`coupledIntrosort` with quicksort partitioning and heapsort fallback at depth `2 * Nat.log 2 xs.size`), Algorithm 1 (`huskySortWith`, `huskySort`, `huskySortInsertion`, `huskySortSeq`), and stability analysis (`mergeHuskysortKey` stability and `huskySortKey_not_stable`).
- `Papers/arxiv_2012_00866/Encoding.lean`: Algorithm 4 (`stringToUInt64`, `stringToLong`), concrete coders (`asciiToLong`, `unicodeToLong` with `>>> 1`, `fiveBitToLong`, `sixBitToLong`, `nanoDateTimeCoder`), positional bit-packing soundness, `3 + 15/16`-character Unicode precision, unsigned-shift necessity, and sharpness witnesses.
- `Papers/arxiv_2012_00866/Inversions.lean`: Inversion counts (`listInversions`, `permInversions`), exact average `X = N (N - 1) / 4` over `S_N`, post-Pass-1 inversion sandwich bounds, and Pass-2 insertion-sort / Pass-1 merge-sort comparison query bounds.
- `Papers/arxiv_2012_00866/Analysis.lean`: Section 3.3 cost model (`T = T₁ + T₂ + T₃`) and `p_crit` characterization, Section 5 array-access formulas (`A_h`, `A_m`), exact break-even point `N = 4` (under both the paper's `11.5 N ln N + 2 N` model and the exact `8 N log₂ N + 2 N` model), asymptotic access ratios, and concrete intended-domain joint witnesses.

## Formalization Map

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2012_00866` | Notes |
| :--- | :--- | :--- |
| §2 (`L320`) Coupled swap invariant | `coupledListSwap`, `coupledListSwap_map`, `coupledListSwap_perm`, `coupledArraySwap` | Uses `List.map_swap` from `CslibFrontier` |
| §3.1, Alg. 1 (`L455-464`, `L586-598`) `Huskysort.sort` & coupled Introsort | `coupledHeapsortRange`, `coupledIntrosort`, `coupledIntrosort_{size,perm,coupled,sorted}`, `huskySortWith`, `huskySort`, `huskySortInsertion`, `huskySortSeq`, `huskySort_{perm,sorted}`, `huskySortInsertion_correct`, `huskySortSeq_{perm,sorted}` | Depth limit `2 * Nat.log 2 xs.size`; skips Pass 2 when `coding.perfect = true` |
| §3.2, Alg. 2 (`L363-390`, `L466-476`, `L603-620`) `Coding` & `huskyEncode` | `Coding`, `HuskyCoder`, `HuskyCoder.IsSound`, `HuskyCoder.huskyEncode`, `HuskyCoder.huskyEncode_{longs,perfect,size}` | `O(N)` auxiliary `longs` array (`longs.size = xs.size`) |
| §3.2 (`L385`) 128-year nanosecond timestamps | `nanoSpan128Years`, `NanoDateTime128`, `nanoDateTimeToLong`, `nanoDateTimeCoder`, `nanoDateTimeCoder_isSound`, `witness_nanoDateTime_huskySort` | Strictly order-preserving (`perfect = true`) |
| §3.2 (`L386-387`) 5-bit & 6-bit word coders | `fiveBitToLong`, `fiveBitCharSeqCoder`, `fiveBitCharSeqCoder_isSound`, `sixBitToLong`, `sixBitCharSeqCoder`, `sixBitCharSeqCoder_isSound` | Perfect on lengths `≤ 12` (5-bit) and `≤ 10` (6-bit) |
| §3.2 (`L377-384`), §3.3 (`L397-399`) Inversions & `X = N(N-1)/4` | `listInversions`, `permInversions`, `avg_permInversions_eq`, `strictReversals`, `encodingDefects`, `pass1_inversions_sandwich`, `coupledIntrosort_inversions_sandwich`, `coupledIntrosort_inversions_zero_of_strictMono`, `coupledIntrosort_strictReversal_forces_inversion` | Built on `TauCeti.Data.Finset.Inversions` |
| §2 (`L306`), §3.2 (`L388-390`), §3.4 (`L431-432`) Insertion & merge comparison bounds | `leOracle`, `insertionSort_countQueries_ge_inversions`, `insertionSort_countQueries_le_inversions_add_length`, `huskyPass2_insertionSort_countQueries_le`, `mergePass1_countQueries_le` | Built on `Cslib.Algorithms.Lean.Query.Sort.{Insertion,Merge}` |
| §3.3 (`L397-411`) Cost model `T = T₁ + T₂ + T₃` & `p_crit` | `avgInversions`, `avgInversions_eq_perm_avg`, `encodeTime`, `quicksortTime`, `postSortTime`, `huskyTotalTime`, `pCrit`, `huskyTotalTime_lt_iff_lt_pCrit`, `huskyTotalTime_perfect_lt_imperfect` | Exact threshold equivalence `T < tTim ↔ p < p_crit` |
| §3.4 (`L420`), §4.3 (`L626-628`, `L649-656`) `unicodeToLong` & `asciiToLong` | `asciiToLong`, `asciiCharSeqCoder`, `asciiCharSeqCoder_isSound`, `asciiToLong_length_sharp`, `unicodeToLong`, `unicodeCharSeqCoder`, `unicodeCharSeqCoder_isSound`, `unicodeToLong_precision_fourth_char`, `unicodeToLong_collision_fourth_char_lsb`, `unicodeToLong_without_shift_inverts` | `3 + 15/16`-char Unicode precision; necessity of `>>> 1`; sharpness of `maxLengthAscii = 9` |
| Alg. 3 (`L478-491`) `huskyEncode` for character sequences | `CharSeqCoder`, `CharSeqCoder.huskyEncodeSeq`, `CharSeqCoder.huskyEncodeSeq_{longs,size,perfect_iff}`, `CharSeqCoder.IsSoundOn`, `ValidCodeUnits` | Exact loop invariant for `isPerfect` |
| Alg. 4 (`L493-517`) `stringToLong` | `stringToUInt64`, `stringToLong`, `packedNat`, `stringToUInt64_toNat`, `stringToLong_toInt`, `stringToLong_mono`, `stringToLong_strictMono`, `stringToLong_nul_collision` | Formalized from Alg. 4 (the Java listing at `L631-636` accidentally repeats `unicodeToLong`) |
| §5 (`L666`), App. A.2 (`L922`) Stability & merge-sort variation | `IsStableBy`, `mergeHuskysortKey`, `mergeHuskysortKey_{perm,sorted,isStableBy}`, `huskySortKey`, `huskySortKey_not_stable` | Stable under merge Pass 1 + stable Pass 2; Introsort Pass 1 is unstable |
| §5 (`L681-736`, Table 1) Array-access formulas & break-even `N = 4` | `huskyNormAccesses`, `huskyNormAccesses_eq`, `huskyAccesses`, `mergeAccessesExact`, `mergeAccessesApprox`, `huskyAccessesDefault`, `huskyAccesses_default_eq`, `mergeAccessesApprox_le_exact`, `huskyAccessesDefault_lt_mergeAccessesApprox_iff`, `mergeAccessesApprox_lt_huskyAccessesDefault_of_le_three`, `huskyAccessesDefault_lt_mergeAccessesApprox_of_ge_four`, `mergeAccessesExact_four_eq`, `huskyAccessesDefault_four_bounds`, `huskyAccessesDefault_thousand_lt_table`, `mergeAccessesExact_lt_huskyAccessesDefault_three`, `huskyAccessesDefault_lt_mergeAccessesExact_of_ge_four`, `accessAdvantage_strictMono`, `huskyAccessesDefault_div_mergeAccesses{Approx,Exact}_tendsto` | Break-even `N = 4` proved in both rounded (`11.5`) and exact (`log₂`) models |

## Formalization Notes

- **Table 1 Huskysort access values (`main.tex:729-732`, `arXiv:2012.00866v1`)**: Under the specialized formula stated immediately above Table 1, $A_h(N) = 6.4 N \ln N + 9 N$ (`main.tex:715`), the printed entries for $N \in \{10^3, 10^6, 10^9\}$ (`55,075`, `101,149,455`, `147,224,183,132`) correspond to $6.67 N \ln N + 9 N$ rather than $6.4 N \ln N + 9 N$. Using the stated formula $A_h(N) = 6.4 N \ln N + 9 N$, `Papers.arxiv_2012_00866.huskyAccessesDefault_thousand_lt_table` proves unconditionally under standard Lean axioms that $A_h(1000) < 53{,}362$ ($\approx 53{,}210 < 55{,}075$), and `Papers.arxiv_2012_00866.huskyAccessesDefault_four_bounds` proves $71 < A_h(4) < 72$ (strictly below `mergeAccessesExact 4 4 = 72`), confirming and strengthening the paper's break-even conclusion at $N = 4$.
- **Scope of empirical JVM benchmarks**: Tables 2–4 (`main.tex:738-789, 863-880`) and Figures 5–9 report empirical JVM wall-clock benchmark measurements rather than mathematical theorems and are outside the scope of formal proof.
