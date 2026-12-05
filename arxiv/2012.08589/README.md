# Sorting Lists with Equal Keys Using Mergesort in Linear Time

Lean 4 formalization of Albert Tedja, *"Sorting Lists with Equal Keys Using Mergesort in Linear Time"* (`arXiv:2012.08589`).

## Source & Attribution

- **Title**: *Sorting Lists with Equal Keys Using Mergesort in Linear Time*
- **Author(s)**: Albert Tedja
- **Copyright**: Copyright © 2020 Albert Tedja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.08589 (`arXiv:2012.08589`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, linked-list algorithm, invariant, lemma, recurrence derivation, complexity bound, stability guarantee, stack-depth bound, and post-sort distinct-key counting claim in `main.tex` under standard Lean axioms.

- **Algorithms modeled directly on linked-list states:** Both the baseline bottom-up mergesort (`Algorithm 1` / `Algorithm 2`, ) and the hop-pointer mergesort (`Algorithm 3`, ) are formalized directly on an explicit in-place pointer state `LinkState n` (`next` and `hop` pointers) inside `Cslib.Algorithms.Lean.TimeM StepCost`, tracking both key comparisons and total elementary operations without proxy or oracle abstractions.
- **Section 7 empirical benchmarks:** `Table 1` and `Table 2` (, `main.tex:143-219`) report empirical comparison measurements averaged over 100 random permutations for $n = 2^7, \dots, 2^{22}$ and $k = 1024$. These experimental measurements lie outside formal proof scope; the qualitative comparison savings are complemented by a formally verified concrete witness (`hopSortList_beats_baseline_witness`).
- **Behavior at $k = 1$ in $O(n \log_2 k)$:** Because $\log_2 1 = 0$ whereas sorting $n$ elements takes $\Theta(n)$ operations, the formalization states non-asymptotic bounds $n \lceil \log_2 k \rceil + O(n)$ for all $k \in \mathbb{N}$ (`hopSortList_comparisons_le`, `hopSortList_steps_le`), asymptotic $O(n)$ for every constant bound $k \le K$ including $K = 1$ (`hopSortList_linear_time_const_k`), and asymptotic $O(n \log_2 k)$ for $k \ge 2$ (`hopSortList_isBigO_n_log_k`, `recurrenceT_isBigO_n_log_k`).

## Formalization Notes

### Head-selection branch in Algorithm 3 (`main.tex:324-330`, `arXiv:2012.08589`)

In `main.tex`, the initial head selection of `MERGE` in Algorithm 3 (, `main.tex:324-330`) uses a two-way comparison copied from baseline Algorithm 1 (`main.tex:247-253`):

```
if a.value <= b.value then
  head <- a; a <- a.hop.next
else
  head <- b; b <- b.hop.next
```

rather than the three-way `< / > / =` segment-splicing branch used inside the `while` loop (`main.tex:334-350`). When the two input lists share the same minimum key (`a.value = b.value`), taking `head <- a` without splicing `b`'s equal-key head segment leaves two consecutive segments of the same key in the merged output. Under standard Lean axioms, `Papers.arxiv_2012_08589.LiteralCounterexamples` formally verifies three consequences of the literal two-way branch (`hopMergeLiteral`):

1. **Maximal hop-segment invariant (`main.tex:77`):** `Papers.arxiv_2012_08589.hopMergeLiteral_violates_strict_invariant` shows that merging two valid singleton lists `[1]` and `[1]` leaves `hop 0 = 0 ≠ 1`, so the first node's hop pointer no longer reaches the end of its equal-key segment (`¬ RepStrictHopChain`).
2. **Stability (`main.tex:226`):** `Papers.arxiv_2012_08589.hopMergesortLiteral_not_stable` shows that running bottom-up mergesort with literal Algorithm 3 on the 5-element equal-key keyed-payload input `[(1, 0), (1, 1), (1, 2), (1, 3), (1, 4)]` outputs `[(1, 0), (1, 1), (1, 2), (1, 4), (1, 3)]`, reversing the relative order of `(1, 3)` and `(1, 4)` (`¬ IsStableSorted`).
3. **Iterated merge cost (`main.tex:89-100`):** `Papers.arxiv_2012_08589.hopMergeLiteral_iterated_unbounded` shows that iterating balanced `hopMergeLiteral` merges on $2^d$ all-equal keys ($k = 1$) produces $d + 1$ unmerged hop segments of key `1`, so merging two such height-$d$ sorted outputs ($p = q = 1$) performs exactly $d + 1$ key comparisons rather than $O(p + q)$.

**Repair:** Replacing `main.tex:324-330` with the same three-way `< / > / =` branch as `main.tex:334-350` (`Papers.arxiv_2012_08589.hopMerge`) splices equal-key head segments on entry. All paper results — preservation of `RepStrictHopChain`, key-stability `IsStableSorted`, Lemma 5.1 (`≤ p + q - 1` comparisons and `≤ p + q` steps), worst-case $O(n \log_2 k)$ and constant-$k$ $O(n)$ bounds, stack depth $\le d$ for $n < 2^d$, and $O(k)$ post-sort distinct-key counting — are proved unconditionally for the repaired algorithm.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2012_08589.Defs` | `StepCost`, `LinkState n`, `NextChainTo`, `distinctKeyCount`, `IsStableSorted`, `HopSegment`, `RepStrictHopChain`, `countDistinctByHops`, binary counter lemmas (`trailingOnes`, `bitIndices`). |
| `Papers.arxiv_2012_08589.Baseline` | Baseline Algorithms 1 & 2 (`baselineMerge`, `mergeCarry`, `insertLoop`, `drainStack`, `baselineSortList`), stability, `O(n log n)` bounds, and stack depth. |
| `Papers.arxiv_2012_08589.HopMerge` | `segMerge`, `hopMergeLoop`, repaired `hopMerge`, literal `hopMergeLiteral`, Lemma 5.1 (`lemma_5_1_merge_cost`, `lemma_5_1_merge_isBigO`), and `distinctKeyCount_hopMerge_le`. |
| `Papers.arxiv_2012_08589.LiteralCounterexamples` | Compiling counterexamples for literal Algorithm 3 (`hopMergeLiteral_violates_strict_invariant`, `hopMergesortLiteral_not_stable`, `hopMergeLiteral_iterated_unbounded`). |
| `Papers.arxiv_2012_08589.HopMergesort` | Full hop-pointer bottom-up mergesort (`hopMergesort`, `hopSortList`), correctness, stability, stack depth, non-asymptotic `n ⌈log₂ k⌉ + O(n)` cost bounds, and `O(k)` unique-key counting. |
| `Papers.arxiv_2012_08589.Recurrence` | Section 6 recurrence `recurrenceT`, closed form `2n + n log₂ k - k`, `O(n)` and `O(n log₂ k)` asymptotic theorems on `hopSortList`, and concrete intended-domain witnesses. |

## Source Correspondence

All declarations live in `namespace Papers.arxiv_2012_08589`.

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Sec. 3 binary stack counter (`main.tex:65`, $c = 7 = 0111_2 \Rightarrow 3$ merges; stack depth $\le \alpha$ for $n \le 2^\alpha - 1$) | `trailingOnes`, `trailingOnes_seven`, `bitIndices_succ_decomp`, `bitIndices_length_le_of_lt_two_pow`, `baselineSortList_stack_depth_le`, `hopSortList_stack_depth_le` | Faithful |
| Algorithm 1 & 2 baseline bottom-up mergesort (, `main.tex:238-312`) | `baselineMerge`, `bottomUpMergesortWith`, `baselineMergesort`, `baselineSortList`, `baselineSortList_correct`, `baselineSortList_comparisons_le`, `baselineSortList_steps_le` | Faithful |
| Sec. 5 hop pointer & segment invariant (`main.tex:77-87`) | `LinkState`, `HopSegment`, `HopSegment.Valid`, `RepWeakHopChain`, `RepStrictHopChain`, `RepStrictHopChain.segs_length_eq_distinctKeyCount` | Faithful |
| Algorithm 3 hop-pointer merge (, `main.tex:314-360`) | `hopMergeLoop`, `hopMerge` (repaired), `hopMergeLiteral` (literal), `hopMerge_spec`, `hopMergeLiteral_violates_strict_invariant`, `hopMergesortLiteral_not_stable`, `hopMergeLiteral_iterated_unbounded` | Repaired (see Formalization Notes) |
| Lemma 5.1 (, `main.tex:89-96`): $O(p + q)$ merge cost | `lemma_5_1_merge_cost`, `lemma_5_1_merge_isBigO` | Faithful (on repaired `hopMerge`) |
| Sec. 5 distinct-key bound (`main.tex:98`): $k \le p + q$ | `distinctKeyCount_hopMerge_le` | Faithful |
| Sec. 6 recurrence (`main.tex:109-140`): expansion, closed form $2n + n \log_2 k - k$, $n = k$ specialization, $O(n)$ and $O(n \log_2 k)$ | `recurrenceT`, `recurrenceT_expand`, `recurrenceT_closed_form`, `recurrenceT_distinct_keys`, `recurrenceT_isBigO_linear`, `recurrenceT_isBigO_n_log_k` | Faithful |
| Abstract, Sec. 6 & Sec. 8 end-to-end hop-pointer mergesort complexity & stability (`main.tex:41, 140, 224-226`) | `hopMergesort`, `hopSortList`, `hopSortList_correct`, `hopSortList_comparisons_le`, `hopSortList_steps_le`, `hopSortList_linear_time_const_k`, `hopSortList_isBigO_n_log_k` | Faithful (on repaired `hopMerge`) |
| Sec. 8 post-sort distinct-key counting (`main.tex:228`) | `countDistinctByHops`, `countDistinctByHops_spec`, `hopSortList_countDistinct` | Faithful |
| Concrete intended-domain & comparison-savings witnesses | `hopSortList_witness_keyed_payloads`, `hopSortList_beats_baseline_witness` | Faithful |

## Upstream Reuse

This formalization directly reuses:
- `Cslib.Algorithms.Lean.TimeM` (`TimeM`) for intrinsic time-complexity monad accounting.
- `Mathlib.Data.Nat.BitIndices` and `Mathlib.Data.Nat.Log` for binary carry/stack-depth analysis and $\lceil \log_2 k \rceil$.
- `Mathlib.Analysis.SpecialFunctions.Log.Base` and `Mathlib.Analysis.Asymptotics.Defs` for $\log_2$ and `Asymptotics.IsBigO`.
- `List.merge`, `List.Perm`, and `List.toFinset` from `Init`/`Mathlib` for functional merge refinement and distinct-key counts.
