# Separating Bohr denseness from measurable recurrence (`arXiv:2002.06994v3`)

Complete Lean 4 formalization of John T. Griesmer, *Separating Bohr denseness from measurable recurrence* (`arXiv:2002.06994v3`; published in *Discrete Analysis*, 2021:9, 20pp), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Formalization Notes

Notes on minor boundary-condition and index discrepancies observed when formalizing `griesmer2021.tex` (`arXiv:2002.06994v3`; published in *Discrete Analysis*, 2021:9, 20pp). None of these affect the downstream proofs in the paper.

### 1. Large-$\varepsilon$ Regime in Lemma 6.1(ii)

- **Source location**: `griesmer2021.tex`, Section 6, Lemma 6.1(ii), lines 588–601.
- **Note**: Lemma 6.1(ii) states that for every $A \subseteq G_N^d$ and $\varepsilon \ge 0$,
  $$\mu(A^{\square}_\varepsilon) = |A|\Bigl(\frac{1}{N} - 2\varepsilon\Bigr)^d,$$
  without assuming $2\varepsilon \le \frac{1}{N}$. When $2\varepsilon > \frac{1}{N}$, the half-open interval $[\varepsilon, \frac{1}{N} - \varepsilon)$ is empty, so $Q_{N, \varepsilon} = \varnothing$ and $A^{\square}_\varepsilon = \varnothing$, giving $\mu(A^{\square}_\varepsilon) = 0$. For odd $d$ and nonempty $A$, the right-hand side $|A|(\frac{1}{N} - 2\varepsilon)^d$ is strictly negative (and for even $d$ it is strictly positive). Only the small-$\varepsilon$ regime ($\varepsilon \to 0^+$) is invoked downstream in Lemma 6.1(iii) and Lemma 7.1.
- **Lean counterexample**: `Papers.arxiv_2002_06994.measureReal_copiedTorusSet_singleton_zero_ne` in `Papers/arxiv_2002_06994/TorusCopying.lean`, taking $N = 2$, $d = 1$, $A = \{0\} \subseteq \mathbb{Z}/2\mathbb{Z}$, and $\varepsilon = 1$, where $\mu(A^{\square}_1) = 0 \ne 1 \cdot (\frac{1}{2} - 2)^1 = -\frac{3}{2}$.
- **Amended formalization**:
  - `Papers.arxiv_2002_06994.measureReal_copiedTorusSet` proves $\mu(A^{\square}_\varepsilon) = |A|(\frac{1}{N} - 2\varepsilon)^d$ under $0 \le \varepsilon$ and $2\varepsilon \le \frac{1}{N}$.
  - `Papers.arxiv_2002_06994.measureReal_copiedTorusSet_eq_max` proves the unconditional formula $\mu(A^{\square}_\varepsilon) = |A| \max(0, \frac{1}{N} - 2\varepsilon)^d$ for all $\varepsilon \ge 0$.

### 2. Dimension Index Typo in Lemma 8.1(ii)

- **Source location**: `griesmer2021.tex`, Section 8, Lemma 8.1(ii), line 716.
- **Note**: In the statement of Lemma 8.1(ii), the source writes $U \subseteq \mathbb{T}^k$ and $V \subseteq \mathbb{T}^r$ for the open target sets of $\bm{\alpha} \in \mathbb{T}^r$ and $\bm{\beta} \in \mathbb{T}^k$, swapping the ambient dimensions $r$ and $k$.
- **Amended formalization**:
  - `Papers.arxiv_2002_06994.isRankBohrNhd_inter_of_isDisjointElem` in `Papers/arxiv_2002_06994/Disjointness.lean` formalizes the statement with matching ambient dimensions $U \subseteq \mathbb{T}^{d_1}$ and $V \subseteq \mathbb{T}^{d_2}$ for $\bm{\alpha} \in \mathbb{T}^{d_1}$ and $\bm{\beta} \in \mathbb{T}^{d_2}$.

## Source & Attribution

- **Title**: *Separating Bohr denseness from measurable recurrence*
- **Author(s)**: John T. Griesmer
- **Copyright**: Copyright © 2020–2021 John T. Griesmer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.06994 (`arXiv:2002.06994v3`); DOI: https://doi.org/10.19086/da.26859; Discrete Analysis, 2021:9, 20pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

In additive combinatorics and topological dynamics, Ruzsa's Bohr neighborhood problem asks whether every set $A \subseteq \mathbb{Z}$ of positive upper Banach density $d^*(A) > 0$ has a difference set $A - A$ containing a Bohr neighborhood of some integer $n \in \mathbb{Z}$. Griesmer resolves this question in the negative: for every $\varepsilon > 0$, there exist a Bohr-dense set $S \subseteq \mathbb{Z}$ and a set $A \subseteq \mathbb{Z}$ with $d^*(A) > \frac{1}{2} - \varepsilon$ and $(A - A) \cap S = \varnothing$. More generally, every Bohr-dense set $S \subseteq \mathbb{Z}$ contains a Bohr-dense $\delta$-nonrecurrent subset for every $\delta < \frac{1}{2}$, and even a Bohr-dense subset $S' \subseteq S$ such that $(S' - m) \setminus \{0\}$ is not a set of measurable recurrence for any $m \in \mathbb{Z}$.

All definitions, intermediate lemmas, propositions, theorems, and corollaries of `griesmer2021.tex` (`arXiv:2002.06994v3`) are formalized in `namespace Papers.arxiv_2002_06994` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including complete proofs of the correspondence, weak-$*$ compactness, and ergodic-averaging lemmas referenced in Section 2 and Section 9 (Appendix).

## Module Map

| File | Source Sections | Key Declarations (`Papers.arxiv_2002_06994`.*) |
|:--- |:--- |:--- |
| `Papers/arxiv_2002_06994/RecurrenceSystems.lean` | §1.1, §2.1–2.3, §3 (Ex. 3.1), §4.2 (Lem. 4.5–4.6), §9 (Appendix) | `IsDeltaNonrecurrent`, `IsMeasurableRecurrenceSet`, `isDeltaNonrecurrent_iff_exists_measurePreserving` / `isDeltaNonrecurrent_iff_forall_interval_card_ge` / `exists_measurePreserving_iff_forall_interval_card_ge` (Lem. 2.1), `isDeltaNonrecurrent_of_forall_finite_subset` (Lem. 2.2), `IsRohlinTower`, `RohlinWitnessesDeltaNonrecurrence`, `isDeltaNonrecurrent_union_add_of_rohlinTower` (Lem. 2.3), `exists_prime_interval_subset_of_isDeltaNonrecurrent` (Lem. 4.5), `not_isMeasurableRecurrenceSet_union` & `not_isMeasurableRecurrenceSet_diff_zero_of_finite` (Lem. 4.6) |
| `Papers/arxiv_2002_06994/BohrNeighborhoods.lean` | §1.1, §3 (Ex. 3.1, Obs. 3.2, Def. 3.3, Obs. 3.4, Lem. 3.5–3.6), §4.1 (Def. 4.1), §8 | `bohrNhd`, `basicBohrNhdZero`, `IsBohrNhd`, `IsBohrDense`, `IsRankBohrDense`, `IsApproxBohrRecurrent`, `bohr_mem_nhds_iff`, `isBohrDense_iff_dense_toBohr`, `isRankBohrNhd_odd` (Ex. 3.1), `exists_finite_subset_sub_isApproxBohrRecurrent` (Lem. 3.5), `exists_finite_seq_iUnion_isBohrDense` (Lem. 3.6), `IsIndependentElem`, `bohrHammingBall`, `IsProperBohrHammingBall` (Def. 4.1) |
| `Papers/arxiv_2002_06994/BiasCells.lean` | §5.1–5.3 (Lem. 5.1–5.4) | `modHammingWeight`, `modHammingBall`, `coordCount`, `biasCell`, `biasCell_add_one` / `disjoint_biasCell_of_ne` / `biasCell_subset_of_le` / `biasCell_add_modHammingBall_subset` (Lem. 5.2), `orbitRepSubsets`, `assembledBias0`, `assembledBias`, `eventually_card_assembledBias_gt` (Lem. 5.3), `eventually_card_assembledBias0_gt` (Lem. 5.4), `exists_gpTile` (Lem. 5.1) |
| `Papers/arxiv_2002_06994/TorusCopying.lean` | §6 (Lem. 6.1, Def. 6.2, Lem. 6.3), §7 (Lem. 7.1) | `zmodToTorus`, `torusCube`, `copiedTorusSet`, `copiedTorusSet_inter` / `measureReal_copiedTorusSet` / `tendsto_measureReal_copiedTorusSet_nhdsWithin_zero` / `copiedTorusSet_add_singleton_subset` (Lem. 6.1), `approxHammingBall` (Def. 6.2), `copiedTorusSet_add_approxHammingBall_subset` & `closure_copiedTorusSet_add_approxHammingBall_subset` (Lem. 6.3), `dense_isIndependentElem_torus`, `exists_torusTile` (Lem. 7.1) |
| `Papers/arxiv_2002_06994/Disjointness.lean` | §4.1 (Lem. 4.2), §8 (Lem. 8.1) | `IsDisjointElem`, `not_isDisjointElem_iff_exists_pontryaginDual`, `isDisjointElem_torus_of_inf_eq_bot`, `isDisjointElem_torus_iff_inf_le_int`, `isRankBohrNhd_inter_of_isDisjointElem`, `isBohrNhdAtMostRank_inter_of_isDisjointElem` (Lem. 8.1), `exists_strictMono_span_inf_eq_bot`, `exists_strictMono_isDisjointElem_of_isIndependentElem`, `exists_basicBohrNhdZero_subset_of_isProperBohrHammingBall`, `IsProperBohrHammingBall.exists_isRankBohrNhd_subset_inter`, `IsProperBohrHammingBall.inter_add_singleton_isRankBohrDense`, `IsProperBohrHammingBall.isRankBohrDense` (Lem. 4.2) |
| `Papers/arxiv_2002_06994/MainResults.lean` | §1.1 (Prob. 1.1, Thm. 1.2, Thm. 1.3, Cor. 1.4), §2.2, §4.2 (Lem. 4.3, Prop. 4.4) | `torusRotationEquiv`, `exists_rohlinTower_torusRotation` (Prop. 4.4), `exists_properBohrHammingBall_isDeltaNonrecurrent_add` (Lem. 4.3), `exists_subset_isBohrDense_isDeltaNonrecurrent` (Thm. 1.3), `exists_isBohrDense_upperBanachDensityInt_gt_disjoint_sub` & `exists_upperBanachDensityInt_gt_not_contains_bohrNhd` (Thm. 1.2 / Prob. 1.1), `exists_subset_isBohrDense_forall_sub_diff_zero_not_isMeasurableRecurrenceSet` (Cor. 1.4) |
