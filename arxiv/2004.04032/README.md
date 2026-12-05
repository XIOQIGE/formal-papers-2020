# Energy Ordering of Vertex-Disjoint Bicyclic Sidigraphs

Lean 4 formalization of **Sumaira Hafeez** and **Rashid Farooq**, *On energy ordering of vertex-disjoint bicyclic sidigraphs*, [`arXiv:2004.04032v1`](https://arxiv.org/abs/2004.04032).

## Formalization Notes

All items below concern compiled statements in `main.tex` (`arXiv:2004.04032v1`). Each discrepancy is verified by an explicit Lean counterexample and paired with its amended theorem under standard Lean axioms.

1. **Lemma 2.12 (lines 271–276) — missing denominator-positivity hypothesis**
   - *Source statement*: For real numbers `z ≥ d > 0` and `e > 0`, claims $\frac{\pi z}{e z^2 - \pi^2} \le \frac{\pi d}{e d^2 - \pi^2}$.
   - *Discrepancy*: Without the sign condition $\pi^2 < e d^2$ (making $e d^2 - \pi^2 > 0$), the inequality reverses when $e d^2 < \pi^2 < e z^2$, since the left-hand side is positive while the right-hand side is negative.
   - *Counterexample & repair*: `Papers.arxiv_2004_04032.inequality_counterexample` (`d = 1`, `z = 4`, `e = 1`) in [`AnalyticLemmas.lean`](Papers/arxiv_2004_04032/AnalyticLemmas.lean); amended statement `inequality_repaired` (assuming `Real.pi ^ 2 < e * d ^ 2`).

2. **Lemmas 3.2, 3.5 & Corollary 3.6 `(ii)`, `(iii)` (lines 293–317, 400–425, 442–465) — global maximum on `[2, n - 2]` for `[r⁻, n - r]` / `[r⁻, n - r - 1]`**
   - *Source statement*: Claims for `n ≡ 2 (mod 4)` (resp. `n ≡ 3 (mod 4)`) that `E(D_n^s[\boldsymbol{r}, n - r])` (resp. `E(D_n^s[\boldsymbol{r}, n - r - 1])`) attains its maximum on `r ∈ [2, n - 2]` at `r = 4`.
   - *Discrepancy*: `r = 4` is maximal only on `[2, n/2]` (`l1_negPos_half_max`). On `[2, n - 2]`, swapping `r ↦ n - r` sends `r = n - 2 ≡ 0 (mod 4)` to the complementary `[n - 2⁻, 2]` with `E[\boldsymbol{n - 2}, 2] = 2 csc(π/(n - 2)) + 2 > E[\boldsymbol{4}, n - 4]` (since `n - 2 ≥ 8` and `2 + 2 csc(π/(n - 2)) > 2√2 + 2 csc(π/(n - 4))`).
   - *Counterexample & repair*: `l1_counterexample` (`n = 10`, `r = 8`), `l4_counterexample` (`n = 11`, `r = 8`), `cor2_ii_counterexample`, `cor2_iii_counterexample`, and repaired maxima `l1_negPos_max_repaired`, `l4_negPos_max_repaired`, `cor2_repaired` in [`EvenCycleEnergies.lean`](Papers/arxiv_2004_04032/EvenCycleEnergies.lean); genuine `IsEvenBicyclic` `Sidigraph` witnesses `l1_sidigraph_counterexample` and `l4_sidigraph_counterexample` in [`BicyclicOrdering.lean`](Papers/arxiv_2004_04032/BicyclicOrdering.lean).

3. **Lemmas 3.3 `(i)` & 3.4 `(i)` (lines 352–399) — direction of maximum for `r ≡ 0 (mod 4)`**
   - *Source statement*: The statement prose asserts that when `r ≡ 0 (mod 4)`, `E(D_n^s[r, \boldsymbol{n - r}])` (resp. `E(D_n^s[r, \boldsymbol{n - r - 1}])`) attains its maximum at `r = 4`, while the displayed chain correctly lists `E[n - 4, 4⁻] > ... > E[4, (n - 4)⁻]` (and Lemma 3.4 also prints `r ≡ 0 (mod 4)` twice).
   - *Discrepancy*: By Lemma 2.8 (`lem6`), `r ↦ 2(cot(π/r) + csc(π/(n - r)))` is strictly increasing on `[2, n - 2]`, so `r = 4` is the minimum and `r = n - 4` (resp. `r = n - 5`) is the maximum.
   - *Counterexample & repair*: `l2_prose_counterexample` (`n = 12`), `l3_prose_counterexample` (`n = 13`), and repaired maxima `l2_part1_max_repaired`, `l3_part1_max_repaired` in [`EvenCycleEnergies.lean`](Papers/arxiv_2004_04032/EvenCycleEnergies.lean); genuine `IsEvenBicyclic` `Sidigraph` witnesses `l2_sidigraph_counterexample` and `l3_sidigraph_counterexample` in [`BicyclicOrdering.lean`](Papers/arxiv_2004_04032/BicyclicOrdering.lean).

4. **Lemmas 3.8, 3.9 & Corollary 3.11 `(ii)`, `(iii)` (lines 513–524, 543–555) — monotonicity direction for negative even cycles (`n ≡ 2, 3 mod 4`)**
   - *Source statement*: Claims `E(D_n^s[\boldsymbol{r}, \boldsymbol{n - r}])` (resp. `E(D_n^s[\boldsymbol{r}, \boldsymbol{n - r - 1}])`) is maximal at `r = 2` and decreases along `r ≡ 2 (mod 4)`.
   - *Discrepancy*: For `n ≡ 2 (mod 4)` and `r ≡ 2 (mod 4)`, `n - r ≡ 0 (mod 4)`, so `E(D_n^s[\boldsymbol{r}, \boldsymbol{n - r}]) = 2(cot(π/r) + csc(π/(n - r)))`, which is strictly increasing on `[2, n - 2]` by Lemma 2.8 (`lem6`). Thus `r = 2` is the minimum (`E = 2 csc(π/(n - 2))`), and the maximum occurs at `r = 4` / `r = n - 4` (`E = 2√2 + 2 cot(π/(n - 4))`).
   - *Counterexample & repair*: `lem13_counterexample` (`n = 10`), `lem14_counterexample` (`n = 11`), `cor3_ii_counterexample`, `cor3_iii_counterexample`, and repaired `lem13_repaired`, `lem14_repaired`, `cor3_repaired` in [`EvenCycleEnergies.lean`](Papers/arxiv_2004_04032/EvenCycleEnergies.lean); genuine `IsEvenBicyclic` `Sidigraph` witnesses `lem13_sidigraph_counterexample` and `lem14_sidigraph_counterexample` in [`BicyclicOrdering.lean`](Papers/arxiv_2004_04032/BicyclicOrdering.lean).

5. **Theorem 3.13 (lines 609–765) — tail equality `E[\boldsymbol{2}, 4] = E[\boldsymbol{2}, 2]`, omitted `(ii)(a)` midpoint, and index typos**
   - *Source statement*: In `(i)` second chains (lines 626, 640), writes `E(D_n^s[\boldsymbol{2}, n - 6]) > E(D_n^s[\boldsymbol{2}, n - 10]) > ... > E(D_n^s[\boldsymbol{2}, 2]) > E(D_n^s[\boldsymbol{2}, \boldsymbol{2}])` (where the `q ≡ 0 (mod 4)` tail reaches `q = 4`, e.g., `n - 2 = 4` at `n = 6` or `n - 6 = 4` at `n = 10`), and analogously in `(ii)` second chains (lines 659, 674) writes `E(D_n^s[\boldsymbol{2}, n - 7]) > E(D_n^s[\boldsymbol{2}, n - 11]) > ... > E(D_n^s[\boldsymbol{2}, 2]) > E(D_n^s[\boldsymbol{2}, \boldsymbol{2}])`; in `(ii)(a)` (lines 656–657), skips from `(n - 7)/2` to `(n - 15)/2` without listing `[(n - 3)/2^-, (n + 1)/2]`; also prints index/modulus typos `n - 12`, `m - 4`, `n - 10`, and `\bmod~2` in `(ii)(b)`, `(iii)(b)`, and `(iv)(b)` (lines 667, 700, 702, 743, 749).
   - *Discrepancy*: `E(\boldsymbol{C}_2) + E(C_4) = 0 + 2 cot(π/4) = 2 = 0 + 2 csc(π/2) = E(\boldsymbol{C}_2) + E(C_2)`, so `[2⁻, 4] > [2⁻, 2]` fails (both equal `2`). In `(ii)(a)`, when `(n - 1)/2 - 3 ≡ 2 (mod 4)` (e.g., `n = 19`), the `r ≡ 0 (mod 4)` ascending half-diagonal reaches `(n - 3)/2` (`= 8`), so `[(n - 3)/2⁻, (n + 1)/2]` (`(8, -1, 10, 1)`) lies strictly between `[4⁻, n - 5]` (`(4, -1, 14, 1)`) and `[(n - 7)/2⁻, (n + 5)/2]` (`(6, -1, 12, 1)`).
   - *Counterexample & repair*: `even_complete_ordering_tail_counterexample`, `even_complete_ordering_tail_sidigraph_counterexample` (genuine `IsEvenBicyclic` graphs for `6 ≤ n`, including `n = 6, 10`), `even_mod3_negPos_missing_midpoint_witness` (`Fin 19`), and repaired chains `even_complete_ordering_repaired` and `even_complete_ordering_sidigraph` in [`EvenCycleOrdering.lean`](Papers/arxiv_2004_04032/EvenCycleOrdering.lean).

6. **Lemmas 3.21–3.23 `(ii)(b)` & Theorem 3.28 `(1)(ii)(b)`, `(2)(ii)(b)`, `(3)(ii)(b)` (lines 882–947, 1102–1236) — invalid starting pair `[n - 3, 5]`**
   - *Source statement*: Starts the `r ≡ 0 (mod 4)`, `n - 3 ≡ 0 (mod 4)` chains at `D_n^s[n - 3, 5]`, stepping down by 4 on the first coordinate and up by 4 on the second.
   - *Discrepancy*: The vertex sum `(n - 3) + 5 = n + 2` exceeds the order `n` of the sidigraph (`n + 2 > n`), and the odd cycle length complementary to `n - 3` is `3` (giving `(n - 3) + 3 = n`), matching `D_n^s[\boldsymbol{n - 3}, \boldsymbol{3}]` in Lemma 3.24 `(i)(c)`.
   - *Counterexample & repair*: `lemn311_ii_b_vertex_sum_gt` in [`MixedCycleLemmas.lean`](Papers/arxiv_2004_04032/MixedCycleLemmas.lean), `mixed_vertex_sum_sidigraph_counterexample` (proving no `Sidigraph (Fin n)` admits vertex-disjoint cycles of lengths `n - 3` and `5`) in [`BicyclicOrdering.lean`](Papers/arxiv_2004_04032/BicyclicOrdering.lean), and repaired starting pairs `(n - 3, 3)` in `lemn311`–`lemn313` and `mixed_complete_ordering`.

7. **Theorem 3.27 `(ii)` & Theorem 3.28 `(1)(ii)(a),(b)`, `(2)(ii)(a),(b)`, `(3)(ii)(a),(b)` (lines 1051, 1097–1236) — label and final equality `[4, 3] = [2, 3]`**
   - *Source statement*: Theorem 3.27 labels its second item `(iii)` and writes `E(D_n^s[4, 3]) > E(D_n^s[2, 3])` at the end of the positive `r ≡ 0 (mod 4)` chains in Theorem 3.28.
   - *Discrepancy*: `E(C_4) + E(C_3) = 2 cot(π/4) + csc(π/6) = 2 + 2 = 4 = 2 csc(π/2) + csc(π/6) = E(C_2) + E(C_3)`. The strict inequality stops at `(4, 3)`, and appending `(2, 3)` yields a non-increasing (`≥`) chain.
   - *Counterexample & repair*: `mixed_pos_four_three_eq_two_three` in [`MixedCycleEnergies.lean`](Papers/arxiv_2004_04032/MixedCycleEnergies.lean), genuine `IsMixedBicyclic` `Sidigraph (Fin 9)` witness `mixed_pos_four_three_sidigraph_counterexample` in [`BicyclicOrdering.lean`](Papers/arxiv_2004_04032/BicyclicOrdering.lean), and strict/weak split chains in `mixed_complete_ordering` in [`MixedCycleTheorem.lean`](Papers/arxiv_2004_04032/MixedCycleTheorem.lean).

8. **Theorem 3.28 `(3)(i)(a)` (line 1199) & `(1)(i)(b)` (line 1076) — arithmetic typo `(2n - 26)/3` and omitted `>`**
   - *Source statement*: For `n ≡ 2 (mod 3)`, prints `E(D_n^s[(2n - 4)/3, (n + 4)/3]) > E(D_n^s[(2n - 16)/3, (n + 4)/3]) > E(D_n^s[(2n - 26)/3, (n + 4)/3])`; at line 1076 in `(1)(i)(b)`, prints `E(D_n^s[(2n - 12)/3, 3]) E(D_n^s[(2n - 24)/3, 3])` without `>`.
   - *Discrepancy*: When `n ≡ 2 (mod 3)`, `2n - 26 ≡ 2 (mod 3)`, so `(2n - 26)/3` is not an integer and is not `(2n - 16)/3 - 4`; the valid step-4 decrement is `(2n - 28)/3`. At line 1076, the strict inequality symbol `>` is omitted between the consecutive terms `(2n - 12)/3` and `(2n - 24)/3`.
   - *Counterexample & repair*: `mixed_mod3_eq_two_arith_counterexample` and `mixed_complete_ordering` in [`MixedCycleTheorem.lean`](Papers/arxiv_2004_04032/MixedCycleTheorem.lean).

9. **Theorem 3.28 `(1)(i)(d),(e)` (lines 1087, 1092) — out-of-class even-cycle term `[\boldsymbol{2}, \boldsymbol{2}]`**
   - *Source statement*: Appends `> E(D_n^s[\boldsymbol{2}, \boldsymbol{2}])` at the end of the mixed-cycle chains `(1)(i)(d)` and `(1)(i)(e)`.
   - *Discrepancy*: `D_n^s[\boldsymbol{2}, \boldsymbol{2}]` consists of two even cycles (with cycle-length sum `p + q = 2 + 2 = 4`, even) rather than one even cycle and one odd cycle, so it does not belong to the mixed-parity bicyclic class considered in Theorem 3.28 (which assumes odd ambient vertex order `n > 5`).
   - *Formalization*: Mixed-cycle chains terminate at `(2, 3)`, while `mixed_neg_two_three_gt_neg_two_two` in [`MixedCycleEnergies.lean`](Papers/arxiv_2004_04032/MixedCycleEnergies.lean) and `mixed_two_two_not_mixed_counterexample` in [`BicyclicOrdering.lean`](Papers/arxiv_2004_04032/BicyclicOrdering.lean) verify that `disjointBicyclic n 2 (-1) 2 (-1)` is `IsEvenBicyclic` (hence `¬ IsMixedBicyclic`) and strictly lower in energy than `disjointBicyclic n 2 (-1) 3 (-1)`.

## Source & Attribution

- **Title**: *On energy ordering of vertex-disjoint bicyclic sidigraphs*
- **Author(s)**: Sumaira Hafeez, Rashid Farooq
- **Copyright**: Copyright © 2020 Sumaira Hafeez, Rashid Farooq (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.04032 (`arXiv:2004.04032v1`, submitted 2020-04-08); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, analytic trigonometric lemmas, strong-component energy reductions, combinatorial structure theorems, extremal bounds, and complete energy ordering theorems from Sections 1–3 of `arXiv:2004.04032v1`. Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external pillar axioms.

Several inequalities and ordering chains in Section 3 contain typographical or mathematical discrepancies in the compiled source text (`arXiv:2004.04032v1`); these are documented with verified Lean counterexamples and amended formulations in `## Formalization Notes`.

## Section-to-Module Map

| Paper section | Key statements & topics | Lean module |
|:--- |:--- |:--- |
| Section 1–2 | Signed digraphs (`Sidigraph`), adjacency energy (`matrixEnergy`), strong-component additivity (`Sidigraph.energy_eq_sum_scc`), positive/negative cycle energies (`posCycleEnergy`, `negCycleEnergy`, `cycleEnergy`) | [`SidigraphEnergy.lean`](Papers/arxiv_2004_04032/SidigraphEnergy.lean) |
| Section 2 | Real-analytic monotonicity and comparison lemmas (`lem1`–`lem7`, `lemn1`–`lemn3`, `sin_bounds_Ioo`, `inequality_repaired`, midpoint and cosecant/cotangent bounds) | [`AnalyticLemmas.lean`](Papers/arxiv_2004_04032/AnalyticLemmas.lean) |
| Section 1–2 | Cycle signs (`directedCycleSign`), vertex-disjoint bicyclic class (`IsVertexDisjointBicyclic`, `IsEvenBicyclic`, `IsOddBicyclic`, `IsMixedBicyclic`), canonical representatives (`disjointBicyclic`), strong-component energy decomposition (`IsVertexDisjointBicyclic.energy_eq_add`) | [`BicyclicStructure.lean`](Papers/arxiv_2004_04032/BicyclicStructure.lean) |
| Section 3.1 | Even-cycle pair energy ordering (`cor1`, `l1_*`–`l4_*`, `cor2_repaired`, `lem12_*`–`lem15_*`, `cor3_repaired`), scalar extremal bounds (`even_extremal_le`), and scalar counterexamples | [`EvenCycleEnergies.lean`](Papers/arxiv_2004_04032/EvenCycleEnergies.lean) |
| Section 3.1 | Concrete `SignedCyclePair` chains for the complete even-cycle ordering (`even_complete_ordering_repaired`, `even_complete_ordering_sidigraph`) and Theorem 3.13 formalization notes witnesses | [`EvenCycleOrdering.lean`](Papers/arxiv_2004_04032/EvenCycleOrdering.lean) |
| Section 3.2 | Odd-cycle pair monotonicity, diagonal ordering (`lemn32`–`lemn35`, `cor31`), scalar extremal bounds (`odd_extremal_le`), and complete ordering (`odd_complete_ordering`, `odd_complete_ordering_explicit`) | [`OddCycleEnergies.lean`](Papers/arxiv_2004_04032/OddCycleEnergies.lean) |
| Section 3.3 | Mixed even–odd cycle chain builders (`mixedPosChain*`, `mixedNegChain*`), chain properties, and scalar extremal bounds (`mixed_extremal_max_le`, `mixed_extremal_min_le`, `mixed_extremal_le`) | [`MixedCycleEnergies.lean`](Papers/arxiv_2004_04032/MixedCycleEnergies.lean) |
| Section 3.3 | Mixed-cycle diagonal ordering across `n mod 3 ∈ {0, 1, 2}` (`lemn311`–`lemn316`) and vertex-sum formalization note witness (`lemn311_ii_b_vertex_sum_gt`) | [`MixedCycleLemmas.lean`](Papers/arxiv_2004_04032/MixedCycleLemmas.lean) |
| Section 3.3 | Complete 30-branch mixed-cycle energy ordering (`mixed_complete_ordering`), explicit named-endpoint theorems (`mixed_complete_ordering_explicit_mod0/1/2`), and arithmetic typo counterexample (`mixed_mod3_eq_two_arith_counterexample`) | [`MixedCycleTheorem.lean`](Papers/arxiv_2004_04032/MixedCycleTheorem.lean) |
| Sections 2–3 | Strong-component `disjointCycleUnion` core isomorphism, graph-level extremal theorems (`even_bicyclic_extremal`, `odd_bicyclic_extremal`, `mixed_bicyclic_extremal`), graph-level ordering bridges (`odd_complete_ordering_sidigraph`, `mixed_complete_ordering_sidigraph`), and genuine `Sidigraph` counterexamples | [`BicyclicOrdering.lean`](Papers/arxiv_2004_04032/BicyclicOrdering.lean) |
