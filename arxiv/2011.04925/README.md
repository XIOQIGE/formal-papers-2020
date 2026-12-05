# Formalization of `arXiv:2011.04925v1`

Lean 4 formalization of *On the Power of Static Assignment Policies for Robust Facility Location Problems* (`arXiv:2011.04925v1`).

## Source & Attribution

- **Title**: *On the Power of Static Assignment Policies for Robust Facility Location Problems*
- **Author(s)**: Omar El Housni, Vineet Goyal, David Shmoys
- **Copyright**: Copyright © 2020 Omar El Housni, Vineet Goyal, David Shmoys (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.04925v1 (`arXiv:2011.04925v1`); arXiv math.OC (2020-11-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source inspected: `samplepaper.tex` (`arXiv:2011.04925v1`, 2020-11-10).

Two statement discrepancies and one typographical inequality in the compiled source text were identified during formalization, verified via explicit counterexample/witness theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and resolved so that all main results (Theorems 1–4) go through in full.

### 1. Stopping-Level Bound in Procedure 1 (Lemma 1, `samplepaper.tex:634–636`)

- **Compiled statement**: Lemma 1 states:
  > *"Moreover, $\ell$ is always less than $\log_{\alpha} k$."*
- **Formalization note**: Procedure 1 (`samplepaper.tex:605–631`) initializes $\ell = 1$ and checks the three stopping conditions at level $\ell$ before incrementing $\ell \leftarrow \ell + 1$. Since $\log_{\alpha} 1 = 0 < 1$, every nonempty client set at $k = 1$ stops at $\ell \ge 1 > \log_{\alpha} 1$ (and similarly for small $k > 1$ when $\log_{\alpha} k < 1$, or when $\lfloor \log_{\alpha} k \rfloor$ increments yield $\ell = \lfloor \log_{\alpha} k \rfloor + 1$ or $+ 2$).
- **Verified Lean 4 witness**: [`procedure1_level_not_lt_logb_of_k_eq_one`](Papers/arxiv_2011_04925/SoftCapacitatedPartition.lean) and [`procedure1_level_not_le_logb_of_k_eq_one`](Papers/arxiv_2011_04925/SoftCapacitatedPartition.lean) prove under standard Lean axioms that for `k = 1`, every `[Nonempty C]` instance and every `α > 1`, `r ≥ 0` produces a valid Procedure 1 partition containing a group of level `ℓ ≥ 1` with `¬ ((ℓ : ℝ) < Real.logb α 1)` and `¬ ((ℓ : ℝ) ≤ Real.logb α 1)`.
- **Adjusted formulation & downstream impact**: Every stopping level of Procedure 1 satisfies the uniform bound `1 ≤ ℓ` and `(ℓ : ℝ) ≤ Real.logb α k + 2` for all `k ≥ 1` and `α > 1` (`Papers.arxiv_2011_04925.procedure1_partition`). Absorbing the `+ 2` slack preserves all downstream bounds in `lemma_C1`, `lemma_C2`, `lemma_C3`, `optStaticSCRFL_le_log_approx_optLPSCRFL`, and `optSCRFL_le_log_approx_optLPSCRFL`.

### 2. Variable Elimination in the Compact Soft-Capacitated LP (Equation (6), `samplepaper.tex:822–833`)

- **Compiled statement**: After presenting the 6-variable compact LP in Equation (5) (`samplepaper.tex:811–821`) with explicit static assignments $y_{ij}$, line 822 asserts that it *"can be reduced, after removing the variables $y_{ij}$, to"* Equation (6) (`samplepaper.tex:823–833`), replacing $y_{ij}$ by $\eta_i + \lambda_{ij}$ in both $\mu + \omega_j \ge \sum_{i \in \mathcal{F}} d_{ij} (\eta_i + \lambda_{ij})$ and $\sum_{i \in \mathcal{F}} (\eta_i + \lambda_{ij}) \ge 1$.
- **Formalization note**: Dualizing the per-facility capacity constraint $\max_{S \in \mathcal{C}^k} \sum_{j \in S} y_{ij} \le x_i$ yields $k \eta_i + \sum_{j \in \mathcal{C}} \lambda_{ij} \le x_i$ with $\eta_i + \lambda_{ij} \ge y_{ij}$ (`samplepaper.tex:808, 816–817`), not $\eta_i + \lambda_{ij} = y_{ij}$. When $\eta_i > y_{ij}$, substituting $\eta_i + \lambda_{ij}$ for $y_{ij}$ in $\sum_i d_{ij} y_{ij}$ overcharges second-stage distances (while decreasing $\eta_i$ and shifting weight into $\lambda_{ij}$ increases first-stage capacity requirements). Consequently, Equation (6) is a valid upper bound (`optStaticSCRFL_le_optCompactLP2`), but its optimal value can be strictly larger than `(Static-SCRFL)`.
- **Verified Lean 4 counterexample**: [`exists_optStaticSCRFL_lt_optCompactLP2`](Papers/arxiv_2011_04925/CompactLP.lean) exhibits a concrete 2-facility, 3-client metric instance in `ℝ` (`k = 1`, unit facility costs `cost ≡ 1`, facility locations `0, 100`, client locations `0, 0, 100`) where `optStaticSCRFL = optCompactLP2WithY ≤ 2 < 3 ≤ optCompactLP2`.
- **Adjusted formulation & downstream impact**: Retaining the explicit static assignment variables $y_{ij}$ from the intermediate 6-variable compact LP in Equation (5) (`samplepaper.tex:811–821`; `IsCompactLP2WithYFeasible`, `optCompactLP2WithY`) yields exact equality with `(Static-SCRFL)` (`Papers.arxiv_2011_04925.optStaticSCRFL_eq_optCompactLP2WithY`). Because Equation (5) already provides an exact polynomial-size compact LP for `(Static-SCRFL)`, Theorems 1–4 are unaffected.

### 3. Filtered Second-Stage Cost Bound in Appendix B Claim (`samplepaper.tex:1022–1029`)

- **Compiled statement**: The unnumbered Claim in Appendix B states $\bar{z} = \frac{1}{\alpha} z$ for the $\alpha$-filtered static assignment $(\bar{x}, \bar{y})$.
- **Formalization note**: Because edges beyond the cutoff index $i^*$ are zeroed out while retained edges are scaled by $1 / \alpha$, the filtered second-stage cost satisfies $\bar{z} \le \frac{1}{\alpha} z$ (strict inequality can occur when truncated edges carry positive cost), which is stronger for minimization.
- **Adjusted formulation**: [`worstCaseStaticAssignCost_filteredAssign_le`](Papers/arxiv_2011_04925/SoftCapacitatedFiltering.lean) proves `worstCaseStaticAssignCost locF locC (filteredAssign locF locC y α) k ≤ (1 / α) * worstCaseStaticAssignCost locF locC y k`, alongside exact first-stage scaling (`firstStageCost_filteredSupply`).

## Scope

All compiled definitions, mathematical formulations, intermediate structural lemmas, and main theorems from `samplepaper.tex` (`arXiv:2011.04925v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2011_04925` on canonical `Mathlib` carriers (`[Fintype F] [Nonempty F]`, `[Fintype C]`, `[PseudoMetricSpace X]`, `Finset`, `Real.log` / `Real.logb`) and `PaperLib.Optimization.Combinatorial.AssignmentPolytope` (`PaperLib.Optimization.exists_binary_isMinOn_subStochasticSet` for bipartite transportation integrality).

The statement discrepancies identified in Lemma 1, Equation (6), and the Appendix B $\alpha$-filtering claim are documented with explicit Lean 4 witnesses in [Formalization Notes](#formalization-notes); all four main theorems (Theorems 1–4) are proved in full. Section 4 (*Conclusion*) contains only prose discussion and open questions and introduces no formal statements.

## Module Map

- `Papers/arxiv_2011_04925/Defs.lean` — Metric distance wrappers, budget-`k` scenario uncertainty set $\mathcal{C}^k$, integer programs (`(URFL)`, `(SCRFL)`), linear relaxations (`(LP-URFL)`, `(LP-SCRFL)`), static policies (`(Static-URFL)`, `(Static-SCRFL)`), compact dualized LPs (Equation (3), Equation (5), Equation (6)), and Procedure 1 partition records.
- `Papers/arxiv_2011_04925/FormulationProps.lean` — Metric triangle inequalities, worst-case scenario supremum properties, feasibility embeddings, nonnegativity bounds, LP relaxation inequalities, and deterministic sorting `sortedOrder`.
- `Papers/arxiv_2011_04925/CompactLP.lean` — Strong duality identity (Equation (2)), equivalence of `(Static-URFL)` and Equation (3), equivalence of `(Static-SCRFL)` and the 6-variable compact LP in Equation (5), upper bound for Equation (6), and separation counterexample `exists_optStaticSCRFL_lt_optCompactLP2`.
- `Papers/arxiv_2011_04925/BipartiteRounding.lean` — Integrality of minimum-cost fractional bipartite transportation (`exists_integral_bipartite_matching_le`) reduced to `PaperLib.Optimization.exists_binary_isMinOn_subStochasticSet`.
- `Papers/arxiv_2011_04925/UncapacitatedStatic.lean` — Greedy static assignment optimality for `(LP-URFL)` (Theorem 1) and integrality of second-stage `(URFL)` assignments (`exists_integral_urfl_of_feasible`).
- `Papers/arxiv_2011_04925/Uncapacitated.lean` — 4-approximation disjoint-ball LP rounding algorithm for `(URFL)` (Theorem 3, Appendix A) and non-vacuity witness `exists_nontrivial_urfl_rounding_instance`.
- `Papers/arxiv_2011_04925/SoftCapacitatedPartition.lean` — Procedure 1 client partition into $C_1 \sqcup C_2 \sqcup C_3$ (Lemma 1 with amended bound $\ell \le \log_\alpha k + 2$ and `k = 1` witnesses `procedure1_level_not_lt_logb_of_k_eq_one` and `procedure1_level_not_le_logb_of_k_eq_one`).
- `Papers/arxiv_2011_04925/SoftCapacitatedStatic.lean` — Per-class analysis (Lemmas 2–4), $O(\log k / \log \log k)$-approximation for `(LP-SCRFL)` (Theorem 2, plus exact equality at `k = 1` and constant bound at `k = 2`), and strict suboptimality instance `exists_optLPSCRFL_lt_optStaticSCRFL`.
- `Papers/arxiv_2011_04925/SoftCapacitatedFiltering.lean` — Appendix B $\alpha$-filtering cutoff radius $g_j = d_j(\alpha)$, $g$-closeness, Markov distance bound, and $1/\alpha$ objective scaling (unnumbered Appendix B Claim).
- `Papers/arxiv_2011_04925/SoftCapacitatedClustering.lean` — Appendix B greedy facility clustering, doubled ceiling supply rounding, and normalized static assignment construction (`exists_rounded_fractional_of_g_close`).
- `Papers/arxiv_2011_04925/SoftCapacitatedRounding.lean` — Bipartite transportation rounding (`optSCRFL ≤ 8 * optStaticSCRFL ≤ 12 * optStaticSCRFL`), $O(\log k / \log \log k)$-approximation for `(SCRFL)` relative to `(LP-SCRFL)` (Theorem 4, Appendix B), integral static policy gap instance `exists_integral_static_scrfl_bad_gap`, and joint non-vacuity witness `exists_nontrivial_scrfl_rounding_instance`.

## Source Correspondence

| Source item (`samplepaper.tex`, `arXiv:2011.04925v1`) | Lean 4 declaration(s) |
|:--- |:--- |
| Section 1.1 & 2.1 (`(URFL)`, `(LP-URFL)`) | `IsURFLFeasible`, `optURFL`, `IsLPURFLFeasible`, `optLPURFL` |
| Section 2.1 (line 286, second-stage integrality) | `exists_integral_urfl_of_feasible` |
| Section 2.2 (Equation (1), `(Static-URFL)`) | `IsStaticPolicy`, `IsStaticURFLFeasible`, `optStaticURFL` |
| Section 1.1 & 2.2 (Theorem 1) | `greedyStaticAssignment`, `exists_optimal_static_policy_for_LPURFL`, `optStaticURFL_eq_optLPURFL` |
| Section 2.2 (Equation (2), Equation (3)) | `worstCaseScenarioValue_eq_maxBudgetLP`, `worstCaseScenarioValue_eq_minDualCover`, `optStaticURFL_eq_optCompactLP1` |
| Section 2.2 & Appendix A (Theorem 3) | `urflObj_roundStaticURFL_four_thirds`, `optURFL_le_four_mul_optStaticURFL`, `optURFL_le_four_mul_optLPURFL`, `exists_nontrivial_urfl_rounding_instance` |
| Section 3.1 (`(SCRFL)`, `(LP-SCRFL)`, `(Static-SCRFL)`) | `IsSCRFLFeasible`, `optSCRFL`, `IsLPSCRFLFeasible`, `optLPSCRFL`, `IsStaticSCRFLFeasible`, `optStaticSCRFL`, `exists_optLPSCRFL_lt_optStaticSCRFL` |
| Section 3.2 (Procedure 1, Lemma 1) | `SoftClientPartition`, `IsValidSoftPartition`, `procedure1_partition`, `procedure1_level_not_lt_logb_of_k_eq_one`, `procedure1_level_not_le_logb_of_k_eq_one` |
| Section 3.2 (Lemmas 2–4, Equation (4)) | `lemma_C1`, `lemma_C2`, `lemma_C3` |
| Section 1.1 & 3.2 (Theorem 2) | `exists_static_scrfl_log_approx`, `optStaticSCRFL_le_log_approx_optLPSCRFL`, `optStaticSCRFL_eq_optLPSCRFL_of_eq_one`, `optStaticSCRFL_le_const_optLPSCRFL_of_eq_two` |
| Section 3.2 (Equation (5), lines 811–821; Equation (6), lines 822–833) | `optStaticSCRFL_eq_optCompactLP2WithY`, `optStaticSCRFL_le_optCompactLP2`, `exists_optStaticSCRFL_lt_optCompactLP2` |
| Appendix B (unnumbered $\alpha$-filtering Claim, lines 1022–1029) | `filtered_isStaticSCRFLFeasible`, `distFC_le_filterRadius_of_filteredAssign_pos`, `firstStageCost_filteredSupply`, `worstCaseStaticAssignCost_filteredAssign_le`, `filterRadius_le_inv_one_sub_mul_clientStaticCost` |
| Section 3.2 & Appendix B (Theorem 4) | `exists_integral_bipartite_matching_le`, `scrflObj_roundStaticSCRFL_half`, `optSCRFL_le_eight_mul_optStaticSCRFL`, `optSCRFL_le_twelve_mul_optStaticSCRFL`, `optSCRFL_le_log_approx_optLPSCRFL`, `optSCRFL_le_twelve_mul_log_approx_optLPSCRFL`, `exists_integral_static_scrfl_bad_gap`, `exists_nontrivial_scrfl_rounding_instance` |

## Verification

```bash
lake build
```
