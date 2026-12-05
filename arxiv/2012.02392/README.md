# Formalization of `arXiv:2012.02392`

Lean 4 formalization of Bo Wei, Sıla Çetinkaya, and Daren B. H. Cline, *"Inbound Replenishment and Outbound Dispatch Decisions under Hybrid Shipment Consolidation Policies: An Analytical Model and Comparison"* (`arXiv:2012.02392`, math.OC, 2020).

## Source & Attribution

- **Title**: *Inbound Replenishment and Outbound Dispatch Decisions under Hybrid Shipment Consolidation Policies: An Analytical Model and Comparison*
- **Author(s)**: Bo Wei, Sıla Çetinkaya, Daren B. H. Cline
- **Copyright**: Copyright © 2020 Bo Wei, Sıla Çetinkaya, Daren B. H. Cline (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02392 (`arXiv:2012.02392`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source text**: `main.tex` (1,186 lines, compiled single-file LaTeX with no external figures).
- **Discrepancies**: Three minor printed discrepancies in `main.tex` are logged, formally disproved by counterexample theorems under standard Lean axioms, and repaired in [Formalization Notes](#formalization-notes).
- **Non-integer cycle-compatibility scope (`Remark 13`, Eq. (34), `main.tex:802–818`)**: As explicitly observed by the authors in Remark 13, exact matching of expected consolidation and replenishment cycle lengths across `QP`, `HP`, and `TP` (`λ T = E[Y_{q_H}] = q` and `M_{G_T}(Q_T) = M_{G_H}(Q_H) = n`) may admit no integer solution `(n, q, Q_T, Q_H, q_H)`: in fact `1 < M_{G_T}(0) < 2` whenever `λ T ≥ 1` (`poissonRenewalFunc_zero_gt_one_lt_two`). Accordingly, `ComparativeAnalysis.lean` provides both exact `HP`-vs-`TP` comparisons (`thm_WCost_HP_lt_TP`, `exists_exact_WCost_HP_lt_TP`), continuous-`K` approximate cost/inventory comparisons (`thm_HCost_comparison`, `thm_AC_comp`), rate comparisons (`thm_WCost_rate_QP_lt_HP_lt_TP`), transshipment (`n = 1`, `Q_H = Q_T = 0`) exact comparisons (`thm_transshipment_AC_comp`), and real-valued cycle-count `(n_R, q_R)` exact comparisons (`thm_WCost_QP_lt_HP_lt_TP_of_realCycles`, `exists_exact_WCost_QP_lt_HP_lt_TP_of_realCycles`). Section 5 (`sec:Conclusion`) is prose-only commentary on future research directions.

## Module Inventory

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv-2012.02392.lean](Papers/arxiv_2012_02392/) | Public umbrella importing all 10 leaf modules |
| [Defs.lean](Papers/arxiv_2012_02392/Defs.lean) | Policy/cost parameters (`HP`, `QP`, `TP`), truncated & conditional Poisson moments, Poisson demand counting process, hitting times, delays, natural filtration, and `AOD`/`AOSD`/`AIR`/`AC` formulas (Tables 1–2) |
| [TruncatedPoissonMoments.lean](Papers/arxiv_2012_02392/TruncatedPoissonMoments.lean) | Closed-form & regularized incomplete-gamma falling factorial moments, gamma representation & derivative (`lem:key`), monotonicity & inequality (`lem:useful1`), and `Var(X_q) < E[X_q]` (`rem: variance`) |
| [DiscreteRenewal.lean](Papers/arxiv_2012_02392/DiscreteRenewal.lean) | `k`-fold truncated & untruncated Poisson convolutions, renewal mass/function `m_{g_H}`/`M_{G_H}` and `m_{g_T}`/`M_{G_T}`, strict monotonicity, and Remark 1 normalization |
| [TruncatedPoissonUnimodality.lean](Papers/arxiv_2012_02392/TruncatedPoissonUnimodality.lean) | Conditional Poisson derivative (`lem:var`), equivalence with conditional expectations on `poissonMeasure`, and unimodality & strict inequality for third falling moments (`lem:useful2`) |
| [ReplenishmentCycle.lean](Papers/arxiv_2012_02392/ReplenishmentCycle.lean) | Stopping time `K_H`, tail probability `P(K_H ≥ k) = G_H^{(k-1)}(Q_H)`, `E[K_H] = M_{G_H}(Q_H)` (`eq:EK`), and Wald's first identity (`KH` / `eq:replenishment cycle`) |
| [HybridInventoryModel.lean](Papers/arxiv_2012_02392/HybridInventoryModel.lean) | `expectedConsolidationCycleLength_HP`, `expectedReplenishCycleLength_HP`, cumulative inventory renewal equation (`eq:holding`) & pathwise expectation, cost decompositions (`RCost`, `HCost`, `DCost`, `WCost`, `exactAC_HP`, `hybridAverageCostRate`), overshoot bounds & erratum disproof, and `QP`/`TP`/quadratic-delay cost definitions (`timeAverageCostRate`, `quadAC_QP`) |
| [PoissonProcessMartingale.lean](Papers/arxiv_2012_02392/PoissonProcessMartingale.lean) | Truncated Poisson load law `N(τ_{q_H} ∧ T_H) = min(N(T_H), q_H)`, Erlang Campbell identity, martingales `N(t) - λ t` and `W(t) - (N(t)^2 - N(t))/(2 λ)` (`lem:martin`), and dyadic optional stopping |
| [HybridCycleDelay.lean](Papers/arxiv_2012_02392/HybridCycleDelay.lean) | Continuous-time `E[τ_{q_H} ∧ T_H]`, `E[W_{HP}]` (`linear delay`), `AOD_HP`, pathwise inventory integral `I(t)`, multi-cycle expectation bridges, and the Renewal Reward Theorem for `exactAC_HP` (`eq:average cost rate`) |
| [SquaredDelay.lean](Papers/arxiv_2012_02392/SquaredDelay.lean) | Appendix A.1 three-term decomposition (`eq:quadratic penalty-1`), exchangeability + Gamma–Exp Fubini cross term (`second term`), `t^2 dN(t)` martingale (`thirdterm`), `E[W'_{HP}]` (`squareddelay`), `AOSD_HP`, and `T_H → ∞` / `q_H → ∞` limits to `QP`/`TP` |
| [ComparativeAnalysis.lean](Papers/arxiv_2012_02392/ComparativeAnalysis.lean) | Main comparative theorems (`thm:AOD`, `thm:AOSD`, `thm:AIR comparison`, `thm:AC_comp`), non-dominance & joint non-vacuity witnesses, transshipment & quadratic-delay comparisons, and `eq:cross3` discrepancy refutation |

## Key Formalized Results

- **Model Formulation & Renewal Reward Theorem (`Section 3`)**:
  - `Papers.arxiv_2012_02392.hasLaw_demandCount_hybridCycleLength`, `integral_demandCount_hybridCycleLength`, `integral_hybridCycleLength` (`eq:consolidation cycle`, `eq:consolidation size`, `main.tex:300–313`)
  - `Papers.arxiv_2012_02392.probReal_le_replenishCycleCount`, `integral_replenishCycleCount_eq`, `integral_replenishDemand_eq` (`KH`, `eq:replenishment cycle`, `eq:EK`, `main.tex:324–355`)
  - `Papers.arxiv_2012_02392.cumInventoryHP_renewal_eq`, `cumInventoryHP_eq_integral`, `intervalIntegral_cycleInventoryLevel_eq`, `integral_inventoryHoldingIntegral_eq` (`eq:holding`, `main.tex:381–411`)
  - `Papers.arxiv_2012_02392.martingale_cumLinearDelay`, `integral_hybridLinearDelay`, `AOD_HP_eq_integral_ratio` (Lemma 2 `lem:martin`, `linear delay`, `AOD_HP`, `main.tex:499–527, 917–936`)
  - `Papers.arxiv_2012_02392.integral_hybridSquaredDelay`, `AOSD_HP_eq_integral_ratio`, `tendsto_integral_hybridSquaredDelay_atTop_TH`, `tendsto_integral_hybridSquaredDelay_atTop_qH`, `tendsto_AOSD_HP_atTop_TH`, `tendsto_AOSD_HP_atTop_qH` (Appendix A.1 & Section 3.2.5, `main.tex:537–566, 862–912`)
  - `Papers.arxiv_2012_02392.exactAC_HP_eq`, `exactAC_HP_sub_approxAC_HP`, `exactAC_TP_sub_approxAC_TP`, `integral_replenishCycleTotalCost_eq`, `tendsto_integral_hybridTotalCost_div`, `tendsto_integral_completedRenewalReward_hybridCost_div` (`eq:average cost rate`, `eq:objectiveofHP`, `main.tex:282, 575–582`)
- **Truncated Poisson Properties (`Section 4.2` & `Appendix A.2`)**:
  - `Papers.arxiv_2012_02392.lem_key_gamma`, `lem_key_hasDerivAt`, `lem_key_deriv` (Lemma 3 `lem:key`, `main.tex:696–706, 938–958`)
  - `Papers.arxiv_2012_02392.lem_useful1_strictMono`, `lem_useful1_lt`, `truncPoissonVar_lt_mean` (Lemma 4 `lem:useful1` and Remark 12 `rem: variance`, `main.tex:710–714, 797, 963–990`)
  - `Papers.arxiv_2012_02392.lem_var_hasDerivAt`, `lem_var_deriv`, `lem_var_eq_zero_iff`, `lem_var_strictMono` (Lemma 5 `lem:var`, `main.tex:717–724, 992–1001`)
  - `Papers.arxiv_2012_02392.lem_useful2_unimodal`, `lem_useful2_lt` (Lemma 6 `lem:useful2`, `main.tex:728–734, 1004–1048`)
- **Comparative Analysis (`Section 4.3`)**:
  - `Papers.arxiv_2012_02392.thm_AOD_QP_lt_HP`, `thm_AOD_HP_lt_TP`, `thm_WCost_HP_lt_TP`, `thm_approxWCost_QP_lt_HP_lt_TP`, `thm_WCost_rate_QP_lt_HP_lt_TP`, `thm_WCost_QP_lt_HP_lt_TP_of_realCycles` (Theorem 7 `thm:AOD`, `main.tex:749–752, 1050–1083`)
  - `Papers.arxiv_2012_02392.thm_AOSD_QP_lt_TP`, `thm_AOSD_HP_lt_TP`, `exists_AOSD_HP_lt_QP`, `exists_AOSD_QP_lt_HP` (Theorem 9 `thm:AOSD`, `main.tex:763–768, 1086–1133`)
  - `Papers.arxiv_2012_02392.rem_variance_comparison` (Remark 12 `rem: variance`, `main.tex:793–800`)
  - `Papers.arxiv_2012_02392.thm_approxAIR_HP_eq_TP`, `AIR_QP_lt_approxAIR_HP`, `thm_HCost_comparison`, `rem_exactfixedleng_compatibility` (Theorem 11 `thm:AIR comparison` & Remark 13 `exactfixedleng`, `main.tex:782–791, 802–818, 1136–1163`)
  - `Papers.arxiv_2012_02392.thm_AC_comp`, `thm_transshipment_AC_comp`, `rem_quadAC_QP_lt_TP`, `rem_quadAC_HP_lt_TP`, `exists_quadAC_HP_lt_QP`, `exists_quadAC_QP_lt_HP` (Theorem 14 `thm:AC_comp` & Remark 15, `main.tex:825–841, 1165–1183`)
  - `Papers.arxiv_2012_02392.nonvacuity_thm_AOD`, `nonvacuity_thm_AIR_and_AC_comp`, `nonvacuity_thm_transshipment`, `exists_exact_WCost_HP_lt_TP`, `exists_exact_WCost_QP_lt_HP_lt_TP_of_realCycles` (joint non-vacuity witnesses)

## Formalization Notes

All discrepancies below concern compiled statements in `main.tex` (`arXiv:2012.02392`). Every item is resolved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with an explicit formal refutation of the literal printed discrepancy, a verified repair, and complete proofs of all downstream results.

### 1. Steady-State Inventory Normalization Denominator (`Remark 1`, `main.tex:413–421`)

- **Source statement (`main.tex:417–419`)**: In Remark 1 (Section 3.2.3), the steady-state probability of inventory level $Q_H - i$ ($i = 0, 1, \dots, Q_H$) under the hybrid policy (`HP`) is written as
  $$\frac{m_{g_H}(i)}{M_{G_H}(Q_T)} = \frac{m_{g_H}(i)}{\sum_{i=0}^{Q_H} m_{g_H}(i)}.$$
- **Discrepancy**: Here $Q_T$ is the order-up-to parameter of the time-based policy (`TP`), whereas the hybrid policy order-up-to level is $Q_H$, and by definition $M_{G_H}(Q_H) = \sum_{i=0}^{Q_H} m_{g_H}(i)$. Since $m_{g_H}(j) > 0$ for every $j \in \mathbb{N}$ when $\mu = \lambda T_H > 0$ and $q_H \ge 1$, the discrete renewal function $M_{G_H}$ is strictly increasing (`Papers.arxiv_2012_02392.strictMono_truncRenewalFunc`), so the ratios with denominator $M_{G_H}(Q_T)$ sum to $1$ over $i = 0, \dots, Q_H$ if and only if $Q_T = Q_H$.
- **Formalization & repair (`Papers/arxiv-2012.02392/DiscreteRenewal.lean`)**:
  - Repaired probability distribution with denominator $M_{G_H}(Q_H)$: `Papers.arxiv_2012_02392.truncRenewalMass_div_truncRenewalFunc_nonneg` and `Papers.arxiv_2012_02392.sum_truncRenewalMass_div_truncRenewalFunc`.
  - Exact characterization and refutation for $Q_T \neq Q_H$: `Papers.arxiv_2012_02392.sum_truncRenewalMass_div_truncRenewalFunc_eq_one_iff` and `Papers.arxiv_2012_02392.sum_truncRenewalMass_div_truncRenewalFunc_ne_one_of_ne`.

### 2. Renewal Overshoot Upper Bound for $\mathbb{E}[K_H]$ (`Section 3.2.3`, `main.tex:438–444`)

- **Source statement (`main.tex:440, 443`)**: Following Eq. (14) (`AIR_HP`), Section 3.2.3 writes
  $$\mathbb{E}\!\left[\sum_{j=1}^{K_H - 1} N_j\right] = \mathbb{E}[K_H]\mathbb{E}[Y_{q_H}] - \mathbb{E}[Y_{q_H}] \le Q_H \quad \text{and} \quad \frac{Q_H}{\mathbb{E}[Y_{q_H}]} + 1 \ge \mathbb{E}[K_H] \ge \frac{Q_H}{\mathbb{E}[Y_{q_H}]} + \frac{1}{\mathbb{E}[Y_{q_H}]}.$$
- **Discrepancy**: While $K_H = \min\{k \ge 1 : \sum_{j=1}^k N_j > Q_H\}$ is a stopping time with respect to $\{N_j\}_{j \ge 1}$, $K_H - 1$ is not a stopping time (the final consolidated load $N_{K_H}$ and $K_H$ are correlated), so Wald's identity does not give $\mathbb{E}[\sum_{j=1}^{K_H-1} N_j] = (\mathbb{E}[K_H] - 1)\mathbb{E}[Y_{q_H}]$. Whenever $\mathbb{E}[Y_{q_H}] < 1$, the valid lower bound $\mathbb{E}[K_H]\mathbb{E}[Y_{q_H}] \ge Q_H + 1$ directly implies $\mathbb{E}[K_H]\mathbb{E}[Y_{q_H}] - \mathbb{E}[Y_{q_H}] > Q_H$ and $\mathbb{E}[K_H] > Q_H / \mathbb{E}[Y_{q_H}] + 1$, contradicting both upper inequalities. Because $N_{K_H} \le q_H$ almost surely, the sharp renewal overshoot upper bound is $\mathbb{E}[K_H]\mathbb{E}[Y_{q_H}] \le Q_H + q_H$.
- **Formalization & repair (`Papers/arxiv-2012.02392/HybridInventoryModel.lean`)**:
  - Valid lower bound and sharp overshoot upper bound: `Papers.arxiv_2012_02392.natCast_add_one_le_truncRenewalFunc_mul_mean` and `Papers.arxiv_2012_02392.truncRenewalFunc_mul_mean_le_add`.
  - Formal disproof under all standing hypotheses ($\lambda > 0$, $T_H > 0$, $q_H \ge 1$) whenever $\mathbb{E}[Y_{q_H}] < 1$: `Papers.arxiv_2012_02392.overshoot_lower_bound_contradicts_paper_upper`.
  - Concrete counterexample witness ($\lambda = 1$, $T_H = 1/2$, $q_H = 2$, $Q_H = 1$): `Papers.arxiv_2012_02392.overshoot_paper_upper_false_witness`.
  - Downstream Eqs. (15)–(18) (`main.tex:452–473`) use the continuous-$K_H$ approximation $\mathbb{E}[K_H] \approx (Q_H + 1)/\mathbb{E}[Y_{q_H}]$ rather than this upper bound and remain intact.

### 3. Missing Factor $q$ in Tail Term of $\mathbb{E}[X_{q+1}^{(3)}]$ (`Appendix A.2`, Eq. (43), `main.tex:1013`)

- **Source statement (`main.tex:1013`, Eq. (43))**: In the proof of Lemma 6, the third falling factorial moment is printed as
  $$\mathbb{E}[X_{q+1}^{(3)}] = (q^2 - 1)\mathbb{P}(X \ge q + 2) + \mu^3 \mathbb{P}(X \le q - 2).$$
- **Discrepancy**: For $X \ge q + 2$, the truncated variable $X_{q+1} = \min(X, q + 1) = q + 1$ satisfies $(q + 1)^{(3)} = (q + 1)q(q - 1) = q(q^2 - 1)$, omitting the factor $q$ in the first term of Eq. (43). For every $\mu > 0$ and $q \ge 2$, this understates $\mathbb{E}[X_{q+1}^{(3)}]$ by $(q - 1)(q^2 - 1)\mathbb{P}(X \ge q + 2) > 0$. The subsequent derivative factorization Eq. (45) (`main.tex:1022`) includes the factor $q$ outside the parentheses, and `main.tex:1044` uses $(q + 1)^{(3)}$ directly, so restoring $q(q^2 - 1)$ in Eq. (43) leaves the proof and conclusion of Lemma 6 valid.
- **Formalization & repair (`Papers/arxiv-2012.02392/{TruncatedPoissonMoments,TruncatedPoissonUnimodality,ComparativeAnalysis}.lean`)**:
  - Repaired closed form: `Papers.arxiv_2012_02392.truncPoissonThirdFalling_eq` ($\mathbb{E}[X_{q+1}^{(3)}] = q(q^2 - 1)\mathbb{P}(X \ge q + 2) + \mu^3\mathbb{P}(X \le q - 2)$ for $q \ge 2$).
  - Exact discrepancy and disproof for all $\mu > 0$ and $q \ge 2$: `Papers.arxiv_2012_02392.eq_cross3_sub_exact`, `Papers.arxiv_2012_02392.eq_cross3_lt_of_ge_two`, and `Papers.arxiv_2012_02392.eq_cross3_false_of_ge_two`.
  - Downstream Lemma 6: `Papers.arxiv_2012_02392.lem_useful2_unimodal` and `Papers.arxiv_2012_02392.lem_useful2_lt`.
