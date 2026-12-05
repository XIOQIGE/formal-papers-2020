# Online Resource Allocation with Stochastic Resource Consumption (`arXiv:2012.07933v2`)

Lean 4 formalization of Jiashuo Jiang and Jiawei Zhang, *"Online Resource Allocation with Stochastic Resource Consumption"* (`arXiv:2012.07933v2`).

## Formalization Notes

Formalization notes for Jiashuo Jiang and Jiawei Zhang, *"Online Resource Allocation with Stochastic Resource Consumption"* (`Online_Resource_Allocatoin_with_Stochastic_Consumption.tex`, `arXiv:2012.07933v2`, submitted `2020-12-14`, revised `2020-12-17`).

### 1. Missing Threshold Cutoff Guard (`μ ≤ ω̄`) in Convexity and Sensitivity Estimates

- **Source locations**:
  - Section 3.2, Lemma 5 (lines 358–360) and Appendix D, Proof of Lemma 5 (lines 787–796).
  - Section 3.2, Lemma 6, equation (15) (lines 362–371) and Appendix E, Proof of Lemma 6 (lines 798–854).
  - Appendix H, Proof of Theorem 4, Lemma 8 (lines 1172–1186).
- **Note**: Assumption 2 (lines 328–337) only restricts the size distribution `F_i` and the monotonicity of `w ↦ w^3 f_i(w)` to the bounded interval `(0, ω̄)`. Outside `(0, ω̄)`, `w ↦ w^3 f_i(w)` may strictly decrease, and Lemma 4 does not control `F_i(w₂) - F_i(w₁)` above `ω̄`. As stated in the source text without restricting capacity targets so that thresholds satisfy `μ ≤ ω̄` (or `r_max μ ≤ ω̄` in the resource-independent setting), neither convexity of `1 / μ` nor the second-order CDF sensitivity inequality (15) holds in general.
- **Lean counterexample**: In [`Errata.lean`](Papers/arxiv_2012_07933/Errata.lean), the unit-rate exponential distribution `expOneMeasure` (`expOneModel : FiniteRewardModel 1 1`) satisfies Assumption 2 on `(0, 1]` (`isTypicalClass_expOneModel`, with `ω̄ = 1`, `λ = 1 / 2`, `γ₁ = 3 / 2`, `γ₂ = 3`) and resource independence (`isResourceIndep_expOneModel`), yet `w ↦ w^3 exp(-w)` decreases for `w > 3`. Consequently:
  - `expOne_inv_threshold_strictly_concave_witness` exhibits thresholds `μ = 4, 6 > 1` where `1 / μ` is strictly concave.
  - `not_unguarded_lemma5_expOne` and `not_unguarded_lemma8_expOne` refute convexity of `1 / μ^{ii_j}` and `1 / μ` on `(0, rem)` for every `rem > 0`.
  - `not_unguarded_lemma6_expOne` and `not_unguarded_lemma6_expOne_rem` show that for every `M : ℝ` and `rem > 0`, there exists `c ∈ (0, rem)` violating the unguarded bound (15).
- **Amended statements**: Guarded by the explicit upper cutoff condition (`y ≤ intSize μ ω̄`, `subLPThreshold ≤ ENNReal.ofReal ω̄`, or `r_max μ ≤ ω̄`) in `convexOn_inv_thresholdFun`, `cdfExt_thresholdFun_sub_le`, `convexOn_inv_weightedThreshold`, `weighted_secondOrder_sensitivity_bound` ([`Sensitivity.lean`](Papers/arxiv_2012_07933/Sensitivity.lean)) and `convexOn_inv_subLPThreshold`, `cdfExt_subLPThreshold_sub_le`, `convexOn_inv_sharedThreshold` ([`ThresholdSensitivity.lean`](Papers/arxiv_2012_07933/ThresholdSensitivity.lean)).

### 2. Missing Interior Mass Guard (`0 < F_i(ω̄)`) and Nontriviality in Cutoffs and Lower Bounds

- **Source locations**:
  - Section 3.3, Lemma 7, equation (18) (lines 399–411), and Theorem 1 (lines 417–425).
  - Section 3.4, Theorem 2, equation (21) (lines 431–437) and Appendix G, Proof of Theorem 2 (lines 1125–1168).
  - Section 4, Theorem 4, equation (31) (lines 543–554), and Theorem 5, equation (33) (lines 556–562, Appendix I lines 1349–1394).
- **Note**: Under Assumption 2, condition `(1)` (`γ₁ F_i(λ w) ≤ F_i(w) ≤ γ₂ F_i(λ w)` on `(0, ω̄)`) holds trivially if `F_i(w) = 0` on `(0, ω̄]`. When `F_i(ω̄) = 0`, `∫₀^{ω̄} u dF_i(u) = 0`, so the cutoff denominators in `K_i` ((18)) and `K̂` ((31)) vanish and the proof constant `Q` in Appendix G divides by zero. Moreover, for initial capacity `c = 1 / 2 > 0`, every arriving request has size `≥ 1` almost surely, so `𝔼[V^{off}(I)] = 0` for all `T`, giving a counterexample to (21) and (33) when `0 < F_i(ω̄)` is omitted.
- **Lean counterexample**: In [`Errata.lean`](Papers/arxiv_2012_07933/Errata.lean), `bumpMeasure` (`bumpModel : FiniteRewardModel 1 1`) has globally continuous density `6(x - 1)(2 - x)` supported on `[1, 2]` and satisfies Assumption 2 at `ω̄ = 1 / 2` (`isTypicalClass_bumpModel`, with `λ = 1 / 2`, `γ₁ = 3 / 2`, `γ₂ = 2`), `IsResourceIndep` (`isResourceIndep_bumpModel`), and `c 0 = 1 / 2 > 0`, while:
  - `bumpModel_Ki_denom_zero` and `bumpModel_KHat_denom_zero` prove the denominators in (18) and (31) are `0`.
  - `expectedOfflineVal_bumpModel_eq_zero` proves `expectedOfflineVal bumpModel.arrivalMeasure (fun _ ↦ 1 / 2) T = 0` for every `T : ℕ`.
  - `not_omega_expectedOfflineVal_bumpModel` and `shiftedBumpCounterexample` show that `Ω(T^{1 / (1 + α)})` fails for every `α` (including `α = 1` solving `1 / γ₂ = λ^α`).
- **Amended statements**: Guarded by `0 < cdf (M.sizeLaw i) ω̄` (and nontrivial positive reward/capacity in lower bounds) in `atp1_sub_regret_le`, `regret_atp1Policy_le` ([`FiniteSupportRegret.lean`](Papers/arxiv_2012_07933/FiniteSupportRegret.lean)), `finiteSupport_expectedOfflineVal_lower` ([`FiniteSupportLower.lean`](Papers/arxiv_2012_07933/FiniteSupportLower.lean)), and `regret_atp2Policy_le`, `resourceIndep_expectedOfflineVal_lower` ([`ResourceIndepPolicy.lean`](Papers/arxiv_2012_07933/ResourceIndepPolicy.lean)).

### Additional Formalization Notes

- In the proof of Lemma 4 (Appendix C, lines 746–748), the source writes `1 - γ₁` in place of `1 - 1 / γ₁` inside `M₂ = (λ (1 - 1 / γ₁))⁻¹`; the statement of Lemma 4 holds and [`Regularity.lean`](Papers/arxiv_2012_07933/Regularity.lean) uses the corrected expression in `typicalM2`.
- In the proof of Theorem 2 (Appendix G, lines 1128–1133), the source chooses `(i, j)` from a horizon-dependent optimal capacity split `c^*_i` and argues using `r_{ii_j} - r_{ii_{j+1}} > 0` at that index. [`FiniteSupportLower.lean`](Papers/arxiv_2012_07933/FiniteSupportLower.lean) avoids horizon dependence and possible tied adjacent sorted rewards by passing to a fixed `T`-independent single-entry capacity split supported on `(i₀, j₀)` with `p_{i₀} > 0`, `r_{i₀ j₀} > 0`, and `c_{j₀} > 0`.

## Source & Attribution

- **Title**: *Online Resource Allocation with Stochastic Resource Consumption*
- **Author(s)**: Jiashuo Jiang, Jiawei Zhang
- **Copyright**: Copyright © 2020 Jiashuo Jiang, Jiawei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.07933 (`arXiv:2012.07933v2`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, assumptions, lemmas, adaptive threshold policies (`ATP₁` and `ATP₂`), regret bounds, sensitivity estimates, and asymptotic prophet lower bounds from Sections 2–4 and Appendices A–I of `Online_Resource_Allocatoin_with_Stochastic_Consumption.tex` (`arXiv:2012.07933v2`, submitted `2020-12-14`, revised `2020-12-17`, through `\end{document}` at line 1395). All proofs are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s or custom axioms.

All hypotheses omitted from several statements in the preprint—specifically the upper threshold boundary guards `μ ≤ ω̄` in threshold convexity and second-order sensitivity estimates, the interior mass condition `0 < F_i(ω̄)` in horizon cutoffs and asymptotic lower bounds, and positive reward/capacity nontriviality in the lower bounds—are explicitly included in the formalized theorems and shown to be necessary by compiling counterexamples in [`Errata.lean`](Papers/arxiv_2012_07933/Errata.lean) (see `## Formalization Notes`).

## Module & Theorem Mapping

| Source item / section | Lean module(s) | Main declarations |
|:--- |:--- |:--- |
| Section 2 (equations (1)–(4)): online model, offline IP, regret | [`Problem.lean`](Papers/arxiv_2012_07933/Problem.lean) | `Request`, `SamplePath`, `arrivalMeasure`, `offlineOptVal`, `expectedOfflineVal`, `OnlinePolicy`, `expectedPolicyReward`, `regret`, `regret_nonneg` |
| Section 3, Assumption 1, equations (5), (9) | [`Problem.lean`](Papers/arxiv_2012_07933/Problem.lean) | `FiniteRewardModel`, `IsLPUBFeasible`, `lpUBVal`, `IsSubLPFeasible`, `subLPVal` |
| Threshold inversion (11), (23) | [`Thresholds.lean`](Papers/arxiv_2012_07933/Thresholds.lean) | `intSize`, `cdfExt`, `thresholdFun`, `intSize_thresholdFun_eq`, `continuousOn_cdfExt_thresholdFun` |
| Section 3.1, Lemma 1 | [`ProphetBound.lean`](Papers/arxiv_2012_07933/ProphetBound.lean) | `expectedOfflineVal_le_lpUBVal` |
| Section 3.1 & Appendix A, Lemma 2 (equation (10)) | [`ProphetBound.lean`](Papers/arxiv_2012_07933/ProphetBound.lean) | `IsCapSplit`, `lpUBVal_eq_sSup_sum_subLPVal`, `exists_isCapSplit_optimal` |
| Section 3.1 & Appendix B, equation (11), Lemma 3 (equations (12), (13)) | [`ProphetBound.lean`](Papers/arxiv_2012_07933/ProphetBound.lean) | `subLPOrder`, `sortedReward`, `subLPThreshold`, `subLPOptSol`, `isSubLPFeasible_subLPOptSol`, `subLPVal_eq_closedForm` |
| Section 3.2, Assumption 2 (equation (14)) & Appendix C, Lemma 4 | [`Regularity.lean`](Papers/arxiv_2012_07933/Regularity.lean) | `IsTypicalClass`, `typicalM1`, `typicalM2`, `typicalM`, `typicalM1_mul_integral_le`, `mul_cdf_le_typicalM2_mul_integral`, `typical_ratio_bound`, `isTypicalClass_uniformUnit` |
| Section 3.2 & Appendices D–E, Lemmas 5, 6 (equation (15)) | [`Sensitivity.lean`](Papers/arxiv_2012_07933/Sensitivity.lean), [`ThresholdSensitivity.lean`](Papers/arxiv_2012_07933/ThresholdSensitivity.lean) | `convexOn_inv_thresholdFun`, `cdfExt_thresholdFun_sub_le`, `convexOn_inv_subLPThreshold`, `cdfExt_subLPThreshold_sub_le` |
| Section 3.3, Algorithm 1 (`ATP₁`) | [`FiniteSupportATP1.lean`](Papers/arxiv_2012_07933/FiniteSupportATP1.lean) | `atp1SubStep`, `atp1Step`, `atp1State`, `atp1Policy`, `atp1Policy_isFeasible` |
| Section 3.3 & Appendix F, Bellman recursion, equation (18), Claims 1–4 | [`FiniteSupportBellman.lean`](Papers/arxiv_2012_07933/FiniteSupportBellman.lean) | `atp1SubVal`, `expectedPolicyReward_atp1Policy_eq_sum`, `atp1SubCutIndex`, `runningMax`, `cdf_mu_sub_cdf_runningMax_le` |
| Section 3.3 & Appendix F, Lemma 7 (equation (19)), Theorem 1 (equation (20)) | [`FiniteSupportRegret.lean`](Papers/arxiv_2012_07933/FiniteSupportRegret.lean) | `atp1_sub_regret_le`, `regret_atp1Policy_le_of_capSplit`, `regret_atp1Policy_le`, `regret_atp1Policy_le_nm2` |
| Section 3.4 & Appendix G, Theorem 2 (equation (21)) & asymptotic optimality | [`FiniteSupportLower.lean`](Papers/arxiv_2012_07933/FiniteSupportLower.lean) | `finiteSupport_subLPVal_single_lower`, `finiteSupport_expectedOfflineVal_lower`, `atp1_expectedPolicyReward_ratio_tendsto_one` |
| Section 4, Assumption 3 & Theorem 3 (equations (22), (23)) | [`Problem.lean`](Papers/arxiv_2012_07933/Problem.lean), [`ResourceIndepBound.lean`](Papers/arxiv_2012_07933/ResourceIndepBound.lean) | `IsResourceIndep`, `sharedIntSize`, `sharedThreshold`, `expectedOfflineVal_le_resourceIndep_bound` |
| Section 4, Algorithm 2 (`ATP₂`, equation (30)) | [`ResourceIndepATP2.lean`](Papers/arxiv_2012_07933/ResourceIndepATP2.lean) | `maxCapIndex`, `atp2Step`, `atp2Policy`, `atp2Policy_isFeasible`, `atp2CutIndex` |
| Section 4 & Appendix H, Lemma 8 & Theorem 4 (equations (31), (32)) | [`Sensitivity.lean`](Papers/arxiv_2012_07933/Sensitivity.lean), [`ThresholdSensitivity.lean`](Papers/arxiv_2012_07933/ThresholdSensitivity.lean), [`ResourceIndepPolicy.lean`](Papers/arxiv_2012_07933/ResourceIndepPolicy.lean) | `convexOn_inv_weightedThreshold`, `convexOn_inv_sharedThreshold`, `weighted_secondOrder_sensitivity_bound`, `regret_atp2Policy_le` |
| Section 4 & Appendix I, Theorem 5 (equation (33)) | [`ResourceIndepPolicy.lean`](Papers/arxiv_2012_07933/ResourceIndepPolicy.lean) | `resourceIndep_expectedOfflineVal_lower_uniform`, `resourceIndep_expectedOfflineVal_lower` |
| Joint non-vacuity benchmark instances (`2 × 2`) | [`Witnesses.lean`](Papers/arxiv_2012_07933/Witnesses.lean) | `finiteSupportBenchmarkModel`, `finiteSupportBenchmark_main_bounds`, `resourceIndepBenchmarkModel`, `resourceIndepBenchmark_main_bounds` |
| Missing boundary condition counterexamples | [`Errata.lean`](Papers/arxiv_2012_07933/Errata.lean) | `expOneModel`, `exp1Counterexample`, `bumpModel`, `shiftedBumpCounterexample` |
