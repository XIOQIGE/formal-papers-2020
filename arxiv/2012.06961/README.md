# Online Stochastic Optimization with Wasserstein Based Non-stationarity

Lean 4 formalization of:
- **Title:** *Online Stochastic Optimization with Wasserstein Based Non-stationarity*
- **Authors:** Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang
- **e-Print:** [arXiv:2012.06961](https://arxiv.org/abs/2012.06961) (`cs.LG`, `math.OC`)
- **Source License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`)

## Overview & Module Architecture

This package formalizes the online constrained stochastic optimization framework, Wasserstein-based non-stationarity ambiguity sets (with and without a prior distribution estimate), Informative Gradient Descent (`IGD`), Uninformative Gradient Descent (`UGD`), finite-support re-solving, static-policy sub-optimality, random reward/consumption extensions, batched infrequent-update `B-IGD`, and minimax regret lower bounds from `arXiv:2012.06961`.

### Paper Modules (`Papers/arxiv_2012_06961/`)
- Root module: `Papers/arxiv_2012_06961.lean` (re-exports all 22 submodules under `namespace Papers.arxiv_2012_06961`)
- Foundations, duality & Wasserstein tools:
  - `Papers/arxiv_2012_06961/MeasurableSelection.lean` — Kuratowski–Ryll-Nardzewski measurable selection for compact-valued upper hemicontinuous/closed correspondences
  - `Papers/arxiv_2012_06961/Model.lean` — `AssumptionOne`, `ZeroActionNonneg`, `rhoDist`, `offlineFeasible`, `offlineOptVal`, `CausalPolicy`, `expectedRegret`, `worstCaseRegret`
  - `Papers/arxiv_2012_06961/DeterministicBound.lean` — fluid deterministic upper bound `pubVal` and Lemma `upper1` (`expected_offlineOptVal_le_pubVal`)
  - `Papers/arxiv_2012_06961/DualAndWasserstein.lean` — Lagrangian dual `dualH`, `dualLQ`, `dualL`, `dualLt`, Wasserstein-1 distance `wDist`, `wbdb`, `wbnb`, ambiguity sets, and Lemma `wasserlemma` (`abs_dualLQ_sub_le_wDist`)
  - `Papers/arxiv_2012_06961/SubdiffAllocation.lean` — convex-analytic subdifferential existence of optimal resource allocations `IsOptimalAllocation` (`exists_optimalAllocation`, Proposition `uppernew2`)
- Known-distribution & prior/uninformative non-stationary regret:
  - `Papers/arxiv_2012_06961/KnownDistribution.lean` — Algorithm `alg:SOA` (`igdPolicy`), dual price bound `norm_igdPrice_le`, and Theorem `newnonstationtheorem`
  - `Papers/arxiv_2012_06961/PriorAndUninformative.lean` — `igdpPolicy`, Lemma `upperlemmawp1`, Lemma `upperlemmawp2`, Theorem `uppertheorem1`, Algorithm `alg:SOAWOP` (`ugdPolicy`), Lemma `upperlemma`, Theorem `uppertheorem`, and Section 6.3 Wasserstein-vs-TV/$\psi$-deviation analysis (`psiDeviation`, `prob_wbdb_le_sqrt_of_pointwise`)
- Minimax lower bounds:
  - `Papers/arxiv_2012_06961/InfiniteSupportBase.lean` & `Papers/arxiv_2012_06961/InfiniteSupportLower.lean` — infinite-support lower-bound construction and Berry–Esseen proof of Proposition `prop:infinitesupportlower`
  - `Papers/arxiv_2012_06961/LowerBounds.lean` — Proposition `worstCase`, Theorem `newlowertheorem`, and Theorem `lowertheorem`
- Extensions (Section 6) & formal witnesses/counterexamples:
  - `Papers/arxiv_2012_06961/FiniteSupportConcentration.lean` & `Papers/arxiv_2012_06961/FiniteSupport.lean` — `FiniteSupportAssumption`, Algorithm `alg:Finitesupport` (`resolvePolicy`), and Theorem `thm:finitesupport`
  - `Papers/arxiv_2012_06961/StaticPolicyBase.lean`, `Papers/arxiv_2012_06961/BidPriceExample.lean` & `Papers/arxiv_2012_06961/StaticPolicy.lean` — `StaticPolicy`, budget-clipped execution, bid-price example, Claim 1 (`claim_staticpolicy`), and Proposition `prop:staticpolicy`
  - `Papers/arxiv_2012_06961/RandomRewardBase.lean`, `Papers/arxiv_2012_06961/RandomRewardBounds.lean` & `Papers/arxiv_2012_06961/RandomReward.lean` — `RandomRewardAssumption`, Theorem `thm:random`, and Corollary `coro:random`
  - `Papers/arxiv_2012_06961/BatchedIGDBase.lean`, `Papers/arxiv_2012_06961/BatchedIGDBounds.lean` & `Papers/arxiv_2012_06961/BatchedIGD.lean` — Algorithm `alg:BatchSOA` (`bigdPolicy`), Lemma `lem:batch`, Theorem `thm:batch`, and Corollary `coro:batch`
  - `Papers/arxiv_2012_06961/CounterexamplesAndWitnesses.lean` — non-degenerate multi-action/multi-resource joint-hypothesis witnesses and formal counterexamples for source nuances

### Shared PaperLib Library Module
- `PaperLib/Optimization/LinearProgramming/RhsSensitivity.lean` — right-hand-side sensitivity and ratio Lipschitz bounds for box-constrained linear programs (`LinearProgramming.boxMaxVal_sub_le_mul_of_ratio`, `LinearProgramming.exists_boxMax_rhs_lipschitz_solution`).

## Statement Correspondence

| Paper Item | Source Location (`arXiv:2012.06961`) | Lean 4 Declaration(s) |
| :--- | :--- | :--- |
| Assumption 1 (`assume`) | Section 2.1, L306–315 | `Papers.arxiv_2012_06961.AssumptionOne`, `Papers.arxiv_2012_06961.ZeroActionNonneg` |
| Lemma 1 (`upper1`) | Section 3.1, L390–392 | `Papers.arxiv_2012_06961.expected_offlineOptVal_le_pubVal` |
| Proposition 1 (`uppernew2`) | Section 3.1, L421–430 | `Papers.arxiv_2012_06961.prop_uppernew2`, `Papers.arxiv_2012_06961.exists_optimalAllocation` |
| Algorithm 1 (`alg:SOA`, `IGD`) | Section 3.2, L489–521 | `Papers.arxiv_2012_06961.igdPolicy`, `Papers.arxiv_2012_06961.igdPrice`, `Papers.arxiv_2012_06961.igdAction` |
| Lemma 2 (`newupperlemma`) | Section 3.2, L527–529 | `Papers.arxiv_2012_06961.norm_igdPrice_le`, `Papers.arxiv_2012_06961.igd_price_bound` |
| Theorem 1 (`newnonstationtheorem`) | Section 3.2, L531–536 | `Papers.arxiv_2012_06961.thm_newnonstationtheorem`, `Papers.arxiv_2012_06961.thm_newnonstationtheorem_O_sqrt` |
| Proposition 2 (`prop:infinitesupportlower`) | Section 3.2, L541–543 | `Papers.arxiv_2012_06961.prop_infinitesupportlower`, `Papers.arxiv_2012_06961.prop_infinitesupportlower_exists` |
| Theorem 2 (`newlowertheorem`) | Section 4.1, L586–589 | `Papers.arxiv_2012_06961.thm_newlowertheorem`, `Papers.arxiv_2012_06961.thm_newlowertheorem_of_le`, `Papers.arxiv_2012_06961.thm_newlowertheorem_exists` |
| Lemma 3 (`wasserlemma`) | Section 4.3, L679–685 | `Papers.arxiv_2012_06961.abs_dualLQ_sub_le_wDist`, `Papers.arxiv_2012_06961.sup_abs_dualLQ_sub_le_wDist` |
| Lemma 4 (`upperlemmawp2`) | Section 4.3, L688–690 | `Papers.arxiv_2012_06961.lemma_upperlemmawp2`, `Papers.arxiv_2012_06961.norm_igdpPrice_le` |
| Theorem 3 (`uppertheorem1`) | Section 4.3, L694–698 | `Papers.arxiv_2012_06961.thm_uppertheorem1`, `Papers.arxiv_2012_06961.thm_uppertheorem1_O_max` |
| Proposition 3 (`worstCase`) | Section 5.1, L728–731 | `Papers.arxiv_2012_06961.prop_worstCase`, `Papers.arxiv_2012_06961.prop_worstCase_exists` |
| Theorem 4 (`lowertheorem`) | Section 5.1, L756–759 | `Papers.arxiv_2012_06961.thm_lowertheorem`, `Papers.arxiv_2012_06961.thm_lowertheorem_of_le`, `Papers.arxiv_2012_06961.thm_lowertheorem_exists` |
| Algorithm 2 (`alg:SOAWOP`, `UGD`) | Section 5.2, L769–799 | `Papers.arxiv_2012_06961.ugdPolicy`, `Papers.arxiv_2012_06961.ugdGamma` |
| Theorem 5 (`uppertheorem`) | Section 5.2, L805–809 | `Papers.arxiv_2012_06961.thm_uppertheorem`, `Papers.arxiv_2012_06961.thm_uppertheorem_O_max` |
| Assumption 2 (`assump:finitesupport`) | Section 6.1, L823–825 | `Papers.arxiv_2012_06961.FiniteSupportAssumption` |
| Algorithm 3 (`alg:Finitesupport`) | Section 6.1, L845–859 | `Papers.arxiv_2012_06961.resolvePolicy`, `Papers.arxiv_2012_06961.fluidLPArgmax` |
| Theorem 6 (`thm:finitesupport`) | Section 6.1, L862–866 | `Papers.arxiv_2012_06961.thm_finitesupport`, `Papers.arxiv_2012_06961.thm_finitesupport_O_one_add_W` |
| Definition 1 (`def:staticpolicy`) | Section 6.2, L877–879 | `Papers.arxiv_2012_06961.StaticPolicy`, `Papers.arxiv_2012_06961.StaticPolicy.toCausalPolicy` |
| Proposition 4 (`prop:staticpolicy`) | Section 6.2, L884–886 | `Papers.arxiv_2012_06961.prop_staticpolicy` |
| Wasserstein advantage (`sec:WassersteinWBNB`) | Section 6.3, L892–941 | `Papers.arxiv_2012_06961.psiDeviation`, `Papers.arxiv_2012_06961.le_psiDeviation`, `Papers.arxiv_2012_06961.prob_wbdb_le_sqrt_of_pointwise` |
| Theorem 7 (`thm:random`) | Section 6.4, L970–975 | `Papers.arxiv_2012_06961.thm_random`, `Papers.arxiv_2012_06961.thm_random_O_sqrt` |
| Corollary 1 (`coro:random`) | Section 6.4, L982–986 | `Papers.arxiv_2012_06961.coro_random`, `Papers.arxiv_2012_06961.coro_random_O_max`, `Papers.arxiv_2012_06961.coro_random_ugd` |
| Algorithm 4 (`alg:BatchSOA`, `B-IGD`) | Section 6.5, L992–1025 | `Papers.arxiv_2012_06961.bigdPolicy`, `Papers.arxiv_2012_06961.bigdPrice`, `Papers.arxiv_2012_06961.bigdAction` |
| Theorem 8 (`thm:batch`) | Section 6.5, L1026–1033 | `Papers.arxiv_2012_06961.thm_batch`, `Papers.arxiv_2012_06961.thm_batch_O`, `Papers.arxiv_2012_06961.thm_batch_sqrt_TK` |
| Corollary 2 (`coro:batch`) | Section 6.5, L1036–1040 | `Papers.arxiv_2012_06961.coro_batch`, `Papers.arxiv_2012_06961.coro_batch_O`, `Papers.arxiv_2012_06961.coro_batch_optimal_step`, `Papers.arxiv_2012_06961.coro_batch_ugd` |
| Lemma 5 (`upperlemmawp1`) | Appendix B.4, L1609–1618 | `Papers.arxiv_2012_06961.prop_upperlemmawp1`, `Papers.arxiv_2012_06961.igdp_upperlemmawp1` |
| Lemma 6 (`upperlemma`) | Appendix C.3, L1719–1721 | `Papers.arxiv_2012_06961.lemma_upperlemma` |
| Claim 1 (in Proof of Prop. 4) | Appendix D.2, L1895–1900 | `Papers.arxiv_2012_06961.claim_staticpolicy` |
| Bid-Price Policy Discussion | Appendix D.2, L1922–1949 | `Papers.arxiv_2012_06961.bidPriceZeroPolicy_regret_and_wbdb`, `Papers.arxiv_2012_06961.expectedRegret_bidPriceZero` |
| Lemma 7 (`lem:batch`) | Appendix D.4, L2022–2024 | `Papers.arxiv_2012_06961.lem_batch`, `Papers.arxiv_2012_06961.norm_bigdPrice_le` |

*(Section 7, `sec_numeric`, L1043–1239, and Appendix E, L2099–2282, contain empirical simulation figures `numericalfigure1` without mathematical theorem statements and are omitted.)*

## Formalization Notes

1. **Zero-action nonnegativity condition in Assumption 1 (`Online_Stochastic_Optimization_with_Wasserstein_Based_Non-stationarity.tex:306-315`, `arXiv:2012.06961`):**
   In the proofs of the dual-price uniform bounds (Lemma `\ref{newupperlemma}` at lines 1317–1321, Lemma `\ref{upperlemmawp2}`, Lemma `\ref{upperlemma}`, and Lemma `\ref{lem:batch}`), the paper relies on nonnegativity of the pointwise dual function `h(p_t; θ_t) ≥ 0` when showing that `0 ≤ f(x̃_t; θ_t) - p_tᵀ g(x̃_t; θ_t)`. Under Assumption `\ref{assume}` as written (`0 ∈ X`, `g(0; θ) = 0`, `|f(x; θ)| ≤ 1`), `f(0; θ)` can be strictly negative (for example, `f(x; θ) = 2x - 1` and `g(x; θ) = x` on `X = [0, 1]` yield `h(3; θ) = -1 < 0` and cause the dual price `p_7 = 7/3` to exceed `q + 1 = 2` at `T = 9`), as formally verified in `Papers.arxiv_2012_06961.erratum1_counterexample_without_zeroActionNonneg`. We isolate the exact condition `ZeroActionNonneg f` (`∀ θ, 0 ≤ f 0 θ`) as an explicit hypothesis in the upper-bound results and prove joint non-degeneracy on multi-action, multi-resource instances in `Papers.arxiv_2012_06961.assumptionOne_and_zeroActionNonneg_nontrivial_witness`.

2. **Non-differentiability of `L(p)` and subdifferential selection in Proposition `\ref{uppernew2}` (`Online_Stochastic_Optimization_with_Wasserstein_Based_Non-stationarity.tex:421-430`, proof `1260-1306`, `arXiv:2012.06961`):**
   At an optimal dual minimizer `p* ∈ argmin_{p ≥ 0} L(p)`, the expected Lagrangian `L(p) = cᵀ p + ∑_t E[h(p; θ_t)]` need not be differentiable, and an arbitrary pointwise Lagrangian maximizer `x*(θ) ∈ argmax_{x ∈ X} (f(x; θ) - p*ᵀ g(x; θ))` need not satisfy complementary slackness `cᵀ p* = ∑_t E[g(x*(θ_t); θ_t)]ᵀ p*` (for instance, `f(x) = x`, `g(x) = x` on `X = [0, 1]` with `T = 1, c = 1` gives `L(p) = p + max(1 - p, 0)`, which is non-differentiable at `p* = 1` where `x* = 0` is a pointwise maximizer with `0 ≠ 1`, as proved in `Papers.arxiv_2012_06961.erratum2_non_differentiable_dualL_and_argmax_violation`). We prove both the general convex-analytic subdifferential existence theorem (`Papers.arxiv_2012_06961.exists_optimalAllocation` and `Papers.arxiv_2012_06961.prop_uppernew2`) via Fenchel–Rockafellar duality (`PaperLib.Analysis.Convex.FenchelRockafellar`) and the differentiable KKT specialization (`Papers.arxiv_2012_06961.isOptimalAllocation_of_argmax_differentiableAt`).

3. **Horizon-regime condition `W_T ≤ T` in minimax lower bounds Theorem `\ref{newlowertheorem}` and Theorem `\ref{lowertheorem}` (`Online_Stochastic_Optimization_with_Wasserstein_Based_Non-stationarity.tex:586-589, 756-759`, `arXiv:2012.06961`):**
   Under Assumption `\ref{assume}` (`|f(x; θ)| ≤ 1`), every trajectory has offline optimum and policy reward in `[-T, T]`, so `worstCaseRegret ≤ 2T` unconditionally (`Papers.arxiv_2012_06961.worstCaseRegret_le_two_mul`). When `W_T` exceeds `(2T + 1) / C` for a given constant `C > 0`, `worstCaseRegret < C · max(√T, W_T)` (`Papers.arxiv_2012_06961.erratum3_unbounded_WT_counterexample`; note also `wDist ≤ 2` under `AssumptionOne`, so `W_T > 2T` imposes no additional restriction on `P`). Accordingly, we prove both the unconditional `Ω(max(√T, min W_T T))` lower bounds (`Papers.arxiv_2012_06961.thm_newlowertheorem`, `Papers.arxiv_2012_06961.thm_lowertheorem`) and the `Ω(max(√T, W_T))` forms under `W_T ≤ T` (`Papers.arxiv_2012_06961.thm_newlowertheorem_of_le`, `Papers.arxiv_2012_06961.thm_lowertheorem_of_le`).

4. **Tier probability sign transposition in Appendix A proof of Proposition `\ref{prop:infinitesupportlower}` (`Online_Stochastic_Optimization_with_Wasserstein_Based_Non-stationarity.tex:1429`, `arXiv:2012.06961`):**
   For the discrete distribution defined at line 1403 (`P(θ = r_j) = 2^{-(j+1)}` for `j ≥ 1` and `P(θ = 0) = 1/2`), the exact tier probabilities for `k ≥ 2` are `P(A_1) = 1/2 - 2^{-k}`, `P(A_2) = 2^{-(k+1)}`, and `P(A_3) = 1/2 + 2^{-(k+1)}` (where line 1429 transposes the `-` and `+` signs between `P(A_1)` and `P(A_3)`). We prove the exact tier identities in `Papers.arxiv_2012_06961.erratum4_appendixA_tier_probabilities` and complete the full Berry–Esseen proof of `Papers.arxiv_2012_06961.prop_infinitesupportlower`.

5. **Budget-clipped execution of static policies (`Online_Stochastic_Optimization_with_Wasserstein_Based_Non-stationarity.tex:877-886`, `arXiv:2012.06961`):**
   Definition `\ref{def:staticpolicy}` specifies per-period measurable maps `h_t^π : Θ → X` (with optional internal randomization `ω`), which must respect cumulative capacities `c` to be admissible in `expectedRegret`. Matching the paper's proof of Proposition `\ref{prop:staticpolicy}` (lines 1885–1921, which stops once cumulative consumption reaches `⌊3T/4⌋`), `Papers.arxiv_2012_06961.StaticPolicy.toCausalPolicy` executes `π.rule ω t (H t)` whenever remaining capacity `staticRemCap` permits and `0 ∈ X` otherwise, and `Papers.arxiv_2012_06961.prop_staticpolicy` quantifies over all randomized static policies `π` under this canonical budget-clipped execution.

## Source & Attribution

- **Original Work:** Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang, *"Online Stochastic Optimization with Wasserstein Based Non-stationarity"*, [arXiv:2012.06961](https://arxiv.org/abs/2012.06961), `https://arxiv.org/abs/2012.06961`.
- **Copyright & License:** Copyright (c) 2020 the author(s). The original paper and mathematical content are licensed under the Creative Commons Attribution 4.0 International License (`CC-BY-4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties (§5):** This adaptation and the underlying work are provided "as-is" without warranties of any kind, express or implied, to the fullest extent permitted by applicable law (see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification Notice:** This repository contains an AI-generated Lean 4 formalization adapting the definitions, theorem statements, and proofs of `arXiv:2012.06961` into machine-checked Lean 4 code.
- **Non-Endorsement:** Neither the original authors nor any affiliated institutions endorse this formalization.
