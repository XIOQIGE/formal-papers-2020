# Suboptimality of Constrained Least Squares and Improvements via Non-Linear Predictors (`arXiv:2009.09304v2`)

Lean 4 formalization of Tomas Vaškevičius and Nikita Zhivotovskiy, *Suboptimality of constrained least squares and improvements via non-linear predictors*, `arXiv:2009.09304v2` (preprint 2020, revised 2021; published in *Bernoulli* 29(1), 473–495, 2023).

## Formalization Notes

**Paper**: Tomas Vaškevičius and Nikita Zhivotovskiy, *Suboptimality of constrained least squares and improvements via non-linear predictors*, `arXiv:2009.09304v2` (preprint submitted 2020-09-19, revised 2021-03-07; published in *Bernoulli* 29(1), 473–495, 2023; DOI: `10.3150/22-bej1465`).

All main results and proofs of `arXiv:2009.09304v2` hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). During formalization against the compiled LaTeX source (`main.tex`, using compiled counters under `showonlyrefs`), we recorded three minor boundary and parameter discrepancies where the literal formula as written fails on a non-degenerate probability law satisfying all standing assumptions of the paper; in each case, both a concrete counterexample on `EuclideanSpace ℝ (Fin d) × ℝ` and the sharp amended statement are proved in `Papers/arxiv_2009_09304/`.

---

### 1. Boundary Case $\min\{n, d\} = 1$ in Theorem 2.1 (Equation (10))

- **Source location**: `main.tex`, Section 2.1, lines 316–325 (Theorem 2.1, Equation (10)), and Section 4.1, lines 751–822 (*Quadratic term*).
- **Note**: Theorem 2.1 quantifies over all $n, d, b, r > 0$ and writes the low-noise complexity term in Equation (10) as $\frac{r^2 b^2 \log(\min\{n, d\})}{n}$. In the proof (Section 4.1, *Quadratic term*, lines 751–822), Oliveira's rank-one concentration bound produces an exponent proportional to $2 \log(\min\{n, d\}) + 2 \log 2 + \log(1/\delta) = 2 \log(2 \min\{n, d\}) + \log(1/\delta)$, and the additive $2 \log 2$ constant is absorbed into $c_1 \log(\min\{n, d\})$. That absorption holds whenever $\min\{n, d\} \ge 2$, whereas whenever $\min\{n, d\} = 1$ (for instance, in dimension $d = 1$ for any sample size $n \ge 1$, or at $n = 1$ for any $d \ge 1$), $\log(\min\{n, d\}) = \log 1 = 0$ in real analysis.
- **Counterexample under standing assumptions**: For any $n, d \ge 1$ with $\min\{n, d\} = 1$, any $b, r > 0$, and any constant $c > 0$, let $P$ be the noiseless bounded distribution placing mass $1/2$ at $(r e_0, r b)$ and mass $1/2$ at $(0, 0)$. Then $\|X\| \le r$ and $|Y| \le r b$ almost surely, $\omega^*_b = b e_0$ achieves $R(\omega^*_b) = 0$ with residual $\xi \equiv 0$, and the multiplier term vanishes identically. Consequently, the right-hand side of Equation (10) equals $\inf_{\lambda > 0} c \lambda r^2 b^2 / n = 0$, whereas the Borel-measurable minimum-norm constrained least squares estimator outputs $0$ on the all-zero sample event (which has probability $2^{-n}$) and incurs expected excess risk at least $2^{-(n+1)} r^2 b^2 > 0$. This is formalized in:
  - `Papers.arxiv_2009_09304.exists_counterexample_thm_main_at_min_eq_one` (`Papers/arxiv_2009_09304/ConstrainedERMUpperBound.lean`)
  - `Papers.arxiv_2009_09304.not_thm_main_at_min_eq_one` and `Papers.arxiv_2009_09304.not_thm_main_dim_one` (`Papers/arxiv_2009_09304/ConstrainedERMUpperBound.lean`)
- **Formalization**: Retaining $\log(2 \min\{n, d\})$ yields a valid bound for all $n, d \ge 1$ (`Papers.arxiv_2009_09304.thm_main_repaired`, `Papers.arxiv_2009_09304.IsIIDSample.thm_main_repaired`), and the literal $\log(\min\{n, d\})$ formula holds for all $\min\{n, d\} \ge 2$ (`Papers.arxiv_2009_09304.thm_main_of_two_le_min`, `Papers.arxiv_2009_09304.IsIIDSample.thm_main_of_two_le_min`).

---

### 2. Boundary Case $n = 1$ in Example 2.7

- **Source location**: `main.tex`, Section 2.4, lines 488–498 (Example 2.7).
- **Note**: Example 2.7 states that under $\|\xi\|_{\psi_2} \lesssim \|\xi\|_{L_2}$, standard sub-Gaussian maximum inequalities give $\|\max_i \xi_i\|_{L_2}^2 \lesssim R(\omega^*_b) \log n$ and hence $\frac{\mathbb{E}[\xi^2 X^{\mathsf{T}} \widehat{\Sigma}_\lambda^{-1} X]}{n} \lesssim \frac{d R(\omega^*_b) \log n}{n}$, without restricting to $n \ge 2$. At $n = 1$, $\log 1 = 0$, so the right-hand side vanishes for every constant $C \in \mathbb{R}$.
- **Counterexample under standing assumptions**: Taking $d = 1$, $n = 1$, $b = r = m = \lambda = 1$, $X = e_0$ almost surely, and $Y \in \{+1, -1\}$ with probability $1/2$ each yields a bounded law (`IsBoundedRegressionLaw P 1 1`) with $\omega^*_1 = 0$, $R(0) = 1$, $\|\xi\|_{\psi_2} \le 2 \sqrt{R(0)}$, and $\frac{1}{n} \mathbb{E}[\xi^2 X^{\mathsf{T}} \widehat{\Sigma}_1^{-1} X] = 1/2 > 0 = C \cdot \frac{1 \cdot R(0) \log 1}{1}$ for every $C \in \mathbb{R}$. This is formalized in:
  - `Papers.arxiv_2009_09304.not_subgaussian_multiplier_log_at_one` (`Papers/arxiv_2009_09304/MultiplierBounds.lean`)
- **Formalization**: Pisier's Orlicz $\psi_2$ maximal inequality gives $\log(2 n)$ for all $n \ge 1$ (`Papers.arxiv_2009_09304.multiplierTerm_le_of_subgaussian_noise_log_two_mul`), and the literal $\log n$ bound holds for all $n \ge 2$ (`Papers.arxiv_2009_09304.multiplierTerm_le_of_subgaussian_noise`).

---

### 3. Exponent of $b$ and Regime Condition in the Online-to-Batch VAW Bound (Equation (17))

- **Source location**: `main.tex`, Section 3.1, lines 585–589 (Equation (17)).
- **Note**: Section 3.1 writes $\lambda^* = \frac{d m^2}{b}$ for the regularization parameter of the online-to-batch Vovk–Azoury–Warmuth (VAW) estimator $\widetilde{f}^{\mathrm{VAW}}_{\lambda^*}$ in order to obtain Equation (17):
  \[
    \mathbb{E} R\bigl(\widetilde{f}^{\mathrm{VAW}}_{\lambda^*}(X)\bigr) - R(\omega^*_b)
    \lesssim \frac{d m^2}{n} \log\!\left(1 + \frac{r^2 b^2 n}{d^2 m^2}\right).
  \]
  In the VAW cumulative regret bound $\frac{\lambda \|\omega\|^2}{n} + \frac{d m^2}{n} \log\bigl(1 + \frac{r^2 n}{\lambda d}\bigr)$ over $\|\omega\| \le b$, balancing $\frac{\lambda b^2}{n}$ against $\frac{d m^2}{n}$ (and matching $\frac{r^2 n}{\lambda^* d} = \frac{r^2 b^2 n}{d^2 m^2}$ inside the logarithm) requires $\lambda^* = \frac{d m^2}{b^2}$ rather than $\frac{d m^2}{b}$, which yields the additive bound
  \[
    \mathbb{E} R\bigl(\widetilde{f}^{\mathrm{VAW}}_{\lambda^*}(X)\bigr) - R(\omega^*_b)
    \le \frac{d m^2}{n} \left(1 + \log\!\left(1 + \frac{r^2 b^2 n}{d^2 m^2}\right)\right).
  \]
  Absorbing the leading additive $1$ into the pure multiplicative logarithmic form of Equation (17) further requires a non-vanishing argument inside the logarithm, such as the regime condition $d^2 m^2 \le r^2 b^2 n$ (so $\log(1 + r^2 b^2 n / (d^2 m^2)) \ge \log 2$). Without such a regime guard, even at $\lambda^* = \frac{d m^2}{b^2}$, taking $d = n = b = m = 1$ and $P = \delta_{(r e_0, 1)}$ gives $\omega^*_1 = e_0$, $R(\omega^*_1) = (1 - r)^2$, and $\widetilde{f}^{\mathrm{VAW}}_{\lambda^*}(r e_0) = 0$, so the excess risk equals $1 - (1 - r)^2 = 2r - r^2$ while $\log(1 + r^2) \le r^2$ vanishes quadratically as $r \to 0^+$.
- **Counterexamples under standing assumptions**:
  - For the regret-bound penalty term, at $d = 1, m = 1, r = 1, \|\omega\| = b$, the literal parameter $\lambda = \frac{d m^2}{b} = \frac{1}{b}$ makes the regularization penalty $\frac{\lambda \|\omega\|^2}{n} = \frac{b}{n}$ grow linearly in $b / n$, strictly exceeding $C \frac{1}{n} \log(1 + b^2 n)$ for sufficiently large $b$ (`Papers.arxiv_2009_09304.vaw_naive_lambda_diverges_counterexample`, `Papers/arxiv_2009_09304/OnlineToBatchVAW.lean`).
  - For the actual online-to-batch excess risk at $\lambda = \frac{d m^2}{b}$ on $d = 1$, for every candidate constant $C \in \mathbb{R}$, choosing sufficiently large $n \ge 2$ with $b = 2n$, $r = (2n)^{-1}$, $m = 1$, and the deterministic noiseless bounded law $P = \delta_{(r e_0, 1)}$ satisfying `IsBoundedRegressionLaw P r 1` (with $r b = 1 = m$, $\omega^*_b = b e_0$, and $R(\omega^*_b) = 0$) sets $\lambda = r$, keeping every prefix prediction at most $1/2$. Consequently, the expected excess risk of `avgVawPredictor` stays bounded in $[1/4, 1]$ (in particular $\ge 1/4$), while the Equation (17) right-hand side $C \frac{1}{n} \log(1 + n) = O\bigl(\frac{\log n}{n}\bigr)$ falls strictly below $1/4$ (`Papers.arxiv_2009_09304.not_avgVawPredictor_naive_lambda_bound`, `Papers/arxiv_2009_09304/OnlineToBatchVAW.lean`).
- **Formalization**: Setting $\lambda^* = \frac{d m^2}{b^2}$ (`Papers.arxiv_2009_09304.tunedVawLambda`) proves the unconditional additive bound $\frac{d m^2}{n}\bigl(1 + \log(1 + \frac{r^2 b^2 n}{d^2 m^2})\bigr)$ for all $n, d \ge 1$ and $b, r, m > 0$ (`Papers.arxiv_2009_09304.avgVawPredictor_tuned_excess_risk_le`), and under the regime condition $d^2 m^2 \le r^2 b^2 n$ establishes the pure multiplicative logarithmic bound of Equation (17) with explicit constant $1 + (\log 2)^{-1}$ (`Papers.arxiv_2009_09304.avgVawPredictor_tuned_excess_risk_le_mul_log`).

## Source & Attribution

- **Title**: *Suboptimality of constrained least squares and improvements via non-linear predictors*
- **Author(s)**: Tomas Vaškevičius, Nikita Zhivotovskiy
- **Copyright**: Copyright © 2020–2023 Tomas Vaškevičius, Nikita Zhivotovskiy (retained by the original authors under CC BY 4.0; arXiv preprint 2020, revised 2021; *Bernoulli* publication 2023).
- **Source**: https://arxiv.org/abs/2009.09304 (`arXiv:2009.09304v2`, submitted 2020-09-19, updated 2021-03-07); DOI: https://doi.org/10.3150/22-bej1465; *Bernoulli* 29(1), 473–495 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, example, lemma, proposition, theorem, and appendix proof in `arXiv:2009.09304v2` is formalized and proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external literature axioms (`megatheorem`s) and zero open-conjecture hypotheses.

All paper-specific declarations live inside `namespace Papers.arxiv_2009_09304` on Mathlib's `EuclideanSpace ℝ (Fin d)` and `MeasureTheory.Measure` probability carriers. Three minor boundary and parameter discrepancies identified in `arXiv:2009.09304v2` (at $\min\{n, d\} = 1$ in Theorem 2.1 / Equation (10), $n = 1$ in Example 2.7, and $\lambda^* = d m^2 / b$ versus $d m^2 / b^2$ with the regime condition $d^2 m^2 \le r^2 b^2 n$ in Section 3.1 / Equation (17)) are documented in `## Formalization Notes` alongside both compiling counterexamples under all standing assumptions and the sharp amended theorems.

## Module & Theorem Map

### Paper Modules (`Papers/arxiv_2009_09304/`)

| Module | Source Coverage | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §1.3 (Notation), §4.1 (Bernstein condition & excess-loss split) | `ballConstraint`, `risk`, `predictorRisk`, `constrainedMinRisk`, `unconstrainedMinRisk`, `IsCovariateBounded`, `IsResponseBounded`, `HasSquareIntegrableResponse`, `IsBoundedRegressionLaw`, `IsOptimalPredictor`, `noiseFunc`, `risk_sub_ge_l2_sq`, `IsConstrainedERM`, `empExcessLoss_eq_add` |
| `EstimatorDefs.lean` | §1.3, §2.1–2.2, §2.4 (slow rate), §3.1, §4.2, App. E | `outerProd`, `unnormRegGram`, `regSampleMoment`, `ridgeEstimator`, `unconstrainedSampleERM`, `minNormSampleERM`, `vawPredictor`, `sampleLeverage`, `modifiedVawPredictor`, `empiricalLeverage`, `multiplierTerm`, `trace_inv_regSampleMoment_mul_zero_le`, `iInf_multiplierTerm_add_le_slowRate` |
| `ConstrainedERMLocalization.lean` | §4.1 (Localization & quadratic fixed point) | `exists_measurable_isConstrainedERM`, `locBall`, `locQuadSup`, `locMultSup`, `quadFixedPoint`, `multFixedPoint`, `risk_sub_le_three_max_fixedPoint_sq`, `integral_quadFixedPoint_sq_le` |
| `ConstrainedERMUpperBound.lean` | §2.1 (Theorem 2.1, Equation (10)), §2.4, §4.1 (Multiplier fixed point) | `integral_multFixedPoint_sq_le`, `thm_main_repaired`, `IsIIDSample.thm_main_repaired`, `thm_main_of_two_le_min`, `IsIIDSample.thm_main_of_two_le_min`, `thm_main_slowRate`, `thm_main_fastRate_of_noise_sq_le`, `not_thm_main_at_min_eq_one` |
| `RidgeAndForsterWarmuth.lean` | §2.2 (Theorem 2.2), App. A | `inv_unnormRegGram_removeNth`, `loo_ridge_sq_residual_sub_eq`, `empiricalLeverage_le_inv_one_add`, `ridge_fitting_term_le`, `ridgeEstimator_excess_risk_le_fourteen`, `IsIIDSample.ridgeEstimator_excess_risk_le` |
| `CouponCollectorLowerBound.lean` | §2.3 (Proposition 2.3), App. B | `pow_le_two_mul_card_missingCouponFinset`, `couponBasisLaw`, `couponERMEstimator`, `prop_lowerbound`, `prop_lowerbound_of_isIIDSample`, `zero_erm_excess_risk_eq_zero` |
| `MultiplierBounds.lean` | §2.4 (Examples 2.4–2.7, Equation (15)) | `popSecondMoment`, `effectiveDim`, `integral_sum_empiricalLeverage_le_effectiveDim`, `multiplierTerm_le_effectiveDim_of_indepFun_noise`, `multiplierTerm_le_eLpNorm_top_mul_effectiveDim`, `multiplierTerm_le_dim_mul_expect_max_noise_sq`, `multiplierTerm_le_of_subgaussian_noise_log_two_mul`, `multiplierTerm_le_of_subgaussian_noise`, `not_subgaussian_multiplier_log_at_one` |
| `L4L2AndSeparation.lean` | §1 (Unnumbered Theorem, Equations (4)–(5)), §2.4 (Proposition 2.8), App. C | `integral_quadForm_inv_popSecondMoment_sq_le`, `multiplierTerm_le_of_l4_l2`, `ridgeEstimator_excess_risk_le_of_l4_l2`, `constrainedERM_excess_risk_le_of_l4_l2`, `l4_l2_multiplier_nonvacuity_fin2`, `proper_vs_improper_separation`, `exists_head_to_head_erm_vs_vaw_gap` |
| `SparseGram.lean` | §3 (Equation (16)), §4.2 (Equations (32)–(34)), App. D.3 | `badDistMeasure`, `ae_badDistMeasure_norm_le_one`, `sparseIndexSet`, `sparseGramMatrix`, `countsVec`, `centeredCountsVec`, `sparseGramMatrix_mulVec_allOnesVec`, `inner_centeredCountsVec_allOnesVec`, `sparseUnitExpectedGram`, `perpProjMatrix` |
| `SpectralPerturbation.lean` | App. D.3 (Deterministic inverse quadratic forms) | `eigenvalues₀_le_lambdaMax_perpProj`, `zeta_inv_quadratic_ge_of_spectral_events`, `allOnes_inv_quadratic_le_of_spectral_events`, `allOnes_inv_sq_quadratic_le_of_spectral_events` |
| `SuboptimalityConcentration.lean` | §4.2 (Lemma 4.3), App. D.3 | `QuadraticFormsGoodEvent`, `bounds_on_quadratic_forms_pi`, `bounds_on_quadratic_forms_covariates`, `bounds_on_quadratic_forms`, `exists_quadraticFormsGoodEvent_256` |
| `SuboptimalityLowerBound.lean` | §3 (Theorem 3.1), §4.2 (Lemmas 4.1–4.2, Equation (35)), App. D.1–D.2 | `isBoundedRegressionLaw_badDistMeasure`, `badDistOptimalPredictor`, `isOptimalPredictor_badDistMeasure_iff`, `badDist_excess_risk_lower_bound`, `erm_expressions_identities`, `erm_suboptimality_lower_bound_pi`, `erm_suboptimality_lower_bound_iid`, `exists_bounded_law_erm_suboptimality_gap`, `erm_suboptimality_nonvacuity_256` |
| `ForsterWarmuthAndVAW.lean` | §3.1 (Equation (18), Unnumbered Forster–Warmuth Theorem, Equation (19)), App. E | `modifiedVawPredictor_removeNth_apply`, `sum_pinvLeverage_eq_rank`, `sum_pinvLeverage_le_dim`, `modifiedVawPredictor_excess_erisk_le`, `modifiedVawPredictor_excess_extUnconstrainedMinRisk_le`, `IsIIDSample.modifiedVawPredictor_excess_extUnconstrainedMinRisk_le` |
| `OnlineToBatchVAW.lean` | §3.1 (Equation (17), VAW regret & online-to-batch) | `vaw_regret_le`, `avgVawPredictor`, `tunedVawLambda`, `avgVawPredictor_excess_risk_le`, `avgVawPredictor_tuned_excess_risk_le`, `avgVawPredictor_tuned_excess_risk_le_mul_log`, `not_avgVawPredictor_naive_lambda_bound`, `vaw_naive_lambda_diverges_counterexample` |

### Reusable `PaperLib` Infrastructure (`PaperLib/Probability/PacBayes/`)

General, paper-independent PAC-Bayes and random-quadratic-form concentration results proved under standard Lean axioms in `namespace ProbabilityTheory`:

- `PaperLib.Probability.PacBayes.RankOneRademacher` & `PaperLib.Probability.PacBayes.RankOneQuadratic`: Oliveira's rank-aware (`min n d`) concentration inequality for empirical averages of bounded rank-one positive-semidefinite quadratic forms on `EuclideanSpace ℝ (Fin d)` via ghost-sample Chebyshev symmetrization, isometric `min(2n, d)` subspace compression, and downward induction (`oliveira_rankOne_quadratic_tail`, `oliveira_rankOne_quadratic_highProb`, `integral_empiricalQuadDiscrepancy_le`).
- `PaperLib.Probability.PacBayes.CovarianceLowerTail`: Oliveira's uniform one-sided lower-tail inequality for sample covariance quadratic forms under marginal $L_4$–$L_2$ hypercontractivity via Gaussian PAC-Bayes variational smoothing on symmetrized truncated directional squares (`oliveira_sampleCov_lower_tail_pi`, `oliveira_sampleCov_lower_tail`, `exists_fin_two_spiky_lowerTail_counterexample`).
