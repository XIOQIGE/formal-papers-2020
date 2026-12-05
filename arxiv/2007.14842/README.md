# Formalization of `arXiv:2007.14842v1`

Lean 4 formalization of Pavlina K. Jordanova and Milan Stehlík, *"Distribution sensitive estimators of the index of regular variation based on ratios of order statistics"* (`arXiv:2007.14842v1`, submitted 2020-07-29; 20th International Conference - AMiTaNS '20, June 24–29, 2020, Albena, Bulgaria, DOI `10.1063/5.0033940`).

## Source & Attribution

- **Title**: *Distribution sensitive estimators of the index of regular variation based on ratios of order statistics*
- **Author(s)**: Pavlina K. Jordanova, Milan Stehlík
- **Copyright**: Copyright © 2020 Pavlina K. Jordanova, Milan Stehlík (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.14842 (`arXiv:2007.14842v1`, submitted 2020-07-29); DOI: https://doi.org/10.1063/5.0033940; 20th International Conference - AMiTaNS '20, June 24-29, 2020, Albena, Bulgaria
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, estimator, distributional identity, and theorem (Theorems 1–6, asymptotic confidence-interval coverage, and regular-variation tail identities) in `arXiv_AMITANS_2020_April.tex` (`arXiv:2007.14842v1`) is formalized in Lean 4 and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- The empirical Monte Carlo simulation plots (Figures 1–3) are numerical illustrations rather than mathematical theorem statements and are outside the formal theorem scope.
- One display-equation typographical discrepancy in equation `(9)` (line 126) is documented with a compiling counterexample and corrected statement in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2007_14842/Defs.lean`](Papers/arxiv_2007_14842/Defs.lean): real harmonic numbers (`harmonicNumber`, bridged to `PaperLib`'s `Harmonic.genHarmonic`), `EReal`-valued left-continuous theoretical quantile (`leftContQuantile` on `unitInterval`, bridged to `ProbabilityTheory.erealLowerQuantile` and `Measure.quantile`), empirical quantile (`empiricalQuantile` on `unitInterval`, delegating `(0, 1]` to `ProbabilityTheory.empiricalQuantile`), central order-statistic ratio estimators `(1)`–`(4)` and sample-path versions (bridged to `empiricalQuantile`), scale-invariance lemmas, the Hill-horror measure `hillHorrorMeasure`, and extreme-quantile estimators.
- [`Papers/arxiv_2007_14842/Distributions.lean`](Papers/arxiv_2007_14842/Distributions.lean): right-tail survival ratio limit (`tendsto_one_sub_cdf_div_of_hasRegularlyVaryingTail`), cumulative distribution functions, strict monotonicity, closed-form quantile functions (`quantile`, `leftContQuantile`), central log-quantile ratios, probability-integral-transform representations, and regular variation (`MeasureTheory.Measure.HasRegularlyVaryingTail`) for canonical `TauCeti.Probability.logLogisticMeasure`, `ProbabilityTheory.frechetMeasure`, and `hillHorrorMeasure`.
- [`Papers/arxiv_2007_14842/OrderStatLaws.lean`](Papers/arxiv_2007_14842/OrderStatLaws.lean): strong consistency of central sample order statistics (`tendsto_orderStatistic_ae`) and empirical quantiles (`tendsto_empiricalQuantile_ae`, `tendsto_coe_empiricalQuantile_ae_leftContQuantile`) via Glivenko–Cantelli uniform convergence, upper-tail empirical quantile plateau (`empiricalQuantile_one_sub_eq_sampleSize_max`), almost-sure convergence (`tendsto_logOrderStatRatio_ae`), and equation `(7)` convergence in probability (`tendstoInMeasure_logOrderStatRatio`) of central log-order-statistic ratios.
- [`Papers/arxiv_2007_14842/BivariateDensity.lean`](Papers/arxiv_2007_14842/BivariateDensity.lean): joint Lebesgue density of bivariate central uniform order statistics `(U_{(i, n)}, U_{(is, n)})` and quantile-transform integration formula.
- [`Papers/arxiv_2007_14842/UniformLogOrderStat.lean`](Papers/arxiv_2007_14842/UniformLogOrderStat.lean): integrability and exact harmonic-number expectations of `-log U_{(r, n)}` and `-log (1 - U_{(r, n)})`.
- [`Papers/arxiv_2007_14842/LogLogisticDensity.lean`](Papers/arxiv_2007_14842/LogLogisticDensity.lean): Theorem 1 (finite-sample improper-integral and `Real.ordinaryHypergeometricPfaff` `{}_2F_1` Gauss hypergeometric Lebesgue density of `α * Q_{i,s}^{LL*}` under `TauCeti.Probability.logLogisticMeasure 1 α`).
- [`Papers/arxiv_2007_14842/LogLogisticConsistency.lean`](Papers/arxiv_2007_14842/LogLogisticConsistency.lean): Theorem 2(i)–(iv) (exact unbiasedness, asymptotic unbiasedness, and strong consistency of `Q_{i,s}^{LL}` and `Q_{i,s}^{LL*}`), equation `(8)` (`tendstoInMeasure_logLogistic_logOrderStatRatio`), weak consistency (`tendstoInMeasure_logLogisticLogRatioStat`), Theorem 3(i)–(ii) (strong consistency of Log-Logistic extreme-quantile estimators), and `exists_logLogistic_iid_sample`.
- [`Papers/arxiv_2007_14842/LogLogisticGammaRatio.lean`](Papers/arxiv_2007_14842/LogLogisticGammaRatio.lean): exact finite-sample distributional identity expressing `α * log(X_{(is, n)} / X_{(i, n)})` as a smooth log-ratio of partial sums of i.i.d. `Gamma(1, 1)` and `Gamma(s - 1, 1)` random vectors.
- [`Papers/arxiv_2007_14842/LogLogisticAsymptotics.lean`](Papers/arxiv_2007_14842/LogLogisticAsymptotics.lean): Theorem 2(v)–(vi) (asymptotic normality of `Q_{i,s}^{LL}` and `Q_{i,s}^{LL*}` via multivariate delta method and Slutsky rescaling), standardized confidence-interval coverage, and the equation `(9)` counterexample (`erratum_ciLL_upper_denom_counterexample`, `exists_erratum_ciLL_upper_denom_counterexample`).
- [`Papers/arxiv_2007_14842/FrechetHillHorror.lean`](Papers/arxiv_2007_14842/FrechetHillHorror.lean): Theorem 4(i)–(ii) (finite-sample Lebesgue density and strong consistency of `Q_{i,s}^{Fr*}` under `ProbabilityTheory.frechetMeasure α`), Theorem 5 (strong consistency of Fréchet extreme-quantile estimators), Theorem 6(i)–(ii) (strong consistency of `Q_{i,s}^{HH*}` and Hill-horror extreme-quantile estimators), and `exists_frechet_iid_sample`, `exists_hillHorror_iid_sample`.

## Main Theorem Correspondence

All public declarations live in `namespace Papers.arxiv_2007_14842`:

| Paper Result (`arXiv_AMITANS_2020_April.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Right-tail regular variation $\bar{F}_X \in RV_{-\alpha}$ (lines 28–30) | `MeasureTheory.Measure.HasRegularlyVaryingTail`, `tendsto_one_sub_cdf_div_of_hasRegularlyVaryingTail`, `hasRegularlyVaryingTail_logLogisticMeasure`, `hasRegularlyVaryingTail_frechetMeasure`, `hasRegularlyVaryingTail_hillHorrorMeasure` |
| Estimators `(1)`–`(4)` & scale invariance (lines 36–41) | `paretoRatioEstimator`, `paretoLogRatioEstimator`, `logLogisticRatioEstimator`, `logLogisticLogRatioEstimator`, `frechetRatioEstimator`, `hillHorrorRatioEstimator`, `lowerOrderStat_eq_empiricalQuantile`, `upperOrderStat_eq_empiricalQuantile`, `logOrderStatRatio_eq_empiricalQuantile`, `*_const_mul` |
| Harmonic numbers $H_{n, m}$, $H_n$ (lines 45–47) | `Harmonic.genHarmonic`, `harmonicNumber`, `genHarmonic_one_eq_harmonicNumber`, `tendsto_harmonicNumber_sub_log` |
| Theoretical & empirical quantile `(5)`, upper tail plateau (lines 49–62, 129) | `leftContQuantile`, `monotone_leftContQuantile`, `leftContQuantile_eq_coe_quantile`, `empiricalQuantile`, `monotone_empiricalQuantile`, `empiricalQuantile_of_nat_mul`, `empiricalQuantile_of_not_nat_mul`, `empiricalQuantile_one_sub_eq_max`, `empiricalQuantile_one_sub_eq_sampleSize_max` |
| Log-Logistic law `(6)` & central quantile ratio (lines 68, 74–75, 91–92) | `TauCeti.Probability.logLogisticMeasure`, `cdf_logLogisticMeasure`, `quantile_logLogisticMeasure`, `leftContQuantile_logLogisticMeasure_*`, `log_quantile_ratio_logLogisticMeasure` |
| **Theorem 1** (unnumbered display, lines 79–87) | `logLogisticScaledStatPDF`, `logLogisticScaledStatHypergeomPDF`, `logLogisticScaledStatPDF_eq_hypergeom`, `map_mul_logLogisticLogRatioStat` |
| **Equation `(7)`** (lines 94–96) | `tendsto_orderStatistic_ae`, `tendsto_empiricalQuantile_ae`, `tendsto_coe_empiricalQuantile_ae_leftContQuantile`, `tendsto_logOrderStatRatio_ae`, `tendstoInMeasure_logOrderStatRatio` |
| **Equation `(8)`** & weak consistency (lines 98–101) | `tendstoInMeasure_logLogistic_logOrderStatRatio`, `tendstoInMeasure_logLogisticLogRatioStat` |
| **Theorem 2(i)** (line 105) | `integrable_logLogisticRatioStat`, `integral_logLogisticRatioStat` |
| **Theorem 2(ii)** (line 106) | `tendsto_logLogisticRatioStat_ae` |
| **Theorem 2(iii)** (line 107) | `integrable_logLogisticLogRatioStat`, `integral_logLogisticLogRatioStat`, `tendsto_integral_logLogisticLogRatioStat` |
| **Theorem 2(iv)** (line 108) | `tendsto_logLogisticLogRatioStat_ae` |
| **Theorem 2(v)** (line 109) | `tendstoInDistribution_logLogisticRatioStat` |
| **Theorem 2(vi)** (lines 110–111) | `tendstoInDistribution_logLogisticLogRatioStat` |
| Standardized pivot & asymptotic CI coverage (lines 117–127, eq. `(9)`) | `tendstoInDistribution_std_logLogisticLogRatioStat`, `tendsto_prob_logLogistic_ci`, `erratum_ciLL_upper_denom_counterexample`, `exists_erratum_ciLL_upper_denom_counterexample` |
| **Theorem 3(i)–(ii)** & eq. `(10)` (lines 130–139) | `logLogisticQuantileEstimator`, `logLogisticStarQuantileEstimator`, `tendsto_logLogisticQuantileEstimator_ae`, `tendsto_logLogisticStarQuantileEstimator_ae` |
| **Theorem 4(i)** (lines 163–165) | `frechetScaledStatPDF`, `leftContQuantile_frechetMeasure_*`, `map_mul_frechetRatioStat` |
| **Theorem 4(ii)** (line 166) | `tendsto_frechetRatioStat_ae` |
| **Theorem 5** & eq. `(11)` (lines 171–178) | `frechetStarQuantileEstimator`, `tendsto_frechetStarQuantileEstimator_ae` |
| **Theorem 6(i)–(ii)** (lines 200–204) | `hillHorrorStarQuantileEstimator`, `leftContQuantile_hillHorrorMeasure_*`, `tendsto_hillHorrorRatioStat_ae`, `tendsto_hillHorrorStarQuantileEstimator_ae` |
| Joint i.i.d. hypothesis non-vacuity witnesses | `exists_logLogistic_iid_sample`, `exists_frechet_iid_sample`, `exists_hillHorror_iid_sample` |

## Formalization Notes

This section records statement discrepancies identified in the compiled LaTeX source `arXiv_AMITANS_2020_April.tex` (`arXiv:2007.14842v1`, submitted 2020-07-29) during Lean 4 formalization.

### 1. Square-Root Denominator in the Upper Endpoint of Display Equation `(9)` (Section 2, line 126)

- **Source location**: `arXiv_AMITANS_2020_April.tex`, Section 2, lines 124–127, display equation `(9)`.
- **Discrepancy**: On line 122, from the standardized asymptotic normality limit
  $$\frac{s\log(s)}{s+1}\sqrt{\frac{2[i(s+1) - 1]}{s-1}}\left(\alpha Q_{i,s}^{LL*} - 1\right) \xrightarrow{d} \theta \sim N(0, 1),$$
  the paper correctly derives the asymptotic $(1 - \alpha_0)$ two-sided confidence interval
  $$\left[\frac{1}{Q_{i,s}^{LL*}} - \frac{z_{1 - \alpha_0/2}(s+1)}{Q_{i,s}^{LL*} s \log(s)}\sqrt{\frac{s - 1}{2[i(s+1) - 1]}},\; \frac{1}{Q_{i,s}^{LL*}} + \frac{z_{1 - \alpha_0/2}(s+1)}{Q_{i,s}^{LL*} s \log(s)}\sqrt{\frac{s - 1}{2[i(s+1) - 1]}}\right],$$
  where both endpoints contain the factor $2$ in the denominator inside the square root. When substituting $Q_{i,s}^{LL*} = \frac{\log(X_{(is, i(s+1)-1)} / X_{(i, i(s+1)-1)})}{2\log(s)}$ to write display equation `(9)` (line 126), the upper endpoint prints $\sqrt{\frac{s - 1}{s[i(s+1) - 1]}}$ (with $s$ in place of $2$ inside the square-root denominator), whereas the lower endpoint keeps $\sqrt{\frac{s - 1}{2[i(s+1) - 1]}}$. For $s > 2$, this shrinks the upper margin by a factor of $\sqrt{2/s}$ and lowers the asymptotic coverage below $1 - \alpha_0$.
- **Compiling counterexample**: In [`Papers/arxiv_2007_14842/LogLogisticAsymptotics.lean`](Papers/arxiv_2007_14842/LogLogisticAsymptotics.lean), `Papers.arxiv_2007_14842.erratum_ciLL_upper_denom_counterexample` (and its concrete product-space instantiation `Papers.arxiv_2007_14842.exists_erratum_ciLL_upper_denom_counterexample`) proves under all standing assumptions of Section 2 (`s = 8 ≥ 2`, `α₀ = 1/2 ∈ (0, 1)`, `α = 1 > 0`, i.i.d. `Log-Logistic(1; 0, 1)` observations) that the asymptotic coverage probability of the printed interval in equation `(9)` converges to
  $$\Phi(z_{3/4} / 2) - \Phi(-z_{3/4}) < \frac{1}{2} = 1 - \alpha_0.$$
- **Corrected formalization**: `Papers.arxiv_2007_14842.tendsto_prob_logLogistic_ci` in [`Papers/arxiv_2007_14842/LogLogisticAsymptotics.lean`](Papers/arxiv_2007_14842/LogLogisticAsymptotics.lean) proves asymptotic $(1 - \alpha_0)$ coverage for the symmetric interval with $2[i(s+1) - 1]$ in both endpoints, matching line 122 of the source.
