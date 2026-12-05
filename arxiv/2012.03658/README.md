# Asymptotic Analysis of Multilevel Best Linear Unbiased Estimators (`arXiv:2012.03658`)

Lean 4 formalization of Daniel Schaden and Elisabeth Ullmann, *Asymptotic Analysis of Multilevel Best Linear Unbiased Estimators* (`arXiv:2012.03658`, `saob_asymptotic_siam_update.tex`).

## Formalization Notes

- **Paper**: Daniel Schaden, Elisabeth Ullmann, *Asymptotic Analysis of Multilevel Best Linear Unbiased Estimators*, `arXiv:2012.03658` (`saob_asymptotic_siam_update.tex`).
- **Explicit asymptotic tolerance cutoff ($\varepsilon \le \varepsilon_0$)**: In Theorem 2.3 and its consequences (Corollaries 3.2–3.5, 3.7–3.8, and 3.10–3.11), the paper states asymptotic complexity bounds in the small-tolerance regime. The formalization makes this convention explicit by taking an arbitrary upper cutoff $\varepsilon \le \varepsilon_0$ (with $0 < \varepsilon_0$), allowing the leading constant $c$ to depend on $\varepsilon_0$. As verified by `not_exists_uniform_complexity_const` in `ComplexityBridge.lean`, no single finite constant can bound the cost uniformly for all $\varepsilon > 0$, because any nonempty sample allocation has positive cost whereas the right-hand side tends to $0$ as $\varepsilon \to \infty$.
- **Explicit coupling-order hypotheses ($q \ge 2$ and $s \ge 2$)**: Corollaries 3.7–3.8 (Richardson extrapolation) and Corollaries 3.10–3.11 (weighted Richardson extrapolation) include the explicit hypotheses $q \ge 2$ and $s \ge 2$, respectively, ensuring positive convergence rates ($\gamma^q > \gamma^1 = 0$, $\gamma^s > 0$) and that the RE difference vectors are supported in the model groups $S^k$.
- **Weighted RE sample-count index and Appendix C proof adjustment**:
  - In Section 3.4, the displayed definition of the weighted RE estimator $\widehat{\mu}^{\mathrm{RE}, s}_{v^{L, t}}$ writes $\frac{1}{m_\ell} \sum_{i = 1}^{m_\ell} Z_\ell(\omega^k_i)$, where the sample-count subscript should match the group index $k$ ($m_k$) as in Eq. (2.6) and Section 3.3; the formalization uses the group sample count $m_k$.
  - In the Appendix C proof of Lemma 3.9, the shift identity $D^{L - t} v^{t, t} = \sum_{k = 1}^t d_k v^{L - t + k, s}$ starts at $k = 1$, whereas $D v^{k, s} = v^{k + 1, s}$ from Eq. (3.6) holds for $k \ge \max(s - 1, 1)$. In `RichardsonEstimates.lean`, the span expansion is indexed starting from $r = \max(s - 1, 1)$, completing the proof of the unchanged statement of Lemma 3.9.
- **Normal-equation feasibility (`IsFeasibleBLUE`)**: Where Sections 2.1–2.2 write $\Psi(m)^{-1}$ assuming $\Psi(m)$ is nonsingular, the formalization generalizes this to normal-equation feasibility `IsFeasibleBLUE` (existence of a vector solving $\Psi(m) x = \alpha$), together with solution-independence theorems showing that the resulting BLUE coefficients and variance do not depend on the chosen solution.

## Source & Attribution

- **Title**: *Asymptotic Analysis of Multilevel Best Linear Unbiased Estimators*
- **Author(s)**: Daniel Schaden, Elisabeth Ullmann
- **Copyright**: Copyright © 2020 Daniel Schaden, Elisabeth Ullmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03658 (`arXiv:2012.03658`); arXiv math.ST (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem and lemma is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2012_03658`.
- All declarations build directly on canonical `Mathlib` and `PaperLib` (`PaperLib.Probability.MonteCarlo.Multilevel.Basic`, `PaperLib.Probability.MonteCarlo.Multilevel.Allocation`) carriers.
- Numerical floating-point plots and PDE solver timings in Sections 4--5 are outside theorem scope; all mathematical derivations, rate formulas (Section 4.1, Table 2), Gaussian toy-model constructions (Section 5), and ACV-MF algebraic identities (Section 6) are formalized.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2012_03658.lean`](Papers/arxiv_2012_03658/) | Root export importing all nine formalization modules |
| [`BLUEModel.lean`](Papers/arxiv_2012_03658/BLUEModel.lean) | Model mean/covariance, model groups, restriction/prolongation matrices $R^k, P^k, C^k$, normal-equation operators $\Psi(m), y(m)$, product `SampleSpace`, `sampleMeasure`, `linearGroupEstimator`, and general sample-varying linear estimators |
| [`RichardsonDefs.lean`](Papers/arxiv_2012_03658/RichardsonDefs.lean) | Down-shift matrix, Richardson extrapolation vectors $v^{k, q}$, model groups $S^k$, $q = 2$ MLMC coincidence, and pathwise $L^2$ asymptotic expansion (`HasPathwiseExpansion`, Assumption 1) |
| [`ComplexityRates.lean`](Papers/arxiv_2012_03658/ComplexityRates.lean) | Giles multilevel complexity rate $\phi(\varepsilon)$, geometric series bounds, optimal level $L(\varepsilon)$, and MLMC sample allocation MSE and cost bounds |
| [`ContinuousAllocation.lean`](Papers/arxiv_2012_03658/ContinuousAllocation.lean) | Continuous sample allocation variance, closed-form minimizer $m^*(p)$, uniqueness, cost-variance equivalence, and KKT optimality conditions (Lemma 2.2) |
| [`SAOBOptimality.lean`](Papers/arxiv_2012_03658/SAOBOptimality.lean) | Multilevel BLUE normal equations, Gauss--Markov minimality, SAOB / $\mathrm{SAOB}, q$ existence, variance minimality (Theorem 2.1), complexity comparison (Theorem 3.1, Remark 1), and non-vacuity witnesses |
| [`RichardsonEstimates.lean`](Papers/arxiv_2012_03658/RichardsonEstimates.lean) | Shifted expansion identity (Appendix B), RE bias/variance/cost estimates (Lemma 3.6), RE difference basis (Section 3.4, Eq. (3.10)), weighted RE coefficients $a_k$, uniform boundedness, and weighted RE bounds (Lemma 3.9, Appendix C) |
| [`ComplexityBridge.lean`](Papers/arxiv_2012_03658/ComplexityBridge.lean) | Asymptotic complexity rate theorem for linear unbiased estimators (Theorem 2.3), non-existence of a uniform constant over all $\varepsilon > 0$ (`not_exists_uniform_complexity_const`), and Section 4 rate witnesses |
| [`EstimatorBounds.lean`](Papers/arxiv_2012_03658/EstimatorBounds.lean) | Asymptotic cost bounds and SAOB comparisons for Monte Carlo (Corollaries 3.2--3.3), MLMC (Corollaries 3.4--3.5), Richardson extrapolation (Corollaries 3.7--3.8), weighted Richardson extrapolation (Corollaries 3.10--3.11), and Section 4.1 (Table 2) elliptic PDE rates |
| [`AcademicAndACV.lean`](Papers/arxiv_2012_03658/AcademicAndACV.lean) | Section 5 Gaussian pathwise-expansion model, relative coefficient/variance errors, and Section 6 ACV-MF equivalence, sign equality, and RE checkerboard sign obstruction |

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2012.03658`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2 (Problem formulation) | `modelMean`, `modelCovMatrix`, `posSemidef_modelCovMatrix`, `variance_linearComb_eq_dotProduct_mulVec` | `BLUEModel.lean` |
| Section 2.1, Eq. (2.3) (Multilevel BLUE) | `AllModelGroups`, `allModelGroup`, `restrictionMatrix`, `prolongationMatrix`, `groupCovMatrix`, `psiMatrix`, `normalEqRHS` | `BLUEModel.lean` |
| Section 2.2, Theorem 2.1 (SAOB variance minimality) | `blueEstimator`, `IsBLUENormalSol`, `isBLUENormalSol_exists`, `IsSAOBAllocation`, `exists_isSAOBAllocation`, `saob_variance_minimal`, `saob_variance_minimal_generalSample`, `saob_variance_minimal_allModelGroups` | `SAOBOptimality.lean` |
| Section 2.3, Lemma 2.2 (Optimal sample allocation) | `continuousSampleVariance`, `optContinuousSamples`, `optContinuousSamples_satisfies_KKT`, `continuousSampleVariance_optContinuousSamples_le`, `eq_optContinuousSamples_of_continuousSampleVariance_eq`, `continuousSampleVariance_optContinuousSamples_eq_sq_iff` | `ContinuousAllocation.lean` |
| Section 2.3, Theorem 2.3 (Asymptotic cost of linear unbiased estimators) | `multilevelComplexityRate`, `saob_linearUnbiased_complexity_rates_of_constants`, `saob_linearUnbiased_complexity_rates`, `not_exists_uniform_complexity_const` | `ComplexityRates.lean`, `ComplexityBridge.lean` |
| Section 3, Theorem 3.1 and Remark 1 (Complexity bound for $\mathrm{SAOB}$ / $\mathrm{SAOB}, q$) | `saob_complexity_optimal`, `saob_complexity_optimal_generalSample`, `saob_complexity_optimal_allModelGroups` | `SAOBOptimality.lean` |
| Section 3.1, Corollaries 3.2--3.3 (MC complexity and SAOB upper bound) | `mcGroup`, `mcCoeff`, `mc_complexity_rates`, `saob_bound_mc` | `EstimatorBounds.lean` |
| Section 3.2, Corollaries 3.4--3.5 (MLMC complexity and SAOB upper bound) | `mlmcGroup`, `mlmcGroup_eq_pair`, `mlmcCoeff`, `mlmcCoeff_eq_single`, `mlmc_complexity_rates`, `saob_bound_mlmc` | `EstimatorBounds.lean` |
| Section 3.3, Assumption 1, Eqs. (3.4)--(3.8), Appendix B (Pathwise expansion and RE vectors) | `reVector`, `reModelGroup`, `HasPathwiseExpansion`, `HasPathwiseExpansion.of_le`, `reVector_shifted_expansion` | `RichardsonDefs.lean`, `RichardsonEstimates.lean` |
| Section 3.3, Lemma 3.6 and Corollaries 3.7--3.8 (RE estimates, complexity, and SAOB upper bound) | `reVector_bias_variance_cost`, `reVector_sub_dotProduct_mulVec_le`, `re_complexity_rates_of_estimates`, `re_complexity_rates`, `saob_bound_re` | `RichardsonEstimates.lean`, `EstimatorBounds.lean` |
| Section 3.4, Eq. (3.10), Lemma 3.9, Appendix C, Corollaries 3.10--3.11 (Weighted RE basis, bounds, complexity, and SAOB upper bound) | `reDiffBasis`, `weightedRECoeff`, `reVector_eq_sum_weightedRECoeff`, `weightedRECoeff_bounded`, `weightedRE_bias_variance_cost`, `weightedRE_sub_dotProduct_mulVec_le`, `weighted_re_complexity_rates_of_estimates`, `weighted_re_complexity_rates`, `saob_bound_weighted_re` | `RichardsonEstimates.lean`, `EstimatorBounds.lean` |
| Section 4.1, Table 2 (Elliptic PDE complexity rates) | `exists_elliptic_complexity_cost_two`, `exists_elliptic_complexity_cost_four`, `exists_elliptic_complexity_cost_six`, `exists_elliptic_mc_complexity_witness`, `table_elliptic_rate_mc_L`, `table_elliptic_rate_mlmc_L`, `table_elliptic_rate_saob_L_high`, `table_elliptic_rate_mc_re`, `table_elliptic_rate_wre2_re`, `table_elliptic_rate_re3_re`, `elliptic_saob_complexity_cost_two`, `elliptic_saob_complexity_cost_six` | `ComplexityBridge.lean`, `EstimatorBounds.lean` |
| Section 5 (Academic Gaussian model, coefficient and relative-variance error metrics) | `stdGaussianSeqMeasure`, `academicToyCholesky`, `academicToyZ`, `academicToyModel`, `academicToyCost`, `academicToyGamma`, `academicToyExpansion_hasPathwiseExpansion`, `posDef_modelCovMatrix_academicToyModel`, `saobCoefficientError`, `saobRelativeVarianceError` | `AcademicAndACV.lean` |
| Section 6 (ACV-MF estimator, alternating sign identity, and checkerboard sign obstruction) | `acvmfGroup`, `acvmfCoeff`, `acvmfEstimator`, `acvmfEstimator_eq_classical_form`, `integral_acvmfEstimator`, `acvmf_sign_equality`, `reVector_checkerboard_sign_obstruction` | `AcademicAndACV.lean` |
