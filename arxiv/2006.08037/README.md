# Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian Optimization

## Formalization Notes

The notes below record mathematical and notational discrepancies observed in the compiled TeX source
`neurips_2020.tex` (up to `\end{document}` on line 1294) of
S. Ashwin Renganathan, Jeffrey Larson, and Stefan Wild, *Recursive Two-Step Lookahead Expected
Payoff for Time-Dependent Bayesian Optimization* (`arXiv:2006.08037v1`, submitted 2020-06-14, CC BY
4.0). Where a discrepancy affects a mathematical identity or theorem statement, a formal
counterexample is verified in `Papers/arxiv_2006_08037/ErrataAndExamples.lean` under standard Lean
axioms.

### 1. Matrix-Inverse Derivative Sign and Missing Observation Vector (Eq. 10 and Supplementary Eq. 23)

- **Location**: `arXiv:2006.08037v1`, `neurips_2020.tex`, Section 2, Eq. (10)
  (lines 592–599) and Supplementary Material, Eq. (23) (lines 1186–1190).
- **Compiled text**: After writing
  $g^*(\mathbf{x}_{j+1}, T) = \mathbf{k}_{j+1}^\top \mathbf{K}_{j+1}^{-1} \mathbf{y}_{j+1}$
  (lines 581–583 and 1182–1185), the source writes
  $$\nabla g^*(\mathbf{x}_{j+1}, T) = \frac{\partial \mathbf{k}_{j+1}^\top}{\partial \mathbf{x}_{j+1}} \mathbf{K}_{j+1}^{-1} + \mathbf{k}_{j+1}^\top \mathbf{K}_{j+1}^{-1} \frac{\partial \mathbf{K}_{j+1}}{\partial \mathbf{x}_{j+1}} \mathbf{K}_{j+1}^{-1}.$$
- **Note**: Two issues appear in this display:
  1. The trailing observation vector $\mathbf{y}_{j+1}$ is omitted on the right-hand side (the
     expression as printed is a row vector rather than a scalar derivative for fixed
     $\mathbf{x}_q^*$).
  2. The derivative of a matrix inverse satisfies $\partial(\mathbf{K}^{-1}) = -\mathbf{K}^{-1}
     (\partial \mathbf{K}) \mathbf{K}^{-1}$, so the sign between the two terms is minus rather than
     plus:
     $$\nabla g^*(\mathbf{x}_{j+1}, T) = \frac{\partial \mathbf{k}_{j+1}^\top}{\partial \mathbf{x}_{j+1}} \mathbf{K}_{j+1}^{-1} \mathbf{y}_{j+1} - \mathbf{k}_{j+1}^\top \mathbf{K}_{j+1}^{-1} \frac{\partial \mathbf{K}_{j+1}}{\partial \mathbf{x}_{j+1}} \mathbf{K}_{j+1}^{-1} \mathbf{y}_{j+1}.$$
- **Formalization & Counterexample**:
  - The corrected formula and its equivalence with the Schur-complement derivative are proved in
    `AugmentedMeanGradient.lean` (`hasFDerivAt_augmentedHorizonMean_matrix`,
    `hasDerivAt_augmentedHorizonMean_matrix`, `hasFDerivAt_augmentedHorizonMean_schur`).
  - `ErrataAndExamples.lean` (`erratum_eq10_plusSign_counterexample`) evaluates the concrete
    spatiotemporal GP (`demoKernel`, `demoPts`, `demoObs`, $x_0 = 0$, $x_q = 1$, $t_{\mathrm{next}}
    = 2$, $T = 3$, $y_{\mathrm{next}} = 2$), where the true derivative is $2759 / 4232$ whereas the
    printed plus sign gives $4049 / 4232 \ne 2759 / 4232$.

### 2. Missing Gradient Operator in Monte Carlo Gradient Estimator (Eq. 12)

- **Location**: `arXiv:2006.08037v1`, `neurips_2020.tex`, Section 2, Eq. (12)
  (lines 610–616).
- **Compiled text**: Eq. (12) writes
  $$\nabla \alpha_{2\mathrm{LEY}}(\mathbf{x}_{j+1}) = \mathbb{E}_j\left[\nabla g^*(\mathbf{x}_{j+1}, T)\right] \approx \frac{1}{M} \sum_{i=1}^M g^*(\mathbf{x}_{j+1}, T) \mid y_{j+1}^i$$
  and the following sentence states that Eq. (12) is an unbiased estimator of
  $\nabla \alpha_{2\mathrm{LEY}}$. (Algorithm 2 on lines 644 and 647 correctly averages the
  gradient samples $d\nu^i = \partial \mu_{j+1}^{i*} / \partial \mathbf{x}_{j+1}$.)
- **Note**: The gradient operator $\nabla$ is missing inside the sum on the right-hand side
  of Eq. (12), making the printed right-hand side identical to the value estimator Eq. (9). Its
  expectation equals $\alpha_{2\mathrm{LEY}}(\mathbf{x}_{j+1})$ rather than
  $\nabla \alpha_{2\mathrm{LEY}}(\mathbf{x}_{j+1})$.
- **Formalization & Counterexample**:
  - The intended Monte Carlo gradient estimator (matching Algorithm 2) and its zero bias / $1/M$
    MSE are proved in `MonteCarloGradient.lean` (`mcTwoStepLookaheadGrad`,
    `mcTwoStepLookaheadDeriv`, `estimatorBias_mcTwoStepLookaheadDeriv_eq_zero`,
    `meanSquaredError_mcTwoStepLookaheadDeriv_canonicalStdGaussian`).
  - `ErrataAndExamples.lean` (`erratum_eq12_unbiasedness_counterexample`) shows on the concrete GP
    that for every $M > 0$ the expectation of the Eq. (12) sum is $\alpha_{2\mathrm{LEY}}(0) \ge
    9/41 > 0$, whereas the true derivative $\alpha_{2\mathrm{LEY}}'(0) < 0$.

### 3. Theorem 3.1 (and Supplementary Theorem 5.1) Hypotheses and Candidate-Dependent Predictive Density

- **Location**: `arXiv:2006.08037v1`, `neurips_2020.tex`, Section 3, Theorem 3.1
  (lines 717–735) and Supplementary Material, Theorem 5.1 and Proof of Theorem 3.1
  (lines 1142–1194).
- **Discrepancies**:
  1. **Index typo in integrability bounds ($q_1, q_2$ vs $q_0, q_1$)**: Lines 723–728 and 1148–1153
     introduce dominating functions $q_0, q_1$ for $|g^* p| \le q_0$ and
     $\|\frac{\partial g^*}{\partial \mathbf{x}_{j+1}} p\| \le q_1$, but then require
     $\int_{\mathcal{Y}} q_1 < \infty$ and $\int_{\mathcal{Y}} q_2 < \infty$ (where $q_2$ is
     undefined and $q_0$ is unconstrained). `ErrataAndExamples.lean`
     (`erratum_thm31_indexTypo_counterexample`) constructs a counterexample with $p = \phi_{0,1}$,
     $g^*(x, y) = \exp(y^2/2)$, $q_0 \equiv (2\pi)^{-1/2}$, and $q_1 = q_2 \equiv 0$, satisfying
     every printed hypothesis while $y \mapsto g^*(x, y) p(y)$ is non-integrable.
  2. **Candidate-dependent predictive density $p(y_{j+1} \mid \mathbf{x}_{j+1})$**: In the
     two-step lookahead expectation $\alpha_{2\mathrm{LEY}}(\mathbf{x}_{j+1}) =
     \mathbb{E}_{y_{j+1} \sim \mathcal{N}(\mu_j(\mathbf{x}_{j+1}, t_{j+1}),
     \sigma_{j,\mathrm{obs}}^2(\mathbf{x}_{j+1}, t_{j+1}))}[g^*(\mathbf{x}_{j+1}, T, y_{j+1})]$,
     the Gaussian distribution of $y_{j+1}$ depends on the decision variable $\mathbf{x}_{j+1}$.
     The proof on lines 1161–1174 differentiates $g^*$ inside $\mathbb{E}_n$ as if the density
     $p(y_{j+1})$ were independent of $\mathbf{x}_{j+1}$, omitting the score-function integral
     $\int_{\mathbb{R}} g^*(\mathbf{x}_{j+1}, T, y)\, \nabla_{\mathbf{x}_{j+1}}
     p(y \mid \mathbf{x}_{j+1})\,\mathrm{d}y$ (equivalently, avoiding it requires the
     reparameterization $y_{j+1} = \mu_j(\mathbf{x}_{j+1}, t_{j+1}) +
     \sigma_{j,\mathrm{obs}}(\mathbf{x}_{j+1}, t_{j+1}) z$ with $z \sim \mathcal{N}(0, 1)$, under
     which the pathwise derivative differs from the fixed-$y$ partial derivative).
     `ErrataAndExamples.lean` (`erratum_thm31_scoreTerm_nonzero`) proves on the concrete GP that
     this omitted score-function term is strictly positive at $x_0 = 0$, so the naive fixed-$y$
     integral does not equal $\alpha_{2\mathrm{LEY}}'(0)$.
  3. **Differentiability of the envelope $g^*(\mathbf{x}_{j+1}, T, y) = \max_{\mathbf{x}_q \in
     \mathcal{X}} \mu_{j+1}(\mathbf{x}_q, T \mid \mathbf{x}_{j+1}, y)$**: Lines 1181–1192 treat
     $\mathbf{x}_q^*$ as fixed while differentiating $g^*$ with respect to $\mathbf{x}_{j+1}$,
     which requires an envelope / Danskin argument (unique maximizer almost surely on compact
     $\mathcal{X}$) since the maximizer $\mathbf{x}_q^*$ depends on $(\mathbf{x}_{j+1}, y)$.
- **Formalization**:
  - `EnvelopeGradient.lean` proves the compact-domain Danskin / envelope derivative for unique
    maximizers (`hasFDerivAt_sSup_of_unique_maximizer`, `hasFDerivAt_optimalHorizonPayoff`).
  - `GradientUnbiasedness.lean` proves the corrected reparameterized Theorem 3.1 interchange under
    $z \sim \mathcal{N}(0, 1)$ (`hasFDerivAt_reparamTwoStepLookahead`,
    `hasDerivAt_reparamTwoStepLookahead`).
  - `ScoreFunctionGradient.lean` proves the un-reparameterized derivative including the explicit
    score-function term (`hasDerivAt_twoStepLookaheadPayoff_scoreFunction`,
    `scoreFunctionTerm_eq_sub`).

### 4. Expected Improvement Closed Form ($\Phi$ / $\phi$ Swap, Supplementary Eq. 16)

- **Location**: `arXiv:2006.08037v1`, `neurips_2020.tex`, Supplementary Material, Expected
  Improvement subsection, Eq. (16) (lines 1036–1038), and the preceding derivation in lines
  1014–1031.
- **Compiled text**: Eq. (16) writes
  $$\alpha_{\mathrm{EI}}(\mathbf{x}, t) = \sigma(\mathbf{x}, t) \Phi\left(\frac{\xi - \mu}{\sigma}\right) + (\mu - \xi) \phi\left(\frac{\xi - \mu}{\sigma}\right)$$
  where $\phi$ and $\Phi$ are the standard normal PDF and CDF.
- **Note**: The standard normal PDF $\phi$ and CDF $\Phi$ are swapped, and the argument of
  the CDF should be $(\mu - \xi)/\sigma$ (using $1 - \Phi((\xi - \mu)/\sigma) = \Phi((\mu - \xi)/\sigma)$):
  $$\alpha_{\mathrm{EI}}(\mathbf{x}, t) = (\mu - \xi) \Phi\left(\frac{\mu - \xi}{\sigma}\right) + \sigma \phi\left(\frac{\mu - \xi}{\sigma}\right).$$
  In addition, lines 1014–1031 briefly write the random variable $Y(\mathbf{x}, t)$ in place of the
  posterior mean $\mu(\mathbf{x}, t)$ inside the density and change-of-variables bounds before
  substituting $\mu$ in Eq. (16).
- **Formalization & Counterexample**:
  - The exact closed form for $\mathbb{E}[\max(0, Y - \xi)]$ when $Y \sim \mathcal{N}(\mu, \sigma^2)$
    is proved in `AcquisitionBenchmarks.lean` (`maxExpectedImprovement_eq_closedForm`).
  - `ErrataAndExamples.lean` (`erratum_suppEq16_eiSwap_counterexample`) verifies that at
    $(\mu, \sigma, \xi) = (0, 1, 0)$ the printed Eq. (16) yields $1/2$, whereas the true Expected
    Improvement equals $(2\pi)^{-1/2} \ne 1/2$.

### 5. Minor Notational Typos in Compiled TeX (`arXiv:2006.08037v1`)

- **Three-step lookahead integral indices (Section 2, Eq. 5, lines 525–531)**: The outer integral is
  written over $y_{q-2}$ while the differential at the end of line 529 is $d\mathbf{x}_{q-1}\,
  dy_{q-1}$ (missing the $y_{q-2}$ integration factor and conditioning on $\mathcal{D}_{q-3},
  y_{q-2}$). The formal multi-step lookahead recursion in `LookaheadAcquisition.lean`
  (`multiStepLookaheadValue`, `multiStepLookaheadQ`) uses the consistent dynamic-programming
  indexing over remaining steps.
- **Probability of Improvement denominator (Supplementary Material, Eq. 18, line 1052)**: The
  denominator is printed as $\sigma(\mathbf{x})$ instead of $\sigma(\mathbf{x}, t)$.
  `AcquisitionBenchmarks.lean` (`timeDependentPI`) uses the time-dependent posterior standard
  deviation $\sigma(\mathbf{x}, t)$.
- **Context-dependent quadratic count (Supplementary Material, line 1064)**: The prose introduces
  "three forms" immediately before displaying four quadratic test functions (`Quadratic-a` through
  `Quadratic-d`, lines 1067–1071); all four are formalized in `AcquisitionBenchmarks.lean`.

## Source & Attribution

- **Title**: *Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian Optimization*
- **Author(s)**: S. Ashwin Renganathan, Jeffrey Larson, Stefan Wild
- **Copyright**: Copyright © 2020 S. Ashwin Renganathan, Jeffrey Larson, Stefan Wild (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.08037 (`arXiv:2006.08037v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Source version**: Compiled TeX `neurips_2020.tex` (`arXiv:2006.08037v1`, submitted 2020-06-14; stops at `\end{document}` on line 1294).
- **Axioms**: Every theorem, lemma, and counterexample across all 11 modules is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms.
- **Namespace & carriers**: All declarations live inside `namespace Papers.arxiv_2006_08037`, built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.PosDef`, `ProbabilityTheory.gaussianReal`, `MeasureTheory.integral`, `ProbabilityTheory.variance`, `ProbabilityTheory.estimatorBias`, `ProbabilityTheory.meanSquaredError`, `PaperLib.Probability.MonteCarlo.Multilevel.Basic`, `PaperLib.Statistics.Bayesian.ExpectedImprovement`, `PaperLib.Statistics.Bayesian.OrdinaryKriging`, `PaperLib.Statistics.Bayesian.UniversalKriging`).
- **Joint intended-domain non-vacuity**: `ConcreteGPModel.lean` (`demoGP_joint_main_theorems`) instantiates the reparameterization gradient interchange theorem, the score-function decomposition theorem, the $1/M$ Monte Carlo gradient MSE theorem, and the recursive `r2LEY` algorithm specification simultaneously on a concrete non-degenerate two-observation spatiotemporal Gaussian process.
- **Formalization notes**: Several sign, notation, and hypothesis discrepancies in the compiled preprint source (including the sign in Eq. 10 / Supplementary Eq. 23, the omitted gradient operator in Eq. 12, the $q_1, q_2$ index typo and omitted candidate-dependent density / score-function treatment in Theorem 3.1 / Supplementary Theorem 5.1, and the $\Phi$/$\phi$ swap in Supplementary Eq. 16) are documented with verified Lean counterexamples in `## Formalization Notes` and `ErrataAndExamples.lean`.
- **Mathematical coverage**: All mathematical definitions, GP kernel and rank-one Schur update identities, lookahead acquisitions, matrix-inverse and envelope gradient formulas, Theorem 3.1 gradient-expectation interchange (both reparameterized and score-function forms), Monte Carlo unbiasedness and $1/M$ MSE bounds, recursive `r2LEY` and baseline selection rules, the normalized simple regret metric, and the analytical synthetic test functions (Quadratic-a/b/c/d, Griewank-2D, Hartmann-3D/6D, Levy-8D, Styblinski-Tang-10D) across Sections 1–4 and the Supplementary Material are formalized in the 11 modules below.

## Module Map

| Module | Source Sections | Key Declarations |
| --- | --- | --- |
| `GaussianProcess.lean` | §1–2 (Eqs. 1–2, product/forgetting kernel, GP posterior & rank-one update) | `productKernel`, `forgettingKernel`, `posDef_forgettingKernel_gram`, `gpPosteriorMean`, `gpPosteriorCov`, `gpPosteriorVar`, `gpObsVar`, `gpPosteriorMean_snoc_eq`, `gpPosteriorCov_snoc_eq`, `gpPosteriorVar_snoc_eq` |
| `AcquisitionBenchmarks.lean` | §4 & Supp. (time-dependent EI/PI/UCB, Bogunovic UCB, normalized simple regret, synthetic functions) | `maxExpectedImprovement`, `maxExpectedImprovement_eq_closedForm`, `timeDependentUCB`, `bogunovicUCBScore`, `timeDependentPI`, `normalizedSimpleRegret`, `quadraticTestA`–`D`, `griewank2D`, `hartmann3D`, `hartmann6D`, `levy8D`, `styblinskiTang10D` |
| `LookaheadAcquisition.lean` | §2 (Eqs. 3–9, `2LEY`, multi-step DP lookahead, MC payoff estimator) | `oneStepAcquisition`, `augmentedHorizonMean`, `optimalHorizonPayoff`, `twoStepLookaheadPayoff`, `sSup_gpPosteriorMean_le_twoStepLookaheadPayoff`, `multiStepLookaheadValue`, `mcTwoStepLookahead`, `integral_mcTwoStepLookahead_canonicalMCSampleSpace`, `variance_mcTwoStepLookahead_canonicalMCSampleSpace` |
| `AugmentedMeanGradient.lean` | §2 & Supp. (corrected Eq. 10 / Eq. 23 matrix-inverse vs Schur derivative) | `hasFDerivAt_matrix_inv_entry`, `hasFDerivAt_augmentedHorizonMean_matrix`, `hasFDerivAt_augmentedHorizonMean_schur`, `hasFDerivAt_augmentedHorizonMean_prod` |
| `EnvelopeGradient.lean` | §2–3 (compact-domain Danskin / envelope theorem for `optimalHorizonPayoff` and `reparamOptimalHorizonPayoff`) | `hasFDerivAt_sSup_of_unique_maximizer`, `hasFDerivAt_optimalHorizonPayoff`, `reparamOptimalHorizonPayoff`, `hasFDerivAt_reparamOptimalHorizonPayoff`, `hasDerivAt_reparamOptimalHorizonPayoff` |
| `GradientUnbiasedness.lean` | §2–3 & Supp. (Eq. 11, reparameterized Theorem 3.1 / Theorem 5.1 interchange) | `hasDerivAt_expectation_of_dominated`, `hasFDerivAt_expectation_of_dominated`, `reparamPathwiseGrad`, `reparamPathwiseDeriv`, `lipschitzOnWith_reparamOptimalHorizonPayoff_of_deriv_le`, `hasFDerivAt_reparamTwoStepLookahead`, `hasDerivAt_reparamTwoStepLookahead` |
| `MonteCarloGradient.lean` | §2–3 (corrected Eq. 12, Algorithm 2 MC gradient estimator, unbiasedness & $1/M$ MSE) | `mcTwoStepLookaheadGrad`, `mcTwoStepLookaheadDeriv`, `mcTwoStepLookaheadWithGrad`, `estimatorBias_mcTwoStepLookaheadDeriv_eq_zero`, `meanSquaredError_mcTwoStepLookaheadDeriv_canonicalStdGaussian` |
| `ScoreFunctionGradient.lean` | §3 & Supp. (Theorem 3.1 / Theorem 5.1 un-reparameterized differentiation with score-function term) | `gaussianPDFDerivMuVar`, `hasDerivAt_gaussianPDFReal_comp`, `optimalHorizonPayoffDeriv`, `hasDerivAt_twoStepLookaheadPayoff_scoreFunction`, `scoreFunctionTerm_eq_sub` |
| `RecursiveAlgorithm.lean` | §2 (Algorithms 1–2 `r2LEY` recursion, continuity & compactness attainment, baseline selectors) | `continuousOn_twoStepLookaheadPayoff`, `exists_isMaxOn_twoStepLookaheadPayoff`, `r2leyStepSelect`, `boTrajectory`, `r2leyTrajectory`, `r2leyTrajectory_spec`, `rEIStepSelect`, `normalizedSimpleRegret_r2leyTrajectory_nonpos` |
| `ConcreteGPModel.lean` | §2–3 (concrete spatiotemporal GP instantiation & joint non-vacuity) | `demoSpatialKernel`, `demoKernel`, `demoPts`, `demoObs`, `demoActionSet`, `demoGP_joint_main_theorems` |
| `ErrataAndExamples.lean` | §2–3 & Supp. (formal counterexamples for compiled-TeX discrepancies) | `erratum_eq10_plusSign_counterexample`, `erratum_eq12_unbiasedness_counterexample`, `erratum_thm31_indexTypo_counterexample`, `erratum_thm31_scoreTerm_nonzero`, `erratum_suppEq16_eiSwap_counterexample` |

## Verification Commands

```bash
lake build --no-ansi -q Papers_arxiv_2006_08037
```
