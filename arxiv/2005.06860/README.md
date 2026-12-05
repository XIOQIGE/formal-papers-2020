# Inference for a Step-Stress Model With Type-II and Progressive Type-II Censoring and Lognormally Distributed Lifetimes

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX source `StepStressCalvino.tex` (`arXiv:2005.06860v1`, Aida Calviño, *Inference for a Step-Stress Model With Type-II and Progressive Type-II Censoring and Lognormally Distributed Lifetimes*) during Lean 4 formalization, together with their corrected statements and compiling counterexamples. Section and table citations follow the compiled `IEEEtran` numbering (Sections I–VII, subsections II-A, II-B, IV-A, IV-B, Tables I–VI, and Eqs. (1)–(31)).

### 1. Parenthesization of the numerator in $\beta_{i,j}^5$ (Section II-B, line 202)

- **Source location**: `StepStressCalvino.tex`, Section II-B (Fisher Information Matrix), unnumbered display for $\beta_{i,j}^5 = \partial \beta_{i,j}^2 / \partial \gamma_1$.
- **Statement in source**:
  $$\beta_{i,j}^5 = \frac{(t_{i,j}+s_{i-1}-\tau_{i-1})}{(t_{i,j}+s_{i-1}-\tau_{i-1})^2}\sum_{h=2}^i (\tau_{h-1}-\tau_{h-2})(x_i-x_{h-1})^2 \exp\{\gamma_1(x_i-x_{h-1})\} - (\beta_i^3)^2.$$
- **Note**: By the quotient rule applied to $\beta_{i,j}^2 = \beta_i^3 / (t_{i,j} + s_{i-1} - \tau_{i-1})$ where $\partial(t_{i,j} + s_{i-1} - \tau_{i-1})/\partial \gamma_1 = \beta_i^3$, the term $-(\beta_i^3)^2$ belongs inside the numerator over $(t_{i,j} + s_{i-1} - \tau_{i-1})^2$, not outside the fraction:
  $$\beta_{i,j}^5 = \frac{(t_{i,j}+s_{i-1}-\tau_{i-1})\sum_{h=2}^i (\tau_{h-1}-\tau_{h-2})(x_i-x_{h-1})^2 \exp\{\gamma_1(x_i-x_{h-1})\} - (\beta_i^3)^2}{(t_{i,j}+s_{i-1}-\tau_{i-1})^2}.$$
- **Formalization & counterexample**: Formalized in [`Papers/arxiv_2005_06860/TypeIILikelihood.lean`](Papers/arxiv_2005_06860/TypeIILikelihood.lean) via `beta5` (corrected) and `beta5Source` (verbatim source formula). Theorem `beta5Source_ne_deriv_beta2` exhibits a 2-step design ($\tau_0 = 0, \tau_1 = 1$, $x_1 = 0, x_2 = 1$) at $\gamma_1 = 0$ and failure time $t = 3$ where `beta5Source` evaluates to $-2/3$ while $\partial \beta_{2,1}^2 / \partial \gamma_1 = 2/9$.

### 2. Sign of $O_{ij}$ in Eqs. (17)–(22) (Section II-B, lines 219–224)

- **Source location**: `StepStressCalvino.tex`, Section II-B (Fisher Information Matrix), Eqs. (17)–(22).
- **Statement in source**: Eq. (13) defines the observed Fisher information matrix as
  $$\mathcal{I}_{obs}(\bm\theta) = (O_{ij}) = \left(-\frac{\partial^2}{\partial\theta_i\partial\theta_j}l(\bm\theta)\right),$$
  whereas Eqs. (17)–(22) write $O_{11} = \partial^2 l(\bm\theta)/\partial \gamma_0^2 = \frac{1}{\sigma^2}\{-r + \dots\}$ (and similarly $O_{22} = \partial^2 l/\partial \gamma_1^2$, $O_{33} = \partial^2 l/\partial \sigma^2$, $O_{12} = \partial^2 l/\partial \gamma_0\partial \gamma_1$, $O_{13} = \partial^2 l/\partial \gamma_0\partial \sigma$, $O_{23} = \partial^2 l/\partial \gamma_1\partial \sigma$).
- **Note**: The right-hand sides of Eqs. (17)–(22) equal the Hessian entries $\partial^2 l(\bm\theta)/\partial \theta_i \partial \theta_j$ (as written without $O_{ij} =$ in Section III, Eqs. (26)–(31)), which are the negatives of $O_{ij} = -\partial^2 l(\bm\theta)/\partial \theta_i \partial \theta_j$.
- **Formalization & counterexample**: Formalized in [`Papers/arxiv_2005_06860/TypeIILikelihood.lean`](Papers/arxiv_2005_06860/TypeIILikelihood.lean) via `typeIILogLikHessian` ($\nabla^2 l$) and `typeIIObservedFisher` ($-\nabla^2 l$). Theorem `typeIIObservedFisher_zero_zero_ne_hessian` shows that on a complete sample with $r = n = 1$ and $\sigma = 1$, $O_{11} = 1 > 0$ whereas $\partial^2 l/\partial \gamma_0^2 = -1 < 0$.

### 3. Stress index $x_1$ instead of $x_i$ in Bootstrap Sample Step 4 (Section IV-B, lines 334 and 337)

- **Source location**: `StepStressCalvino.tex`, Section IV-B (Bootstrap Confidence Intervals, *Bootstrap Sample*), Step 4 (lines 334 and 337).
- **Statement in source**: For interior steps $i = 2, \dots, m - 1$, Step 4 writes $\hat\gamma_0 + \hat\gamma_1 x_1$ both inside the cumulative exposure threshold $\Phi(\{\log(\tau_i + \hat s_{i-1} - \tau_{i-1}) - (\hat\gamma_0 + \hat\gamma_1 x_1)\}/\hat\sigma)$ and inside the simulated failure time $t^*_{i, \cdot} = \tau_{i-1} - \hat s_{i-1} + \exp\{\hat\sigma \Phi^{-1}(U_{l:r}) + (\hat\gamma_0 + \hat\gamma_1 x_1)\}$.
- **Note**: On interior step $i \in \{2, \dots, m - 1\}$ (requiring $m \ge 3$ so Step 4 executes), the cumulative exposure model Eq. (5) uses step-$i$ stress $x_i$ ($\hat\gamma_0 + \hat\gamma_1 x_i$), matching Step 3 for $i = 1$ ($x_1$) and Step 5 for $i = m$ ($x_m$). Using $x_1$ instead of $x_i$ violates $G(t^*_{i,\cdot}) = U_{l:r}$ and can violate threshold monotonicity $G(\tau_{i-1}) < G(\tau_i)$ whenever $\hat\gamma_1 \ne 0$.
- **Formalization & counterexample**: Formalized in [`Papers/arxiv_2005_06860/ConfidenceIntervals.lean`](Papers/arxiv_2005_06860/ConfidenceIntervals.lean) via `StepStressDesign.stepInverseCdf` and `StepStressDesign.cumExposureCdf_stepInverseCdf_eq` (using `d.stress i`). Theorem `step4Bootstrap_counterexample` constructs a 3-step design `step4CounterexampleDesign` ($m = 3$, $\tau = (0, 1, 3/2)$, $x = (0, 1, 2)$) and evaluates interior step $i = 2$ (0-indexed `1`) at upper boundary $t = \tau_2 = 3/2$:
  - For $(\gamma_0, \gamma_1, \sigma) = (0, 1, 1)$, the true CDF is $G(\tau_2) = \Phi(\log(1/2 + e) - 1) < \Phi(\log(1/2 + e))$ (the verbatim Step 4 threshold), and at the interior midpoint quantile $u = (G(\tau_1) + G(\tau_2))/2$, the corrected `stepInverseCdf` lands in $(\tau_1, \tau_2]$ and satisfies $G(t^*) = u$ while `step4BootstrapSource` fails to invert $G$ ($G(t^*_{\mathrm{src}}) \ne u$).
  - For $(\gamma_0, \gamma_1, \sigma) = (0, -1, 1)$, the verbatim Step 4 threshold at $\tau_2$ evaluates to $\Phi(\log(1/2 + e^{-1})) < \Phi(0) = G(\tau_1) < G(\tau_2)$, directly violating threshold monotonicity across steps.

## Source & Attribution

- **Title**: *Inference for a Step-Stress Model With Type-II and Progressive Type-II Censoring and Lognormally Distributed Lifetimes*
- **Author(s)**: Aida Calviño
- **Copyright**: Copyright © 2020 Aida Calviño (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.06860 (`arXiv:2005.06860v1`); arXiv math.ST (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical model, likelihood equations, observed Fisher information matrices, approximate and bootstrap confidence interval constructions, and moment/quantile calibration formulas of Aida Calviño (`arXiv:2005.06860v1`, `StepStressCalvino.tex`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2005_06860` and build directly on `Mathlib.Probability.Distributions.Gaussian.Real`, `TauCeti.Probability.Distributions.Gaussian.{Cdf,Quantile}`, `TauCeti.Probability.Distributions.LogNormal.{Basic,Quantile}`, `PaperLib.Statistics.Survival.Defs`, and `PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky`.

## Module Map

- [`Papers/arxiv_2005_06860/Model.lean`](Papers/arxiv_2005_06860/Model.lean): Sections I and II (Eqs. (1)–(5), Fig. 1):
  - Step-level lognormal distribution (`logNormalStepMeasure`, `logNormalStepCdf`, `logNormalStepPdf`), linear link $\mu_i = \gamma_0 + \gamma_1 x_i$ (Eq. (3)), and inverse-power / Arrhenius stress transformations (`inversePowerStress`, `arrheniusStress`).
  - $m$-step accelerated life test design (`StepStressDesign`, leaving `stress : Fin m → ℝ` unconstrained so both increasing covariates and decreasing Kelvin Arrhenius covariates $x_i = 1/(k V_i)$ are supported directly), equivalent prior exposure times $s_{i-1}$ (`equivStartTime`), recurrence and uniqueness proofs (`equivStartTime_succ`, `logNormalStepCdf_equivStartTime_eq`, `equivStartTime_unique_of_eq`, Eq. (4)).
  - Global cumulative exposure CDF $G(t)$ and PDF $g(t)$ (`cumExposureCdf`, `cumExposurePdf`, Eq. (5)), continuity across step boundaries (`continuous_cumExposureCdf`), piecewise differentiability $G'(t) = g(t)$ (`hasDerivAt_cumExposureCdf`), strict monotonicity on $[0, \infty)$ (`strictMonoOn_cumExposureCdf`), and probability-measure identification (`isProbabilityMeasure_cumExposureMeasure`, `cdf_cumExposureMeasure_eq`, `survivalFun_cumExposureMeasure_eq`).
- [`Papers/arxiv_2005_06860/TypeIILikelihood.lean`](Papers/arxiv_2005_06860/TypeIILikelihood.lean): Sections II-A and II-B (Eqs. (6)–(13) and (17)–(22)):
  - Type-II censored step-stress sample (`TypeIICensoredSample`, pinning `(maxFailureStep, maxFailureTime)` to the actual largest observed failure even when $n_m = 0$), likelihood (`typeIILikelihood`, Eq. (6)), log-likelihood (`typeIILogLikelihood`, Eq. (7)), positivity (`typeIILikelihood_pos`), and exact logarithmic relation (`log_typeIILikelihood`).
  - First-order sensitivity terms ($\beta_i^3, \beta_{i,j}^2, \beta_{i,j}^1$), standard normal hazard rate $\phi/(1-\Phi)$, score vector (`typeIIScoreGamma0`, `typeIIScoreGamma1`, `typeIIScoreSigma`, `typeIIScoreVec`, Eqs. (8)–(11)), `HasDerivAt` proofs for every first partial derivative, and complete-sample ($r = n$) score characterizations (`complete_sample_scoreGamma0_eq_zero_iff`, `complete_sample_scoreSigma_eq_zero_iff`).
  - Second-order sensitivity terms ($\beta_{i,j}^5, \beta_{i,j}^4$), Hessian matrix (`typeIILogLikHessian`, Eqs. (17)–(22)), observed Fisher information matrix $\mathcal{I}_{obs}(\bm\theta) = -\nabla^2 l(\bm\theta)$ (`typeIIObservedFisher`, Eq. (13)), symmetry proofs, all nine second-order `HasDerivAt` identities, and counterexamples to the two typographical discrepancies in Section II-B (`beta5Source_ne_deriv_beta2`, `typeIIObservedFisher_zero_zero_ne_hessian`).
- [`Papers/arxiv_2005_06860/ProgressiveLikelihood.lean`](Papers/arxiv_2005_06860/ProgressiveLikelihood.lean): Section III (Eq. (14), Eqs. (15)–(16), Eq. (23), Eqs. (26)–(31)) and Section V (Illustrative example, Table I):
  - Progressively Type-II censored sample (`ProgressiveCensoredSample`) with removal scheme $R_1, \dots, R_r$ ($\sum_{k=1}^r R_k = n - r$), normalizing constant $C = \prod_{j=1}^r \sum_{k=j}^r (R_k + 1)$ (`progNormConst`), likelihood (`progLikelihood`, Eq. (14)), log-likelihood (`progLogLikelihood`), positivity, and logarithmic relation.
  - Progressive score equations (`progScoreGamma0`, `progScoreGamma1`, `progScoreSigma`, `progScoreVec`, Eqs. (15)–(16) and (23)), Hessian (`progLogLikHessian`, Eqs. (26)–(31)), observed Fisher information (`progObservedFisher`, Eq. (13)), and `HasDerivAt` proofs for all first and second partial derivatives.
  - Exact specialization to complete samples ($R_1 = \dots = R_r = 0$, `progLikelihood_complete`) and conventional Type-II censoring ($R_1 = \dots = R_{r-1} = 0, R_r = n - r$, `progNormConst_typeII`, `progLikelihood_typeII`), plus a concrete 3-step witness from Section V, Table I using physical Kelvin Arrhenius covariates $x_i = 1/(k V_i)$ for $50^\circ\text{C}, 150^\circ\text{C}, 300^\circ\text{C}$ (`illustrativeDesign`, `illustrativeDesign_stress_strictAnti`, `illustrativeSample`, `illustrative_joint_witness`).
- [`Papers/arxiv_2005_06860/ConfidenceIntervals.lean`](Papers/arxiv_2005_06860/ConfidenceIntervals.lean): Section IV (Eqs. (24)–(25), Bootstrap Sample Steps 1–7, Percentile Bootstrap CI), Section V (one-sided test for $\gamma_1 > 0$), and Section VI (Simulation study moment/quantile calibration):
  - Standard normal upper quantile $z_{1-\alpha/2}$ (`stdNormUpperQuantile`), approximate asymptotic covariance $\mathcal{I}_{obs}^{-1}(\hat{\bm\theta})$ (`approxAsympCov`, Eq. (24)), positive-definiteness diagonal positivity (`approxAsympCov_diag_pos`), two-sided and unilateral confidence intervals (`approxConfidenceInterval`, Eq. (25); `approxLowerBound`, `approxLowerBound_pos_iff_quantile_lt_pivot`, Section V), exact Gaussian coverage (`gaussian_approxPivot_coverage`), and asymptotic standard-normal convergence of the Studentized pivot $Z_{\theta_i} = (\hat{\theta}_i - \theta_i)/\sqrt{V_{ii}}$ via Slutsky's theorem (`slutsky_approxPivot_tendstoInDistribution`).
  - Balakrishnan–Sandhu (1995) progressive uniform order statistics (`balakrishnanSandhuBeta`, `balakrishnanSandhuOrderStat`, `(0, 1)` bounds and strict monotonicity), cumulative exposure quantile inversion (`stepInverseCdf`, `cumExposureCdf_stepInverseCdf_eq`), genuine 3-step counterexample to the step-index typo in Bootstrap Step 4 (`step4CounterexampleDesign`, `step4Bootstrap_counterexample`), and percentile bootstrap confidence interval ordering (`percentileBootstrapCI`, `percentileBootstrapCI_le`).
  - Step-level lognormal mean and variance formulas (`integral_id_logNormalStepMeasure`, `variance_id_logNormalStepMeasure`) and Section VI moment-inversion and change-time calibration (`calibSigma`, `calibMu`, `integral_id_logNormalMeasure_calib`, `variance_id_logNormalMeasure_calib`, `cumExposureCdf_two_step_calibration`).

## Scope

- All definitions, mathematical derivations, score/Hessian identities, specializations, confidence interval coverage/asymptotic theorems, and calibration formulas in Sections I–VI of `arXiv:2005.06860v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical simulation tables and plots (Tables I–II in Section V, Tables III–VI and Figs. 2–7 in Section VI) report simulated datasets and Monte Carlo empirical outputs and are outside the scope of deductive theorem statements.
- Three typographical/sign formalization notes in `arXiv:2005.06860v1` are documented with compiling counterexamples and corrected formulations in `## Formalization Notes`.
