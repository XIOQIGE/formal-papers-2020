# Objective Bayesian Analysis for the Differential Entropy of the Gamma Distribution (`arXiv:2012.14081v2`)

## Formalization Notes

The notes below record discrepancies identified during the Lean 4 formalization of Eduardo Ramos, Osafu A. Egbon, Pedro L. Ramos, Francisco A. Rodrigues, and Francisco Louzada, *Objective Bayesian analysis for the differential entropy of the Gamma distribution* (`arXiv:2012.14081v2`, `main.tex`).

---

### 1. Sample-Size Threshold for Finite Posterior Mean of Entropy (`n ≥ 2` vs. `n ≥ 3`)

#### 1.1 Theorem 3.6 (`main.tex` line 297; Appendix proof lines 901–926)

- **Compiled statement**: Theorem 3.6 states that the posterior mean of $H$ relative to the $\beta$-reference prior $\pi_2$ (Eq. (12)) is finite for all $n \ge 2$ (under the standing assumption in Section 3, `main.tex` line 222, that the positive sample contains at least two distinct observations).
- **Note**: In the proof of Theorem 3.6 (`main.tex` line 916), the small-$W$ majorant integral on $(0, 1)$ is written as
  $$\int_0^1 W^{-1} \times W^{-1} \times 1 \times W^{n-1} \, dW = \int_0^1 W^{n-3} \, dW,$$
  which converges if and only if $n - 3 > -1$, i.e., $n \ge 3$. Moreover, because $\delta_2(W)$ is only an upper bound on $|\psi(nW) - \log(\delta_1(W)\sum_{i=1}^n x_i)|$, one checks directly that as $W \to 0^+$,
  $$\psi(nW) - \log\!\left(\delta_1(W)\sum_{i=1}^n x_i\right) = -\frac{1}{nW} + \frac{1}{W} + O(\log W) = \frac{n-1}{n}\,W^{-1} + O(\log W).$$
  For $n = 2$, $(n-1)/n = 1/2 > 0$, while $\sqrt{\psi'(W)} \sim W^{-1}$ and $\Gamma(2W)/\Gamma(W)^2 \sim \tfrac{1}{2} W$, so the inner $H$-integral times the marginal $W$-density behaves as $\tfrac{1}{4} W^{-1}$ as $W \to 0^+$ and is non-integrable on $(0, 1)$ for **every** positive sample of size $n = 2$ with distinct observations.
- **Formalized counterexample & adjusted formulation (`PosteriorIntegrability.lean`)**:
  - `not_integrable_entropy_refBetaPosteriorMeasure_two`: proves $\neg \mathrm{Integrable}\,(\lambda p.\, p.2)\,(\mathrm{refBetaPosteriorMeasure}\,x)$ for every $x : \mathrm{Fin}\,2 \to \mathbb{R}$ with $x_i > 0$ and $x_0 \ne x_1$.
  - `not_integrable_entropy_refBetaPosteriorMeasure_sample_one_two`: concrete counterexample on $x = (1, 2)$.
  - `integrable_entropy_refBetaPosteriorMeasure` & `integrable_entropy_refBetaPosteriorMeasure_iff_three_le`: proves that for $n \ge 2$ and positive distinct observations, the posterior mean of $H$ under $\pi_2$ is finite if and only if $n \ge 3$.

#### 1.2 Theorem 3.8 (`main.tex` lines 333–336)

- **Compiled statement**: Theorem 3.8 states that the posterior mean of $H$ relative to the $\alpha$-reference prior $\pi_3$ (Eq. (14)) is finite for all $n \ge 2$, citing domination by $\pi_2$ and Theorem 3.6.
- **Note**: As $W \to 0^+$, $\sqrt{(W\psi'(W) - 1)/W} \sim W^{-1}$ has the same $W^{-1}$ singularity as $\sqrt{\psi'(W)}$. Thus at $n = 2$ the integrand again behaves as $\tfrac{1}{4} W^{-1}$ as $W \to 0^+$, and the posterior mean of $H$ under $\pi_3$ diverges for every positive sample of size $n = 2$ with distinct observations.
- **Formalized counterexample & adjusted formulation (`PosteriorIntegrability.lean`)**:
  - `not_integrable_entropy_refAlphaPosteriorMeasure_two`: proves divergence for every positive distinct sample of size $n = 2$.
  - `not_integrable_entropy_refAlphaPosteriorMeasure_sample_one_two`: concrete counterexample on $x = (1, 2)$.
  - `integrable_entropy_refAlphaPosteriorMeasure` & `integrable_entropy_refAlphaPosteriorMeasure_iff_three_le`: proves finiteness of the posterior mean of $H$ under $\pi_3$ if and only if $n \ge 3$.

#### 1.3 Theorem 3.10 (`main.tex` line 373; Appendix proof lines 951–974)

- **Compiled statement**: Theorem 3.10 states that the posterior mean of $H$ relative to Tibshirani's matching prior $\pi_4$ (Eq. (18)) is finite for all $n \ge 2$.
- **Note**: In the proof of Theorem 3.10 (`main.tex` line 965), the small-$W$ majorant integral on $(0, 1)$ is written as
  $$\int_0^1 W^{-1} \times W^{-3/2} \times 1 \times W^{n-1} \, dW = \int_0^1 W^{n - 7/2} \, dW,$$
  which converges if and only if $n - \tfrac{7}{2} > -1$, i.e., $n > \tfrac{5}{2}$, hence $n \ge 3$ for integers $n$. At $n = 2$, the integrand behaves as $\tfrac{1}{4} W^{-3/2}$ as $W \to 0^+$, which diverges on $(0, 1)$.
- **Formalized counterexample & adjusted formulation (`PosteriorIntegrability.lean`)**:
  - `not_integrable_entropy_matchingPosteriorMeasure_two`: proves divergence for every positive distinct sample of size $n = 2$.
  - `not_integrable_entropy_matchingPosteriorMeasure_sample_one_two`: concrete counterexample on $x = (1, 2)$.
  - `integrable_entropy_matchingPosteriorMeasure` & `integrable_entropy_matchingPosteriorMeasure_iff_three_le`: proves finiteness of the posterior mean of $H$ under $\pi_4$ if and only if $n \ge 3$.

---

### 2. Minor Display & Notational Slips in `main.tex`

1. **Parameter terminology (Eq. (2), `main.tex` lines 106–108)**: The text calls $\beta > 0$ a "scale parameter", whereas the density $f(x \mid \alpha, \beta) = \frac{\beta^\alpha}{\Gamma(\alpha)} x^{\alpha - 1} e^{-\beta x}$ uses the rate parametrization.
2. **Likelihood and log-likelihood displays (Eq. (4)–(5), `main.tex` lines 140–156)**:
   - Equation (4) writes $\prod_{i=1}^n x_i^W$ in place of $\prod_{i=1}^n x_i^{W-1}$.
   - Equation (5) omits the sample-size factor $n$ in front of $W \log \delta(W, H)$, and both score displays $\partial l / \partial W$ and $\partial l / \partial H$ (`main.tex` lines 153–156) omit the factor $n$ in front of $\log \delta(W, H) - \psi(W)$ and $\sigma W$ / $-W$ respectively (and $\partial l / \partial W$ writes $-\sum_{i=1}^n \log(x_i)$ instead of $+\sum_{i=1}^n \log(x_i)$). In `Reparametrization.lean`, `gammaEntropyLogLikelihood` equals $\log L(W, H \mid \mathbf{x})$ from Eq. (4) (omitting the parameter-free constant $-\sum_{i=1}^n \log x_i$ relative to $\sum_{i=1}^n \log f(x_i \mid W, \delta(W, H))$).
3. **Asymptotic confidence interval (Eq. (7), `main.tex` lines 183–185)**: Because $\operatorname{Var}(\hat{H}_{\mathrm{MLE}}) \approx \frac{1}{n}(I(W, H)^{-1})_{22}$, the standard error in the $100(1 - a)\%$ confidence interval carries the factor $1/\sqrt{n}$, i.e., $\hat{H} \pm Z_{a/2}\sqrt{((1 - W)^2\psi'(W) + 2 - W)/n}$.
4. **Posterior density displays (Eq. (12), `main.tex` line 289 and Eq. (18), `main.tex` line 365)**: Both equations write $\delta(W, H)^{nH}$ and $\prod_{i=1}^n x_i^H$ in place of $\delta(W, H)^{nW}$ and $\prod_{i=1}^n x_i^W$ (the Appendix proofs on lines 888 and 937 use the correct exponent $nW$).
5. **Prior argument order (Eq. (17), `main.tex` line 361) and MSE display (Eq. (19), `main.tex` line 396)**: Line 361 writes $\pi_4(H, \delta(W, H))$ for $\pi_4(W, H)$, and line 396 omits the `=` sign in $\mathrm{MSE}_H = \sum_{i=1}^N (\hat{H}_i - H)^2 / N$.

## Source & Attribution

- **Title**: *Objective Bayesian Analysis for the Differential Entropy of the Gamma Distribution*
- **Author(s)**: Eduardo Ramos, Osafu A. Egbon, Pedro L. Ramos, Francisco A. Rodrigues, Francisco Louzada
- **Copyright**: Copyright © 2020 Eduardo Ramos, Osafu A. Egbon, Pedro L. Ramos, Francisco A. Rodrigues, Francisco Louzada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.14081 (`arXiv:2012.14081v2`); arXiv `math.ST` (2020; revised 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the mathematical definitions, reparametrization calculus, objective priors, posterior propriety theorems, and sharp posterior mean integrability criteria of Eduardo Ramos, Osafu A. Egbon, Pedro L. Ramos, Francisco A. Rodrigues, and Francisco Louzada, *Objective Bayesian analysis for the differential entropy of the Gamma distribution* (`arXiv:2012.14081v2`).

All declarations in `Papers/arxiv_2012_14081/` live inside `namespace Papers.arxiv_2012_14081` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

- **Theoretical results (Sections 1–3)**: Every mathematical definition, proposition, and theorem in Sections 1–3 is formalized, including the sharp necessary and sufficient sample-size condition $n \ge 3$ for finiteness of the posterior mean of the Shannon entropy $H$ under the $\beta$-reference prior $\pi_2$ (Theorem 3.6), $\alpha$-reference prior $\pi_3$ (Theorem 3.8), and Tibshirani matching prior $\pi_4$ (Theorem 3.10), together with compiling counterexamples at $n = 2$ (documented in `## Formalization Notes`).
- **Simulation & application sections (Sections 4–5)**: Exact algebraic definitions of the Monte Carlo bias/MSE estimators (`mcBias`, `mcMSE`), the closed-form Louzada–Ramos initializers $(\tilde{\alpha}, \tilde{\beta}, \tilde{W}, \tilde{H})$ (`louzadaRamosAlpha`, `louzadaRamosBeta`, `louzadaRamosInitW`, `louzadaRamosInitH`), and the $n = 21$ sugarcane harvester failure-time dataset (`sugarcaneFailureTimes`) with verified posterior propriety and finite posterior entropy mean under all four objective priors are formalized. Numerical Monte Carlo simulation tables (Tables 1–2) and R/MCMC outputs are empirical simulation artifacts rather than mathematical theorems and are outside the formal theorem scope.

## Module Structure

- **[`Papers/arxiv_2012_14081.lean`](Papers/arxiv_2012_14081/)**: Root umbrella re-exporting all four paper modules.
- **[`PaperLib/InformationTheory/Entropy/Gamma.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Entropy/Gamma.lean)**: Reusable Gamma differential entropy formula `InformationTheory.gammaDiffEntropyReal`, inverse rate map `InformationTheory.gammaRateOfEntropy`, logarithmic Gamma integrals, and sharp two-sided trigamma rational bounds (`0⁺` and `+∞` asymptotics).
- **[`Papers/arxiv_2012_14081/AsymptoticProportionality.lean`](Papers/arxiv_2012_14081/AsymptoticProportionality.lean)**: Extended-real asymptotic proportionality `AsymptoticPropAt` (Definition 3.1), improper integral comparison `integralPropOn_erealIoo_left` / `integralPropOn_erealIoo_right` (Proposition 3.2), Gamma-product kernel asymptotics $\Gamma(nW)/\Gamma(W)^n$, logarithmic posterior-mean majorant `gammaMeanMajorant` ($\delta_2$), and sample AM–GM log-gap `gammaSampleLogGap` ($q > 0$).
- **[`Papers/arxiv_2012_14081/Reparametrization.lean`](Papers/arxiv_2012_14081/Reparametrization.lean)**: Entropy-shape reparametrization homeomorphism `gammaEntropyReparamHomeomorph`, likelihood and log-likelihood equations, Jacobian matrix $J$ and Fisher information matrix $I(W, H)$, inverse entry $(I(W, H)^{-1})_{22} = (1 - W)^2 \psi'(W) + 2 - W$, asymptotic confidence interval, Monte Carlo bias/MSE definitions, and Louzada–Ramos closed-form initial estimators.
- **[`Papers/arxiv_2012_14081/ObjectivePriors.lean`](Papers/arxiv_2012_14081/ObjectivePriors.lean)**: Objective priors $\pi_1, \pi_2, \pi_3, \pi_4$ in both $(\alpha, \beta)$ and $(W, H)$ coordinates, Jacobian transformation invariance identities, $0^+$ and $+\infty$ endpoint asymptotics, joint posterior kernels, marginal $W$-kernels, and closed-form conditional $H$-integrals via the substitution $u = \exp(-H)$.
- **[`Papers/arxiv_2012_14081/PosteriorIntegrability.lean`](Papers/arxiv_2012_14081/PosteriorIntegrability.lean)**: Joint Fubini integrability and probability-measure proofs for all four objective posteriors for $n \ge 2$ (Theorems 3.3, 3.5, 3.7, and 3.9), finiteness of the Jeffreys posterior mean of $H$ for $n \ge 2$ (Theorem 3.4), sharp $n \ge 3$ posterior mean integrability and $n = 2$ counterexamples for $\pi_2, \pi_3, \pi_4$ (Theorems 3.6, 3.8, 3.10), and Section 5.2 sugarcane dataset theorems.

## Key Formalized Results

| Paper Reference | Lean Declaration (`Papers.arxiv_2012_14081.*`) | Summary |
|:--- |:--- |:--- |
| Eq. (3) | `InformationTheory.diffEntropy_gammaMeasure` | Closed-form differential entropy $H(\alpha, \beta) = \alpha - \log \beta + \log \Gamma(\alpha) + (1 - \alpha)\psi(\alpha)$ |
| Eq. (4)–(5) | `gammaEntropyReparamHomeomorph`, `gammaEntropyLikelihood`, `gammaEntropyLogLikelihood` | One-to-one reparametrization $(W, H) \leftrightarrow (\alpha, \beta)$ and likelihood/score equations |
| Section 2 ($I(W, H)^{-1}$, Eq. (7)) | `gammaEntropyFisherMatrix_inv_one_one`, `gammaEntropyConfInterval` | $(I(W, H)^{-1})_{22} = (1 - W)^2 \psi'(W) + 2 - W$ and asymptotic $100(1 - a)\%$ confidence interval |
| Definition 3.1 | `AsymptoticPropAt` | Extended-real asymptotic proportionality $g(x) \propto_{x \to a} h(x)$ |
| Proposition 3.2 | `integralPropOn_erealIoo_left`, `integralPropOn_erealIoo_right` | Equivalence of improper integrability on $(a, c)$ and $(c, b)$ under asymptotic proportionality |
| Section 3.1–3.3 Priors | `jeffreysPriorRate_jacobian`, `refBetaPriorRate_jacobian`, `refAlphaPriorRate_jacobian`, `matchingPriorRate_jacobian` | Jacobian transformation invariance of $\pi_1, \pi_2, \pi_3, \pi_4$ under $(\alpha, \beta) \mapsto (W, H)$ |
| Theorem 3.3 | `isProbabilityMeasure_jeffreysPosteriorMeasure` | Jeffreys posterior $\pi_1(W, H \mid \mathbf{x})$ is proper for all $n \ge 2$ |
| Theorem 3.4 | `integrable_entropy_jeffreysPosteriorMeasure` | Posterior mean of $H$ under $\pi_1$ is finite for all $n \ge 2$ |
| Theorem 3.5 | `isProbabilityMeasure_refBetaPosteriorMeasure` | $\beta$-reference posterior $\pi_2(W, H \mid \mathbf{x})$ is proper for all $n \ge 2$ |
| Theorem 3.6 (repaired) | `integrable_entropy_refBetaPosteriorMeasure`, `integrable_entropy_refBetaPosteriorMeasure_iff_three_le` | Posterior mean of $H$ under $\pi_2$ is finite iff $n \ge 3$ (diverges for all distinct positive samples at $n = 2$) |
| Theorem 3.7 | `isProbabilityMeasure_refAlphaPosteriorMeasure` | $\alpha$-reference posterior $\pi_3(W, H \mid \mathbf{x})$ is proper for all $n \ge 2$ |
| Theorem 3.8 (repaired) | `integrable_entropy_refAlphaPosteriorMeasure`, `integrable_entropy_refAlphaPosteriorMeasure_iff_three_le` | Posterior mean of $H$ under $\pi_3$ is finite iff $n \ge 3$ (diverges for all distinct positive samples at $n = 2$) |
| Theorem 3.9 | `isProbabilityMeasure_matchingPosteriorMeasure` | Tibshirani matching posterior $\pi_4(W, H \mid \mathbf{x})$ is proper for all $n \ge 2$ |
| Theorem 3.10 (repaired) | `integrable_entropy_matchingPosteriorMeasure`, `integrable_entropy_matchingPosteriorMeasure_iff_three_le` | Posterior mean of $H$ under $\pi_4$ is finite iff $n \ge 3$ (diverges for all distinct positive samples at $n = 2$) |
| Section 4 (Eq. (20)–(21)) | `louzadaRamosAlpha_pos`, `louzadaRamosBeta_pos`, `louzadaRamosInitW`, `louzadaRamosInitH` | Positivity and entropy consistency of the closed-form Louzada–Ramos initial estimators |
| Section 5.2 Application | `isProbabilityMeasure_sugarcaneFailureTimes`, `integrable_entropy_sugarcaneFailureTimes` | Joint propriety and finite entropy mean on the $n = 21$ sugarcane harvester dataset |
