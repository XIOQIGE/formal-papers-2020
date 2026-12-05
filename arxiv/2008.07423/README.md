# Varentropy of Past Lifetimes (`arXiv:2008.07423v1`)

Complete, `sorry`-free Lean 4 formalization of Francesco Buono and Maria Longobardi, *Varentropy of past lifetimes* (`arXiv:2008.07423v1`, `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following mathematical discrepancies were identified in `arXiv:2008.07423v1` (`main.tex`) during formalization:

### 1. Section 2, Example 1, Item 2 — Past varentropy of the exponential distribution (`main.tex`, lines 163–164)

- **Compiled statement in `arXiv:2008.07423v1`**: For $X \sim \mathrm{Exp}(\lambda)$ with rate parameter $\lambda > 0$ and $t > 0$, `main.tex` (lines 163–164) displays:
  $$V({}_t X) = 1 - 2\lambda^2 \log \lambda + 2 \log \lambda + \frac{e^{-\lambda t}}{1 - e^{-\lambda t}} \left[-\lambda^2 t^2 + 2\lambda^3 t \log \lambda - 2\lambda t \log \lambda - \frac{\lambda^2 t^2 e^{-\lambda t}}{1 - e^{-\lambda t}}\right].$$
- **Note**: For $X \sim \mathrm{Exp}(\lambda)$ and $t > 0$, the conditional density on $(0, t)$ is $f_{{}_t X}(x) = \frac{\lambda e^{-\lambda x}}{1 - e^{-\lambda t}}$, so $-\log f_{{}_t X}(x) = -\log\!\left(\frac{\lambda}{1 - e^{-\lambda t}}\right) + \lambda x$. Because adding a constant does not change variance,
  $$V({}_t X) = \mathrm{Var}(\lambda X \mid X \le t) = \lambda^2 \mathrm{Var}(X \mid X \le t) = 1 - \frac{\lambda^2 t^2 e^{-\lambda t}}{(1 - e^{-\lambda t})^2}.$$
  The four $\log \lambda$ terms printed in `main.tex` lines 163–164 (`- 2\lambda^2 \log \lambda + 2 \log \lambda` and `+ 2\lambda^3 t \log \lambda - 2\lambda t \log \lambda` inside the bracket) do not cancel whenever $\lambda \ne 1$.
- **Formal counterexample**: `Papers.arxiv_2008_07423.pastVarentropy_expPdf_ne_paperClaimed` in `Papers/arxiv_2008_07423/Examples.lean` proves that at $\lambda = 2$ and $t = 1$,
  `pastVarentropy (expPdf 2) 1 ≠ paperClaimedExpPastVarentropy 2 1`.
- **Formalization**: `Papers.arxiv_2008_07423.pastVarentropy_expPdf` in `Papers/arxiv_2008_07423/Examples.lean` proves the exact identity
  $$V({}_t X) = 1 - \frac{\lambda^2 t^2 e^{-\lambda t}}{(1 - e^{-\lambda t})^2}$$
  for all $\lambda > 0$ and $t > 0$.

### 2. Section 3, Theorem 3, Equation (3.1) — Typographical variable in the Cacoullos–Papathanasiou weight (`main.tex`, line 386)

- **Compiled statement in `arXiv:2008.07423v1`**: Equation (3.1) (`main.tex`, line 386) prints
  $$(\sigma^2(t))^* \omega_{(t)}(x) f_{X_{(t)}}(x) = \int_0^x (m^*(z) - z) f_{X_{(t)}}(z)\,\mathrm{d}z, \quad x > 0,$$
  writing $m^*(z)$ inside the integrand instead of the mean $m^*(t) = \mathbb{E}(X_{(t)})$ of the inactivity time $X_{(t)}$.
- **Mathematical discrepancy and repair**: In the general Cacoullos–Papathanasiou identity recalled immediately below on `main.tex` line 396 ($\sigma^2 \omega(x) f(x) = \int_0^x (\mu - z) f(z)\,\mathrm{d}z$) and in the differentiated identity on `main.tex` line 403 ($\omega_{(t)}(x) \frac{f_{X_{(t)}}'(x)}{f_{X_{(t)}}(x)} = \frac{m^*(t) - x}{(\sigma^2(t))^*} - \omega_{(t)}'(x)$), the constant $\mu$ is the mean $m^*(t)$ of $X_{(t)}$ rather than $m^*(z)$. Using the constant mean $m^*(t)$ in `Papers.arxiv_2008_07423.cacoullosWeight` (`Papers/arxiv_2008_07423/BoundsAndPRHR.lean`), Theorem 3 (`pastVarentropy_ge_varInactivityTime_mul_sq_expectation_deriv`) holds as stated.

## Source & Attribution

- **Title**: *Varentropy of past lifetimes*
- **Author(s)**: Francesco Buono, Maria Longobardi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2008.07423 (`arXiv:2008.07423v1`); arXiv math.PR (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, displayed identity, example, proposition, and theorem across Sections 1–4 of `arXiv:2008.07423v1` is formalized inside `namespace Papers.arxiv_2008_07423` across the modules under `Papers/arxiv_2008_07423/`.
- All proofs depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the one-dimensional log-concave varentropy upper bound $V(f) \le 1$ of Fradelizi, Madiman, and Wang (2016), which is proved unconditionally via the Prékopa–Leindler inequality in `PaperLib.InformationTheory.Entropy.DifferentialVarentropy`.
- See `## Formalization Notes` for two typographical/algebraic discrepancies identified in `arXiv:2008.07423v1` (the printed exponential-distribution past varentropy formula in Section 2 and the integrand variable typo in Equation (3.1)).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2008_07423/Defs.lean` | Measure-theoretic carrier bridges (`lifetimeMeasure`, `ProbabilityTheory.cdf`, `ProbabilityTheory.survivalFun`), core definitions (`pastCdf`, `pastSurvival`, `pastPdf`, `inactivityPdf`, `residualPdf`, `pastEntropy`, `pastVarentropy`, `residualEntropy`, `residualVarentropy`, `revHazardRate`, `cumRevHazardRate`, `genRevHazardRate`, `meanInactivityTime`, `varInactivityTime`), and integral representations (Section 1 Eqs. (1.1)–(1.6), Section 2 Eqs. (2.3)–(2.4) & (2.7), and Section 3 unnumbered $(\sigma^2(t))^*$). |
| `Papers/arxiv_2008_07423/Examples.lean` | Section 2 Example 1, items 1–3: uniform $U(0, b)$, exponential $\mathrm{Exp}(\lambda)$ (exact formula and counterexample showing the printed formula in `main.tex` disagrees), and linear density $f(x) = 2x$ on $(0, 1)$. |
| `Papers/arxiv_2008_07423/DynamicsAndTransformations.lean` | Section 1 Eqs. (1.4) & (1.7)–(1.9), Section 2 Proposition 1, Theorem 1 (parts (i) and (ii), Eq. (2.6)), Theorem 2, Eq. (2.8) & Proposition 2 (Eq. (2.9), linear transformations $Y = aX + b$), and Eq. (2.11) & Proposition 3 (strictly increasing and strictly decreasing transformations $Y = \phi(X)$). |
| `Papers/arxiv_2008_07423/BoundsAndPRHR.lean` | Section 3 Theorem 3 (Eqs. (3.1)–(3.3), Cacoullos–Papathanasiou variance lower bound for inactivity time), Theorem 4 (log-concave upper bound $V({}_t X) \le 1$), and Section 4 proportional reversed hazard rate (PRHR) model $X^{(a)}$ (Eq. (4.1) and unnumbered displays), parallel systems, and change-of-variables formulas for $H({}_t X^{(a)})$ and $V({}_t X^{(a)})$. |
| `PaperLib/InformationTheory/Entropy/DifferentialVarentropy.lean` | Paper-independent prerequisite module defining `InformationTheory.shannonDiffVarentropy` on finite-dimensional real inner product spaces and proving nonnegativity, dilation invariance, interval truncation and exponential tail decay for log-concave densities, and the Fradelizi–Madiman–Wang bound `shannonDiffVarentropy_le_one_of_isLogConcaveDensity`. |

## Paper-to-Lean Correspondence

| Paper Location (`main.tex`) | Mathematical Statement | Lean Declaration (`Papers.arxiv_2008_07423`) |
|:--- |:--- |:--- |
| Section 1, Eq. (1.1) | $H({}_t X) = -\int_0^t \frac{f(x)}{F(t)} \log \frac{f(x)}{F(t)}\,\mathrm{d}x = H(X_{(t)})$ | `pastEntropy`, `pastEntropy_eq_inactivityEntropy` (`Defs.lean`) |
| Section 1, Eq. (1.2) | $m^*(t) = \frac{1}{F(t)} \int_0^t F(t - x)\,\mathrm{d}x = \frac{1}{F(t)} \int_0^t F(x)\,\mathrm{d}x$ | `meanInactivityTime`, `meanInactivityTime_eq_div_integral_sub`, `meanInactivityTime_eq_inactivity_expectation` (`Defs.lean`) |
| Section 1, Eq. (1.3) | $q(t) = f(t) / F(t)$ | `revHazardRate` (`Defs.lean`) |
| Section 1, Eq. (1.4) | $\Lambda^*(t) = \int_t^{+\infty} q(x)\,\mathrm{d}x = -\log F(t)$ | `cumRevHazardRate` (`Defs.lean`), `hasDerivAt_cumRevHazardRate`, `cumRevHazardRate_eq_integral_Ioi_revHazardRate` (`DynamicsAndTransformations.lean`) |
| Section 1, Eqs. (1.5)–(1.6) | $H({}_t X) = -\Lambda^*(t) - \frac{1}{F(t)} \int_0^t f(x) \log f(x)\,\mathrm{d}x = 1 - \frac{1}{F(t)} \int_0^t f(x) \log q(x)\,\mathrm{d}x$ | `pastEntropy_eq_neg_cumRevHazard_sub`, `pastEntropy_eq_one_sub_integral_log_revHazard` (`Defs.lean`) |
| Section 1, Eq. (1.7) | $H'({}_t X) = q(t)[1 - H({}_t X) - \log q(t)]$ | `hasDerivAt_pastEntropy` (`DynamicsAndTransformations.lean`) |
| Section 1, Eqs. (1.8)–(1.9) | $F(t) = \exp(-\int_t^{+\infty} q(x)\,\mathrm{d}x)$, $q(t) = \frac{1 - (m^*(t))'}{m^*(t)}$ | `pastCdf_eq_exp_neg_integral_revHazardRate`, `revHazardRate_eq_one_sub_deriv_meanInactivityTime` (`DynamicsAndTransformations.lean`) |
| Section 2, Eqs. (2.3)–(2.4) | $V({}_t X) = \int_0^t \frac{f(x)}{F(t)} [\log \frac{f(x)}{F(t)}]^2\,\mathrm{d}x - [H({}_t X)]^2 = \frac{1}{F(t)} \int_0^t f(x) (\log f(x))^2\,\mathrm{d}x - (\Lambda^*(t) + H({}_t X))^2 = V(X_{(t)})$ | `pastVarentropy`, `pastVarentropy_eq_sub_sq`, `pastVarentropy_eq_inactivityVarentropy` (`Defs.lean`) |
| Section 2, Example 1 (Item 1) | $X \sim U(0, b)$: $H({}_t X) = \log t$, $V({}_t X) = 0$ | `pastEntropy_uniformPdf`, `pastVarentropy_uniformPdf` (`Examples.lean`) |
| Section 2, Example 1 (Item 2) | $X \sim \mathrm{Exp}(\lambda)$: $H({}_t X)$ and $V({}_t X) = 1 - \frac{\lambda^2 t^2 e^{-\lambda t}}{(1 - e^{-\lambda t})^2}$ | `pastEntropy_expPdf`, `pastVarentropy_expPdf`, `pastVarentropy_expPdf_ne_paperClaimed` (`Examples.lean`) |
| Section 2, Example 1 (Item 3) | $f(x) = 2x$ on $(0, 1)$: $H({}_t X) = \frac{1}{2} + \log(t/2)$, $V({}_t X) = \frac{1}{4}$ | `pastEntropy_linearUnitPdf`, `pastVarentropy_linearUnitPdf_paper_form`, `pastVarentropy_linearUnitPdf` (`Examples.lean`) |
| Section 2, Proposition 1 | $V'({}_t X) = -q(t)[V({}_t X) - (H({}_t X) + \log q(t))^2]$ | `hasDerivAt_pastVarentropy` (`DynamicsAndTransformations.lean`) |
| Section 2, Theorem 1 (i)–(ii) & Eq. (2.6) | Constant $V({}_t X) = v \implies |H({}_t X) + \log q(t)| = \sqrt{v}$; $H({}_t X) + \log q(t) = c \implies V({}_t X) = c^2 + \frac{V(X) - c^2}{F(t)}$ | `abs_pastEntropy_add_log_revHazard_eq_sqrt_of_const`, `pastVarentropy_eq_of_pastEntropy_add_log_revHazard_eq_const` (`DynamicsAndTransformations.lean`) |
| Section 2, Eq. (2.7) & Theorem 2 | $q_\alpha(t) = f(t) / [F(t)]^{1-\alpha}$; $q_{1-c}(t) = e^{c - H(X)}$ iff $H({}_t X) + \log q(t) = c$ | `genRevHazardRate`, `genRevHazardRate_zero` (`Defs.lean`), `genRevHazardRate_eq_exp_iff` (`DynamicsAndTransformations.lean`) |
| Section 2, Eq. (2.8) & Prop. 2 (Eq. (2.9)) | $Y = aX + b$ ($a > 0, b \ge 0$): $H({}_t Y) = H({}_{(t-b)/a} X) + \log a$, $V({}_t Y) = V({}_{(t-b)/a} X)$ | `pastEntropy_linearTransformPdf`, `pastVarentropy_linearTransformPdf` (`DynamicsAndTransformations.lean`) |
| Section 2, Eq. (2.11) & Prop. 3 | Strictly monotonic $Y = \phi(X)$: past entropy and past varentropy for increasing (i) and decreasing (ii) $\phi$ | `pastEntropy_incTransformPdf`, `pastVarentropy_incTransformPdf`, `pastEntropy_decTransformPdf`, `pastVarentropy_decTransformPdf` (`DynamicsAndTransformations.lean`) |
| Section 3 (unnumbered display) | $(\sigma^2(t))^* = \frac{2}{F(t)} \int_0^t \mathrm{d}y \int_0^y F(x)\,\mathrm{d}x - (m^*(t))^2 = \mathrm{Var}(X_{(t)})$ | `varInactivityTime`, `varInactivityTime_eq_inactivity_variance` (`Defs.lean`) |
| Section 3, Theorem 3 (Eqs. (3.1)–(3.3)) | $V({}_t X) \ge (\sigma^2(t))^* [\mathbb{E}(\omega_{(t)}'(X_{(t)}))]^2$ | `cacoullosWeight`, `cacoullos_papathanasiou_inactivity_bound`, `cacoullosWeight_mul_log_deriv_inactivityPdf`, `pastVarentropy_ge_varInactivityTime_mul_sq_expectation_deriv` (`BoundsAndPRHR.lean`) |
| Section 3, Theorem 4 | Log-concave $f \implies V({}_t X) \le 1$ | `pastVarentropy_le_one_of_isLogConcaveDensity` (`BoundsAndPRHR.lean`) |
| Section 4, Eq. (4.1) & unnumbered displays | PRHR model $F^{(a)}(t) = [F(t)]^a$, $q^{(a)}(t) = a q(t)$, $\Lambda^{(a)*}(t) = a \Lambda^*(t)$, parallel system $\max_i X_i$, $H({}_t X^{(a)})$, and $V({}_t X^{(a)})$ | `prhrCdf`, `prhrPdf`, `prhrGamma`, `pastCdf_prhrPdf`, `revHazardRate_prhrPdf`, `cumRevHazardRate_prhrPdf`, `parallelSystem_measure_eq_prhrCdf`, `pastEntropy_prhrPdf_eq_change_of_variables`, `pastVarentropy_prhrPdf_eq_change_of_variables` (`BoundsAndPRHR.lean`) |
