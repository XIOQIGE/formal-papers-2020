# On ratio measures of population heterogeneity for meta-analyses (`arXiv:2009.10332v1`)

Lean 4 formalization of the mathematical definitions, algebraic and logit-scale identities,
second-order Taylor-series Delta-method variance and bias approximations, and confidence-interval
properties from Maxwell Cairns and Luke Prendergast, *On ratio measures of population heterogeneity
for meta-analyses* (`arXiv:2009.10332v1`).

## Formalization Notes

The notes below record typographical and algebraic discrepancies identified in the compiled LaTeX
source (`main.tex`, `arXiv:2009.10332v1`) during formalization,
together with their formal resolutions and verified counterexamples in
`Papers/arxiv_2009_10332/ExamplesAndErrata.lean`.

### 1. Cochran's $Q$ Algebraic Expansion (Section 1.1, `main.tex` line 64)

- **Compiled statement**: In `main.tex` (Section 1.1, line 64),
  Cochran's $Q$ statistic is printed as
  $$Q = \sum_{i=1}^K W_i Y_i - S_1^{-1} \sum_{i=i}^K (W_i Y_i)^2$$
  (and the fixed-effect estimator on line 61 is printed as $\widehat{\beta} = \sum_{k=i}^K w_i Y_i$).
- **Note**: The standard Cochran (1954) / Biggerstaff–Tweedie (1997) statistic is
  $$Q = \sum_{i=1}^K W_i (Y_i - \widehat{\beta}_{\mathrm{FE}})^2 = \sum_{i=1}^K W_i Y_i^2 - S_1^{-1} \left(\sum_{i=1}^K W_i Y_i\right)^2.$$
  In the printed formula, the first term has $Y_i$ instead of $Y_i^2$ and the second term sums
  $(W_i Y_i)^2$ instead of squaring the sum $\sum_{i=1}^K W_i Y_i$. For $K = 2$ studies with
  $v_1 = v_2 = 1$ ($W_1 = W_2 = 1$, $S_1 = 2$) and $Y_1 = 0, Y_2 = 4$, the literal printed
  expression evaluates to $(0 + 4) - \frac{1}{2}(0 + 16) = -4 < 0$, violating non-negativity of
  $Q$, whereas Cochran's $Q$ equals $8$.
- **Formalization**: `Papers.arxiv_2009_10332.cochranQ` defines $Q = \sum_i W_i (Y_i - \widehat{\beta}_{\mathrm{FE}})^2$, `cochranQ_eq_sum_sq_sub` proves its exact algebraic expansion, and `erratum_cochranQ_printed_counterexample` in `ExamplesAndErrata.lean` verifies the $K = 2$ counterexample.

### 2. Normalizing Denominator in Small-Variance Asymptotics (Section 3, Examples 1–2, Equations (11)–(12), `main.tex` lines 272 and 287)

- **Compiled statement**: In Section 3, Examples 1 and 2 (`main.tex` lines 272 and 287, Equations (11)
  and (12)), the small-within-study-variance ($v_i \ll \tau^2$) approximations for
  $\mathrm{Var}[\mathrm{logit}(\widehat{M}_1)]$ and $\mathrm{bias}[\mathrm{logit}(\widehat{M}_1)]$
  using the untruncated DerSimonian–Laird estimator $T^2$ are printed as
  $$\mathrm{Var}[\mathrm{logit}(\widehat{M}_1)] \approx \frac{1}{2}\left(S_2 - 2\frac{S_3}{S_1} + \frac{S_2^2}{S_1^2}\right) + \frac{1}{K}\cdot\frac{\tau^2}{\beta^2},$$
  $$\mathrm{bias}[\mathrm{logit}(\widehat{M}_1)] \approx \frac{1}{2}\left[\frac{1}{K}\frac{\tau^2}{\beta^2} - \left(S_2 - 2\frac{S_3}{S_1} + \frac{S_2^2}{S_1^2}\right)\right].$$
- **Note**: As stated on line 267 (`main.tex`), $\mathrm{Var}(T^2) = \mathrm{Var}(Q) / (S_1 - S_2 / S_1)^2$, where Biggerstaff and Tweedie (1997) give $\mathrm{Var}(Q) = 2(K - 1) + 4(S_1 - S_2 / S_1)\tau^2 + 2(S_2 - 2 S_3 / S_1 + S_2^2 / S_1^2)\tau^4$. Dividing $\mathrm{Var}(T^2)$ by $4\tau^4$ and taking $\tau^2 \to \infty$ (with fixed $v_i > 0$) yields
  $$\lim_{\tau^2 \to \infty} \frac{\mathrm{Var}(T^2)}{4\tau^4} = \frac{1}{2(S_1 - S_2 / S_1)^2}\left(S_2 - 2\frac{S_3}{S_1} + \frac{S_2^2}{S_1^2}\right),$$
  which differs from the printed expression by the normalizing factor $(S_1 - S_2 / S_1)^2$ in the
  denominator whenever $S_1 - S_2 / S_1 \neq 1$ (for instance, for $K = 2$, $v_1 = 1$, $v_2 = 2$,
  we have $S_1 - S_2 / S_1 = 2/3$, so $(S_1 - S_2 / S_1)^2 = 4/9 \neq 1$).
- **Formalization**: `PointEstimation.lean` proves the exact Biggerstaff–Tweedie quadratic-form variance (`cochranQVar`) and exact large-$\tau^2$ limits with the $(S_1 - S_2 / S_1)^2$ denominator (`tendsto_dlTauSqUntruncVar_div_atTop`), and `erratum_smallv_denominator_counterexample` in `ExamplesAndErrata.lean` verifies the $K = 2$ discrepancy.

### 3. Minor Typographical Misprints in Displayed Identities (Sections 4.1 & 4.2.4, `main.tex` lines 303, 306, and 381)

- **Inverse-logit back-transformation (`main.tex` line 303)**: Printed as
  $\exp(\rho_i)/[1 + \exp(\rho_i)] = \rho_i$, where the right-hand side is a typographical misprint
  for $\mathrm{logit}^{-1}(\rho_i)$ (cf. Section 3 on line 232, where
  $\mathrm{logit}^{-1}(v) = \exp(v)/(1 + \exp(v))$ is stated correctly). For example, at $\rho = 0$
  we have $\exp(0)/(1 + \exp(0)) = 1/2 \neq 0$. Formalized via `invLogit` (`invLogit_eq_exp_div`)
  in `Measures.lean`, with the $\rho = 0$ counterexample verified in
  `erratum_invLogit_line303_counterexample` (`ExamplesAndErrata.lean`).
- **Logit link display (`main.tex` line 306)**: Printed as
  $\log(\mathrm{CV}_B) = \mathrm{logit}(M_1) = \mathrm{logit}(M_1)/2$, where the rightmost
  numerator is a typographical misprint for $M_2$ (cf. Equation (10) on line 153 and Section 3 on
  line 232). Formalized as `logit (measureM2 tau beta) = 2 * logit (measureM1 tau beta)` in
  `logit_measureM2_eq_two_mul`.
- **PropImp trigonometric constraint (`main.tex` line 381)**: Printed as
  $[1.96 \sin^2(\theta_1) + 1.96 \cos^2(\theta_1)] = 1.96^2$, omitting the exponent on the
  left-hand factor $1.96$. Formalized for arbitrary $z \in \mathbb{R}$ as
  `(z * Real.sin theta) ^ 2 + (z * Real.cos theta) ^ 2 = z ^ 2` in `z_sin_sq_add_z_cos_sq`.

## Source & Attribution

- **Title**: *On ratio measures of population heterogeneity for meta-analyses*
- **Author(s)**: Maxwell Cairns, Luke Prendergast
- **Copyright**: Copyright © 2020 Maxwell Cairns, Luke Prendergast (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.10332 (`arXiv:2009.10332v1`); arXiv stat.ME (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are formalized in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms:

- **Sections 1–2 (`Measures.lean`)**: Inverse-variance weights $W_i = 1/v_i$, power sums $S_r$,
  fixed-effect and random-effects estimators, Cochran's $Q$ and its algebraic identity, the
  DerSimonian–Laird estimator $T^2$, Higgins–Thompson $I^2$, the Diamond Ratio $\mathrm{DR}$,
  the between-study coefficient of variation $\mathrm{CV}_B = \tau / |\beta|$, Crippa et al.'s
  $R_b$, the $[0, 1]$-bounded heterogeneity measures $M_1 = \tau / (\tau + |\beta|)$ and
  $M_2 = \tau^2 / (\tau^2 + \beta^2)$, their reciprocal and $\mathrm{CV}_B$ link identities,
  their logit-scale links $\mathrm{logit}(M_1) = \log(\mathrm{CV}_B)$ and
  $\mathrm{logit}(M_2) = 2\log(\mathrm{CV}_B)$, and Remark 1 on meta-regression moderator
  dependence.
- **Section 3 & Appendix A (`PointEstimation.lean`)**: Second-order Taylor expansion of
  $\mathrm{logit}(\widehat{M}_1) = \frac{1}{2}\log(\widehat{\tau}^2) - \log|\widehat{\beta}|$
  with exact remainder identity and cubic error bound, Theorem 1 (Delta-method first-order
  approximate variance and second-order approximate bias of $\mathrm{logit}(\widehat{M}_1)$),
  Corollary 1 (scaling factors $4$ and $2$ for $\mathrm{logit}(\widehat{M}_2)$), and Examples 1–2
  (Biggerstaff–Tweedie quadratic-form variance of Cochran's $Q$, untruncated DerSimonian–Laird
  variance, and small-within-study-variance limits).
- **Section 4 (`ConfidenceIntervals.lean`)**: Logit-scale and back-transformed Wald-type
  confidence intervals, conservative absolute-value and squared-parameter interval mappings,
  monotonicity and reciprocal-inversion derivations for fixed-parameter, joint, and
  $\alpha$-adjusted intervals, deterministic and Bonferroni probabilistic coverage bounds, the
  PropImp interval estimator and its three special-case inclusions ($\theta = \pi/4, \pi/2, 0$),
  and the zero-denominator obstruction for MOVER-R when the interval for $\beta$ straddles zero.
- **Section 6 & Source Notes (`ExamplesAndErrata.lean`)**: Algebraic consistency checks for the
  three published meta-analysis datasets in Tables 3 and 5 (Normand 1999, Bangert-Drowns et al.
  2004, Zhu et al. 2020) and explicit counterexamples for compiled typographical discrepancies
  documented in `## Formalization Notes`.

Empirical Monte Carlo R simulation studies in Section 2.5 (Table 2 and Figure 2) and Section 5
(Table 4 and Figures 3–5) are numerical experiments rather than mathematical theorems and are not
formalized.

## Module Map

- `Papers/arxiv_2009_10332/Measures.lean` — Meta-analysis heterogeneity statistics and ratio
  measures $I^2, \mathrm{DR}, \mathrm{CV}_B, R_b, M_1, M_2$ (Sections 1–2, Remark 1).
- `Papers/arxiv_2009_10332/PointEstimation.lean` — Second-order Taylor expansion, Delta-method
  variance and bias approximations, and small-variance limits (Section 3, Theorem 1, Corollary 1,
  Appendix A).
- `Papers/arxiv_2009_10332/ConfidenceIntervals.lean` — Wald-type, fixed-parameter, joint,
  $\alpha$-adjusted, and PropImp confidence intervals and MOVER-R analysis (Section 4).
- `Papers/arxiv_2009_10332/ExamplesAndErrata.lean` — Dataset consistency checks for Tables 3 and 5
  (Section 6) and counterexamples for source formula discrepancies (`## Formalization Notes`).
