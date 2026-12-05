# NOMA-Based Cooperative Relaying with Receive Diversity in Nakagami-$m$ Fading Channels (`arXiv:2011.11692v1`)

Formalization in Lean 4 of *NOMA-Based Cooperative Relaying with Receive Diversity in Nakagami-$m$ Fading Channels* by Vaibhav Kumar, Barry Cardiff, and Mark F. Flanagan (`arXiv:2011.11692v1`, *IEEE Open Journal of the Communications Society*, Nov. 2020).

All definitions, propositions, theorems, and corollaries are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv-2011.11692.lean`](Papers/arxiv_2011_11692/) — root export umbrella for `Papers.arxiv_2011_11692`.
- [`Papers/arxiv-2011.11692/SystemModel.lean`](Papers/arxiv_2011_11692/SystemModel.lean) — Section II system model over independent integer-shape Nakagami-$m$ fading channels (`TauCeti.Probability.nakagamiMeasure`), SC and MRC effective channel gains, decoding SINR/SNR expressions, ergodic rate expectation and tail-integral identities, outage probability product factorizations, and joint inhabitation on a concrete Nakagami-$m$ channel space (`exists_nakagami_channel_model`).
- [`Papers/arxiv-2011.11692/SelectionCombining.lean`](Papers/arxiv_2011_11692/SelectionCombining.lean) — Section III-A, Section III-C, and Appendix A: multinomial survival-function expansions for SC bottleneck gains, closed-form ergodic rates (`ergodicRateS1SC_eq_closed`, Theorem 1; `ergodicRateS2SC_eq_closed`, Proposition 1; `ergodicRateSC_eq_closed`), Rayleigh ($m = 1$) and single-antenna ($N_r = N_d = 1$) specializations, and closed-form outage probability (`outageProbSC_eq_closed`).
- [`Papers/arxiv-2011.11692/MaximalRatioCombining.lean`](Papers/arxiv_2011_11692/MaximalRatioCombining.lean) — Section IV-A, Section IV-C, and Appendix B: Gamma distribution of MRC link gains, closed-form ergodic rates (`ergodicRateS1MRC_eq_closed`, Theorem 2; `ergodicRateS2MRC_eq_closed`, Proposition 2; `ergodicRateMRC_eq_closed`), Rayleigh ($m = 1$) and single-antenna specializations, and closed-form outage probability (`outageProbMRC_eq_closed`).
- [`Papers/arxiv-2011.11692/HighSNRAsymptotics.lean`](Papers/arxiv_2011_11692/HighSNRAsymptotics.lean) — Sections III-B, IV-B, and V: high-SNR ergodic rate limits for $s_1$, digamma-Gamma high-SNR approximations for $s_2$, multiplexing-gain slope $\frac{1}{2}\log_2 \rho + \mathcal{O}(1)$ for CRS-NOMA and CRS-OMA, high-SNR saturation $\bar{C}_{\mathrm{NOMA}}(\rho) - \bar{C}_{\mathrm{OMA}}(\rho) = \mathcal{O}(1)$, and joint non-vacuity instantiation (`highsnr_channel_model_nonvacuous`).
- [`Papers/arxiv-2011.11692/DiversityAndOptimization.lean`](Papers/arxiv_2011_11692/DiversityAndOptimization.lean) — Sections III-D, IV-D, and V: small-argument regularized incomplete Gamma asymptotics at $0^+$ (with the corrected $1/\Gamma(m+1)$ leading coefficient in Eq. (15) and a compiling counterexample), full diversity order $\min\{m_{sd}N_d, m_{sr}N_r, m_{rd}N_d\}$ for SC and MRC (`diversityOrderSC_eq`, `diversityOrderMRC_eq`), unimodal threshold minimization at $a_2^* = 1/(2 + \theta)$ (and Nakagami CCDF-product reductions `outageProbSC_le_iff_ccdf_prod_ge_nakagami`, `outageProbMRC_le_iff_ccdf_prod_ge_nakagami`), pathwise/statistical dominance of MRC over SC (`ergodicRateSC_le_mrc`, `outageProbMRC_le_outageProbSC`), and joint non-vacuity instantiation (`joint_nakagami_model_nonvacuous`).
- [`PaperLib/Analysis/SpecialFunctions/IncompleteGammaLaplace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/IncompleteGammaLaplace.lean) — reusable library module establishing integer-order Laplace and logarithmic-Mellin integral identities for incomplete Gamma and digamma functions (`Real.integral_Ioi_pow_mul_exp_neg_div_one_add_mul`, `Real.integral_Ioi_pow_mul_exp_neg_mul_log`).

## Scope & Notes

- Every mathematical definition, theorem, proposition, integral/series evaluation, asymptotic limit, diversity-order law, threshold monotonicity/unimodality property, and MRC-vs-SC dominance inequality in `arXiv:2011.11692v1` is formalized and proved under standard Lean axioms.
- Section V numerical search tables over discrete grid points $a_2 \in \{0.01, 0.02, \dots, 0.24\}$ and simulation curve plots (Figs. 2–8) are grounded by the exact analytical formulas, threshold monotonicity/unimodality theorems (`delta1_strictMonoOn_a2`, `delta2_strictAntiOn_a2`, `delta2_strictMonoOn_a2`, `delta2_min_le`, `delta2_unique_min`, `delta2_min_at_R_one`), and MRC-vs-SC dominance theorems (`ergodicRateSC_le_mrc`, `outageProbMRC_le_outageProbSC`).
- See `## Formalization Notes` for the leading-coefficient factor in Eq. (15) of `arXiv:2011.11692v1`.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of *NOMA-Based Cooperative Relaying with Receive Diversity in Nakagami-$m$ Fading Channels* (`arXiv:2011.11692v1`, `open.tex`) during formalization.

### 1. Missing Factor $1/m$ in the Small-Argument Leading Coefficient of $\mathcal{T}(m, \Omega, x)$ (Section III-D, Eq. (15))

- **Location**: `open.tex`, Section III-D (SC diversity analysis), Eq. (15) (`open.tex:271-275`), and Eq. (16) (`open.tex:277-282`).
- **Note**: For $\mathcal{T}(m, \Omega, x) \triangleq \frac{1}{\Gamma(m)}\gamma\!\left(m, \frac{mx}{\Omega}\right)$ with $m \in \mathbb{Z}_+$ and $\Omega > 0$, Eq. (15) writes the double power-series expansion and extracts the $(\beta, \delta) = (0, 0)$ term as
  $$\mathcal{T}(m, \Omega, x) = \sum_{\beta = 0}^{\infty} \sum_{\delta = 0}^{\infty} \frac{(-1)^{\beta}}{\beta !\,\Gamma(m + \delta + 1)} \left(\frac{mx}{\Omega}\right)^{m + \beta + \delta} = \frac{1}{\Gamma(m)}\left(\frac{m}{\Omega}\right)^m x^m + \mathscr{O}\!\left(x^{m+1}\right),$$
  setting $\mathfrak{C}(m, \Omega) \triangleq \frac{1}{\Gamma(m)}\left(\frac{m}{\Omega}\right)^m$. However, evaluating the $(\beta, \delta) = (0, 0)$ summand gives $\frac{1}{\Gamma(m + 1)} = \frac{1}{m\,\Gamma(m)}$ rather than $\frac{1}{\Gamma(m)}$, omitting a factor of $1/m$ whenever $m \ge 2$ (the two expressions coincide only for $m = 1$).
- **Counterexample**: Under the standing assumptions $m \in \mathbb{Z}_+$ and $\Omega > 0$, take $m = 2$ and $\Omega = 2$. Then $\mathcal{T}(2, 2, x) = P(2, x) = 1 - (1 + x)e^{-x}$ satisfies
  $$\lim_{x \to 0^+} \frac{\mathcal{T}(2, 2, x)}{x^2} = \frac{1}{\Gamma(3)}\left(\frac{2}{2}\right)^2 = \frac{1}{2} \neq 1 = \frac{1}{\Gamma(2)}\left(\frac{2}{2}\right)^2,$$
  so $\mathcal{T}(2, 2, x) - \frac{1}{\Gamma(2)}\left(\frac{2}{2}\right)^2 x^2$ is not $\mathscr{O}(x^3)$ as $x \to 0^+$. This counterexample is formalized and proved in `Papers.arxiv_2011_11692.erratum_eq226_counterexample` (`Papers/arxiv-2011.11692/DiversityAndOptimization.lean`).
- **Formalization**: Replace $\frac{1}{\Gamma(m)}$ in the leading coefficient $\mathfrak{C}(m, \Omega)$ of Eq. (15) and Eq. (16) by $\frac{1}{\Gamma(m + 1)} = \frac{1}{m\,\Gamma(m)}$, yielding
  $$\mathcal{T}(m, \Omega, x) = \frac{1}{\Gamma(m + 1)}\left(\frac{m}{\Omega}\right)^m x^m + \mathscr{O}\!\left(x^{m+1}\right) \qquad (x \to 0^+),$$
  formalized in `Papers.arxiv_2011_11692.regularizedGamma_scaled_sub_isBigO` and `Papers.arxiv_2011_11692.tendsto_regularizedGamma_scaled_div_pow`. The diversity order $\min\{m_{sd}N_d, m_{sr}N_r, m_{rd}N_d\}$ in Section III-D and Section IV-D is unaffected because the strictly positive constant factor $(1/m)^N$ cancels in $\lim_{\rho \to \infty} (-\ln P_{\mathrm{out}}(\rho) / \ln \rho)$.

## Source & Attribution

- **Title**: *NOMA-Based Cooperative Relaying with Receive Diversity in Nakagami-m Fading Channels*
- **Author(s)**: Vaibhav Kumar, Barry Cardiff, Mark F. Flanagan
- **Copyright**: Copyright © 2020 Vaibhav Kumar, Barry Cardiff, Mark F. Flanagan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.11692 (`arXiv:2011.11692v1`); IEEE Open Journal of the Communications Society (IEEE OJ-COMS), Nov. 2020
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
