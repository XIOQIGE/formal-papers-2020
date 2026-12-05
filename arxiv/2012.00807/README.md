# Formalization of `arXiv:2012.00807`

Complete Lean 4 formalization of Geoffrey Chinot, Matthias Löffler, and Sara van de Geer,
*On the robustness of minimum norm interpolators and regularized empirical risk minimizers*
(`arXiv:2012.00807`, *The Annals of Statistics*, DOI `10.1214/22-aos2190`).

## Scope

Every compiled definition, lemma, proposition, and theorem in `L1Interpolation.tex` is formalized in `Papers/arxiv_2012_00807/` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. All declarations live inside `namespace Papers.arxiv_2012_00807` and are re-exported from [`Papers/arxiv_2012_00807.lean`](Papers/arxiv_2012_00807/).

Four mathematical discrepancies in the compiled source preprint (Lemma 2.1, Theorem 2.2, Proposition 2.1, and the non-sparse displays of Theorems 3.1–3.2) are documented in [Formalization Notes](#formalization-notes), each paired with both a formalized counterexample to the literal printed statement and a formalized proof of the sharp repaired theorem.

## Source & Attribution

- **Title**: *On the robustness of minimum norm interpolators and regularized empirical risk minimizers*
- **Author(s)**: Geoffrey Chinot, Matthias Löffler, Sara van de Geer
- **Copyright**: Copyright © 2022 Geoffrey Chinot, Matthias Löffler, Sara van de Geer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.00807 (`arXiv:2012.00807`); DOI: https://doi.org/10.1214/22-aos2190; The Annals of Statistics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2012_00807/Defs.lean) | Sec. 2.1–2.3 | `dualNorm`, `normSubdiff`, `predNorm`, `IsMinNormInterpolator`, `IsRERM`, `IsNoiseInterpolator`, `HasSmallBall`, `localRadFixedPoint`, `smallBallCone`, `subdiffLower`, `subdiffUpper` |
| [`DualityAndLowerBound.lean`](Papers/arxiv_2012_00807/DualityAndLowerBound.lean) | Sec. 2.2, 2.4, 5.2, App. D | `hasSmallBall_of_l4_le_l2` (Lemma 2.1, repaired), `noiseInterpolator_norm_eq_sSup`, `noiseInterpolator_norm_bounds` (Lemma 2.2), `minimax_adversarial_lower_bound` (Prop. 2.1, repaired), counterexamples |
| [`GeneralTheory.lean`](Papers/arxiv_2012_00807/GeneralTheory.lean) | Sec. 2.2–2.3, 5.1, 5.3 | `smallBall_quadratic_process_lower_bound_sharp`, `smallBall_interpolator_bound` (Prop. 5.1), `minNormInterpolator_predNorm_le_of_not_mem_cone*` (Prop. 5.2), `minNormInterpolator_error_bound` (Thm. 2.1), `rerm_norm_le` (Lemma 5.1), `rerm_empirical_sq_le` (Lemma 5.2), `rerm_error_bound*` (Thm. 2.2, repaired), `exists_rerm_prob_typo_counterexample` |
| [`GaussianMoments.lean`](Papers/arxiv_2012_00807/GaussianMoments.lean) | Sec. 5.4–5.6 | Gaussian $L_4$-$L_2$ small-ball verification and Rademacher symmetrization identities for vector and matrix Gaussian designs |
| [`GaussianConcentration.lean`](Papers/arxiv_2012_00807/GaussianConcentration.lean) | Sec. 5.4–5.6, App. A–C | Bellec localized Gaussian width (`integral_sSup_inner_sqrt_l1Ball_le_bellec`), sub-gamma maximal $\chi^2$ bound (`integral_sup'_groupNormSq_stdGaussian_le`), Mills-ratio lower tail, sphere $\varepsilon$-net covering, Laurent–Massart $\chi^2$ lower tail, Davidson–Szarek operator-norm tails |
| [`SparseRegressionDefs.lean`](Papers/arxiv_2012_00807/SparseRegressionDefs.lean) | Sec. 3.1, 5.4 | `l1Seminorm`, `linfNorm`, `dualNorm_l1Seminorm`, `invSqrtL1OpNorm`, `maxDiag`, `HasRestrictedEigenvalue`, `localRadFixedPoint_l1_le`, `l1_subdiffLower_ge_half`, `l1_subdiffUpper_le` |
| [`SparseRegressionNoise.lean`](Papers/arxiv_2012_00807/SparseRegressionNoise.lean) | Sec. 5.4, App. A | `sparse_dual_inf_lower_bound`, `sparse_dual_sInf_lower_bound` (Lemma 5.3) |
| [`SparseRegression.lean`](Papers/arxiv_2012_00807/SparseRegression.lean) | Sec. 3.1, 5.4 | `sparseRegression_interpolator_error_bound` (Thm. 3.1, repaired), `sparseRegression_rerm_error_bound` (Thm. 3.2, repaired), `*_of_maxDiag_le_one`, `exists_sparseRegression_unscaled_counterexample` |
| [`GroupLassoDefs.lean`](Papers/arxiv_2012_00807/GroupLassoDefs.lean) | Sec. 3.2, 5.5 | `groupLassoSeminorm`, `dualNorm_groupLassoSeminorm`, `groupImbalance`, `IsGroupSparse`, `localRadFixedPoint_groupLasso_le` |
| [`GroupLassoNoise.lean`](Papers/arxiv_2012_00807/GroupLassoNoise.lean) | Sec. 5.5, App. B | `groupLasso_dual_inf_lower_bound` (Lemma 5.4), `groupLasso_subdiffLower_ge_half`, `groupLasso_subdiffUpper_le` |
| [`GroupLasso.lean`](Papers/arxiv_2012_00807/GroupLasso.lean) | Sec. 3.2, 5.5 | `groupLasso_interpolator_error_bound` (Thm. 3.3), `groupLasso_rerm_error_bound` (Thm. 3.4) |
| [`TraceRegressionDefs.lean`](Papers/arxiv_2012_00807/TraceRegressionDefs.lean) | Sec. 3.3, 5.6 | `nuclearSeminorm`, `dualNorm_nuclearSeminorm`, `normSubdiff_nuclearSeminorm_eq`, `localRadFixedPoint_nuclear_le`, `nuclear_subdiffLower_ge_half`, `nuclear_subdiffUpper_le` |
| [`TraceRegression.lean`](Papers/arxiv_2012_00807/TraceRegression.lean) | Sec. 3.3, 5.6, App. C | `trace_spectral_inf_lower_bound` (Lemma 5.5), `traceRegression_interpolator_error_bound` (Thm. 3.5), `traceRegression_rerm_error_bound` (Thm. 3.6) |
| [`EuclideanRegressionDefs.lean`](Papers/arxiv_2012_00807/EuclideanRegressionDefs.lean) | Sec. 3.4 | `euclideanSeminorm`, `sortedEigenvalue`, `tailEigenSum`, `effectiveRankIndex`, `localRadFixedPoint_euclidean_le` |
| [`EuclideanRegression.lean`](Papers/arxiv_2012_00807/EuclideanRegression.lean) | Sec. 3.4 | `euclidean_dual_inf_lower_bound`, `euclideanRegression_interpolator_error_bound` (Thm. 3.7) |

## Verification

Build and check the full paper with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2012_00807'
```

## Formalization Notes

This file records mathematical discrepancies found in the compiled LaTeX source
`L1Interpolation.tex` (`arXiv:2012.00807`, *On the robustness of
minimum norm interpolators and regularized empirical risk minimizers* by Geoffrey Chinot, Matthias
Löffler, and Sara van de Geer). Each item below is false as literally printed under the paper's
standing assumptions and is accompanied by both a compiling counterexample and a proved sharp
repair in `Papers/arxiv_2012_00807/`.

### 1. Lemma 2.1 (, Section 2.2, line 287): Missing Square in the Paley–Zygmund Factor

- **Compiled statement**: Assumes $\|\langle h, X \rangle\|_{L_4(\mu)} \le B \|\langle h, X \rangle\|_{L_2(\mu)}$ for all $h \in \mathbb{H}$ and concludes that the small-ball condition holds for every $\kappa \in [0, 1]$ with $\delta = (1 - \kappa^2) / B^4$.
- **Mathematical discrepancy**: Applying the Paley–Zygmund inequality to $Z = \langle h, X \rangle^2$ yields
  $$\mathbb{P}(Z \ge \kappa^2 \mathbb{E}[Z]) \ge (1 - \kappa^2)^2 \frac{(\mathbb{E}[Z])^2}{\mathbb{E}[Z^2]} \ge \frac{(1 - \kappa^2)^2}{B^4},$$
  with $(1 - \kappa^2)^2$ rather than $(1 - \kappa^2)$. For the symmetric 4-point distribution $\mu = \frac{9}{20}(\delta_1 + \delta_{-1}) + \frac{1}{20}(\delta_{\sqrt{10}} + \delta_{-\sqrt{10}})$ on $\mathbb{R}$, the exact $L_4$-$L_2$ ratio satisfies $B^4 = 1090 / 361$, and at $\kappa = \sqrt{3/5}$ one has $\mathbb{P}(|X| \ge \kappa \|X\|_{L_2(\mu)}) = 1/10 < 722/5450 = (1 - \kappa^2)/B^4$.
- **Formalized counterexample**: `Papers.arxiv_2012_00807.exists_l4_le_l2_counterexample_linear_paley` in [`DualityAndLowerBound.lean`](Papers/arxiv_2012_00807/DualityAndLowerBound.lean) constructs a non-degenerate real probability measure $\mu$ on $\mathbb{R}$ (`0 < predNormSq μ 1`) and $B \ge 1$, $\kappa \in [0, 1]$ satisfying the $L_4$-$L_2$ condition for all $h \in \mathbb{R}$ (and the repaired bound `HasSmallBall μ κ ((1 - κ^2)^2 / B^4)`) while violating `HasSmallBall μ κ ((1 - κ^2) / B^4)`.
- **Repaired statement**: `Papers.arxiv_2012_00807.hasSmallBall_of_l4_le_l2` and `Papers.arxiv_2012_00807.hasSmallBall_of_l4_le_l2_of_nondegenerate` prove `HasSmallBall μ κ ((1 - κ^2)^2 / B^4)` (used throughout Sections 3.1–3.4 with $\delta = (1 - \kappa^2)^2 / 3$).

### 2. Theorem 2.2 (, Section 2.3, line 410): Missing `1 -` in the Probability Lower Bound

- **Compiled statement**: States that the RERM prediction-error bounds hold "with probability at least $2 \exp(-\delta^2 n / 16)$".
- **Mathematical discrepancy**: This is a typographical omission of "$1 -$": the paper's own proof (Section 5.3, lines 829 and 863) establishes the event with probability at least $1 - 2\exp(-\delta^2 n / 16)$ (and in fact $1 - \exp(-\delta^2 n / 8)$ via Proposition 5.1). As printed, $2\exp(-\delta^2 n / 16) > 1$ for small $n$, which cannot lower-bound a probability.
- **Formalized counterexample**: `Papers.arxiv_2012_00807.exists_rerm_prob_typo_counterexample` in [`GeneralTheory.lean`](Papers/arxiv_2012_00807/GeneralTheory.lean) exhibits a standard Gaussian model satisfying all hypotheses of Theorem 2.2 for which $2\exp(-\delta^2 n / 16) > 1$.
- **Repaired statement**: `Papers.arxiv_2012_00807.rerm_error_bound` proves the bound with probability at least $1 - 2\exp(-\delta^2 n / 16)$, and `Papers.arxiv_2012_00807.rerm_error_bound_sharp` proves the sharper probability $1 - \exp(-\delta^2 n / 8)$.

### 3. Proposition 2.1 (, Section 2.4, line 434): Factor-of-2 Threshold Slip ($\varepsilon^2 / 16$ vs. $\varepsilon^2 / 32$)

- **Compiled statement**: Assumes $0, h_1 \in L$ with $\|\langle h_1, X \rangle\|_{L_2(\mu)}^2 = \varepsilon^2 / 8$ and concludes
  $$\inf_{\tilde h} \sup_{h^* \in L} \sup_{\|\xi\|_2 \le \sqrt{n}\,\varepsilon} \mathbb{P}\!\left(\|\langle \tilde h - h^*, X \rangle\|_{L_2(\mu)}^2 \ge \frac{\varepsilon^2}{16}\right) \ge \frac{3}{8}.$$
- **Mathematical discrepancy**: For any two points $0, h_1$ with squared $L_2(\mu)$-distance $\varepsilon^2 / 8$, the constant midpoint estimator $\tilde h \equiv h_1 / 2$ has squared $L_2(\mu)$ error
  $$\|\langle \tilde h - 0, X \rangle\|_{L_2(\mu)}^2 = \|\langle \tilde h - h_1, X \rangle\|_{L_2(\mu)}^2 = \frac{1}{4}\|\langle h_1, X \rangle\|_{L_2(\mu)}^2 = \frac{\varepsilon^2}{32} < \frac{\varepsilon^2}{16}$$
  deterministically (so the probability of error $\ge \varepsilon^2 / 16$ is $0$, not $\ge 3/8$). In the proof (Appendix D, line 1239), the triangle inequality $\|a + b\|_2 \le \|a\|_2 + \|b\|_2$ squares to $\|a + b\|_2^2 \le 2(\|a\|_2^2 + \|b\|_2^2)$, which requires threshold $\varepsilon^2 / 32$ rather than $\varepsilon^2 / 16$ (alternatively, $\|\langle h_1, X \rangle\|_{L_2(\mu)}^2 = \varepsilon^2 / 4$ would give threshold $\varepsilon^2 / 16$).
- **Formalized counterexample**: `Papers.arxiv_2012_00807.exists_prop_lower_bd_counterexample` in [`DualityAndLowerBound.lean`](Papers/arxiv_2012_00807/DualityAndLowerBound.lean) constructs an explicit standard Gaussian model on $\mathbb{R}$ with $L = \{0, h_1\}$ satisfying $\|\langle h_1, X \rangle\|_{L_2(\mu)}^2 = \varepsilon^2 / 8$ and exhibits the midpoint estimator $\tilde h \equiv h_1 / 2$ achieving probability $0 < 3/8$ at threshold $\varepsilon^2 / 16$.
- **Repaired statement**: `Papers.arxiv_2012_00807.minimax_adversarial_lower_bound` proves the minimax lower bound $\ge 3/8$ at the sharp threshold $\varepsilon^2 / 32$.

### 4. Theorems 3.1 and 3.2 (, , Section 3.1, lines 463 and 489): Missing $\max_i \Sigma_{ii}$ Factor in the Non-Sparse Term

- **Compiled statements**: In the non-sparse displays of Theorem 3.1 (line 463) and Theorem 3.2 (line 489), the prediction error $\|\Sigma^{1/2}(\hat h - h^*)\|_2^2$ (resp. $\|\Sigma^{1/2}(\hat h_\lambda - h^*)\|_2^2$) is bounded by
  $$\left(1 \vee \sup_{\|b\|_1 = 1} \|\Sigma^{-1/2} b\|_1^2 \max_i \Sigma_{ii}\right)\left(\frac{\|\xi\|_2^2}{\beta n} + \|h^*\|_1^2 \frac{\log(p/n)}{n}\right)$$
  (plus $\lambda \|h^*\|_1$ for Theorem 3.2).
- **Mathematical discrepancy**: The prefactor $M(\Sigma) := 1 \vee \bigl(\sup_{\|b\|_1 = 1} \|\Sigma^{-1/2} b\|_1^2 \max_i \Sigma_{ii}\bigr)$ is invariant under rescaling $\Sigma \mapsto \sigma^2 \Sigma$ ($\sigma > 0$), whereas in the noiseless regime ($\xi = 0$) the left-hand side $\|\Sigma^{1/2}(\hat h - h^*)\|_2^2$ scales as $\sigma^2$ while the printed right-hand side is independent of $\sigma$. In the proof (Section 5.4, line 912), the local Rademacher fixed point satisfies $r^*(\gamma)^2 \lesssim (\max_i \Sigma_{ii}) \log(p/n) / n$, so the factor $\max_i \Sigma_{ii}$ multiplies $\|h^*\|_1^2 \log(p/n) / n$ as well as $\|\hat\nu\|_1^2$ (for $\|\hat\nu\|_1^2$, it combines with $\|\Sigma^{-1/2}\|_{1 \to 1}^2$ into $M(\Sigma)$, whereas for $\|h^*\|_1^2$ it remains uncancelled).
- **Formalized counterexample**: `Papers.arxiv_2012_00807.exists_sparseRegression_unscaled_counterexample` in [`SparseRegression.lean`](Papers/arxiv_2012_00807/SparseRegression.lean) constructs, for every $C, c_1, c_2 > 0$ and $\beta < 1$, dimensions $0 < n < p$ satisfying $p \ge c_1 n \log^{1/(1-\beta)}(n)$ and $1 - p\exp(-c_2 n) > 0$, covariance $\Sigma = \sigma^2 I_p$ (with $M(\Sigma) = 1$), $h^* = (1, \dots, 1)$, $\xi = 0$, and $\lambda = 1$, such that both a minimum-$\ell_1$ interpolator $\hat h$ and a Lasso RERM $\hat h_\lambda$ violate the literal unscaled displays with probability $1$ for large $\sigma$.
- **Repaired statements**: `Papers.arxiv_2012_00807.sparseRegression_interpolator_error_bound` and `Papers.arxiv_2012_00807.sparseRegression_rerm_error_bound` in [`SparseRegression.lean`](Papers/arxiv_2012_00807/SparseRegression.lean) prove the sharp bounds carrying $\max_i \Sigma_{ii}$ (`maxDiag hp S`) on the $\|h^*\|_1^2 \log(p/n)/n$ term, and `sparseRegression_interpolator_error_bound_of_maxDiag_le_one` / `sparseRegression_rerm_error_bound_of_maxDiag_le_one` recover the literal printed displays whenever $\max_i \Sigma_{ii} \le 1$.
