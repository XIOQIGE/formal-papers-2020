# Formalization of *Reconfigurable Intelligent Surface assisted Multi-user Communications: How Many Reflective Elements Do We Need?* (`arXiv:2012.10736v1`)

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing Hongliang Zhang, Boya Di, Zhu Han, H. Vincent Poor, and Lingyang Song, *Reconfigurable Intelligent Surface assisted Multi-user Communications: How Many Reflective Elements Do We Need?* (`arXiv:2012.10736v1`, `RIS_Letter_r1.tex`). All counterexamples referenced below are formalized on canonical real, complex, and matrix carriers under all standing positivity assumptions in [`Papers/arxiv_2012_10736/Errata.lean`](Papers/arxiv_2012_10736/Errata.lean).

### 1. Extraneous Factor of 2 in the Radial Aperture Path-Loss Integral (`RIS_Letter_r1.tex:200, 394`)

- **Source statement (`arXiv:2012.10736v1`, Section III, Proposition 3, and Appendix B, Eq. (29))**:
  Evaluating the improper polar-coordinate integral over the infinite RIS aperture yields
  $$\frac{A z_0^3 \lambda^2}{32\pi^2} \int_0^{+\infty} \frac{1}{\bigl(\rho^2 + (z_0 + z_k)^2 / 4\bigr)^{7/2}} \rho \, d\rho = \frac{2 A z_0^3 \lambda^2}{5\pi^2 (z_0 + z_k)^5}.$$
- **Note**: Substituting $u = \rho^2 + (z_0 + z_k)^2/4$ ($du = 2\rho\,d\rho$) gives
  $$\int_0^{+\infty} \frac{\rho}{\bigl(\rho^2 + (z_0 + z_k)^2 / 4\bigr)^{7/2}} \, d\rho = \frac{1}{5}\left(\frac{(z_0 + z_k)^2}{4}\right)^{-5/2} = \frac{32}{5 (z_0 + z_k)^5}.$$
  Multiplying by $\frac{A z_0^3 \lambda^2}{32\pi^2}$ cancels the factor $32$, giving $\frac{A z_0^3 \lambda^2}{5\pi^2 (z_0 + z_k)^5}$ rather than $\frac{2 A z_0^3 \lambda^2}{5\pi^2 (z_0 + z_k)^5}$ (for example, at $A = z_0 = z_k = \lambda = 1$, the integral equals $\frac{1}{160\pi^2} \ne \frac{2}{160\pi^2}$).
- **Formalization resolution**: `asymptoticChannelGainLimit` and `proposition_channel_path_loss_integral` in [`AsymptoticCapacity.lean`](Papers/arxiv_2012_10736/AsymptoticCapacity.lean) formalize the exact integral value $\frac{A z_0^3 \lambda^2}{5\pi^2 (z_0 + z_k)^5}$, and `proposition_system_capacity_limit_bound` parameterizes $\tilde{C}$ via `βinf : Fin K → ℝ`. The counterexample at $(A, z_0, z_k, \lambda) = (1, 1, 1, 1)$ is proved in `Papers.arxiv_2012_10736.erratum_radial_integral_factor_of_two`.

### 2. Reciprocal Path-Loss vs. Channel-Gain Convention (`RIS_Letter_r1.tex:115, 379`)

- **Source statement (`arXiv:2012.10736v1`, Section II.B, line 115, vs. Appendix B, Eq. (27), line 379)**:
  Section II.B writes $g_n^{km} = (\beta_n^k)^{-1/2} h_n^{km} \Gamma_n$ with $\beta_n^k = \frac{64\pi^3}{A a b \lambda^2} \frac{(l_n d_n^k)^2}{\cos^3(\alpha_n^k)}$, whereas Appendix B Eq. (27) writes $\beta_n^k = \frac{A a b z_0^3 \lambda^2}{64\pi^3 ((x - x_0)^2 + y^2 + z_k^2)((x + x_0)^2 + y^2 + z_0^2)^{5/2}}$, and the subsequent capacity and rate formulas (Eqs. (11), (17), (21)–(24)) place $\bar{\beta}^k$ in the numerator of the SNR.
- **Note**: With $l_n^2 = (x + x_0)^2 + y^2 + z_0^2$, $(d_n^k)^2 = (x - x_0)^2 + y^2 + z_k^2$, and $\cos(\alpha_n^k) = z_0 / l_n$, the expression in Section II.B is the dimensionless free-space path-loss ratio ($\ge 1$ in the far field), whereas Appendix B Eq. (27) is its exact reciprocal (the channel power gain $\le 1$).
- **Formalization resolution**: Both quantities are defined explicitly in [`SystemModel.lean`](Papers/arxiv_2012_10736/SystemModel.lean) as `elementPathLossRatio` and `elementChannelGain`, related by `elementPathLossRatio_mul_elementChannelGain_eq_one`, and `risChannelMatrix` uses the channel power gain convention matching Appendix B Eq. (27) and Eqs. (11), (17), (21)–(24). The strict inequality `ratio ≠ gain` at standard simulation parameters ($A = 1, a = b = 0.02\text{ m}, z_0 = z_k = 25\text{ m}, \lambda = 0.05\text{ m}, x_0 = 50\text{ m}, x = y = 0$) is proved in `Papers.arxiv_2012_10736.erratum_path_loss_reciprocal_convention`.

### 3. Additive Constant `K` vs. `1` in the Product Inequality (`RIS_Letter_r1.tex:284`)

- **Source statement (`arXiv:2012.10736v1`, Section IV.B, Eq. (22))**:
  To express the lower-bound constraint $\hat{\epsilon} \ge \eta$ from Eq. (17), Eq. (22) writes
  $$\prod_{k} \frac{K + \frac{P}{\sigma^2} \Lambda_k \Gamma^2 \bar{\beta}^k N (\mu - 1)}{\left(K + \frac{P}{\sigma^2} \Lambda_k \Gamma^2 \mu \frac{2 A z_0^3 \lambda^2}{5\pi^2(z_0 + z_k)^5}\right)^{\eta}} \ge 1.$$
- **Note**: Each summand in the numerator and denominator of $\hat{\epsilon}$ in Eq. (17) is $\log_2(1 + \cdots)$, so multiplying through by the denominator and exponentiating produces $1 + \cdots$ inside every factor of the product, not $K + \cdots$. Whenever $K \ge 2$, the product inequality with additive constant $K$ is not equivalent to $\hat{\epsilon} \ge \eta$: for $K = 2, \eta = 1/2, \Lambda_k = 1/2, P = 2, \sigma^2 = 1, \Gamma = 1, \bar{\beta}^k = 1, \beta_\infty^k = 1, \mu = 2$, at $N = 1$ we have $\hat{\epsilon} \ge \eta$ while the Eq. (22) product equals $9/4 \ne 1$, and at $N = 0$ we have $\hat{\epsilon} = 0 < 1/2 = \eta$ while the Eq. (22) product equals $1 \ge 1$.
- **Formalization resolution**: `iff_rateToCapacityRatioLowerBound_ge` in [`ElementSizing.lean`](Papers/arxiv_2012_10736/ElementSizing.lean) proves the exact equivalence with additive constant $1$, and `Papers.arxiv_2012_10736.erratum_product_inequality_constant` formalizes the $K = 2$ counterexample.

### Additional Notation Notes

- **Proper complex second moments (`RIS_Letter_r1.tex:115, 173`)**: In Section II.B and Proposition 1, proper complex fading coefficients $h_n^{km}$ (which may follow any i.i.d. $L^2$ proper complex distribution, not only $\mathcal{CN}(0, 1)$) are written as $\mathbb{E}[(h_n^{km})^2] = 1$ rather than $\mathbb{E}[|h_n^{km}|^2] = 1$ and $\mathbb{E}[(h_n^{km})^2] = 0$; `proposition_central_moments` and `proposition_central_clt` in [`AsymptoticCapacity.lean`](Papers/arxiv_2012_10736/AsymptoticCapacity.lean) state the proper complex unit-variance and zero pseudo-variance conditions explicitly for arbitrary i.i.d. $L^2$ proper complex fading.
- **Matrix product order, outer expectation, and strict $K < M$ requirement (`RIS_Letter_r1.tex:260–265`)**: In Section IV.A Eq. (19), $[(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k} = \frac{\mathbb{E}[\mathrm{Tr}\{(\mathbf{H}\mathbf{H}^H)^{-1}\}]}{K \bar{\beta}^k}$ omits the outer $\mathbb{E}$ on the left-hand side and writes $\mathbf{H}\mathbf{H}^H$ in place of $\mathbf{H}^H\mathbf{H}$ for $\mathbf{H} \in \mathbb{C}^{M \times K}$ ($K < M$). Moreover, although Section II.A states $M \ge K$, the inverse complex Wishart expectation in Proposition 6 and Eqs. (19)–(20) carries $(M - K)$ in the denominator and diverges when $M = K$; accordingly, `expected_inv_risChannel_diag_wishart`, `expected_inv_risChannel_trace_wishart`, and `proposition_rate_ratio_lower_bound` in [`ElementSizing.lean`](Papers/arxiv_2012_10736/ElementSizing.lean) require strict $K < M$ and prove the identities for $\mathbb{E}[[(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k}]$ and $\mathbb{E}[\mathrm{Tr}((\mathbf{H}^H\mathbf{H})^{-1})]$ (while the $M = K$ boundary case $\hat{\epsilon} = 0$ is formalized separately in `remark_equal_antennas_users_zero` for Remark 3).

## Source & Attribution

- **Title**: *Reconfigurable Intelligent Surface assisted Multi-user Communications: How Many Reflective Elements Do We Need?*
- **Author(s)**: Hongliang Zhang, Boya Di, Zhu Han, H. Vincent Poor, Lingyang Song
- **Copyright**: Copyright © 2020 Hongliang Zhang, Boya Di, Zhu Han, H. Vincent Poor, Lingyang Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10736 (`arXiv:2012.10736v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This directory contains a Lean 4 formalization of Hongliang Zhang, Boya Di, Zhu Han, H. Vincent Poor, and Lingyang Song, *Reconfigurable Intelligent Surface assisted Multi-user Communications: How Many Reflective Elements Do We Need?* (`arXiv:2012.10736v1`, `RIS_Letter_r1.tex`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders:

- **Section II (`SystemModel`)**: RIS reflective element factor $\Gamma_n = \Gamma e^{-j\theta_n}$, 3D element channel power gain and path-loss ratio (Equations (1)–(3)), effective channel matrix $\mathbf{G} = \mathbf{B}^{1/2}\mathbf{H}^T$, zero-forcing (ZF) precoding matrix $\mathbf{V} = \mathbf{G}^H(\mathbf{G}\mathbf{G}^H)^{-1}$ and normalized beamforming vectors $\mathbf{w}_k = \mathbf{v}_k/\|\mathbf{v}_k\|_F$ (Equations (4)–(6)), received SNR $\gamma_k$ and expected data rate $r_k$ (Equations (7)–(8)), dirty-paper coding (DPC) capacity definitions (Equations (9), (12)), and the inverse Gram matrix simplification of $r_k$ (Proposition 5, Equation (13), Appendix C, Equations (30)–(32)).
- **Section III (`AsymptoticCapacity`)**: Finite-$N$ zero mean, unit second absolute moment, and zero pseudo-variance of the normalized RIS-reflected sum $S_N$ together with phase-shift invariance (Remark 1), convergence in distribution of $S_N$ to $\mathcal{CN}(0, 1)$ via the multivariate Lindeberg–Feller central limit theorem (Proposition 1, Equation (10)), Jensen's upper bound on DPC sum capacity and its complex Wishart evaluation $\mathbb{E}[[\mathbf{G}\mathbf{G}^H]_{k,k}] = \bar{\beta}^k \Gamma^2 M N$ (Proposition 2, Equation (11), Remark 2, Appendix A, Equations (25)–(26)), exact finite-disk and improper 3D radial aperture integrals (Proposition 3, Appendix B, Equations (27)–(29)), and the infinite-RIS asymptotic capacity ceiling $C \le \tilde{C}$ (Proposition 4, Equation (12)).
- **Section IV (`ElementSizing`)**: Convexity of $t \mapsto \log_2(1 + a/t)$ and Jensen's lower bound on the ZF sum-rate $R = \sum_k r_k$ (Equation (18)), inverse complex Wishart diagonal and trace expectations $\mathbb{E}[[(\mathbf{G}\mathbf{G}^H)^{-1}]_{k,k}] = \mathbb{E}[\mathrm{Tr}((\mathbf{H}^H\mathbf{H})^{-1})]/(K\bar{\beta}^k) = (N\Gamma^2\bar{\beta}^k(M - K))^{-1}$ for $K < M$ (Equations (19)–(20)), closed-form rate-to-capacity ratio lower bound $\epsilon \ge \hat{\epsilon}$ (Proposition 6, Equations (17)–(21)), vanishing lower bound when $M = K$ (Remark 3), product equivalence for $\hat{\epsilon} \ge \eta$ and closed-form high-SNR element threshold (Section IV.B, Equations (22)–(24)), BS-antenna vs. RIS-element trade-off monotonicity (Section VI), and a concrete $M = 10, K = 5, N = 100$ simulation parameter witness (Section V).
- **Statement Discrepancies (`Errata`)**: Three statement discrepancies in `arXiv:2012.10736v1` (an extraneous factor of $2$ in the radial aperture integral in Proposition 3 / Eq. (29), reciprocal path-loss vs. channel-gain notation between Section II.B and Appendix B Eq. (27), and an additive $K$ vs. $1$ in Section IV.B Eq. (22)) are documented in `## Formalization Notes` with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2012_10736/Errata.lean). Section V only reports Monte Carlo simulation curves without additional mathematical theorems.

## Module Structure

- [`Papers/arxiv_2012_10736.lean`](Papers/arxiv_2012_10736/): Root entry point importing all formalization modules.
- [`Papers/arxiv_2012_10736/SystemModel.lean`](Papers/arxiv_2012_10736/SystemModel.lean): System model, channel matrix, ZF precoding, DPC capacity definitions, and Proposition 5 (Section II, Section IV, Appendix C).
- [`Papers/arxiv_2012_10736/AsymptoticCapacity.lean`](Papers/arxiv_2012_10736/AsymptoticCapacity.lean): Complex CLT, DPC capacity upper bound, Wishart moment evaluation, radial aperture integrals, and infinite-RIS capacity ceiling (Section III, Appendices A–B).
- [`Papers/arxiv_2012_10736/ElementSizing.lean`](Papers/arxiv_2012_10736/ElementSizing.lean): ZF sum-rate Jensen bound, inverse Wishart expectations, ratio lower bound $\hat{\epsilon}$, high-SNR element sizing, trade-off monotonicity, and non-vacuity witness (Section IV, Sections V–VI).
- [`Papers/arxiv_2012_10736/Errata.lean`](Papers/arxiv_2012_10736/Errata.lean): Compiling counterexamples for the three statement discrepancies in `arXiv:2012.10736v1`.

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2012.10736v1`) | Lean 4 Declarations (`Papers.arxiv_2012_10736`) |
|:--- |:--- |
| Section II.A–B, Eqs. (1)–(3) (Reflection factor, path-loss/channel gain, channel matrix $\mathbf{G}$) | `risReflectionCoeff`, `elementChannelGain`, `elementPathLossRatio`, `elementPathLossRatio_mul_elementChannelGain_eq_one`, `risChannelMatrix`, `risChannelMatrix_mul_conjTranspose` |
| Section II.C, Eqs. (4)–(8) (ZF precoder $\mathbf{V}$, $\mathbf{w}_k$, SNR $\gamma_k$, rate $r_k$) | `zfPrecoderUnnorm`, `zfPrecoderCol`, `zfUserSnr`, `zfUserRate`, `zfPrecoderUnnorm_mul_left` |
| Section III, Proposition 1, Eq. (10) & Remark 1 (Normalized sum moments, phase invariance, CLT) | `risNormalizedSum`, `proposition_central_moments`, `remark_phase_invariance`, `proposition_central_clt` |
| Section III, Proposition 2, Eqs. (9), (11), (25)–(26) & Remark 2 (DPC capacity bound & achievability) | `dpcSystemCapacity`, `proposition_capacity_upper_bound`, `expected_risChannel_diag_wishart`, `proposition_capacity_upper_bound_wishart`, `remark_equal_eigenvalues_achievability`, `remark_scalar_gram_capacity_achievability` |
| Section III, Proposition 3 & Appendix B, Eqs. (27)–(29) (Radial aperture path-loss integral) | `asymptoticChannelGainLimit`, `radialApertureIntegrand`, `proposition_channel_finite_disk_integral`, `proposition_channel_finite_disk_setIntegral`, `proposition_channel_path_loss_integral` |
| Section III, Proposition 4, Eq. (12) (Infinite-RIS capacity ceiling $\tilde{C}$) | `asymptoticCapacityLimit`, `proposition_system_capacity_limit_bound` |
| Section IV, Proposition 5, Eq. (13) & Appendix C, Eqs. (30)–(32) (ZF rate inverse-Gram formula) | `zfColumnNormSq_eq_inv_diag`, `zfUserSnr_eq_inv_diag`, `proposition_zf_user_rate` |
| Section IV.A, Proposition 6, Eqs. (14), (17)–(21) & Remark 3 (Ratio lower bound $\hat{\epsilon}$ & $\mu = 1$ zero bound) | `rateToCapacityRatio`, `rateToCapacityRatioLowerBound`, `logb2_one_add_div_convexOn`, `zf_sum_rate_jensen_lower_bound`, `expected_inv_risChannel_diag_wishart`, `expected_inv_risChannel_trace_wishart`, `proposition_rate_ratio_lower_bound`, `remark_equal_antennas_users_zero` |
| Section IV.B, Eqs. (22)–(24) & Section VI (High-SNR element threshold & antenna trade-off) | `iff_rateToCapacityRatioLowerBound_ge`, `highSnrMinElements`, `high_snr_element_count_iff`, `sufficient_element_count_of_per_user_high_snr`, `element_threshold_antitone_in_antenna_ratio`, `exists_nondegenerate_ris_system_witness` |
