# Improved User Fairness in Decode-Forward Relaying Non-orthogonal Multiple Access Schemes with Imperfect SIC (`arXiv:2004.12353v1`)

## Formalization Notes

The following discrepancies in the compiled source `kara_draft.tex` (`arXiv:2004.12353v1`) were identified during formalization, repaired in the main formalization modules, and verified via explicit counterexamples in `Papers/arxiv_2004_12353/ErrataCounterexamples.lean`:

1. **Upper integration limit in Ergodic Capacity integrals (Section III.A, Eqs. (20) and (23), `kara_draft.tex:652, 669`)**:
   - **Source statement**: Eqs. (20) and (23) write the improper integral for $C_1$ and $C_2$ over $(0, \infty)$:
     $$C_1 = \frac{1}{2\ln 2}\int_0^\infty \frac{\exp\!\left(-\frac{z}{(\alpha_1 - \alpha_2 z)\rho_s \sigma_{s,r}^2} - \frac{z}{(\beta_1 - \beta_2 \Xi_1 z)\rho_r \sigma_{r,1}^2}\right)}{1 + z}\,dz$$
     and analogously for $C_2$.
   - **Note**: Because $Z_i = \min\{\mathrm{SINR}_i^{(s,r)}, \mathrm{SINR}_i^{(r,i)}\}$ is bounded above by the interference ceiling $\eta_1 = \min\{\alpha_1/\alpha_2, \beta_1/(\Xi_1 \beta_2)\}$ (or $\alpha_1/\alpha_2$ when $\Xi_1 = 0$), its survival function $1 - F_{Z_i}(z)$ vanishes identically for $z \ge \eta_i$. Beyond the poles $\alpha_1/\alpha_2$ and $\beta_1/(\Xi_1 \beta_2)$, the denominators $\alpha_1 - \alpha_2 z$ and $\beta_1 - \beta_2 \Xi_1 z$ become negative, making the exponential integrand exceed $(1 + z)^{-1}$ and hence non-integrable on $(0, \infty)$ (`not_integrableOn_paperEcIntegrand1_Ioi`, `exists_paperEcIntegrand1_not_integrableOn_Ioi`, `not_integrableOn_paperEcIntegrand2_Ioi`).
   - **Amended form**: Restrict the domain of integration to $(0, \eta_i)$ in `ecIntegralR1` and `ecIntegralR2` (`ErgodicCapacity.lean`).

2. **Omitted $1 +$ inside the logarithm of high-SNR Ergodic Capacity limits (Section III.A, Eqs. (21) and (24), `kara_draft.tex:658, 674`)**:
   - **Source statement**: Eqs. (21) and (24) state $C_i \approx \frac{1}{2}\log_2 \eta_i$ as $\rho_s, \rho_r \to \infty$.
   - **Note**: Since $R_i = \frac{1}{2}\log_2(1 + Z_i)$ and $Z_i \to \eta_i$ almost surely as $\rho_s, \rho_r \to \infty$, the true high-SNR limit is $\frac{1}{2}\log_2(1 + \eta_i)$. When $\eta_i < 1$ (for example, $\alpha_1 = 3/5, \alpha_2 = 2/5, \beta_1 = 1/5, \beta_2 = 4/5, \Xi_1 = 1/2$, giving $\eta_1 = 1/2$), $\frac{1}{2}\log_2 \eta_1 = -1/2 < 0$, whereas $C_1 \ge 0$ (`paperHighSnrEc1_lt_zero_of_lt_one`, `paperHighSnrEc2_lt_zero_of_lt_one`).
   - **Amended form**: Use $\frac{1}{2}\log_2(1 + \eta_i)$ for finite-SNR strict upper bounds and asymptotic high-SNR limits in `ergodicCapacityR1_lt_highSNR`, `ergodicCapacityR2_lt_highSNR`, `ergodicCapacityC1_lt_highSNR`, `ergodicCapacityC2_lt_highSNR`, `tendsto_ergodicCapacityR1_of_tendsto`, `tendsto_ergodicCapacityR1_atTop`, `tendsto_ergodicCapacityR2_of_tendsto`, `tendsto_ergodicCapacityR2_atTop`, `tendsto_ergodicCapacityC1_of_tendsto`, and `tendsto_ergodicCapacityC2_of_tendsto` (`ErgodicCapacity.lean`), with the SINR ceilings $\eta_i$ defined by `etaR1`, `etaR2`, `etaC1`, `etaC2` (and `ecUpperR1`, `ecUpperR2`, `ecUpperC1` for the integration bounds).

3. **Omitted saturation $P_i(\mathrm{out}) = 1$ above the interference ceiling in Outage Probability (Section III.B, Eqs. (28) and (29), `kara_draft.tex:698, 705`)**:
   - **Source statement**: Eqs. (28) and (29) state $P_i(\mathrm{out}) = 1 - \exp(\dots)$ unconditionally for all target rates $\acute{R}_i$ ($\phi_i = 2^{2\acute{R}_i} - 1$).
   - **Note**: When $\phi_i \ge \eta_i$, the event $Z_i < \phi_i$ has probability $1$. When $\phi_i$ exceeds both hop poles (for example, $\alpha_1 = 0.8, \alpha_2 = 0.2, \beta_1 = 0.2, \beta_2 = 0.8, \Xi_1 = 0.1$, and $\acute{R}_1 = 2$ so $\phi_1 = 15$), the unguarded exponential formula becomes strictly negative (`paperOp1_neg_of_gt_ceilings`, `exists_paperOp1_neg_witness`).
   - **Amended form**: Define `outageFormulaR1`, `outageFormulaR2`, `outageFormulaC1`, and `outageFormulaC2` piecewise, taking value $1$ when $\phi_i$ reaches or exceeds either hop's interference ceiling (`OutageProbability.lean`).

4. **Swapped power-allocation indices in QPSK SIC BEP parameters (Section III.C, Eqs. (35), (37), and (39)–(40), `kara_draft.tex:748, 757, 769`)**:
   - **Source statement**: For $M_1 = M_2 = 4$ (QPSK) in Phase 1 of R-DFNOMA ($\alpha_1 > \alpha_2$), line 748 lists $\nu_{2,q}^{(s,r)} = \bigl[\frac{\alpha_1}{2}, \frac{(\sqrt{\alpha_2} - \sqrt{\alpha_1})^2}{2}, \frac{(\sqrt{\alpha_2} + \sqrt{\alpha_1})^2}{2}, \frac{(2\sqrt{\alpha_2} - \sqrt{\alpha_1})^2}{2}, \frac{(2\sqrt{\alpha_2} + \sqrt{\alpha_1})^2}{2}\bigr]$, line 757 equates Phase-2 ML parameters $(L_2^{(r,2)}, \varsigma_{2,q}^{(r,2)}, \nu_{2,q}^{(r,2)})$ directly to Phase-1 parameters without substituting $(\alpha_1, \alpha_2) \mapsto (\beta_2, \beta_1)$, and line 769 (printed immediately after Eq. (40) and governing both conditional Eq. (39) and averaged Eq. (40)) similarly copies $(L_2^{(s,r)}, \varsigma_{2,q}^{(s,r)}, \nu_{2,q}^{(s,r)})$ unchanged into $(L_1^{(r,1)}, \varsigma_{1,q}^{(r,1)}, \nu_{1,q}^{(r,1)})$ without substituting $(\alpha_1, \alpha_2) \mapsto (\beta_2, \beta_1)$.
   - **Note**: In Phase 1 of R-DFNOMA, $x_1$ is the higher-power symbol ($\alpha_1 > \alpha_2$) and $x_2$ is the lower-power symbol decoded after SIC; therefore the roles of $(\alpha_1, \alpha_2)$ in the conventional near-user QPSK SIC formula ($\alpha_2^* > \alpha_1^*$) are swapped (`paperEq35CondBep_lt_trueQpskSicCondBep_witness`). Likewise, Phase 2 uses power split $(\beta_2, \beta_1)$ with $\beta_2 > \beta_1$ rather than $(\alpha_1, \alpha_2)$ (`paperEq37CondBep_ne_trueQpskMlCondBep_witness`, `paperEq40CondBep_ne_trueQpskSicCondBep_witness`).
   - **Amended form**: Parameterize `qpskFarNu wHi wLo` and `qpskNearNu wHi wLo` by the higher-power weight $w_{\mathrm{hi}}$ and lower-power weight $w_{\mathrm{lo}}$, evaluated at $(w_{\mathrm{hi}}, w_{\mathrm{lo}}) = (\alpha_1, \alpha_2)$ in Phase 1 of R-DFNOMA and $(w_{\mathrm{hi}}, w_{\mathrm{lo}}) = (\beta_2, \beta_1)$ in Phase 2 (`BitErrorProbability.lean`).

5. **Factor of $2$ and triple-sum normalization in intermediate BEP expressions (Section III.C, Eqs. (30)–(31), `kara_draft.tex:713, 722`)**:
   - **Source statement**: Eq. (30) subtracts $N_i(x_i \to \hat{x}_i) \cap N_i(\hat{x}_i \to \tilde{x}_i)$ once rather than twice, and Eq. (31) writes an unnormalized triple sum over $k, l \ne k, p \ne l$.
   - **Note**: Simultaneous bit errors in both hops cancel modulo $2$, giving $|E_1 \triangle E_2| = |E_1| + |E_2| - 2|E_1 \cap E_2|$ and $P(E_1 \triangle E_2) = p_1 + p_2 - 2 p_1 p_2$ (which the paper correctly uses in Eq. (32)), whereas subtracting once gives the union probability $p_1 + p_2 - p_1 p_2$ (`paperEq30Prob_gt_trueE2eBep`, `paperEq30Prob_witness`, `paperEq31TripleSum_gt_one_witness`).
   - **Amended form**: Formalize the exact symmetric-difference bit error law `e2eBep pHop1 pHop2 = pHop1 * (1 - pHop2) + (1 - pHop1) * pHop2` from Eq. (32) (`BitErrorProbability.lean`).

## Source & Attribution

- **Title**: *Improved User Fairness in Decode-Forward Relaying Non-orthogonal Multiple Access Schemes with Imperfect SIC*
- **Author(s)**: Ferdi Kara, Hakan Kaya
- **Copyright**: Copyright © 2020 Ferdi Kara, Hakan Kaya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.12353 (`arXiv:2004.12353v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers the analytical definitions, derivations, performance expressions, and fairness comparisons in `kara_draft.tex` (`arXiv:2004.12353v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with reusable probability-theoretic foundations in `PaperLib`:

- **Reusable `PaperLib` modules**:
  - `PaperLib/Probability/Distributions/ComplexGaussianFading.lean`: real/imaginary coordinate independence, Rayleigh amplitude pushforwards, exponential squared-norm pushforwards, almost-sure non-vanishing, and phase-compensated division laws for scalar proper complex Gaussian variables $\mathcal{CN}(m, v)$.
  - `PaperLib/Probability/GaussianTail/ExponentialExpectation.lean`: exact Simon–Alouini Rayleigh-fading expectations $\mathbb{E}_{\Gamma \sim \mathrm{Exp}(r)}[Q(\sqrt{2 c \Gamma})] = \frac{1}{2}(1 - \sqrt{c / (r + c)})$, finite linear combinations, parameter monotonicity, and high-SNR limits.
- **Paper modules (`namespace Papers.arxiv_2004_12353`)**:
  - `Papers/arxiv_2004_12353/SystemModel.lean`: path-loss variance $\sigma_{i,k}^2 = \mu d_{i,k}^{-\tau}$, independent Rayleigh fading links $h_{s,r}, h_{r,1}, h_{r,2}$, baseband superposition signals, ML/SIC decision metrics, and instantaneous SINRs for Reversed DF-NOMA (R-DFNOMA) and Conventional DF-NOMA (C-DFNOMA) (Section II, Eqs. (1)–(17)).
  - `Papers/arxiv_2004_12353/ErgodicCapacity.lean`: achievable Shannon rates, high-SNR interference ceilings $\eta_1, \eta_2$, repaired single-integral ergodic capacity representations over $(0, \eta_i)$, finite-SNR strict upper bounds, and asymptotic high-SNR capacity limits (Section III.A, Eqs. (18)–(24)).
  - `Papers/arxiv_2004_12353/OutageProbability.lean`: target SINR thresholds $\phi_i = 2^{2\acute{R}_i} - 1$, piecewise-saturated closed-form outage probabilities, SNR/rate/SIC monotonicity, and high-SNR outage floors (Section III.B, Eqs. (25)–(29)).
  - `Papers/arxiv_2004_12353/BitErrorProbability.lean`: two-hop end-to-end bit error law, Rayleigh-faded Gaussian $Q$-function linear combinations, first-principles AWGN derivations of Gray-coded QPSK ($M_1 = M_2 = 4$) ML and post-SIC conditional BEPs, and closed-form end-to-end ABEPs (Section III.C, Eqs. (30)–(42)).
  - `Papers/arxiv_2004_12353/UserFairness.lean`: proportional fairness indices ($PF_c, PF_o, PF_e$), minimax comparison metrics, analytical fairness and worst-user dominance proofs comparing R-DFNOMA and C-DFNOMA under symmetric user channels, and concrete parameter witnesses (Section III.D & Section IV, Eqs. (43)–(47)).
  - `Papers/arxiv_2004_12353/ErrataCounterexamples.lean`: explicit counterexamples and proofs documenting five formula discrepancies in `arXiv:2004.12353v1` (detailed in `## Formalization Notes`).

Numerical Monte Carlo simulation plots in Section IV (Figures 2–16) are empirical validations of the analytical formulas above; the underlying analytical formulas, asymptotic limits, and fairness/dominance properties discussed in Section IV are formally proved in `ErgodicCapacity.lean`, `OutageProbability.lean`, `BitErrorProbability.lean`, and `UserFairness.lean`.
