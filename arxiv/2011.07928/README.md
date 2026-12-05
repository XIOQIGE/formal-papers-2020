# Compressive Sensing Based Joint Activity and Data Detection for Grant-Free Massive IoT Access (`arXiv:2011.07928v1`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, derivations, algorithms, complexity formulas, and analytical results in `arXiv:2011.07928v1`.

## Source & Attribution

- **Title**: *Compressive Sensing Based Joint Activity and Data Detection for Grant-Free Massive IoT Access*
- **Author(s)**: Yikun Mei, Zhen Gao, Yongpeng Wu, Wei Chen, Jun Zhang, Derrick Wing Kwan Ng, Marco Di Renzo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2011.07928 (`arXiv:2011.07928v1`); arXiv cs.IT (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Notes

- **Namespace**: Every declaration resides inside `namespace Papers.arxiv_2011_07928` and is exported through `Papers/arxiv_2011_07928.lean`.
- **Empirical Simulation Plots**: All mathematical models, algorithms (Algorithms 1–4), factor-graph and EM derivations (Appendices A–B), computational complexity expressions (Table I), and performance metric definitions ($\mathrm{ADEP}$, $\mathrm{BER}$, and $\mathrm{MSE}$ in Section V, Eqs. (44)–(45)) are formalized; the numerical Monte Carlo simulation plots in Section V (Figs. 5–12) are empirical benchmark curves rather than analytical theorems.
- **Source Discrepancies**: Three typographical discrepancies in the compiled source (the $(1 + c)^2$ vs. $1 + c^2$ factor in Eq. (23), the sum-of-products expansion in Eq. (46), and the $+$ sign before the squared-residual term in Eq. (48)) are documented with genuine-carrier counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Sections & Equations | Key Formalized Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2011_07928/SystemModel.lean` | Section II (Eqs. (1)–(3)), Section III-A/B (Eqs. (4)–(7), Figs. 1–2) | Discrete modulation constellations (`Constellation`, `qpskConstellation`), uplink grant-free SMV/MMV models (`receivedSymbolVec`, `mmvReceivedMatrix`), $\ell_0$ JADD problem (`IsJaddOptimal`), pre-equalized sensing matrices (`preEqualizedSensingMatrix`), slotted common support (`HasCommonSupport`), partial DFT spreading matrices (`partialDftMatrix` on `Matrix.dftMatrix`), and Woodbury LMMSE matrix reduction (`lmmseMatrix_eq_of_isPartialUnitary`, `traceNormalizedLmmse_eq_of_isPartialUnitary`). |
| `Papers/arxiv_2011_07928/PosteriorInference.lean` | Section III-C-1 (Eqs. (8), (14)–(18), (26)–(30)) | Spike-and-slab prior measures (`spikeSlabMeasure`), complex Gaussian density (`complexGaussianPdf`, `complexGaussianPdf_eq_properComplexGaussianPDFReal`), SSL Bayes posterior activity ratio and measure (`sslPosteriorRatio`, `sslPosteriorMeasure`, `sslBayesPosterior_eq`), posterior mean and variance (`sslPosteriorMean`, `sslPosteriorVar`), conditional-expectation orthogonality (`integral_spikeSlabMeasure_sub_sslPosteriorMean_mul_pdf`), and Bayesian activity detectors (`bayesianActivityDetector_iff`, `slotActivityDetector_iff`). |
| `Papers/arxiv_2011_07928/FactorGraph.lean` | Section III-C-2 (Fig. 3, Eqs. (31)–(35)), Appendix B (Eqs. (60)–(65)) | Bipartite ASL factor graph (`AslFactorNode`, `aslFactorGraph`) and tree acyclicity (`aslFactorGraph_isAcyclic`), sum-product forward/backward messages (`aslForwardMsg`, `aslBackwardMsg`), exact extrinsic marginalization (`aslBackwardMsg_eq_extrinsicMarginal`, `aslPosteriorRatio_eq_exactMarginal`, `aslGlobalMarginal_eq_deviceMarginal`), and ASL posterior moments (`aslPosteriorMean`, `aslPosteriorVar`). |
| `Papers/arxiv_2011_07928/ExpectationMaximization.lean` | Section III-C-1/2 (Eqs. (19)–(22), (25), (36)), Appendix A (Eqs. (46)–(59)) | EM noise-variance and sparsity-ratio updates (`emNoiseVarUpdate`, `emSmvSparsityUpdate`, `emSslSparsityUpdate`, `emAslSparsityUpdate`), expected squared-residual decomposition (`expected_residual_sq_eq_emNoiseVarUpdate`), strict global maximization of the noise and sparsity $Q$-objectives (`emNoiseAuxObj_le_max`, `emSparsityAuxObj_le_max`), Dirac score limit (`tendsto_emSparsityScoreExpectation`), leave-one-out ASL stability (`emAslLeaveOneOut_pos_of_single_slot_zero`), and genuine-carrier counterexamples for printed Eqs. (46) & (48). |
| `Papers/arxiv_2011_07928/Initialization.lean` | Section III-C-1 (Eqs. (23)–(24)) | Gaussian soft-thresholding tail second moment on `gaussianPDFReal 0 1` and `cdf (gaussianReal 0 1)` (`phaseTransitionDenom_eq_sub_two_mul_integral`), repaired phase-transition sparsity initialization in $(0, 1]$ (`phaseTransitionInit`, `phaseTransitionInit_mem_Ioc`), benchmark counterexamples for printed Eq. (23) (`phaseTransitionObjRaw_gt_one_witness`, `not_bddAbove_phaseTransitionObjRaw`), and stochastic SNR noise initialization (`snrNoiseInit`, `integral_snrNoiseInit_eq_of_snr`). |
| `Papers/arxiv_2011_07928/OampAlgorithms.lean` | Section III-C-1/2 (Eqs. (9)–(13), Algorithms 1 & 2) | OAMP linear estimator (`oampLeStep`, `oampLeVariance`) and divergence-free nonlinear estimator (`oampNleStep`, `oampNleVariance`), $L^2$ error orthogonality and extrinsic variance identity (`oampNleStep_orthogonality_and_mse`), iterative OAMP-MMV-SSL (`oampSslRun`) and OAMP-MMV-ASL (`oampAslRun`), $T = 1$ reduction (`oampAslStep_finOne_eq_ssl`), and Genie-Aided OAMP support invariance (`genieOampSslStep_preserves_support`). |
| `Papers/arxiv_2011_07928/SicDetection.lean` | Section III-D (Eqs. (37)–(40), Fig. 4, Algorithm 3) | SIC residual cancellation and strict $\ell_0$ reduction (`sicResidualVec_eq_compl_sum`, `l0Norm_sicMasked_lt`), bit-labeled constellations (`BitLabeledConstellation`, `qpskBitLabeled`), exact soft LLR and Bayesian log-odds (`exactBitLlr_eq_bayesLogOdds`), max-log ALLR approximation error bound and low-noise limit (`abs_exactBitLlr_sub_approxBitLlr_le`, `tendsto_mul_exactBitLlr_nhdsGT_zero`), top-$N_{\mathrm{SIC}}$ ranking (`selectTopActiveDevices`), channel codecs (`BlockChannelCodec`, `hardDecisionCodec`), and SIC-based OAMP-MMV (`sicOampSslRun`, `sicOampAslRun`, `sicRun_terminates`). |
| `Papers/arxiv_2011_07928/StateEvolution.lean` | Section IV-A/B (Eqs. (41a)–(43b), Algorithm 4, Table I), Section V (Eqs. (44)–(45)) | Circularly symmetric complex Gaussian law (`ProbabilityTheory.stdComplexGaussianMeasure`, `stdComplexGaussianMeasure_eq_map_prod`), scalar state evolution orthogonality, MMSE optimality, strict variance contraction, and NLE variance bridge (`se_mmse_orthogonality`, `seMmseError_lt_tau`, `seNleError_eq_oampNleVariance`), Monte Carlo SE (`seMcSslRun`, `seMcAslRun`), per-iteration multiplication counts (`sslIterComplexMuls`, `aslIterComplexMuls`), and $\mathrm{ADEP}$, $\mathrm{BER}$, and $\mathrm{MSE}$ metrics (`activityDetectionErrorProb`, `bitErrorRate`, `mmvMeanSquareError`). |

## Formalization Notes

### Source Paper Discrepancies (`arXiv:2011.07928v1`)

Formalization notes and statement discrepancies identified in the compiled LaTeX source
`massive_access_v4.tex` of Yikun Mei, Zhen Gao, Yongpeng Wu, Wei
Chen, Jun Zhang, Derrick Wing Kwan Ng, and Marco Di Renzo, *"Compressive Sensing Based Joint
Activity and Data Detection for Grant-Free Massive IoT Access"*, `arXiv:2011.07928v1` (submitted
November 16, 2020; revised August 23, 2021).

---

### 1. Phase-Transition Sparsity Initialization Formula (Section III-C-1, Eq. (23), )

- **Compiled source location**: Section III-C-1, line 331 (, Eq. (23)),
  cited in Algorithm 1 (line 363), Algorithm 2 (line 507), and Algorithm 4 (line 650).
- **Printed formula vs. intended formula**:
  Equation (23) initializes the prior sparsity ratio $\lambda_{k,t}^0 \in [0, 1]$ using the
  Donoho–Maleki–Montanari $\ell_1$ phase-transition formula cited from Vila and Schniter, *IEEE
  Trans. Signal Process.* 61(19):4658–4672, 2013 (`\cite{EM}`), but prints $(1 + c)^2 \Phi(-c)$
  in place of $(1 + c^2) \Phi(-c)$ in both the numerator and denominator:
  $$\lambda_{k,t}^0 = \frac{M}{K} \max_{c > 0} \frac{1 - 2 K \left[(1 + c)^2 \Phi(-c) - c \phi(c)\right] / M}{1 + c^2 - 2 \left[(1 + c)^2 \Phi(-c) - c \phi(c)\right]}.$$
- **Mathematical consequence on the paper's benchmark domain**:
  Because $(1 + c)^2 \Phi(-c) - c \phi(c) > (1 + c^2)/2$ for small positive $c$, the printed
  denominator $1 + c^2 - 2[(1 + c)^2 \Phi(-c) - c \phi(c)]$ is strictly negative on $(0, c_0)$ and
  crosses zero at a pole $c_0 \in (1/5, 1/4)$ ($c_0 \approx 0.24573$). At the paper's benchmark
  system dimensions $M = 70$, $K = 500$ (Section V, lines 722 and 799):
  - At $c = 1/5 > 0$, the printed objective strictly exceeds $1$
    (`Papers.arxiv_2011_07928.phaseTransitionObjRaw_gt_one_witness`), outside the probability
    domain $[0, 1]$ required by Eq. (8).
  - At $c = 1/4 > 0$, the printed objective is strictly negative
    (`Papers.arxiv_2011_07928.phaseTransitionObjRaw_neg_witness`).
  - Over $c \in (0, \infty)$, the printed objective is unbounded above (`+∞` left-hand limit at
    $c_0$), so the maximum in Eq. (23) does not exist in $\mathbb{R}$
    (`Papers.arxiv_2011_07928.not_bddAbove_phaseTransitionObjRaw`).
- **Formalized repair**:
  Replacing $(1 + c)^2$ by $1 + c^2$ recovers the exact Gaussian soft-thresholding second moment
  $\int_c^\infty (z - c)^2 \phi(z)\,dz = (1 + c^2)\Phi(-c) - c\phi(c)$
  (`Papers.arxiv_2011_07928.phaseTransitionDenom_eq_sub_two_mul_integral`), for which the
  denominator satisfies $D(c) > c^2 > 0$ for all $c > 0$
  (`Papers.arxiv_2011_07928.phaseTransitionDenom_pos`) and the supremum
  `Papers.arxiv_2011_07928.phaseTransitionInit` lies strictly in $(0, 1]$ whenever $0 < M \le K$
  (`Papers.arxiv_2011_07928.phaseTransitionInit_mem_Ioc`).

---

### 2. Joint Log-Likelihood and EM Noise-Variance Objective Sign (Appendix A, Eqs. (46) & (48), , )

- **Compiled source location**: Appendix A, lines 876–880 (,
  Eq. (46)) and lines 891–895 (, Eq. (48)).
- **Printed formulas vs. intended formulas**:
  1. Equation (46) expands $\ln p(\mathbf{X}, \mathbf{Y}) = \ln p(\mathbf{Y} \mid \mathbf{X}) + \ln p(\mathbf{X})$ as a sum of products rather than a sum of logarithms:
     $$\prod_{m=1}^M \prod_{t=1}^T \mathcal{CN}(y_{m,t}; e_{m,t}, \sigma^2) + \prod_{k=1}^K \prod_{t=1}^T p(x_{k,t})$$
     (whereas Eq. (53), , subsequently uses the intended $\sum_{k,t} \ln p(x_{k,t})$).
  2. Equation (48) writes a $+$ sign instead of a $-$ sign before the
     expected squared-residual sum:
     $$Q(\boldsymbol{\theta}, \boldsymbol{\theta}^{i-1}) = -M T \ln \sigma^2 + \sum_{m=1}^M \sum_{t=1}^T \frac{\mathrm{E}\!\left[\lvert y_{m,t} - e_{m,t}\rvert^2 \,\middle|\, \mathbf{Y}; \boldsymbol{\theta}^{i-1}\right]}{\sigma^2}.$$
- **Mathematical consequence**:
  - For every positive Gaussian observation likelihood product and Gaussian-smoothed spike-and-slab
    prior product, the sum of products strictly exceeds the joint log-likelihood
    (`Papers.arxiv_2011_07928.emJointLogLikelihood_lt_raw`), and fails specifically on
    non-degenerate compressed-sensing dimensions $M = 2 < K = 4$, $T = 2$ with QPSK modulation
    and a partial DFT sensing matrix
    (`Papers.arxiv_2011_07928.emJointLogLikelihood_ne_raw_qpsk_partialDft`).
  - With the printed $+$ sign in Eq. (48), for every $M, T > 0$ and non-negative expected residual
    sum $S \ge 0$, the derivative with respect to $\sigma^2 > 0$ is
    $$\frac{\partial Q_{\mathrm{raw}}}{\partial (\sigma^2)} = -\frac{M T}{\sigma^2} - \frac{S}{(\sigma^2)^2} < 0$$
    everywhere on $(0, \infty)$ (`Papers.arxiv_2011_07928.deriv_emNoiseAuxObjRaw_neg`), so
    $Q_{\mathrm{raw}}$ has no critical point on $(0, \infty)$ and the paper's update rule
    $(\sigma^2)^i = S / (M T)$ in Eq. (22) / Eq. (49) is strictly dominated by $S / (2 M T)$
    (`Papers.arxiv_2011_07928.emNoiseAuxObjRaw_not_max`,
    `Papers.arxiv_2011_07928.emNoiseAuxObjRaw_not_max_witness`).
- **Formalized repair**:
  Using the log-factorization identity `Papers.arxiv_2011_07928.emJointLogLikelihood_eq_sum_log`
  and the Gaussian log-density $-M T \ln \sigma^2 - S / \sigma^2$
  (`Papers.arxiv_2011_07928.emNoiseAuxObj`), $(\sigma^2)^i = S / (M T)$ is the unique critical
  point (`Papers.arxiv_2011_07928.deriv_emNoiseAuxObj_eq_zero_iff`) and global maximizer on
  $(0, \infty)$ (`Papers.arxiv_2011_07928.emNoiseAuxObj_le_max`), yielding Eq. (22) / Eq. (49).
