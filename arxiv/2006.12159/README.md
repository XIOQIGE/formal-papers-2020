# Covert Communications with Constrained Age of Information (`arXiv:2006.12159v1`)

Lean 4 formalization of Yida Wang, Shihao Yan, Weiwei Yang, and Yueming Cai, *Covert Communications with Constrained Age of Information* (`arXiv:2006.12159v1`, `cs.IT` / `eess.SP` / `math.IT`).

## Scope

- **Source version**: `arXiv:2006.12159v1` (`creation1.tex`, together with diagrams `System_model2.eps` and `Table.eps`).
- **Mathematical scope**: All compiled definitions, intermediate derivations, Lemma 1, Theorems 1–4, Remarks 1–2, Appendix A, and Appendix B are formalized in full inside `namespace Papers.arxiv_2006_12159`. Where the literal text of `creation1.tex` contains algebraic slips—specifically the $p < 1/2$ branch of Theorem 3 (Eq. `(21)`, `creation1.tex:292`), the corresponding Eq. `(25)` optimization formula in Theorem 4 (`creation1.tex:375-377`, alongside Eq. `(26)`), and the boundary inequality in Remark 2—both the exact amended theorems and compiling rational-parameter counterexamples to the literal printed expressions are provided (see `## Formalization Notes`). Section V (*Numerical Results*, simulation plots `Simulation1.eps` and `Simulation2.eps`) consists of illustrative simulation figures rather than mathematical theorems.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [`SystemModel.lean`](Papers/arxiv_2006_12159/SystemModel.lean) | Full-duplex received signal and SINR at Bob, closed-form Rayleigh decoding probability $q(P_A)$, monotonicity and limits in $P_A$, instantaneous AoI $A(t)$, cycle areas $Q_k$, interval decompositions, and renewal-reward sandwiching |
| [`AgeOfInformation.lean`](Papers/arxiv_2006_12159/AgeOfInformation.lean) | Shifted geometric moments, compound geometric sum first and second moments (Lemma 1 & Appendix A), and almost-sure and expected long-run average AoI $\overline{A} = 1/(pq)$ (Theorem 1), including invariance under the initial $+1$ slot offset |
| [`AoIInstantiation.lean`](Papers/arxiv_2006_12159/AoIInstantiation.lean) | Canonical infinite-product probability spaces realizing Lemma 1 and Theorem 1 and bridging $pq = p \cdot q(P_A)$ to `decodingSuccessProb` |
| [`CovertDetection.lean`](Papers/arxiv_2006_12159/CovertDetection.lean) | Willie's radiometer model, Neyman–Pearson Bayes optimality, strong-law asymptotic power, optimal threshold $\tau^*$ and $\xi^*$ (Theorem 2 & Appendix B), amended expected detection error probability $\overline{\xi^*}$ (Theorem 3), and counterexample to Eq. `(21)` |
| [`CovertDesign.lean`](Papers/arxiv_2006_12159/CovertDesign.lean) | Feasibility of Optimization Problem P1 (Eq. `(24)`), power thresholds $\rho_1, \rho_2$, strict unimodality of $\overline{\xi^*}(p)$, global optimality of $p^*$ across all three regimes of Theorem 4 (`Table.eps`), and necessary and sufficient conditions for positive covertness (Remark 2) |
| [`CovertDesignErratum.lean`](Papers/arxiv_2006_12159/CovertDesignErratum.lean) | Compiling rational-parameter counterexample showing that Eq. `(25)` optimizes the inaccurate Eq. `(21)` formula rather than true $\overline{\xi^*}$ |

## Source-to-Lean Correspondence

| Source Reference (`creation1.tex`) | Mathematical Content | Lean Declarations (`Papers.arxiv_2006_12159`) |
|:--- |:--- |:--- |
| Sec. II, Eq. `(1)` (`creation1.tex:103`) | Received signal at Bob under full-duplex AN & expected received power | `bobReceivedSignal`, `integral_normSq_bobReceivedSignal` |
| Sec. II, Eq. `(2)` (`creation1.tex:107`) | Target SINR $\beta = 2^R - 1$, SINR $\gamma_B$, decoding probability $q(P_A)$, monotonicity & limits | `sinrThreshold`, `sinrBob`, `decodingSuccessProb`, `measureReal_sinrBob_gt_eq_decodingSuccessProb`, `measureReal_sinrBob_gt_complexGaussian`, `strictMonoOn_decodingSuccessProb`, `tendsto_decodingSuccessProb_nhdsWithin_zero`, `tendsto_decodingSuccessProb_atTop` |
| Sec. II-A, Eqs. `(3)–(8)`, `System_model2.eps` | Instantaneous AoI $A(t) = t - r(t)$, counts $N_t, M_k$, intervals $X_k, T_i$, decomposition $X_k = \sum_{i=M_{k-1}+1}^{M_k} T_i$ (and $+1$ at $k=1$) | `lastDecodingTime`, `instantAoI`, `decodingCountBefore`, `txCountBefore`, `decodingInterval`, `txInterval`, `decodingInterval_eq_sum_txInterval`, `decodingInterval_one_eq_sum_txInterval_add_one` |
| Sec. II-B, Eq. `(9)` (`creation1.tex:149-154`) | Willie's received signal under $H_0$ and $H_1$ & expected power | `willieReceivedSignalH0`, `willieReceivedSignalH1`, `integral_normSq_willieReceivedSignalH0` |
| Sec. III, Lemma 1 (Eqs. `(10)–(11)`), App. A (Eq. `(27)`) | Shifted geometric moments & compound sum moments $\mathbb{E}[X_k] = 1/(pq)$, $\mathbb{E}[X_k^2] = (2-pq)/(pq)^2$ | `integral_of_hasLaw_shiftedGeometric`, `integral_sq_of_hasLaw_shiftedGeometric`, `integral_compoundRandomSum_shiftedGeometric`, `integral_sq_compoundRandomSum_shiftedGeometric`, `integral_and_integral_sq_canonicalCompoundSum` |
| Sec. III, Eqs. `(12)–(14)`, Theorem 1 (Eq. `(15)`) | Cycle area $Q_k = (X_k^2 + X_k)/2$, renewal-reward sandwiching, and long-run average AoI $\overline{A} = 1/(pq)$ | `aoiCycleArea`, `cumulativeAoI`, `completedRenewalReward_le_cumulativeAoI_le_inclusiveRenewalReward`, `averageAoI_formula`, `ae_tendsto_cumulativeAoI_div`, `tendsto_integral_cumulativeAoI_div`, `ae_tendsto_cumulativeAoI_div_shift_add_one`, `tendsto_integral_cumulativeAoI_div_shift_add_one`, `canonicalRenewal_averageAoI`, `canonicalRenewal_averageAoI_decodingSuccessProb` |
| Sec. IV, Eqs. `(16)–(18)` | Detection error probability $\xi$, LRT-to-radiometer Bayes optimality, and $n \to \infty$ power $P_W$ | `receivedPowerH0`, `receivedPowerH1`, `sampleAvgPower`, `radiometer_bayes_optimal_of_monotoneLikelihoodRatio`, `ae_tendsto_sampleAvgPower` |
| Sec. IV-A, Theorem 2 (Eqs. `(19)–(20)`), App. B (Eqs. `(28)–(30)`) | False alarm $P_{FA}$, miss detection $P_{MD}$, threshold $\rho_0$, optimal radiometer threshold $\tau^*$, minimum error $\xi^*$ | `falseAlarmProb`, `missDetectionProb`, `detectionErrorProb`, `channelQualityThreshold`, `minDetectionErrorFactor`, `optThreshold`, `minDetectionErrorProb`, `isLeast_detectionErrorProb_of_ge`, `isGLB_detectionErrorProb_of_lt`, `isGLB_detectionErrorProb` |
| Sec. IV-B, Theorem 3 (Eq. `(21)`), Remark 1 (`creation1.tex:331`) | Amended expected detection error probability $\overline{\xi^*}$ and Eq. `(21)` counterexample | `expDetectionRatio`, `expTailFactor`, `expectedMinDetectionError`, `integral_minDetectionErrorProb_eq`, `paperFormulaEq12`, `expectedMinDetectionError_lt_paperFormulaEq12`, `counterexample_theorem3_eq12` |
| Sec. IV-C, Problem P1 (Eq. `(24)`), Theorem 4 (Eqs. `(25)–(26)`, `Table.eps`), Remark 2 (`creation1.tex:391`) | Feasibility $p \in [1/(q\delta), 1]$, thresholds $\rho_1, \rho_2$, unimodality of $\overline{\xi^*}$, global optimality of $p^*$ in all three regimes, Remark 2, and Eq. `(25)` counterexample | `isFeasibleTransmitProb`, `powerThresholdOfTarget`, `covertObjectiveLeft`, `interiorOptTransmitProb`, `strictMonoOn_expectedMinDetectionError`, `strictAntiOn_expectedMinDetectionError`, `pDagger`, `pDoublePrime`, `pDoubleDagger`, `optimalTransmitProb`, `theorem4_regime1_pDagger`, `theorem4_regime2_pDagger`, `theorem4_regime3_pDoubleDagger`, `theorem4_optimalTransmitProb`, `remark2_pos_expectedMinDetectionError_iff`, `remark2_necessary_of_pos`, `remark2_boundary_eq_thresholdOne`, `counterexample_theorem4_eq376` |

## Formalization Notes

The notes below record mathematical and notational discrepancies identified while formalizing Yida Wang, Shihao Yan, Weiwei Yang, and Yueming Cai, *Covert Communications with Constrained Age of Information* (`arXiv:2006.12159v1`, `creation1.tex`).

### 1. Expected Detection Error Probability for $p < 1/2$ in Theorem 3 (Eq. `(21)`, `creation1.tex:292`)

- **Compiled statement**: For $p < 1/2$, Eq. `(21)` writes
  $$\overline{\xi^*} = (1 - p)\theta_1 \varphi + p(1 - \varphi),$$
  where $\theta_1 = \frac{\lambda_{AW} P_B}{\lambda_{AW} P_B + \lambda_{BW} P_A}$, $\varphi = \exp\!\left(-\frac{1}{1-\theta_1}\ln\frac{1-p}{p}\right) = \left(\frac{p}{1-p}\right)^{\frac{1}{1-\theta_1}}$, and $\rho_0 = \frac{P_B}{\lambda_{BW} P_A}\ln\frac{1-p}{p}$.
- **Note**: For $g_{AW} = |h_{AW}|^2 \sim \mathrm{Exp}(\lambda_{AW})$, Theorem 2 gives $\xi^* = p$ on $\{g_{AW} < \rho_0\}$. Because
  $$\lambda_{AW}\rho_0 = \frac{\lambda_{AW} P_B}{\lambda_{BW} P_A}\ln\frac{1-p}{p} = \frac{\theta_1}{1 - \theta_1}\ln\frac{1-p}{p} = \left(\frac{1}{1 - \theta_1} - 1\right)\ln\frac{1-p}{p},$$
  the cumulative probability on $\{g_{AW} < \rho_0\}$ is $\Pr(g_{AW} < \rho_0) = 1 - e^{-\lambda_{AW}\rho_0}$, where
  $$e^{-\lambda_{AW}\rho_0} = \exp\!\left(-\left(\frac{1}{1-\theta_1} - 1\right)\ln\frac{1-p}{p}\right) = \frac{1-p}{p}\,\varphi$$
  rather than $\varphi$. Evaluating $\int_0^{\rho_0} p \lambda_{AW} e^{-\lambda_{AW} x}\,dx = p(1 - e^{-\lambda_{AW}\rho_0})$ and adding the tail integral $\int_{\rho_0}^\infty (1-p) e^{-\frac{\lambda_{BW}P_A}{P_B}x} \lambda_{AW} e^{-\lambda_{AW}x}\,dx = (1-p)\theta_1 \varphi$ therefore gives
  $$\mathbb{E}[\xi^*] = (1 - p)\theta_1 \varphi + p\!\left(1 - \frac{1-p}{p}\varphi\right) = p - (1 - p)(1 - \theta_1)\varphi,$$
  which differs from the literal Eq. `(21)` expression by $(1 - 2p)\varphi > 0$ for every $p \in (0, 1/2)$ (and ensures $\mathbb{E}[\xi^*] \le p$, whereas literal Eq. `(21)` exceeds the trivial Bayes bound $p$ on open parameter regions).
- **Formal verification & repair**:
  - `expectedMinDetectionError_lt_paperFormulaEq12` (`CovertDetection.lean`) proves `paperFormulaEq12 - expectedMinDetectionError = (1 - 2 * p) * expTailFactor > 0` for all $p < 1/2$ (where `paperFormulaEq12` records the literal Eq. `(21)` expression).
  - `counterexample_theorem3_eq12` (`CovertDetection.lean`) provides an explicit rational-parameter counterexample at $P_A = P_B = \lambda_{AW} = \lambda_{BW} = 1$ and $p = 1/3$, where $\int \xi^*(x)\,d\mathrm{Exp}(1) = 1/4$, whereas literal Eq. `(21)` evaluates to $1/3$.
  - `integral_minDetectionErrorProb_eq` (`CovertDetection.lean`) proves the amended identity $\mathbb{E}[\xi^*] = p - (1 - p)(1 - \theta_1)\varphi$.

### 2. Suboptimal Interior Transmit Probability $p''$ in Theorem 4 (Eq. `(25)`, `creation1.tex:375-377`)

- **Compiled statement**: In Case II of the proof of Theorem 4 (`creation1.tex:374-377`), Eq. `(25)` defines
  $$p'' = \arg\max_{1/(q\delta) \le p < 1/2} (1 - p)\theta_1 \varphi + p(1 - \varphi),$$
  and `creation1.tex:374` writes `(1/(pq), 1/2)` in prose before writing `[1/(qδ), 1/2)` in Eq. `(25)`.
- **Note**: Eq. `(25)` maximizes the literal Eq. `(21)` formula rather than the true expected detection error probability $\overline{\xi^*}(p) = p - (1 - p)(1 - \theta_1)\varphi$. On $(0, 1/2]$, the true objective $\overline{\xi^*}(p)$ is strictly concave and attains a unique interior maximizer $p^* \in (0, 1/2)$ (`interiorOptTransmitProb`), so on $[1/(q\delta), 1/2)$ its unique maximizer is $p'' = \max(1/(q\delta), p^*)$ (`pDoublePrime`), which always satisfies $\overline{\xi^*}(p'') > \overline{\xi^*}(1/2)$ whenever $1/(q\delta) < 1/2$ (`pDoubleDagger_eq_pDoublePrime`).
- **Formal verification & repair**:
  - `counterexample_theorem4_eq376` (`CovertDesignErratum.lean`) proves at $P_A = P_B = \lambda_{AW} = \lambda_{BW} = \lambda_{AB} = \lambda_{BB} = R = \phi = 1$, $\sigma_B^2 = 0$, and $\delta = 6$ (where $q = 1/2$, $1/(q\delta) = 1/3 < 1/2$, $\delta > 2$, and $P_A > \rho_2$) that maximizing the literal Eq. `(21)` expression on $[1/3, 1/2)$ produces a point $p_{\mathrm{paper}} < 2/5$, whereas the true optimal transmit probability $p''$ satisfies $5/12 < p'' < 1/2$ and achieves strictly higher expected detection error probability.
  - `theorem4_regime3_pDoubleDagger` and `theorem4_optimalTransmitProb` (`CovertDesign.lean`) establish strict global optimality of $p^*$ across all three parameter regimes of `Table.eps`.

### 3. Strict Power Inequality in Remark 2 (`creation1.tex:391`)

- **Compiled statement**: Remark 2 states that *"it is necessary to guarantee $\delta > 1$ and $P_A \ge \rho_1$ to achieve non-zero expected detection error probability."*
- **Note**: While $\delta > 1$ and $P_A \ge \rho_1$ are necessary for feasibility of Problem P1 (Eq. `(24)`), at the equality boundary $P_A = \rho_1$ (with $\delta > 1$) we have $q(\rho_1) = 1/\delta$, so the unique feasible transmit probability is $p = 1/(q\delta) = 1$, at which $\overline{\xi^*}(1) = (1 - 1)\theta_1 = 0$. Achieving strictly positive expected detection error probability $\overline{\xi^*}(p) > 0$ requires the strict inequality $P_A > \rho_1$ together with $\delta > 1$.
- **Formal verification & repair**:
  - `remark2_boundary_eq_thresholdOne` (`CovertDesign.lean`) proves that at $P_A = \rho_1$ ($\delta > 1$), the only feasible transmit probability is $p = 1$ with $\overline{\xi^*}(1) = 0$.
  - `remark2_pos_expectedMinDetectionError_iff` (`CovertDesign.lean`) proves the exact equivalence $(\exists p \text{ feasible},\; \overline{\xi^*}(p) > 0) \iff (\delta > 1 \land P_A > \rho_1)$.

### 4. Minor Formula and Notation Discrepancies

- **Exponential rate vs. mean (`creation1.tex:85`, `395`)**: Section II prose (and Section V simulation setup) refers to $\lambda_x$ ($x \in \{AB, AW, BW\}$) as the mean of $|h_x|^2$ and omits $\lambda_{BB}$, whereas every formula in the paper (Eq. `(2)`, Eqs. `(19)`–`(20)`, Eq. `(21)`, Eq. `(29)`) uses $\lambda_x$ ($x \in \{AB, AW, BW, BB\}$) as the exponential rate parameter (`|h_x|^2 ~ Exp(λ_x)`, mean $1/\lambda_x$).
- **Initial inter-decoding interval offset (Eq. `(8)`, `creation1.tex:139`)**: Because $t'_0 = t_0 = 0$ and $t'_1 - t_{M_1} = 1$, the first interval satisfies $X_1 = \sum_{i=1}^{M_1} T_i + 1$ rather than $\sum_{i=1}^{M_1} T_i$ (`decodingInterval_one_eq_sum_txInterval_add_one`), while $X_k = \sum_{i=M_{k-1}+1}^{M_k} T_i$ holds for all $k \ge 2$ (`decodingInterval_eq_sum_txInterval`). Both `ae_tendsto_cumulativeAoI_div_shift_add_one` and `tendsto_integral_cumulativeAoI_div_shift_add_one` prove that this single-slot initial offset vanishes asymptotically, leaving $\overline{A} = 1/(pq)$ unchanged.
- **Cycle area last summand (Eq. `(13)`, `creation1.tex:208`)**: Eq. `(13)` prints $Q_k = 1 + (1 + 1) + \cdots + (1 + X_k) = \frac{X_k^2 + X_k}{2}$; the final summand of $1 + 2 + \cdots + X_k$ is $X_k$, matching the stated closed form $(X_k^2 + X_k)/2$ (`sum_instantAoI_cycle`).
- **Subscript in Willie's $H_1$ signal (Eq. `(9)`, `creation1.tex:152`)**: Eq. `(9)` prints $\sqrt{P_B} h_{AB} \mathbf{x}_B(j)$ in place of $\sqrt{P_B} h_{BW} \mathbf{x}_B(j)$ (corrected in Eq. `(18)`).
- **Missing $P_A$ factor in $\theta_3$ (Eq. `(29)`, `creation1.tex:445`)**: Appendix B writes $\theta_3 = \exp\!\left(-\lambda_{BW}\frac{\tau - \sigma_W^2 - |h_{AW}|^2}{P_B}\right)$, omitting the transmit power factor $P_A$ multiplying $|h_{AW}|^2$ in Eqs. `(19)`–`(20)` (`creation1.tex:266`, `273`) and `creation1.tex:441`.

## Source & Attribution

- **Title**: *Covert Communications with Constrained Age of Information*
- **Author(s)**: Yida Wang, Shihao Yan, Weiwei Yang, Yueming Cai
- **Copyright**: Copyright © 2020 Yida Wang, Shihao Yan, Weiwei Yang, Yueming Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.12159 (`arXiv:2006.12159v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
