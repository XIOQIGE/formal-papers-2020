# Man-in-the-Middle and Denial of Service Attacks in Wireless Secret Key Generation

Lean 4 formalization of **Miroslav Mitev, Arsenia Chorti, E. Veronica Belmega, and Martin Reed**, *"Man-in-the-Middle and Denial of Service Attacks in Wireless Secret Key Generation"*, [`arXiv:2003.12034v1`](https://arxiv.org/abs/2003.12034) (`cs.CR`, `cs.IT`, `math.IT`, 2020), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Two-Antenna Precoding Power Constraint (`main.tex`, Section II, Eq. (2), lines 144–147)**
   - **Compiled statement**: Under the equal-injection condition $P_1 = \frac{H_{B2} - H_{A2}}{H_{A1} - H_{B1}} P_2$ (Eq. (1)) and total transmit power constraint $\mathbb{E}[|\mathbf{P} X_J|^2] \le \Gamma$ (with normalized symbol power $\mathbb{E}[|X_J|^2] = 1$), Eq. (2) states that $P_2$ should satisfy
     $$P_2 \le \frac{\sqrt{\Gamma}}{\left|\frac{H_{B2} - H_{A2}}{H_{A1} - H_{B1}}\right|}.$$
   - **Note**: Because Mallory transmits across both antennas ($\mathbf{P} = [P_1, P_2]^T \in \mathbb{C}^2$), the squared Euclidean norm of the precoding vector is
     $$\|P_1\|^2 + \|P_2\|^2 = \left(1 + \left\|\frac{H_{B2} - H_{A2}}{H_{A1} - H_{B1}}\right\|^2\right) \|P_2\|^2.$$
     Hence $\|P_1\|^2 + \|P_2\|^2 \le \Gamma$ is equivalent to
     $$\|P_2\| \le \frac{\sqrt{\Gamma}}{\sqrt{1 + \left\|\frac{H_{B2} - H_{A2}}{H_{A1} - H_{B1}}\right\|^2}},$$
     whereas Eq. (2) omits the $1 + \cdot$ term inside the square root (and becomes undefined when $H_{A2} = H_{B2}$).
   - **Formalization & counterexample**: `injectionPrecoding_normSq_le_iff` and `canonicalInjectionPrecoder_spec` in [`Papers/arxiv_2003_12034/InjectionAttack.lean`](Papers/arxiv_2003_12034/InjectionAttack.lean) establish the exact norm bound and construct a budget-saturating precoder, while `errata_eq2_power_bound_violates_budget` exhibits $H_{A1} = 1$, $H_{B1} = 0$, $H_{A2} = 0$, $H_{B2} = 1$, $\Gamma = 1$, and $P_2 = 1$ (giving $P_1 = 1$), which satisfies Eq. (2) ($1 \le \sqrt{1} / 1$) while violating the power budget ($\|P_1\|^2 + \|P_2\|^2 = 2 > 1 = \Gamma$).

2. **QPSK Pilot Randomization Leakage Claim (`main.tex`, Section II, Eq. (13), lines 196–198)**
   - **Compiled statement**: Following Lemma 1, Section II states that because $X$ and $Y$ are independent zero-mean uniform QPSK symbols, $(XW, YW) \sim \mathcal{CN}(\mathbf{0}, \sigma_J^2 P \Gamma \mathbf{I}_2)$ and consequently Eq. (13) states
     $$L \le I(\tilde{Z}_A, \tilde{Z}_B; W) = 0.$$
   - **Note**: Although $XW$ and $YW$ are uncorrelated and each marginally follows $\mathcal{CN}(0, P \sigma_J^2 \Gamma)$ (proved in `qpsk_mul_injected_cnLaw`), uncorrelated marginal Gaussians need not be jointly Gaussian or independent. Because every symbol in the scaled QPSK constellation $\{\pm r \pm j r\}$ ($r = \sqrt{P/2}$) has constant modulus $\|X\| = \|Y\| = \sqrt{P}$, the identity $\|XW\| = \|YW\| = \sqrt{P}\|W\|$ holds almost surely. Consequently, for every $P > 0$ and $\sigma_J^2 \Gamma > 0$, $(XW, YW)$ does not follow the independent product $\mathcal{CN}(0, P \sigma_J^2 \Gamma) \otimes \mathcal{CN}(0, P \sigma_J^2 \Gamma)$ and $XW, YW$ are not independent. Moreover, $\|\tilde{Z}_A\| = \sqrt{P}\|YH + W + N_A\|$ carries information about $\|W\|$, so $(\tilde{Z}_A, \tilde{Z}_B)$ is not independent of $W$ and the mutual information $I(\tilde{Z}_A, \tilde{Z}_B; W) = D_{\mathrm{KL}}\bigl(P_{(\tilde{Z}_A, \tilde{Z}_B), W} \Vert P_{(\tilde{Z}_A, \tilde{Z}_B)} \otimes P_W\bigr)$ is strictly positive for all $P > 0$, $\sigma^2 \ge 0$, $\sigma_J^2 > 0$, and $\Gamma > 0$.
   - **Formalization**: [`Papers/arxiv_2003_12034/InjectionAttack.lean`](Papers/arxiv_2003_12034/InjectionAttack.lean) proves the true marginal laws (`qpsk_mul_injected_cnLaw`, `qpsk_mul_noise_cnLaw`) alongside the formal disproofs `qpsk_mul_injected_joint_ne_prod`, `qpsk_mul_injected_not_indep`, `localObsAlice_not_indep_injected`, `localObs_not_indep_injected`, and `eq13_mutualInfo_pos`. Sections III–IV take the cited per-subcarrier rate $R(p, \gamma_i)$ in Eq. (17) as the game payoff, so the game-theoretic results in Lemma 2, Theorem 1, Lemma 3, and Theorem 2 are unaffected.

3. **Zero-Power Boundary in Strategic Jammer Best Response (`main.tex`, Section IV-B, Lemma 3 & Eq. (31), lines 384–389)**
   - **Compiled statement**: Lemma 3 states in Eq. (31) that the strategic jammer's best-response set is $\{((\Gamma, \dots, \Gamma), \epsilon) \mid \epsilon \in [0, p)\}$ for leader action $p \in \mathcal{A}_L = [0, P]$.
   - **Note**: At the boundary action $p = 0 \in \mathcal{A}_L$, the half-open interval $[0, p) = [0, 0)$ is empty. Under Eq. (29), every nonnegative sensing threshold $p_{\text{th}} \ge 0$ satisfies $p_{\text{th}} \ge 0 = p$, so the only feasible allocation is $\underline{\gamma} = (0, \dots, 0)$ (yielding zero sum-rate $C_K(0, \underline{0}) = 0$).
   - **Formalization**: In [`Papers/arxiv_2003_12034/StrategicThresholdGame.lean`](Papers/arxiv_2003_12034/StrategicThresholdGame.lean), `isStrategicJammerBestResponse_iff` formalizes Eq. (31) under the explicit hypothesis $0 < p$, while `isStrategicJammerBestResponse_zero_iff` characterizes the $p = 0$ boundary as $\underline{\gamma} = (0, \dots, 0)$ and $p_{\text{th}} \ge 0$. In addition, `isStrategicThresholdStackelbergEq_iff` makes explicit the standing lower bound $0 \le \epsilon$ from Eq. (29) alongside Eq. (34)'s $\epsilon < P$.

## Source & Attribution

- **Title**: *Man-in-the-Middle and Denial of Service Attacks in Wireless Secret Key Generation*
- **Author(s)**: Miroslav Mitev, Arsenia Chorti, E. Veronica Belmega, Martin Reed
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2003.12034 (`arXiv:2003.12034v1`); arXiv cs.CR (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2003_12034`:

- [`Papers/arxiv_2003_12034/InjectionAttack.lean`](Papers/arxiv_2003_12034/InjectionAttack.lean) — **Section II & Fig. 1**:
  - Two-antenna null-space precoding injection condition (`injectionPrecoding_eq_iff`, Eq. (1)), exact transmit power constraint (`injectionPrecoding_normSq_le_iff`), budget-saturating precoder (`canonicalInjectionPrecoder_spec`), and counterexample to the approximate power bound in Eq. (2) (`errata_eq2_power_bound_violates_budget`).
  - Unrandomized and QPSK-randomized pilot observations (`localObsAlice_expand`, `localObsBob_expand`, Eqs. (3)–(4) and (6)–(8)).
  - Circularly symmetric complex Gaussian distributions $\mathcal{CN}(0, v)$ (`cnLaw`, induced from `TauCeti.Probability.properComplexGaussianMeasure`), discrete uniform QPSK pilot constellation $\{\pm r \pm j r\}$ (`qpskLaw`, moments `integral_qpskLaw` and `integral_normSq_qpskLaw`), **Lemma 1** (`lemma1_sharedRandomness_cnLaw`, proving $X Y H \sim \mathcal{CN}(0, P^2 \sigma^2)$), marginal post-multiplied laws (`qpsk_mul_injected_cnLaw`, `qpsk_mul_noise_cnLaw`), and formal refutation of **Eq. (13)** (`qpsk_mul_injected_joint_ne_prod`, `qpsk_mul_injected_not_indep`, `localObsAlice_not_indep_injected`, `localObs_not_indep_injected`, `eq13_mutualInfo_pos`).
- [`Papers/arxiv_2003_12034/SecretKeyRate.lean`](Papers/arxiv_2003_12034/SecretKeyRate.lean) — **Section III**:
  - Per-subcarrier secret key rate $R(p, \gamma)$ (`subcarrierRate`, Eq. (17)) and $N$-subcarrier sum-rate $C_K(p, \underline{\gamma})$ (`sumKeyRate`, Eq. (18)).
  - Rational normal form (`subcarrierRate_eq_logb_div`), positivity (`subcarrierRate_pos`), strict antitonicity in jamming power $\gamma \ge 0$ (`subcarrierRate_strictAntiOn_gamma`), strict convexity in $\gamma \ge 0$ (`subcarrierRate_strictConvexOn_gamma`), and strict monotonicity in transmit power $p \ge 0$ (`subcarrierRate_strictMonoOn_power`).
- [`Papers/arxiv_2003_12034/FixedThresholdGame.lean`](Papers/arxiv_2003_12034/FixedThresholdGame.lean) — **Section IV-A (Fixed Sensing Threshold $p_{\text{th}}$)**:
  - Leader and follower action sets $\mathcal{A}_L = [0, P]$ and $\mathcal{A}_J(p)$ (`leaderActionSet`, `jammerActionSet`, Eq. (19)), Stackelberg equilibrium and best-response predicates (`IsFixedThresholdStackelbergEq`, `IsJammerBestResponse`, Eqs. (20)–(21)).
  - **Lemma 2**: optimality and uniqueness of uniform jamming power allocation across all $N$ subcarriers (`jammerBestResponseFn_isBestResponse`, `isJammerBestResponse_iff_eq`, Eq. (22)) and simplified sum-rate (`sumKeyRate_jammerBestResponseFn`, Eq. (24)).
  - **Theorem 1**: complete Stackelberg equilibrium characterization (`isFixedThresholdStackelbergEq_iff_of_threshold_lt`, Eq. (25)) across $P \lesseqqgtr p_{\text{th}}(\sigma_J^2 \Gamma + 1)$, the low-power regime $P \le p_{\text{th}}$ (`isFixedThresholdStackelbergEq_of_le_threshold`), and relative deviation losses $F, D$ (`deviationLossFullPower`, `deviationLossThreshold`, Eqs. (27)–(28)).
- [`Papers/arxiv_2003_12034/StrategicThresholdGame.lean`](Papers/arxiv_2003_12034/StrategicThresholdGame.lean) — **Section IV-B (Strategic Sensing Threshold $p_{\text{th}}$)**:
  - Joint jammer action set $\hat{\mathcal{A}}_J(p)$ (`strategicJammerActionSet`, Eq. (29)) and best-response relation (`IsStrategicJammerBestResponse`, Eq. (30)).
  - **Lemma 3**: exact characterization of the jammer best-response set $\{((\Gamma, \dots, \Gamma), \epsilon) \mid \epsilon \in [0, p)\}$ for $p > 0$ (`isStrategicJammerBestResponse_iff`, Eq. (31)) and the $p = 0$ boundary (`isStrategicJammerBestResponse_zero_iff`).
  - **Theorem 2**: characterization and infinitude of Stackelberg equilibria $\{(P, (\Gamma, \dots, \Gamma), \epsilon) \mid \epsilon \in [0, P)\}$ (`isStrategicThresholdStackelbergEq_iff`, `strategicThresholdStackelbergEqSet_infinite`, Eq. (34)), relative jammer gain $E$ (`strategicJammerGain`, Eq. (37)), and concrete narrowband IoT parameter instantiation (`iot_benchmark_instantiation`).

## Scope Notes

- All mathematical definitions, lemmas, and theorems in Sections II–IV of `arXiv:2003.12034v1` are formalized under standard Lean axioms, with Eq. (2) repaired and Eq. (13) formally refuted as documented in `## Formalization Notes`.
- The per-subcarrier rate formula $R(p, \gamma)$ in Eq. (17) is cited in the source preprint from earlier literature and taken as the defining payoff expression for the game-theoretic analysis in Sections III–IV.
- Figures 2–4 (`1.eps`, `222.eps`, `Figure_p_th_small.eps`) are numerical simulation plots rather than formal propositions; the paper's narrowband IoT parameter benchmark ($N = 10$, $p_{\text{th}} = 2$, $\Gamma = 4$, $\sigma^2 = \sigma_J^2 = 1$) is instantiated in `iot_benchmark_instantiation`.
