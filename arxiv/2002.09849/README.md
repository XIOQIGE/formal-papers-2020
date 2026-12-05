# Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization

Lean 4 formalization of Jingwei Zhang, Yong Zeng, and Rui Zhang, *Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization* (`arXiv:2002.09849v1`).

## Formalization Notes

The notes below document mathematical statements and minor notational conventions in Jingwei Zhang, Yong Zeng, and Rui Zhang, *Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization* (`arXiv:2002.09849v1`) that require clarification, extra hypotheses, or adjusted formulations under the paper's standing assumptions, together with machine-checked counterexamples and proofs in `Papers.arxiv_2002_09849`. Equation numbers follow the compiled PDF of `arXiv:2002.09849v1` (`(1)`–`(48)`).

### 1. Expected Squared Norm of the Rician Small-Scale Fading Vector (`Section II-A`, eq. (4))

- **Source location**: `arXiv:2002.09849v1`, Section II-A (`paper.tex`, lines 263–267, eq. (4)).
- **Source statement**: The text states $\mathbb{E}[\|\mathbf{g}_k[n]\|^2] = 1$ while defining
  $$\mathbf{g}_k[n] = \sqrt{\frac{G}{G+1}}\,\bar{\mathbf{g}}_k[n] + \sqrt{\frac{1}{G+1}}\,\tilde{\mathbf{g}}_k[n],$$
  where $\bar{\mathbf{g}}_k[n] = [e^{j\theta_{k,1}[n]}, \dots, e^{j\theta_{k,M}[n]}]^T \in \mathbb{C}^M$ has unit-modulus entries and $\tilde{\mathbf{g}}_k[n] \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$.
- **Note**: Because $\|\bar{\mathbf{g}}_k[n]\|^2 = M$ and $\mathbb{E}[\|\tilde{\mathbf{g}}_k[n]\|^2] = M$, independence of $\tilde{\mathbf{g}}_k[n]$ from the deterministic LoS component gives $\mathbb{E}[\|\mathbf{g}_k[n]\|^2] = M$, which equals $1$ only in the single-antenna case $M = 1$.
- **Lean counterexample & repair** (`Papers/arxiv_2002_09849/ChannelRate.lean`):
  - `integral_sq_vecNorm2_ricianSmallScale` proves $\mathbb{E}[\|\mathbf{g}_k[n]\|^2] = M$ for all $M \in \mathbb{N}$ and $G \ge 0$.
  - `ricianSmallScale_norm_sq_counterexample` exhibits the concrete instance $M = 2, G = 1, \theta_{k,1}[n] = \theta_{k,2}[n] = 0$, where $\mathbb{E}[\|\mathbf{g}_k[n]\|^2] = 2 \neq 1$.
  - `normalizedRicianSmallScale` and `integral_sq_vecNorm2_normalizedRicianSmallScale` provide the adjusted formulation: rescaling by $1/\sqrt{M}$ restores $\mathbb{E}[\|(1/\sqrt{M})\,\mathbf{g}_k[n]\|^2] = 1$ for every $M \ge 1$ and $G \ge 0$.

### 2. Inverse-Gram Expectation and Ergodic Rate Lower Bound (`Section II-A`, eq. (13))

- **Source location**: `arXiv:2002.09849v1`, Section II-A (`paper.tex`, lines 341–346, eq. (13)).
- **Source statement**: For $2 \le K_n \le M$ under the Rician fading channel model of eq. (4), eq. (13) writes the lower bound
  $$R_k[n] \geq a_k[n]\log_2\!\left(1 + \frac{p_k[n]}{\mathbb{E}\bigl[\,[(\mathbf{H}[n]^H\mathbf{H}[n])^{-1}]_{k,k}\,\bigr]\sigma^2}\right) = a_k[n]\log_2\!\left(1 + \frac{(M - K_n)p_k[n]\gamma_0}{(z[n]^2 + \|\mathbf{q}[n] - \mathbf{d}_k\|^2)^{\alpha/2}}\right),$$
  equating $\mathbb{E}\bigl[\,[(\mathbf{H}[n]^H\mathbf{H}[n])^{-1}]_{k,k}\,\bigr]$ with $\frac{1}{\beta_0 d_k[n]^{-\alpha}(M - K_n)}$.
- **Note**: By Jensen's inequality applied to the convex function $x \mapsto \log_2(1 + c/x)$ on $(0, \infty)$ together with the complex Wishart Schur-complement distribution (an inverse $\mathrm{Gamma}(M - K_n + 1, 1)$ marginal for the orthogonal projection residual), the identity $\mathbb{E}\bigl[\,[(\mathbf{H}[n]^H\mathbf{H}[n])^{-1}]_{k,k}\,\bigr] = \frac{1}{\beta_0 d_k[n]^{-\alpha}(M - K_n)}$ and the resulting ergodic rate lower bound hold under Rayleigh fading ($G = 0$) with $2 \le K_n < M$. Both extensions claimed in eq. (13) fail distributionally:
  1. At the boundary $K_n = M$ under Rayleigh fading ($G = 0$), $\mathbf{H}[n]^H\mathbf{H}[n]$ is almost surely invertible, yet $[(\mathbf{H}[n]^H\mathbf{H}[n])^{-1}]_{k,k}$ follows an inverse $\mathrm{Exp}(1)$ law whose expectation diverges ($\int [(\mathbf{H}^H\mathbf{H})^{-1}]_{k,k} = +\infty$, matching the vanishing denominator $M - K_n = 0$).
  2. Under Rician fading with $G > 0$ even strictly inside $2 \le K_n < M$, collinear LoS steering vectors cause strong inter-user correlation so that the true ergodic ZF rate $R_k[n]$ can be strictly smaller than eq. (13)'s right-hand side.
- **Lean proof & distributional counterexamples** (`Papers/arxiv_2002_09849/ChannelRate.lean`, `ErgodicRate.lean`, `Defs.lean`):
  - `ae_isUnit_gram_rayleigh`, `integral_inv_gram_diag_rayleigh`, `rayleigh_ergodic_rate_lower_bound`, and `approxSlotRate_le_ergodicSlotRate_rayleigh` (`ErgodicRate.lean`) prove the exact Rayleigh ($G = 0$, $K_n < M$) inverse-Gram expectation and end-to-end ergodic rate lower bound without extra distributional hypotheses.
  - `rayleigh_eq13_k_eq_M_divergent_counterexample` (`ErgodicRate.lean`) proves that at $M = 2, K_n = 2, G = 0$ with distinct sensors $\mathbf{d}_0 = (-1, 0)$ and $\mathbf{d}_1 = (1, 0)$, the Gram matrix is almost surely invertible while the inverse-Gram diagonal has infinite Lebesgue integral and is not integrable.
  - `rician_eq13_positive_G_counterexample` (`ErgodicRate.lean`) proves that at $M = 3, K_n = 2, G = 100$ with distinct sensors $\mathbf{d}_0 = (-1, 0), \mathbf{d}_1 = (1, 0)$, UAV position $\mathbf{q} = (0, 0)$, $z = 1, \alpha = 2, \beta_0 = 1, \sigma^2 = 1, p = 1$, and collinear unit-modulus LoS steering vectors $\bar{\mathbf{g}}_0 = \bar{\mathbf{g}}_1 = [1, 1, 1]^T$, the true ergodic ZF rate under `jointRicianMeasure 100` satisfies $R_0 < \log_2(3/2)$, strictly violating eq. (13).
  - `approxSlotRate` (`Defs.lean`, eq. (14)) formalizes the closed-form analytical rate approximation $r_k[n]$ adopted for Sections III–IV.

### 3. Finite-$N$ Discrete `(P2)` Duality Gap vs. Continuous Time-Sharing Strong Duality (`Section III`, eq. (17))

- **Source location**: `arXiv:2002.09849v1`, Section III (`paper.tex`, line 406, problem `(P2)`, eq. (17)).
- **Source statement**: Section III states that `(P2)` satisfies the Yu–Lui time-sharing condition and therefore has zero duality gap with its Lagrange dual `(D2)` (eqs. (20a)–(20c)).
- **Note**: For finite discrete slot counts $N$, the binary scheduling variables $a_k[n] \in \{0, 1\}$ make discrete `(P2)` non-convex and can leave a strictly positive duality gap; zero duality gap holds for the continuous time-sharing relaxation of `(P2)` (and is approached asymptotically by discrete $N$-slot `(P2)` as $N \to \infty$).
- **Lean witness & strong duality proof** (`Papers/arxiv_2002_09849/TimeSharingDuality.lean` and `RelaxedDuality.lean`):
  - `discrete_P2_duality_gap_counterexample` (`TimeSharingDuality.lean`) and `discrete_P2_duality_gap_example` (`RelaxedDuality.lean`) exhibit a $K = 2, N = 1, M = 1, \bar{P} = 1$ instance where every discrete `(P2)`-feasible schedule has max-min rate $r \le 0$, whereas continuous time-sharing (and the Lagrange dual) achieves $1/2 > 0$.
  - `timeSharing_strong_duality` and `timeSharing_strong_duality_asymptotic_P2` (`TimeSharingDuality.lean`) prove exact zero duality gap for the continuous time-sharing relaxation of `(P2)` under $K \ge 1$ and $\bar{P} > 0$ (via Yu–Lui convexity and Hahn–Banach Slater separation) and asymptotic attainment by discrete $N$-slot `(P2)` as $N \to \infty$.

### 4. Factor-$N$ Scaling in the Single-Slot Dual Subproblem (`Section III-A`, eqs. (24)–(25))

- **Source location**: `arXiv:2002.09849v1`, Section III-A (`paper.tex`, lines 472–484, eqs. (24)–(25)).
- **Source statement**: Substituting optimal water-filling powers into eq. (24) gives $g_1(\boldsymbol{\lambda}, \boldsymbol{\mu}) = \sum_{n=1}^N \max_{\mathbf{q}[n], \{a_k[n]\}} \sum_{k=1}^K \frac{a_k[n]}{N} f_k(\mathbf{q}[n], \kappa_n) + N \bar{P} \sum_{k=1}^K \mu_k$, whereas eq. (25) omits the $1/N$ factor when dropping the slot index $n$ (and correspondingly writes $N$ identical single-slot copies).
- **Note**: Keeping the $1/N$ factor per slot ensures that summing over $N$ identical slots matches the horizon-averaged rate $\frac{1}{N} \sum_{n=1}^N r_k[n]$ in eq. (18) and eq. (24).
- **Lean formalization** (`Papers/arxiv_2002_09849/RelaxedDuality.lean`): `wf_slot_identity` and `slotDualGain` retain the exact $\frac{a_k}{N} f_k(\mathbf{q}, \kappa)$ scaling matching eq. (18) and eq. (24).

### 5. Omitted Average Transmit Power Constraint in Linear Program `(P2.1)` (`Section III-C`, eqs. (32a)–(32c))

- **Source location**: `arXiv:2002.09849v1`, Section III-C (`paper.tex`, lines 533–540, problem `(P2.1)`, eqs. (32a)–(32c)).
- **Source statement**: Given $\Omega$ dual-optimal hovering modes $\{(\mathbf{q}^*_\omega, \{p^*_{k,\omega}\}, \{a^*_{k,\omega}\})\}_{\omega=1}^\Omega$ maximizing the single-slot Lagrangian at $(\boldsymbol{\lambda}^*, \boldsymbol{\mu}^*)$, problem `(P2.1)` optimizes the hovering durations $\{\tau_\omega\}_{\omega=1}^\Omega$ and minimum rate $r$ subject only to
  $$\frac{1}{T}\sum_{\omega=1}^\Omega \tau_\omega \bar{r}^*_{k,\omega} \ge r \quad (\forall k \in \mathcal{K}), \qquad \sum_{\omega=1}^\Omega \tau_\omega = T, \qquad \tau_\omega \ge 0,$$
  omitting the per-sensor average transmit power constraint $\frac{1}{T}\sum_{\omega=1}^\Omega \tau_\omega p^*_{k,\omega} \le \bar{P}$.
- **Note**: When multiple hovering modes tie in the single-slot Lagrangian at $(\boldsymbol{\lambda}^*, \boldsymbol{\mu}^*)$, individual modes need not satisfy $p^*_{k,\omega} \le \bar{P}$. Without enforcing $\frac{1}{T}\sum_{\omega=1}^\Omega \tau_\omega p^*_{k,\omega} \le \bar{P}$ in `(P2.1)`, an optimal solution of `(P2.1)` can violate the average transmit power budget and achieve an objective strictly larger than the optimal value of time-sharing `(P2)`.
- **Lean counterexample & repair** (`Papers/arxiv_2002_09849/Defs.lean`, `RelaxedDuality.lean`, and `P21Repair.lean`):
  - `p21_omitted_power_counterexample` (`P21Repair.lean`) constructs a genuine $K = 2, \Omega = 3, M = 3, T = 1, \bar{P} = 1, \alpha = 2, z = 1$ instance with distinct sensor coordinates $\mathbf{d}_0 = (-1/10, 0)$ and $\mathbf{d}_1 = (1/10, 0)$ where three hovering modes ($\mathbf{q}_0 = \mathbf{d}_0$ with schedule $(1, 0)$, $\mathbf{q}_1 = \mathbf{d}_1$ with schedule $(0, 1)$, and $\mathbf{q}_2 = (0, 0)$ with schedule $(1, 1)$) tie globally in the single-slot Lagrangian at $(\boldsymbol{\lambda}^*, \boldsymbol{\mu}^*) = ((1/2, 1/2), (1/2, 1/2))$. Literal `(P2.1)` selects $\boldsymbol{\tau}_{\mathrm{viol}} = (0, 0, 1)$, violating the average transmit power budget ($p_2 > 1 = \bar{P}$), whereas repaired `(P2.1)` selects a convex combination $\boldsymbol{\tau}_{\mathrm{rep}} = ((1 - \theta)/2, (1 - \theta)/2, \theta)$ satisfying average power with equality and attaining the strictly lower true time-sharing `(P2)` optimum $r_{\mathrm{rep}} < r_{\mathrm{viol}}$. (See also `literalP21_power_violation_counterexample` in `RelaxedDuality.lean`.)
  - `IsFeasibleRepairedP21` adjoins $\frac{1}{T}\sum_{\omega=1}^\Omega \tau_\omega p^*_{k,\omega} \le \bar{P}$, and `repaired_p21_optimal_gives_timeSharing_optimal` proves that any solution of repaired `(P2.1)` satisfying complementary slackness attains the dual bound and is globally optimal for time-sharing `(P2)`.

### 6. Non-Uniqueness of Per-Slot Schedules in Dual Subproblem `(D3)` (`Section IV-B` & `Appendix`, line 930)

- **Source location**: `arXiv:2002.09849v1`, Section IV-B and Appendix (`paper.tex`, line 930, eqs. (33a)–(33e), (39)–(48)).
- **Source statement**: The Appendix asserts that the optimal scheduling $\{a_k[n]\}$ solving the decoupled dual subproblem `(D3)` is unique across time slots, so no time-sharing reconstruction is needed to recover a primal solution to `(P3)`.
- **Note**: Even when slot trajectories $\mathbf{q}[n]$ are fixed, symmetric sensor geometries or equal dual gains can produce multiple distinct binary schedules $\mathbf{a}^{(1)} \neq \mathbf{a}^{(2)}$ that tie for the global maximum of the per-slot Lagrangian at dual-optimal multipliers $(\boldsymbol{\nu}^*, \boldsymbol{\phi}^*)$, leaving a strictly positive discrete duality gap in `(P3)` for finite $N$.
- **Lean counterexample** (`Papers/arxiv_2002_09849/SubproblemP3.lean`):
  - `p3_nonunique_tie_counterexample` constructs a symmetric $K = 2, N = 1, M = 1, \gamma_0 = 1, \alpha = 2, \bar{P} = 1$ instance with distinct sensor locations $\mathbf{d}_0 = (1, 0)$ and $\mathbf{d}_1 = (-1, 0)$ and UAV position $\mathbf{q}[0] = (0, 0)$ where two distinct schedules $\mathbf{a}^{(1)} = (1, 0)$ and $\mathbf{a}^{(2)} = (0, 1)$ both attain $g_2(\boldsymbol{\nu}^*, \boldsymbol{\phi}^*) = 1/2$ at $(\boldsymbol{\nu}^*, \boldsymbol{\phi}^*) = ((1/2, 1/2), (1/(8\ln 2), 1/(8\ln 2)))$, while every discrete feasible solution of `(P3)` has $r \le 0$ and every positive dual-feasible $(\boldsymbol{\nu}, \boldsymbol{\phi})$ satisfies $g_2(\boldsymbol{\nu}, \boldsymbol{\phi}) \ge \frac{1}{2}\log_2(3/2) > 0$.

### 7. Omitted Scheduling Indicator $a_k[n]$ in Trajectory Subproblem `(P4)` (`Section IV-C`, eq. (34a))

- **Source location**: `arXiv:2002.09849v1`, Section IV-C (`paper.tex`, line 630, eq. (34a)).
- **Source statement**: Constraint `(34a)` writes $\frac{1}{N} \sum_{n=1}^N \log_2\!\bigl(1 + \varepsilon_k[n] / (z[n]^2 + \|\mathbf{q}[n] - \mathbf{d}_k\|^2)^{\alpha/2}\bigr) \ge r$, omitting the outer indicator $a_k[n]$ present in `(P1)` and Lemma 1 (eq. (35)).
- **Note**: Whenever inactive sensors are assigned zero transmit power ($a_k[n] = 0 \implies p_k[n] = 0$, hence $\varepsilon_k[n] = 0$ and $\log_2(1 + 0) = 0$), as holds for water-filling solutions of `(P3)` (eq. (42)), literal `(P4)` and faithful `(P4)` have identical feasible sets.
- **Lean formalization** (`Papers/arxiv_2002_09849/Defs.lean`): `IsFeasibleLiteralP4`, `IsFeasibleP4`, and `isFeasibleLiteralP4_iff_isFeasibleP4_of_inactive_zero` formalize both formulations and prove their exact equivalence under `a_k[n] = 0 → p_k[n] = 0`.

## Source & Attribution

- **Title**: *Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization*
- **Author(s)**: Jingwei Zhang, Yong Zeng, Rui Zhang
- **Copyright**: Copyright © 2020 Jingwei Zhang, Yong Zeng, Rui Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.09849 (`arXiv:2002.09849v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, propositions, theorems, and counterexamples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- All declarations live inside `namespace Papers.arxiv_2002_09849` across the ten modules under `Papers/arxiv_2002_09849/`.
- Section V numerical simulation plots (Figures 2–8) are empirical simulation figures rather than mathematical claims and are outside scope, though the underlying rotary-wing UAV propulsion power and energy model (eq. (38)), its analytical properties, and a joint non-vacuity witness on a multi-antenna wireless sensor network are formalized in `Defs.lean` and `ScaAndBcdConvergence.lean`.
- Mathematical clarifications and discrepancies identified in the source preprint are documented with machine-checked counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- **`Papers/arxiv_2002_09849/Defs.lean`** (`Section II-A`, `Section II-B`, `Section III`, `Section IV`, `Section V`, eqs. (1)–(38)):
  3D coordinate geometry (`PlanePos`, `SpacePos`, `to3DPos`, `uavDist`), large-scale path loss (`pathLossGain`, `refSNR`), Rician small-scale fading (`losVec`, `ricianSmallScale`, `ricianSmallScaleMeasure`), binary scheduling and ZF/MRC receive beamforming (`IsBinarySchedule`, `activeUsers`, `activeChannelMatrix`, `zfRawMatrix`, `zfBeamVec`, `mrcBeamVec`, `beamSNR`, `ergodicSlotRate`), closed-form rate approximations (`muxGain`, `approxSlotRate`, `approxAvgRate`), optimization problem formulations `(P1)`, `(P2)`, time-sharing `(P2)`, `(P2.1)` (literal and repaired), `(P3)`, `(P4)` (literal and faithful), and the rotary-wing propulsion power/energy model (`PropulsionParams`, `propulsionPower`, `propulsionEnergy`).
- **`Papers/arxiv_2002_09849/ChannelRate.lean`** (`Section II-A`, eqs. (4)–(15)):
  ZF pseudo-inverse and interference-cancellation identities (`zfRawMatrix_conjTranspose_mul`, `vecInner_zfBeamVec_col_of_ne`, `vecNorm2_zfBeamVec`, `beamSNR_zfBeamVec`, `linearCombiner_zfBeamMatrix_rxSignal`), MRC receive SNR and Cauchy–Schwarz single-user optimality (`beamSNR_mrcBeamVec`, `beamSNR_le_beamSNR_mrcBeamVec`), Rician second-moment analysis and $1/\sqrt{M}$ normalization repair (`integral_sq_vecNorm2_ricianSmallScale`, `ricianSmallScale_norm_sq_counterexample`, `integral_sq_vecNorm2_normalizedRicianSmallScale`), and Jensen/Gamma primitives (`convexOn_logb_one_add_div`, `jensen_logb_one_add_div`, `map_sq_vecNorm2_stdComplexGaussian`, `integral_inv_sq_vecNorm2_stdComplexGaussian`, `rayleigh_inv_gram_expectation_formula`).
- **`Papers/arxiv_2002_09849/ErgodicRate.lean`** (`Section II-A`, eqs. (11)–(15)):
  End-to-end Wishart Schur-complement proof of almost-sure Gram invertibility (`ae_isUnit_gram_rayleigh`), exact inverse-Gram diagonal expectation (`integral_inv_gram_diag_rayleigh`), Rayleigh ergodic ZF rate lower bound (`rayleigh_ergodic_rate_lower_bound`, `approxSlotRate_le_ergodicSlotRate_rayleigh`), boundary $K_n = M$ infinite-mean divergence counterexample (`rayleigh_eq13_k_eq_M_divergent_counterexample`), and positive-$G$ Rician ergodic rate counterexample strictly violating eq. (13) (`rician_eq13_positive_G_counterexample`).
- **`Papers/arxiv_2002_09849/RelaxedDuality.lean`** (`Section III`, eqs. (17)–(32c)):
  Partial Lagrangian `ℒ₁`, dual feasible set, boundedness, and weak duality (`lagrangian1`, `dualFunc1`, `dualFunc1_bddAbove`, `weak_duality_P2`), water-filling KKT global optimality and uniqueness (`wfPower_isGlobalMax`, `wfPower_unique_of_pos`, `wf_slot_identity`), sorting-based top-$m$ single-slot scheduling optimality (`top_m_schedule_optimal`), sensor bounding-box projection localization (`projectToSensorBox`, `slotDualGain_le_projectToSensorBox`, `stationarySlotRate_le_projectToSensorBox`), subgradients of $g_1$ (`dualFunc1_subgradient`), discrete duality gap witness (`discrete_P2_duality_gap_example`), `(P2.1)` power-violation counterexample (`literalP21_power_violation_counterexample`), and asymptotic hover-and-fly rate lower bound (`hover_and_fly_asymptotic_rate_bound`).
- **`Papers/arxiv_2002_09849/TimeSharingDuality.lean`** (`Section III`, lines 406, 528–542):
  Horizon scaling invariance (`isFeasibleTimeSharingP2_scale`), exact rational realizations and floor-rounding convergence of continuous time-sharing ensembles to discrete $N$-slot `(P2)` (`timeSharing_realizes_discrete_P2`, `timeSharing_slot_rounding_bound`, `timeSharing_slot_rounding_asymptotic`), discrete vs. continuous duality gap witness (`discrete_P2_duality_gap_counterexample`), saddle-point optimality (`timeSharing_weak_duality`, `timeSharing_optimal_of_saddle`), and general Yu–Lui + Slater strong duality existence (`timeSharing_strong_duality`, `timeSharing_strong_duality_asymptotic_P2`).
- **`Papers/arxiv_2002_09849/P21Repair.lean`** (`Section III-C`, eqs. (32a)–(32c)):
  Global optimality of repaired `(P2.1)` for time-sharing `(P2)` under complementary slackness (`repaired_p21_optimal_gives_timeSharing_optimal`) and full KKT 3-mode tie counterexample proving that omitting the average transmit power constraint in `(P2.1)` violates the power budget and overestimates the true time-sharing optimum (`p21_omitted_power_counterexample`).
- **`Papers/arxiv_2002_09849/AsymptoticOptimality.lean`** (`Section III-C`, Footnote 1 and line 564):
  Endpoint augmentation with zero hovering duration (`endpoint_augmented_timeSharing_same_value`) and constructive hover-and-fly trajectory realization proving asymptotic optimality of the `(P2)` time-sharing rate for `(P1)` as $T \to \infty$ or $v_{\mathrm{h}} \to \infty$ (`asymptotic_optimality_P1_of_large_T_or_speed`, `asymptotic_optimality_P1_tendsto_T`, `asymptotic_optimality_P1_large_speed`).
- **`Papers/arxiv_2002_09849/TspInitialization.lean`** (`Section IV-A`, lines 580–597):
  Euclidean tour distance (`tspPathDist`), existence and optimality of the minimum-flying-time permutation $\pi^*$ (`exists_optimal_tspPerm`, `optimalTspPerm`, `minTspTime`), proportional hovering-time trajectory construction for $T \ge T_{\mathrm{tsp}}$ (`tspInitialTrajectory`, `tspInitialTrajectory_feasible`, `tspInitialTrajectory_visits_hover`), and TSPN disk-reachability feasibility for $T < T_{\mathrm{tsp}}$ (`IsTSPNFeasible`, `exists_tspn_feasible_of_endpoint_feasible`).
- **`Papers/arxiv_2002_09849/SubproblemP3.lean`** (`Section IV-B` and `Appendix`, eqs. (33a)–(33e), (39)–(48)):
  Partial Lagrangian `ℒ₂`, dual function $g_2(\boldsymbol{\nu}, \boldsymbol{\phi})$, and weak duality for fixed-trajectory subproblem `(P3)` (`lagrangian2`, `dualFunc2`, `weak_duality_P3`), slot-dependent water-filling KKT global optimality (`wfPowerP3_isGlobalMax`, `wfP3_slot_identity`), subgradients of $g_2$ (`dualFunc2_subgradient`), and symmetric 2-sensor tie counterexample to Appendix line 930 (`p3_nonunique_tie_counterexample`).
- **`Papers/arxiv_2002_09849/ScaAndBcdConvergence.lean`** (`Section IV-C` and `Section V`, Lemma 1, eqs. (34a)–(38)):
  Exact first-order global concave lower bound on $r_k[n]$ (`lemma1_sca_tight_at_basepoint`, `lemma1_sca_lower_bound`), convexity of the `(P4.1)` feasible set (`concaveOn_scaLowerBoundSlotRate`, `convex_isFeasibleP41`), monotone convergence of Algorithm 2 (BCD + SCA) to a finite limit (`algorithm2_step_preserves_feasibleP1`, `algorithm2_step_monotone`, `algorithm2_sequence_converges`), propulsion power and energy bounds (`propulsionPower_ge_bladeProfile`, `propulsionPower_lt_hover_at_moderate_speed`, `propulsionEnergy_lt_hover_counterexample`), and a joint non-vacuity witness on a multi-antenna wireless sensor network (`joint_nonvacuity_multiAntenna_wsn`).
