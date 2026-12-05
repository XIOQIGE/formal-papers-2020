# Energy-Efficient RIS-Aided Cell-Free MIMO Communications (`arXiv:2011.08473v1`)

This directory contains a Lean 4 formalization of the mathematical system model, algorithms,
convergence and complexity results, and asymptotic/unimodality performance analyses of
*Beyond Cell-free MIMO: Energy Efficient Reconfigurable Intelligent Surface Aided Cell-free MIMO
Communications* (`arXiv:2011.08473v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom or external
axioms.

## Source & Attribution

- **Title**: *Beyond Cell-free MIMO: Energy Efficient Reconfigurable Intelligent Surface Aided Cell-free MIMO Communications*
- **Author(s)**: Yutong Zhang, Boya Di, Hongliang Zhang, Jinlong Lin, Yonghui Li, Lingyang Song
- **Copyright**: Copyright © 2020 Yutong Zhang, Boya Di, Hongliang Zhang, Jinlong Lin, Yonghui Li, Lingyang Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08473 (`arXiv:2011.08473v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every compiled mathematical model, definition, reduction, algorithm,
  convergence/complexity property, probabilistic expectation/Jensen bound, and analytical
  lemma/proposition/appendix in `cell-free_RIS_arxiv.tex` (Sections II–V and Appendices A–D).
  Section VI (`Simulation Results`, `P.eps`, `M.eps`, `L.eps`, `Lrate.eps`, `iteration.eps`,
  and Table II) reports empirical Monte Carlo curves rather than mathematical theorems.
- **Source discrepancies**: Several printed formulas in `arXiv:2011.08473v1` omit hypotheses or
  contain algebraic/sign/factor discrepancies; each is documented collegially below in
  `## Formalization Notes` together with a compiling Lean counterexample and its sharp repair.

## Module Map

- [SystemModel.lean](Papers/arxiv_2011_08473/SystemModel.lean) — Sections II–III: $b$-bit discrete phase shifts, unit-modulus
  RIS responses, unitary diagonal phase-shift matrix $\mathbf{Q}$, direct and reflected cascade
  channel $\mathbf{H} = \mathbf{H}_D + \mathbf{H}_{RU}^H \mathbf{Q} \mathbf{H}_{BR}$, downlink
  signal model, SINR, sum rate, per-BS and hardware static power, energy efficiency
  $\eta = B R / \mathcal{P}$, and problem decomposition.
- [DigitalBeamforming.lean](Papers/arxiv_2011_08473/DigitalBeamforming.lean) — Section IV-A, Lemma 1, Algorithm 1:
  zero-forcing digital precoding $\mathbf{V}_D = \mathbf{H}^H(\mathbf{H}\mathbf{H}^H)^{-1}\mathbf{P}^{1/2}$,
  interference cancellation, exact vs. reduced power-allocation objective, scalar quadratic-transform
  completion of squares and concavity (`quadraticTransform`, `IsTwoBlockAlternatingTrajectory`),
  compactness of the feasible power set, and concrete Algorithm 1 convergence (`digitalAlgOptIter`).
- [DigitalAlgorithm.lean](Papers/arxiv_2011_08473/DigitalAlgorithm.lean) — Section IV-A, Algorithm 1: antenna-to-user
  dimension bound $K \le N N_a$, continuity and global maximizer existence for both reduced and
  exact ZF objectives, cluster-point optimality for `digitalAlgOptIter`, and concrete callback-free
  exact ZF Algorithm 1 convergence and cluster-point optimality (`exactDigitalAlgOptIter`).
- [ShermanMorrisonPhase.lean](Papers/arxiv_2011_08473/ShermanMorrisonPhase.lean) — Section IV-B, Appendix A: elementwise
  rank-one reflected-channel separation, trace invariants $E_1$–$E_8$, rank-one Sherman–Morrison
  invertibility and inversion (`isUnit_add_smul_vecMulVec_iff`,
  `inv_add_smul_vecMulVec_eq_sub_trace`), and two-step Sherman–Morrison rational trace expansion.
- [WeierstrassStationarity.lean](Papers/arxiv_2011_08473/WeierstrassStationarity.lean) — Section IV-B, Appendix B:
  exact derivative of the rational phase objective, trigonometric Laurent stationarity polynomial,
  auxiliary-angle expansion, Weierstrass tangent half-angle quartic equivalence, and end-to-end
  single-element `analogPowerObj` stationarity equivalence.
- [AnalogBeamforming.lean](Papers/arxiv_2011_08473/AnalogBeamforming.lean) — Section IV-B–C, Algorithm 2, Section V-A:
  nearest-point circular $b$-bit phase quantization, $[0, \pi)$ arctangent branch selection,
  coordinate-wise phase sweeps and finite-step local minimization, search complexity ($ML$ vs.
  $2^{bML}$), general alternating EEM boundedness/convergence, and a concrete non-degenerate
  multi-BS multi-RIS multi-user intended-domain witness (`exists_intended_domain_witness`).
- [EEMAlgorithm.lean](Papers/arxiv_2011_08473/EEMAlgorithm.lean) — Sections III, IV-C: topological closedness, boundedness,
  and compactness of the digital, discrete RIS, and joint HBF feasible sets, objective continuity,
  subproblem and joint maximizer attainment, and concrete callback-free alternating EEM convergence
  and cluster-point block-coordinate optimality (`eemConcreteV`, `eemConcreteQ`,
  `clusterPoint_eemConcrete`, `exists_clusterPoint_eemConcrete`).
- [ChannelHardening.lean](Papers/arxiv_2011_08473/ChannelHardening.lean) — Section V-B-2 (Eqs. (33)–(34)):
  rank-one outer-product identities, satisfiable channel-hardening energy
  bound (`reflectedChannel_dotProduct_le_of_hardening`), co-aligned and square equality cases,
  $K < ML$ left-Gram rank obstruction (`channelHardening_left_gram_ne_of_lt`), and Eq. (33)
  counterexamples (`exists_counterexample_channelHardening_rankOne_step`,
  `exists_counterexample_channelHardening_outerProduct_and_step`).
- [PowerAndRISCount.lean](Papers/arxiv_2011_08473/PowerAndRISCount.lean) — Section V-B-1, Proposition 1:
  high-SNR and exact multi-user ZF transmit-power optimization, `IsGreatest`/`sSup` budget
  saturation characterizations, Jensen optimality of uniform power allocation, direct bridge
  to `SystemModel.energyEfficiency` (`isGreatest_energyEfficiency_zfPower_budget`), and concrete
  Hadamard witness (`exists_witness_isGreatest_energyEfficiency_zfPower_budget`).
- [RISCountAnalysis.lean](Papers/arxiv_2011_08473/RISCountAnalysis.lean) — Section V-B-2, Proposition 2, Appendix C:
  beamformer-matrix bridge (`risCountC3_of_beamformer`), asymptotic RIS-count decay for both
  high-SNR and exact multi-user models, and Appendix C grouping and Jensen discrepancy counterexamples
  and sharp repairs.
- [RISSizeAnalysis.lean](Papers/arxiv_2011_08473/RISSizeAnalysis.lean) — Section V-B-3, Lemma 2, Proposition 3, Appendix D:
  asymptotic vanishing of energy efficiency as $L \to \infty$ (both high-SNR models and directly on
  `SystemModel.energyEfficiency`), small-size unimodality, sharp dichotomy for the exact
  multi-user RIS-size model, and threshold counterexamples and repaired domain unimodality theorems.
- [FadingExpectation.lean](Papers/arxiv_2011_08473/FadingExpectation.lean) — Section II-C, Section III-A, Appendix D:
  ergodic per-user and sum rates bridged to `SystemModel.userSINR`/`sumRate`, expectation
  linearity for $M \times L$ elementwise channel powers (and pointwise non-constancy witness
  `exists_counterexample_elementPower_pointwise_ne_expected`), concave Jensen upper bound on
  ergodic rates, and a concrete strict-gap fading distribution
  (`exists_strict_jensen_gap_ergodicUserRate`).

## Key Declarations

| Declaration | Role |
| :--- | :--- |
| `equivChannel`, `energyEfficiency`, `IsFeasibleHBF` | Downlink RIS-aided cell-free MIMO channel, energy efficiency, and HBF feasibility |
| `hbf_joint_le_iff_subproblems`, `isOptimalHBF_imp_subproblems` | Joint HBF problem decomposition into digital and analog subproblems |
| `zfBeamformer`, `interUserInterference_zfBeamformer` | Zero-forcing precoder and complete inter-user interference cancellation |
| `zfPowerAllocObj_max_iff_zfQuadTransformObj_max`, `energyEfficiency_zfBeamformer_max_iff_exactZFQuadTransformObj_max` | Quadratic-transform equivalences (Lemma 1) for reduced and exact ZF objectives |
| `zfPowerAllocObj_digitalAlgIter_tendsto`, `clusterPoint_exactDigitalAlgOptIter` | Unconditional convergence and cluster-point optimality of concrete Algorithm 1 |
| `analogPowerObj_reflectedChannel_eq_elemDecomp` | Exact elementwise Gram separation at RIS element $(m, l)$ |
| `shermanMorrison_step2_trace_eq_rationalPhase` | Two-step Sherman–Morrison degree-3 rational trace formula |
| `deriv_rationalPhaseObj_eq_zero_iff`, `deriv_analogPowerObj_equivChannel_eq_zero_iff_weierstrassQuarticPoly` | Exact derivative, Laurent stationarity, and end-to-end Weierstrass quartic equivalence on `analogPowerObj` |
| `exists_risCoordSweepIter_localMin`, `risCoordSweep_numUpdates` | Finite-step ($\le 2^{bML}$) coordinate-sweep local optimality and $ML$ update count |
| `eem_energyEfficiency_sequence_tendsto`, `exists_clusterPoint_eemConcrete` | Boundedness, monotone convergence, and cluster-point optimality of alternating EEM iterates |
| `exists_intended_domain_witness` | Non-degenerate joint witness verifying HBF, ZF, SINR, rate, EE, and quadratic transform |
| `existsUnique_optimalTotalPower`, `isGreatest_energyEfficiency_zfPower_budget`, `exists_witness_isGreatest_energyEfficiency_zfPower_budget` | High-SNR uniqueness, direct multi-user Proposition 1 budget saturation on `energyEfficiency`, and Hadamard witness |
| `reflectedChannel_dotProduct_le_of_hardening`, `channelHardening_left_gram_ne_of_lt` | Reflected-channel norm bound under Eq. (34) and rank impossibility for $K < ML$ |
| `exists_threshold_strictAntiOn_highSnrEERISCount`, `exists_threshold_strictAntiOn_exactZFEERISCount` | Eventual strict decay as $M \to \infty$ (Proposition 2 / Appendix C) |
| `tendsto_energyEfficiency_risSize_atTop` | Asymptotic vanishing of `SystemModel.energyEfficiency` as $L \to \infty$ (Lemma 2) |
| `smallSizeEERISSize_unimodal_of_corrected_prop3_threshold`, `exactMultiUserEERISSize_unimodal_of_derivNum_one_pos` | Sharp unimodality and decay of RIS-size energy efficiency (Proposition 3 / Appendix D) |
| `expectation_sum_elementPower_eq`, `ergodicUserRate_le_logb_one_add_expectedSNR`, `exists_strict_jensen_gap_ergodicUserRate` | Appendix D expectation linearity, ergodic-rate Jensen upper bound, and strict-gap witness |

## Formalization Notes

All discrepancies identified in compiled formulas of `arXiv:2011.08473v1`
(`cell-free_RIS_arxiv.tex`) are recorded below collegially, with explicit compiling
counterexamples and proved repairs under standard Lean axioms:

1. **Zero-Forcing Transmit Power Term in Eq. (15a) (`cell-free_RIS_arxiv.tex:398`, Section IV-A):**
   With $\mathbf{V}_D = \mathbf{H}^H (\mathbf{H}\mathbf{H}^H)^{-1} \mathbf{P}^{1/2}$ and uniform
   amplifier weight $\omega$, true total transmit power equals
   $\mathrm{Re}(\mathrm{Tr}(\mathbf{P}^{1/2} (\mathbf{H}\mathbf{H}^H)^{-1} \mathbf{P}^{1/2}))$
   rather than $\sum_{k=1}^K p_k$ (and bandwidth $B$ is omitted from Eq. (15a)). When
   $\mathbf{H}\mathbf{H}^H = \mathbf{I}_K$, the expressions coincide up to $B$
   (`Papers.arxiv_2011_08473.energyEfficiency_zfBeamformer_eq_mul_zfPowerAllocObj_of_mul_conjTranspose_eq_one`).
   `Papers.arxiv_2011_08473.exists_counterexample_zfPowerAllocDen_ne_totalPower` exhibits a feasible
   $K = 2, N = 2, N_a = 1$ system with $\mathbf{H}\mathbf{H}^H = 4 \mathbf{I}_2$ where the two
   totals differ ($\frac{3}{2} \ne 6$), while `Papers.arxiv_2011_08473.energyEfficiency_zfBeamformer_eq`
   and `Papers.arxiv_2011_08473.exactZFQuadTransformObj` formalize the exact ZF problem directly.

2. **Missing Square Root on Quadratic-Transform Multiplier Eq. (17) (`cell-free_RIS_arxiv.tex:416`, Lemma 1):**
   Completing the square in Eq. (16a) yields unique optimal multiplier
   $y^\star = R^{1/2} / (\omega \sum_{k=1}^K p_k + \mathcal{P}_s)$, whereas Eq. (17) omits
   the exponent $1/2$ on the numerator (and prints upper limit $k$ instead of $K$).
   `Papers.arxiv_2011_08473.exists_counterexample_paperQuadMultiplier` and
   `Papers.arxiv_2011_08473.zfQuadTransformObj_paperQuadMultiplier_lt` show strict
   suboptimality whenever $R \notin \{0, 1\}$, while `Papers.arxiv_2011_08473.optimalQuadMultiplier`
   and `Papers.arxiv_2011_08473.zfPowerAllocObj_max_iff_zfQuadTransformObj_max` establish the exact
   equivalence.

3. **Swapped and Truncated Elementwise Gram Decomposition (`cell-free_RIS_arxiv.tex:477`, Section IV-B):**
   Line 477 prints $\mathbf{C}_j = \mathbf{A}_j \mathbf{A}_j^H + \mathbf{B}_j \mathbf{B}_j^H$
   and $\mathbf{D}_j = \mathbf{A}_j + \mathbf{A}_j^H$, whereas expanding
   $(\mathbf{A}_j + q_j \mathbf{B}_j)(\mathbf{A}_j + q_j \mathbf{B}_j)^H$ for $|q_j| = 1$
   requires $\mathbf{D}_j = \mathbf{A}_j \mathbf{A}_j^H + \mathbf{B}_j \mathbf{B}_j^H$ and
   $\mathbf{C}_j = \mathbf{A}_j \mathbf{B}_j^H$.
   `Papers.arxiv_2011_08473.exists_counterexample_swapped_elemDecomp` refutes the literal
   printed matrices, and `Papers.arxiv_2011_08473.mul_conjTranspose_elemDecomp` along with
   `Papers.arxiv_2011_08473.analogPowerObj_reflectedChannel_eq_elemDecomp` prove the exact
   separation.

4. **Invariant $E_1$ and Coefficient $a_3$ in Appendix A (`cell-free_RIS_arxiv.tex:812, 834`, Table III):**
   Line 812 prints $E_1 = \mathrm{eig}(\mathbf{A}_j)$ rather than $E_1 = \mathrm{Tr}(\mathbf{D}_j^{-1})$,
   and Table III omits $+ 2 E_1 E_3 - E_2$ from $a_3$.
   `Papers.arxiv_2011_08473.exists_counterexample_E1_eig` and
   `Papers.arxiv_2011_08473.exists_counterexample_coeffA3Paper` refute both literal formulas on a
   non-degenerate RIS channel system, and
   `Papers.arxiv_2011_08473.shermanMorrison_step2_trace_eq_rationalPhase` proves the exact
   two-step Sherman–Morrison expansion with `traceInvE1` and `coeffA3Exact`.

5. **Auxiliary-Angle and Half-Angle Formulas in Appendix B (`cell-free_RIS_arxiv.tex:858-862`):**
   Equation (37) omits $\mathrm{Re}(b_3)$ and line 861 inverts the tangent ratios
   $\tan \gamma_1, \tan \gamma_2$ relative to the $\sin(\alpha + \gamma)$ identity; line 862 prints
   $\sin \alpha = \frac{2 \tan(\alpha/2)}{1 + \tan^2 \alpha}$ with $\tan^2 \alpha$ instead of
   $\tan^2(\alpha/2)$ in the denominator.
   `Papers.arxiv_2011_08473.exists_counterexample_appendixB_auxAngle` and
   `Papers.arxiv_2011_08473.sin_pi_div_three_ne_two_tan_half_div_one_add_tan_sq` refute both
   expressions, while `Papers.arxiv_2011_08473.stationaryLaurentPoly_re_eq_aux_angle`,
   `Papers.arxiv_2011_08473.stationaryLaurentPoly_re_eq_zero_iff_weierstrassQuarticPoly`, and
   `Papers.arxiv_2011_08473.deriv_analogPowerObj_equivChannel_eq_zero_iff_weierstrassQuarticPoly`
   prove the exact identities.

6. **Derivative Formula Eq. (29) in Proposition 1 (`cell-free_RIS_arxiv.tex:576`, Section V-B-1):**
   Equation (29) multiplies the static-power numerator term $\frac{B}{\ln 2} \mathcal{P}_s$
   by an extra $\omega$ and prints $\omega^3 (\sum p_k)^3$ instead of $\omega^2 (\sum p_k)^3$ in
   the denominator. `Papers.arxiv_2011_08473.powerDerivPaper_ne_deriv_highSnrEEPower_counterexample`
   refutes the literal formula, while `Papers.arxiv_2011_08473.hasDerivAt_highSnrEEPower` and
   `Papers.arxiv_2011_08473.isGreatest_energyEfficiency_zfPower_budget` (together with
   `highSnrEEPower`, `exactZFEEPower`, and
   `exists_witness_isGreatest_energyEfficiency_zfPower_budget`) prove Proposition 1 rigorously.

7. **Channel-Hardening Outer-Product Step Eq. (33) (`cell-free_RIS_arxiv.tex:611-627`, Section V-B-2):**
   Line 615 replaces the rank-1 outer product $\mathbf{H}_{RU,k} \mathbf{H}_{RU,k}^H$ with the
   scalar trace $\mathrm{Tr}(\mathbf{H}_{RU,k}^H \mathbf{H}_{RU,k}) \approx ML$, which fails for
   $ML > 1$, and the reversed left-Gram identity $\mathbf{H}_{RU} \mathbf{H}_{RU}^H = (ML) \mathbf{I}_{ML}$
   is impossible whenever $K < ML$.
   `Papers.arxiv_2011_08473.exists_counterexample_channelHardening_rankOne_step`,
   `Papers.arxiv_2011_08473.exists_counterexample_channelHardening_outerProduct_and_step`, and
   `Papers.arxiv_2011_08473.channelHardening_left_gram_ne_of_lt` formalize the counterexamples and
   rank obstruction, while `Papers.arxiv_2011_08473.reflectedChannel_dotProduct_le_of_hardening`
   proves the sound upper bound under Eq. (34) alongside `channelHardening_gram_eq`,
   `channelHardening_power_eq`, `channelHardening_reflectedChannel_power_eq_of_aligned`, and
   `channelHardening_reflectedChannel_power_eq_of_unitary_left`.

8. **Appendix C Grouping Eq. (40) and Jensen Step Eq. (41) (`cell-free_RIS_arxiv.tex:884, 893`):**
   Eq. (40) inserts an extra factor $c_1$ in $(c_1 - c_2)(M c_1 c_4 + M^2 c_3)$ instead of
   $(c_1 - c_2)(M c_4 + M^2 c_3)$, and Eq. (41) omits $K$ on $\log_2(\cdot)$ and reverses
   Jensen's inequality so $L^2 (\sum_k g_k)/\sigma^2 > e^2$ alone does not force $c_1 < c_2$ for
   imbalanced user gains. `Papers.arxiv_2011_08473.risCountDerivNumPaperDecomp_ne_exact_counterexample`,
   `Papers.arxiv_2011_08473.jensen_paper_inequality_counterexample`,
   `Papers.arxiv_2011_08473.jensen_paper_scaled_inequality_counterexample`, and
   `Papers.arxiv_2011_08473.exists_counterexample_appendixC_c1_lt_c2` refute the printed steps,
   while `Papers.arxiv_2011_08473.risCountDerivNum_eq_three_terms`,
   `Papers.arxiv_2011_08473.jensen_logb_sum_sub_sum_logb`,
   `Papers.arxiv_2011_08473.exists_threshold_strictAntiOn_highSnrEERISCount`, and
   `Papers.arxiv_2011_08473.exists_threshold_strictAntiOn_exactZFEERISCount` prove Proposition 2.

9. **Proposition 3 Threshold and Appendix D Formulas (`cell-free_RIS_arxiv.tex:653, 945, 950, 959`):**
   Equation (47) (line 945) omits $M L$ from the numerator logarithm (yielding an everywhere
   decreasing function, `Papers.arxiv_2011_08473.droppedML_strictAntiOn_Ici`), and Proposition 3
   (line 653) and Appendix D (line 959) omit the RIS array gain factor $M$ inside the threshold
   logarithm $\mathcal{P}_s / (M P_R) > \ln(N P_T / (K \sigma^2))$ (while Eq. (48) at line 950
   includes $\omega$ inside $A_0 = \frac{M}{K} \omega \sum_{k=1}^K a_k$ whereas Equation (49) at
   line 956 omits $\omega$; both conventions are formalized in
   `smallSizeEERISSize_unimodal_of_corrected_prop3_threshold` and
   `smallSizeEERISSize_unimodal_of_corrected_prop3_threshold_noOmega`).
   `Papers.arxiv_2011_08473.exists_counterexample_prop3_threshold` refutes both the line 653/959
   and line 958 thresholds simultaneously on both `smallSizeEERISSize` and `exactMultiUserEERISSize`,
   while `Papers.arxiv_2011_08473.smallSizeEERISSize_unimodal_of_corrected_prop3_threshold`,
   `Papers.arxiv_2011_08473.smallSizeEERISSize_unimodal_and_tendsto_zero`,
   `Papers.arxiv_2011_08473.exactMultiUserEERISSize_unimodal_of_derivNum_one_pos`, and
   `Papers.arxiv_2011_08473.exactMultiUserEERISSize_strictAntiOn_of_derivNum_one_nonpos` prove
   the sharp repaired unimodality and decay results.

10. **Appendix D Expectation Replacement and Jensen Bound (`cell-free_RIS_arxiv.tex:932-940`):**
    Equation (46) (line 933) replaces the random elementwise sum $\sum_{m,l} \mathbf{h}_{m,l,k}
    \mathbf{h}_{m,l,k}^H \mathbf{V}_{D,k}^H \mathbf{V}_{D,k}/\sigma^2$ by $M L a_k$, which holds
    in expectation (`Papers.arxiv_2011_08473.expectation_sum_elementPower_eq`) rather than
    pointwise on non-constant fading realizations
    (`Papers.arxiv_2011_08473.exists_counterexample_elementPower_pointwise_ne_expected`), and
    line 940 approximates $\mathbb{E}[\log_2(1 + \mathrm{SNR}_k)]$ by $\log_2(1 + \mathbb{E}
    [\mathrm{SNR}_k])$, which is a concave Jensen upper bound
    (`Papers.arxiv_2011_08473.ergodicUserRate_le_logb_one_add_expectedSNR`,
    `Papers.arxiv_2011_08473.ergodicSumRate_elementPower_le_logb_one_add_ML_a`) that is strict
    for non-constant fading (`Papers.arxiv_2011_08473.exists_strict_jensen_gap_ergodicUserRate`).
