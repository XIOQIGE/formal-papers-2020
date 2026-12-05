# Beam Management in 5G: A Stochastic Geometry Analysis (`arXiv:2012.03181v1`)

Lean 4 formalization of the stochastic geometry cellular network, directional beamforming,
downlink SINR coverage, ergodic Shannon rate, geometry-based beam reselection, 3GPP multi-panel
time overhead, and effective area spectral efficiency framework of Sanket S. Kalamkar, François
Baccelli, Fuad M. Abinader Jr., Andrea S. Marcano Fani, and Luis G. Uzeda Garcia
(`arXiv:2012.03181v1`).

## Formalization Notes

The notes below record typographical discrepancies identified in the compiled LaTeX source
(`beam_management.tex`, `arXiv:2012.03181v1`) during the Lean 4
formalization, together with their mathematical repairs and formal counterexamples.

### 1. Section III, Equation (12) (`beam_management.tex`, line 331): Path-Loss Exponent in Sub-6 GHz Thermal Noise Factor

- **Source statement**: In Section III, Lemma 2 (line 331), the conditional success probability for
  the sub-6 GHz band is printed as
  $$q_{\mathrm{s}}(n, k, \beta, G_0) = \int_0^\infty f_R(r)
    \exp\!\left(-\frac{\beta r^{\alpha_{\mathrm{L}}} \sigma^2}{P K G_0}\right)
    \exp\!\left(-\int_r^\infty F(\alpha_{\mathrm{N}}, \alpha_{\mathrm{N}}, w, G_0)\,\mathrm{d}w\right)
    \mathrm{d}r,$$
  retaining the LOS path-loss exponent $\alpha_{\mathrm{L}}$ in the thermal noise exponential.
- **Note**: In the sub-6 GHz regime (Section II-E, line 256), blockages are neglected and all
  links experience pure NLOS propagation with path-loss law $l(r) = K r^{-\alpha_{\mathrm{N}}}$.
  Accordingly, the proof on line 335 states that Equation (12) is obtained by substituting
  $R_{\mathrm{c}} = \infty$ and replacing $\alpha_{\mathrm{L}}$ with $\alpha_{\mathrm{N}}$ in
  Equation (11) (equivalently setting $R_{\mathrm{c}} = 0$ in Equation (11)), which requires
  $\alpha_{\mathrm{N}}$ in both the thermal noise and interference factors.
- **Formalization & Counterexample**:
  - The intended pure-NLOS conditional and total success probabilities are formalized as
    `Papers.arxiv_2012_03181.sub6CondSuccessProb` and
    `Papers.arxiv_2012_03181.sub6SuccessProb`, proved equal to `condSuccessProb` and
    `successProb` at $R_{\mathrm{c}} = 0$ in
    `Papers.arxiv_2012_03181.condSuccessProb_zero_rc_eq_sub6CondSuccessProb` and
    `Papers.arxiv_2012_03181.successProb_zero_rc_eq_sub6SuccessProb`.
  - The literal printed Equation (12) integrand and integral are recorded as
    `Papers.arxiv_2012_03181.literalSub6NoiseIntegrand` and
    `Papers.arxiv_2012_03181.literalSub6CondSuccessProb`. Theorem
    `Papers.arxiv_2012_03181.literalSub6NoiseIntegrand_ne_sub6_of_alphaL_ne_alphaN` proves that
    whenever $\alpha_{\mathrm{L}} \neq \alpha_{\mathrm{N}}$ and $\lambda, P, K, G_0, \sigma^2,
    \beta, r > 0$ with $r \neq 1$, the literal printed integrand strictly differs from the pure-NLOS
    integrand. At the integral and stochastic-PPP level,
    `Papers.arxiv_2012_03181.literalSub6CondSuccessProb_lt_sub6CondSuccessProb_example` proves
    that the printed Equation (12) integral is strictly smaller than `sub6CondSuccessProb` at
    positive physical parameters ($\lambda = 10$, $\alpha_{\mathrm{L}} = 2$,
    $\alpha_{\mathrm{N}} = 3$, $n = k = 1$, $G_{\mathrm{m}} = 2$, $G_{\mathrm{s}} = 1/2$,
    $P = K = \sigma^2 = \beta = G_0 = 1$), and
    `Papers.arxiv_2012_03181.sinrSuccessProb_pppSub6DownlinkSINR_ne_literalSub6CondSuccessProb`
    (witnessed unconditionally by `Papers.arxiv_2012_03181.exists_pppSub6_eq12_counterexample`)
    proves that the sub-6 GHz marked-PPP success probability strictly differs from the literal
    printed Equation (12) integral.

### 2. Section III, Equation (14) (`beam_management.tex`, line 350): Intermediate Upper Integration Limit in Ergodic Rate Derivation

- **Source statement**: In the proof of Theorem 1 (lines 349–351), the intermediate integral after
  evaluating $\mathbb{P}(\log(1 + \min(\mathsf{SINR}_{n,k}, Q_{\mathrm{max}})) > z)$ is printed as
  $$W \int_0^{Q_{\mathrm{max}}} p_{\mathrm{s}}(n, k, e^z - 1)\,\mathrm{d}z.$$
- **Note**: For $\mathsf{SINR}_{n,k} \ge 0$ and $Q_{\mathrm{max}} \ge 0$, the event
  $\log(1 + \min(\mathsf{SINR}_{n,k}, Q_{\mathrm{max}})) > z$ holds if and only if
  $z < \log(1 + Q_{\mathrm{max}})$ and $\mathsf{SINR}_{n,k} > e^z - 1$. Thus the intermediate upper
  integration limit prior to substituting $u = e^z - 1$ is $\log(1 + Q_{\mathrm{max}})$ rather
  than $Q_{\mathrm{max}}$; after substituting $u = e^z - 1$, the upper limit becomes
  $e^{\log(1 + Q_{\mathrm{max}})} - 1 = Q_{\mathrm{max}}$, matching the final formula in
  Equation (13) (line 341).
- **Formalization & Counterexample**:
  - `Papers.arxiv_2012_03181.log_one_add_min_gt_iff` establishes the exact event equivalence
    $z < \log(1 + \min(\mathsf{SINR}, Q_{\mathrm{max}})) \iff z < \log(1 + Q_{\mathrm{max}})
    \wedge e^z - 1 < \mathsf{SINR}$.
  - `Papers.arxiv_2012_03181.integral_log_one_add_min_eq_ergodicShannonRate`,
    `Papers.arxiv_2012_03181.integral_Ioi_sinrSuccessProb_log_one_add_min`, and
    `Papers.arxiv_2012_03181.ergodicShannonRate_eq_integral_log_cap` formalize the complete
    chain from $W\,\mathbb{E}[\log(1 + \min(\mathsf{SINR}, Q_{\mathrm{max}}))]$ through
    $W \int_0^{\log(1 + Q_{\mathrm{max}})} p_{\mathrm{s}}(e^z - 1)\,\mathrm{d}z$ to
    $W \int_0^{Q_{\mathrm{max}}} \frac{p_{\mathrm{s}}(z)}{z + 1}\,\mathrm{d}z$.
  - `Papers.arxiv_2012_03181.literalEq14IntermediateIntegral_gt_ergodicShannonRate` proves that
    for any $W > 0$, $Q_{\mathrm{max}} > 0$, and antitone $p_{\mathrm{s}}$ with
    $p_{\mathrm{s}}(e^{Q_{\mathrm{max}}} - 1) > 0$, the literal printed upper limit
    $W \int_0^{Q_{\mathrm{max}}} p_{\mathrm{s}}(e^z - 1)\,\mathrm{d}z$ is strictly larger than
    $W \int_0^{\log(1 + Q_{\mathrm{max}})} p_{\mathrm{s}}(e^z - 1)\,\mathrm{d}z$, and
    `Papers.arxiv_2012_03181.exists_literalEq14IntermediateIntegral_ne_ergodicShannonRate`
    exhibits a concrete probability-space counterexample ($\mathsf{SINR} \sim \mathrm{Unif}[0, 2]$,
    $W = 1$, $Q_{\mathrm{max}} = \log 2$).

### 3. Section IV-C3, Equation (22) (`beam_management.tex`, line 453): Inverted Ratio in Probabilistic Beam Switch Probability

- **Source statement**: In Section IV-C3 (line 453), the probability that the current and next
  serving BSs lie in the coverage of different MT beams during a BS handover for $2^k$ ($k \ge 1$)
  uniformly oriented MT beams is printed as
  $$p_{\mathrm{sw}} = \frac{\pi}{2^k}\sin\frac{2^k}{\pi}, \qquad k \geq 1.$$
- **Note**: Both occurrences of $\frac{2^k}{\pi}$ are inverted in Equation (22). Corollary 3
  of the cited reference (F. Baccelli and S. S. Kalamkar, *On point processes defined by angular
  conditions on Delaunay neighbors in the Poisson-Voronoi tessellation*, `arXiv:2010.16116`) and
  the numerical values stated immediately afterward on line 456 ($0.637$, $0.9$, and $0.975$ for
  $2^k = 2, 4, 8$ beams) correspond to
  $$p_{\mathrm{sw}}(k) = \frac{2^k}{\pi}\sin\frac{\pi}{2^k},$$
  which evaluates to $\frac{2}{\pi} \approx 0.6366$, $\frac{2\sqrt{2}}{\pi} \approx 0.9003$, and
  $\frac{8}{\pi}\sin\frac{\pi}{8} \approx 0.9745$.
- **Formalization & Counterexample**:
  - The intended probability is formalized as `Papers.arxiv_2012_03181.beamSwitchProb`, with
    closed-form evaluations `beamSwitchProb_one` and `beamSwitchProb_two`, positivity
    `beamSwitchProb_pos`, and upper bound `beamSwitchProb_lt_one` ($0 < p_{\mathrm{sw}}(k) < 1$
    for all $k \ge 1$).
  - The literal printed expression is formalized as `Papers.arxiv_2012_03181.literalBeamSwitchProb`,
    and Theorem `Papers.arxiv_2012_03181.literalBeamSwitchProb_four_neg` proves that at $k = 4$
    ($2^4 = 16$ MT beams), `literalBeamSwitchProb 4 < 0` because $\pi < 16 / \pi < 2\pi$, showing
    that the literal display leaves the probability interval $[0, 1]$.

## Source & Attribution

- **Title**: *Beam Management in 5G: A Stochastic Geometry Analysis*
- **Author(s)**: Sanket S. Kalamkar, François Baccelli, Fuad M. Abinader Jr., Andrea S. Marcano Fani, Luis G. Uzeda Garcia
- **Copyright**: Copyright © 2020 Sanket S. Kalamkar, François Baccelli, Fuad M. Abinader Jr., Andrea S. Marcano Fani, Luis G. Uzeda Garcia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03181 (`arXiv:2012.03181v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv-2012.03181.lean`](Papers/arxiv_2012_03181/): Root umbrella module re-exporting all
  eight formalization modules under `namespace Papers.arxiv_2012_03181`.
- [`Papers/arxiv-2012.03181/PoissonPPPBasics.lean`](Papers/arxiv_2012_03181/PoissonPPPBasics.lean): Planar Poisson random
  measure foundations built on `TauCeti.Probability.IsPoissonRandomMeasure` and
  `PaperLib.Probability.StochasticGeometry.VoronoiTessellation`, including void probabilities,
  spherical contact distributions, Campbell–Mecke integration
  (`lintegral_mecke_of_isPoissonRandomMeasure`), polar radial integration in $\mathbb{R}^2$, and
  Poisson–Voronoi cell membership and typical cell area.
- [`Papers/arxiv-2012.03181/Model.lean`](Papers/arxiv_2012_03181/Model.lean): System model (Section II) and network setup
  geometry (Section VI), including planar Poisson point process (PPP) nearest-BS distance
  density/CDF/survival functions bridged to `TauCeti.Probability.IsPoissonRandomMeasure`,
  sectorized directional beamforming gains, mobility-induced beam misalignment probabilities,
  LOS ball path loss and unit-mean Rayleigh fading Laplace transforms, downlink SINR, four-state
  interfering antenna gain probabilities, and Poisson–Voronoi typical cell area and inter-site
  distance relations.
- [`Papers/arxiv-2012.03181/ErgodicRate.lean`](Papers/arxiv_2012_03181/ErgodicRate.lean): Downlink SINR success probability
  and capped ergodic Shannon rate (Section III and Appendix A), including measure-theoretic
  threshold success probability (`sinrSuccessProb`), four-state interference Laplace radial
  integrand, radial integral splitting at the LOS ball radius $R_{\mathrm{c}}$, sub-6 GHz pure-NLOS
  reduction, and the full layer-cake expectation and change-of-variables derivation
  (`integral_log_one_add_min_eq_ergodicShannonRate`) from
  $W\,\mathbb{E}[\log(1 + \min(\mathsf{SINR}, Q_{\mathrm{max}}))]$ to
  $W \int_0^{Q_{\mathrm{max}}} \frac{p_{\mathrm{s}}(z)}{z + 1}\,\mathrm{d}z$.
- [`Papers/arxiv-2012.03181/MarkedPPPModel.lean`](Papers/arxiv_2012_03181/MarkedPPPModel.lean): Independently marked
  homogeneous planar PPP downlink network (`MarkedBSPoint`, `rayleighFadingMeasure`,
  `interfGainMeasure`, `servingGainMeasure`, `markedBSIntensity`, `pppInterference`,
  `pppDownlinkSINR`, `pppSub6DownlinkSINR`), a.s. existence and uniqueness of the nearest serving BS
  (`ae_exists_unique_nearestBS_dirac`), a.s. finiteness of exterior interference
  (`ae_exteriorInterferenceENNReal_lt_top`), and PGFL Laplace functional evaluations
  (`lintegral_expNeg_exteriorInterference_of_lt_Rc`,
  `lintegral_expNeg_exteriorInterference_of_ge_Rc`).
- [`Papers/arxiv-2012.03181/SuccessProbAndRatePPP.lean`](Papers/arxiv_2012_03181/SuccessProbAndRatePPP.lean): End-to-end
  stochastic marked-PPP derivations of Lemma 1 (`lemma_one_condSuccessProb_eq`,
  `lemma_one_successProb_eq`), Lemma 2 (`lemma_two_sub6CondSuccessProb_eq`,
  `lemma_two_sub6SuccessProb_eq`), Theorem 1 (`theorem_one_pppErgodicShannonRate_eq`,
  `theorem_one_pppSub6ErgodicShannonRate_eq`), an integral-level and marked-PPP Equation (12)
  counterexample (`literalSub6CondSuccessProb_lt_sub6CondSuccessProb_example`,
  `sinrSuccessProb_pppSub6DownlinkSINR_ne_literalSub6CondSuccessProb`,
  `exists_pppSub6_eq12_counterexample`), and an unconditional product-space non-vacuity witness
  (`exists_markedPPP_lemma_one_theorem_one_witness`).
- [`Papers/arxiv-2012.03181/BeamReselection.lean`](Papers/arxiv_2012_03181/BeamReselection.lean): Beam (re)selection
  intensities, time-of-stay, and 3GPP multi-panel UE time overheads (Section IV and Appendix B),
  including BS handover intensity, closed-form beam reselection intensities and strip integrals,
  effective reselection intensity and time-of-stay under SSB periodicity $\tau$, limited/full/
  probabilistic overhead formulas, and the overhead sandwich ordering.
- [`Papers/arxiv-2012.03181/BeamReselectionPPP.lean`](Papers/arxiv_2012_03181/BeamReselectionPPP.lean): End-to-end planar
  PPP derivation of Theorem 2 (Section IV-B and Appendix B), formalizing
  the single-boundary and $2^{n-1}$-boundary beam-reselection point processes
  (`singleBoundaryReselectionCount`, `multiBeamReselectionCount`), the Campbell–Mecke bridge
  (`lintegral_singleBoundaryReselectionCount_eq_campbell`), slanted strip integration, uniform
  orientation averaging, multi-beam superposition (`theorem_two_linearBeamReselectionIntensity`,
  `theorem_two_geomBeamReselectionIntensity`), and a planar PPP non-vacuity witness
  (`exists_planarPPP_theorem_two_witness`).
- [`Papers/arxiv-2012.03181/EffectiveASE.lean`](Papers/arxiv_2012_03181/EffectiveASE.lean): Effective area spectral
  efficiency $\mathcal{R}_{\mathrm{eff}}(n, k) = \lambda (1 - T_{\mathrm{o}}(n))^{+}
  \mathcal{R}(n, k)$, finite-range and global existence of the optimal BS beam index $n_* \in
  \mathbb{N}$ across all three overhead regimes (Section V), decibel and $\mathrm{dBm}$ unit
  conversions (Section VI), heterogeneous mobile terminal mixture dominance bounds (Section VII-B),
  and monotonicity and scaling laws for beam misalignment, time-of-stay, and measurement overheads
  (Section VIII).
- `## Formalization Notes`: Formalized repairs and counterexamples for
  three typographical equation discrepancies in `arXiv:2012.03181v1`.

## Formalized Results and Scope

All definitions, lemmas, propositions, theorems, and corollaries in the compiled LaTeX source
(`beam_management.tex`) are formalized in Lean 4 and proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **System Model & Network Setup (Sections II and VI)**: Nearest-BS distance law
   $f_R(r) = 2\pi\lambda r e^{-\lambda\pi r^2}$ and its void-probability / spherical-contact
   identities, beamwidth $\varphi_n = 2\pi / 2^n = \pi / 2^{n-1}$, sectorized antenna pattern
   $G_n(\psi)$ with canonical gains $2^n$ and $2^{-n}$, mobility-induced misalignment
   probabilities $p_{\rm bm}^{\rm BS}$ and $p_{\rm bm}^{\rm MT}$, serving and interfering
   four-state gain distributions, LOS ball path loss $l(r)$, Rayleigh fading Laplace transform,
   marked planar PPP interference and downlink SINR (`MarkedPPPModel.lean`), and Poisson–Voronoi
   cell radius / inter-site distance $\mathrm{ISD} = 2 / \sqrt{\pi\lambda}$.
2. **Ergodic Shannon Rate (Section III and Appendix A)**: Definition 1 (`sinrSuccessProb`),
   Lemma 1 (`lemma_one_condSuccessProb_eq`, `lemma_one_successProb_eq`, bridging the marked PPP
   downlink SINR via PGFL Laplace functional to `condSuccessProb` and `successProb`), Lemma 2
   (`lemma_two_sub6CondSuccessProb_eq`, `lemma_two_sub6SuccessProb_eq`, bridging the pure-NLOS
   sub-6 GHz marked PPP SINR to `sub6CondSuccessProb` and `sub6SuccessProb`), Theorem 1
   (`integral_log_one_add_min_eq_ergodicShannonRate`, `theorem_one_pppErgodicShannonRate_eq`,
   `theorem_one_pppSub6ErgodicShannonRate_eq`), and non-vacuity witness
   (`exists_markedPPP_lemma_one_theorem_one_witness`).
3. **Beam (Re)Selection & Overheads (Section IV and Appendix B)**: BS handover intensity
   $\mu_{\rm c} = \frac{4\sqrt{\lambda}}{\pi} v$, Theorem 2
   (`theorem_two_linearBeamReselectionIntensity`, `theorem_two_geomBeamReselectionIntensity`,
   and `exists_planarPPP_theorem_two_witness`, proving the linear and time intensities directly
   from the planar PPP crossing point process via Campbell–Mecke integration), Corollaries 1–3 and
   Remark 1 (`effBeamReselectionIntensity`, `geomTimeOfStay`, `effTimeOfStay`), and the limited,
   full, and probabilistic beam switch overhead regimes (`limitedTimeOverhead`,
   `fullTimeOverhead`, `probTimeOverhead`, `beamSwitchProb`).
4. **Effective ASE, Mixture Bounds & Metric Tradeoffs (Sections V–VIII)**: Effective area
   spectral efficiency (`effectiveASE`, `effectiveASELimited`, `effectiveASEFull`,
   `effectiveASEProb`), optimal BS beam index attainment across all three overhead regimes
   (`exists_max_on_Icc`, `exists_optimalBSBeamIndex_limited`, `exists_optimalBSBeamIndex_full`,
   `exists_optimalBSBeamIndex_prob`), heterogeneous MT
   mixture bounds (`mixedMTPerformance_le_max`, `mixedMTLimitedASE_le_homogeneous`), and
   monotonicity/scaling theorems for misalignment probability, time-of-stay, and measurement
   overheads. Numerical simulation figures in Sections VI–VIII (Tables I–III and Figs. 4–12) are
   represented via their exact closed-form expressions, parameter conversions, and analytical
   monotonicity/mixture theorems rather than external floating-point plots.
