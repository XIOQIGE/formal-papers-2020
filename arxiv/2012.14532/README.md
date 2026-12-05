# Average-Distance Problem with Curvature Penalization for Data Parameterization: Regularity of Minimizers

Formalization in Lean 4 of Xinyang Lu and Dejan Slepčev, *Average-distance problem with curvature penalization for data parameterization: regularity of minimizers* (`arXiv:2012.14532v1`, `curve-pen-arXiv.tex`, lines 1–2899), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Average-distance problem with curvature penalization for data parameterization: regularity of minimizers*
- **Author(s)**: Xinyang Lu, Dejan Slepcev
- **Copyright**: Copyright © 2020 Xinyang Lu, Dejan Slepcev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.14532 (`arXiv:2012.14532v1`); arXiv math.AP (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, propositions, theorems, and corollaries of the paper (`Problem 1.1–1.3`, `Definition 3.2`, `Lemmas 2.1–2.3`, `Theorem 2.4`, `Lemmas 2.5–2.8`, `Lemma 3.1`, `Theorem 1.4`, `Corollaries 3.3–3.4`, spatial homothety scaling Eq. (3.12), and Appendix §4 Euler elastica equations) are formalized in `namespace Papers.arxiv_2012_14532` using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero `sorry`s and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`; zero megatheorems).

Where the compiled source text omits hypotheses or contains sign/exponent discrepancies (including the finite-measure total-mass factor $\mu(\mathbb{R}^d)$, positive lower length bound in Lemma 2.1, $\mu \neq 0$ in Lemma 2.3, uniform compact support in Lemma 2.8, middle-branch gluing domain in Eq. (3.4), density rescaling in Eq. (3.12), radial integral exponent $(d-1)$ in Corollary 3.4, and signs/coefficients in Appendix §4), both the **repaired statements** and **explicit counterexamples** refuting the unadjusted formulations are proved in Lean and documented under [Formalization Notes](#formalization-notes) below.

## Module Map

- [Papers/arxiv-2012.14532.lean](Papers/arxiv_2012_14532/Umbrella.lean): Umbrella module re-exporting all 18 paper leaves and proving `nonvacuity_standing_hypotheses` (joint instantiation of standing hypotheses, positive-length minimizer existence, Lemma 2.5 bounds, Theorem 1.4 $C^{1,1}$ regularity, Corollary 3.3, and Corollary 3.4).
- [Defs.lean](Papers/arxiv_2012_14532/Defs.lean): Admissible continua `𝒜` (`IsAdmissibleContinuum`), Problem 1.1 (`setAvgDistEnergy`), `ConstSpeedCurve` (`𝒞*`), `ArcLengthCurve` (`𝒞`), constant-speed map `Φ` (`toConstSpeed`), `reverse`, and `restrictSubinterval`.
- [Basic.lean](Papers/arxiv_2012_14532/Basic.lean): Orientation-invariant pseudometric `m` on `𝒞`, `preferredOrientation`, convergence characterizations (`tendsto_arcLengthCurve_iff`, `tendsto_eVariationOn_preferredOrientation_Icc`), Problem 1.2 (`avgDistCurveEnergy`), Hausdorff continuity (`tendsto_integral_infDist_rpow_of_hausdorffDist`), Theorem 1.4 constants (`derivLipschitzBound`, `paperDerivLipschitzBound`), Eq. (3.1) (`abs_rpow_sub_rpow_le`), Eq. (3.2) (`half_angle_le_norm_sub_and_le_angle`), and `projectedMass` (Definition 3.2).
- [CurvatureEnergy.lean](Papers/arxiv_2012_14532/CurvatureEnergy.lean): `MemH2`, `curvatureVec`, `curvatureSqIntegral`, Problem 1.3 (`curvPenalizedEnergy`), `C¹` Sobolev embedding (`curvPenalizedEnergy_lt_top_imp_contDiffOn`), velocity-difference Cauchy–Schwarz estimate, and Eq. (2.3) (`curvatureSqIntegral_toConstSpeed`).
- [CurveReparam.lean](Papers/arxiv_2012_14532/CurveReparam.lean): Orientation-reversal invariance (`curvPenalizedEnergy_reverse`), inverse arc-length map `ConstSpeedCurve.toArcLength`, affine Sobolev interval pullbacks, and continuous velocity map `constSpeedVelMap`.
- [SmoothDensity.lean](Papers/arxiv_2012_14532/SmoothDensity.lean): Constructive `H²` unit-speed approximation in `𝒞` (`d ≥ 2`), Lemma 2.6 (`tendstoGamma_curvPenalizedEnergy`), corner witness (`rightAngleCornerCurve`), and 1D sharpness (`not_exists_memH2_tendsto_tentCurve1D`).
- [VelocityCompactness.lean](Papers/arxiv_2012_14532/VelocityCompactness.lean): Velocity BV compactness (Lemma 2.1, `exists_subseq_constSpeedCurve_of_velocity_bv`) and shrinking-arc counterexample (`shrinkingArcSeq_curvatureVec_unbounded`).
- [CurvatureSemicontinuity.lean](Papers/arxiv_2012_14532/CurvatureSemicontinuity.lean): Length continuity for arbitrary continuous uniform limits (Lemma 2.2, `tendsto_length_of_tendsto_uniform_of_curvatureSqIntegral_bdd`) and lower semicontinuity of squared curvature and `curvPenalizedEnergy`.
- [WeakCurvatureConvergence.lean](Papers/arxiv_2012_14532/WeakCurvatureConvergence.lean): Weak-* / weak `L²` curvature convergence (`tendsto_integral_inner_curvatureVec_of_tendsto_uniform`) for positive-length limit curves.
- [ExistenceMinimizers.lean](Papers/arxiv_2012_14532/ExistenceMinimizers.lean): Sublevel compactness (Lemma 2.3, `exists_subseq_tendsto_of_curvPenalizedEnergy_le`) with `μ = 0` counterexample (`shiftingUnitSegments_not_tendsto_of_zero_measure`), Theorem 2.4 (`exists_isMinOn_curvPenalizedEnergy`), and Lemma 2.5 (`minimizer_length_curvature_confinement_bounds`, `paper_minimizer_bounds_of_isProbabilityMeasure`) with finite-measure counterexample (`twoPointMass_refutes_unadjusted_length_bound`).
- [GammaStability.lean](Papers/arxiv_2012_14532/GammaStability.lean): Non-`C¹` unpenalized minimizer (Lemma 2.7, `exists_measure_unique_nonC1_minimizer_avgDist`), weak-* measure stability `Γ`-convergence (Lemma 2.8, `tendstoGamma_curvPenalizedEnergy_of_weakStar`), and escaping-mass counterexample (`escapingMassSeq_refutes_gamma_without_uniform_support`).
- [CurvatureODE.lean](Papers/arxiv_2012_14532/CurvatureODE.lean): Appendix §4 first variations (`hasDerivAt_lengthAction`, `hasDerivAt_geometricCurvatureAction`), vector Euler–Lagrange equation (`eulerLagrange_of_stationary`), planar Frenet–Serret identities (`planar_frenetSerret`), planar Euler elastica ODE (`planar_elastica_ode`), and sign/coefficient counterexamples (`unitCircleLengthVariation_ne_paperFormula`, `equilibriumCircle_refutes_paperElasticaODE`).
- [HalfHolderRegularity.lean](Papers/arxiv_2012_14532/HalfHolderRegularity.lean): `C^{1,1/2}` tangent regularity (Lemma 3.1, `minimizer_half_holder`, `paper_minimizer_half_holder_of_isProbabilityMeasure`) and finite-measure counterexample (`fourPointCircle_refutes_unadjusted_half_holder`).
- [LipschitzRegularity.lean](Papers/arxiv_2012_14532/LipschitzRegularity.lean): Distance confinement (`infDist_le_supportDoubleDiam_of_mem_support`), piecewise homothety competitor (`homothetyCompetitor`), and `C^{1,1}` regularity (Theorem 1.4, `minimizer_deriv_lipschitz`, `paper_minimizer_deriv_lipschitz_of_isProbabilityMeasure`, `minimizer_lipschitzWith_tangentMap`).
- [LipschitzCounterexample.lean](Papers/arxiv_2012_14532/LipschitzCounterexample.lean): 801-point circle counterexample (`circlePoints_refutes_unadjusted_deriv_lipschitz`) refuting the unadjusted finite-measure Lipschitz bound `paperDerivLipschitzBound` in literal Theorem 1.4.
- [HomothetyScaling.lean](Papers/arxiv_2012_14532/HomothetyScaling.lean): Homothety scaling covariance (`curvPenalizedEnergy_map_smul_scale`, `isMinOn_map_smul_scale`, `derivLipschitzBound_scale`, `derivLipschitzBound_rescaled_scale`) and non-degenerate two-point counterexample (`twoPointProb_refutes_unadjusted_scale`).
- [RidgeProjection.lean](Papers/arxiv_2012_14532/RidgeProjection.lean): Lebesgue nullity of the ridge via Rademacher (`volume_medialAxisCore_eq_zero`), a.e. unique nearest point (`ae_hasUniqueNearestPoint_of_absolutelyContinuous`), normal-hyperplane containment, Corollary 3.3 (`corollary_3_3_projectedMass_singleton_eq_zero`), and Cousin's partition lemma (`cousin_partition`).
- [MassProjection.lean](Papers/arxiv_2012_14532/MassProjection.lean): Tubular normal-strip volume bound (`volume_normalStrip_le`) without global injectivity assumptions and repaired Corollary 3.4 (`corollary_3_4_projectedMass_Icc_le`, `corollary_3_4_projectedMass_Icc_le_of_isProbabilityMeasure`).
- [MassProjectionCounterexample.lean](Papers/arxiv_2012_14532/MassProjectionCounterexample.lean): Thin-rectangle counterexample (`thinRectangle_refutes_paper_mass_proj`) refuting the unadjusted $O(D^d)$ exponent in Corollary 3.4.

## Formalization Notes

This section records the mathematical discrepancies between the compiled LaTeX source of Xinyang Lu and Dejan Slepčev, *Average-distance problem with curvature penalization for data parameterization: regularity of minimizers* (`arXiv:2012.14532v1`, `curve-pen-arXiv.tex`, lines 1–2899), and the Lean 4 formalization in `Papers.arxiv_2012_14532`, together with the repaired statements and explicit counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing Total-Mass Factor $\mu(\mathbb{R}^d)$ for General Finite Measures

- **Source locations**: `curve-pen-arXiv.tex`, Eq. (2.2) (line 626), Lemma 2.5
  (lines 1310–1330), Lemma 3.1 (lines 1514–1519), and
  Theorem 1.4 (Eq. (1.4), lines 516–528).
- **Discrepancy**: Throughout the paper (lines 176, 240, 328, 517, 1154, 1311, 1439, 1515), $\mu$
  is assumed only to be a finite nonnegative Borel measure compactly supported in $\mathbb{R}^d$
  without imposing $\mu(\mathbb{R}^d) = 1$, yet Eq. (2.2) (line 626) writes
  $\mathcal{E}(\varphi_0) \le (\operatorname{diam}\operatorname{supp}\mu)^p$ for a singleton curve
  $\varphi_0 \equiv x_0 \in \operatorname{supp}\mu$. Because the average-distance integral
  integrates over $\mu$, the true singleton bound is
  $(\operatorname{diam}\operatorname{supp}\mu)^p \mu(\mathbb{R}^d)$. Omitting $\mu(\mathbb{R}^d)$
  makes the stated upper bounds in Lemma 2.5
  ($L(\varphi) \le (\operatorname{diam}\operatorname{supp}\mu)^p / \lambda$), Lemma 3.1, and
  Theorem 1.4 ($\vartheta = p D^{p-1}$ in Eq. (1.4)) false when $\mu(\mathbb{R}^d) > 1$.
- **Counterexamples & Repairs**:
  - `Papers.arxiv_2012_14532.twoPointMass_refutes_unadjusted_length_bound` constructs the
    two-point measure $\mu = 2\delta_{(-1,0)} + 2\delta_{(1,0)}$ in $\mathbb{R}^2$ ($\mu(\mathbb{R}^2) = 4$,
    $\operatorname{diam}\operatorname{supp}\mu = 2$, $\lambda = 3/2$, $\varepsilon = 1$, $p = 1$),
    where the horizontal segment `segAB` of length $2$ minimizes $\mathcal{E}_\mu^{3/2, 1, 1}$
    and satisfies $2 > 4/3 = (\operatorname{diam}\operatorname{supp}\mu)^1 / \lambda$.
  - `Papers.arxiv_2012_14532.fourPointCircle_refutes_unadjusted_half_holder` constructs the
    symmetric four-point measure $\mu = 250000000000(\delta_{(R,0)} + \delta_{(0,R)} +
    \delta_{(-R,0)} + \delta_{(0,-R)})$ in $\mathbb{R}^2$ with $R = 10^{-3}$ ($\mu(\mathbb{R}^2)
    = 10^{12}$, $\lambda = 1$, $\varepsilon = 1$, $p = 2$), refuting the unadjusted $C^{1,1/2}$
    bound of Lemma 3.1.
  - `Papers.arxiv_2012_14532.circlePoints_refutes_unadjusted_deriv_lipschitz` constructs the
    finite measure $\mu = 10^{10} \sum_{k=0}^{800} \delta_{p_k}$ supported on $801$ equally spaced
    points on the circle of radius $1/10$ in $\mathbb{R}^2$ ($\lambda = \varepsilon = p = 1$,
    $\operatorname{diam}\operatorname{supp}\mu > 0$), directly refuting the literal Theorem 1.4
    Lipschitz bound `paperDerivLipschitzBound` ($\sqrt{6}$).
  - The sharp finite-measure bounds include $\mu(\mathbb{R}^d)$
    (`minimizer_length_curvature_confinement_bounds`, `minimizer_half_holder`, `derivLipschitzBound`,
    and `minimizer_deriv_lipschitz`), and their probability-measure specializations
    (`paper_minimizer_bounds_of_isProbabilityMeasure`, `paper_minimizer_half_holder_of_isProbabilityMeasure`,
    `paper_minimizer_deriv_lipschitz_of_isProbabilityMeasure`) recover the paper's exact formulas
    when `[IsProbabilityMeasure μ]`.

### 2. Omitted Hypotheses in Compactness and Stability Lemmas

1. **Positive Uniform Length Lower Bound in Lemma 2.1 (lines 643–656)**:
   - **Discrepancy**: Lemma 2.1 states that if $\gamma_n \in \mathcal{C}^*$ have uniformly bounded
     lengths $L(\gamma_n) \le L_0$ and uniformly bounded velocity total variations
     $\mathrm{Var}_{[0,1]}(\gamma_n') \le V$, then a subsequence converges weakly-$*$ in the sense
     that the curvature measures $\ddot\gamma_n$ converge weakly-$*$ as vector measures. When
     $L(\gamma_n) \to 0$, however, the rescaled curvature vectors $\kappa_{\gamma_n} =
     |\gamma_n'|^{-1} (\gamma_n' / |\gamma_n'|)'$ can blow up even while $\operatorname{TV}(\gamma_n')$
     remains bounded.
   - **Counterexample & Repair**:
     `Papers.arxiv_2012_14532.shrinkingArcSeq_curvatureVec_unbounded` constructs the shrinking
     circular arcs $\gamma_n(s) = (n+1)^{-1}(\cos s, \sin s)$ on $[0, 1]$ in $\mathbb{R}^2$, which
     satisfy $\Gamma_{\gamma_n} \subseteq \overline{B_1(0)}$, $L(\gamma_n) = (n+1)^{-1} \le 1$,
     and $\mathrm{Var}_{[0,1]}(\gamma_n') \le 1$, yet admit a continuous test function $f_0 \in
     C([0,1]; \mathbb{R}^2)$ along which no subsequence has convergent curvature integrals.
     Uniform velocity convergence holds unconditionally under the BV bound
     (`exists_subseq_constSpeedCurve_of_velocity_bv`), while adding the positive limit-length
     hypothesis $L(\gamma) > 0$ yields weak-$*$ / weak-$L^2$ curvature convergence
     (`tendsto_integral_inner_curvatureVec_of_tendsto_uniform`).

2. **Nonzero Measure Hypothesis in Lemma 2.3 (lines 1153–1158)**:
   - **Discrepancy**: Lemma 2.3 asserts that for any compactly supported finite nonnegative measure
     $\mu$ on $\mathbb{R}^d$ (line 1154), every sequence $\{\varphi_n\} \subset \mathcal{C}$ with
     $\sup_n \mathcal{E}_\mu^{\lambda,\varepsilon,p}(\varphi_n) < \infty$ admits a convergent
     subsequence in $(\mathcal{C}, m)$. For the zero measure $\mu = 0$ (which is finite with
     compact empty support), the energy reduces to
     $\lambda L(\varphi) + \varepsilon \int |\kappa_\varphi|^2$, which is translation invariant
     and therefore not coercive.
   - **Counterexample & Repair**:
     `Papers.arxiv_2012_14532.shiftingUnitSegments_not_tendsto_of_zero_measure` constructs the
     translated unit segments $\varphi_n(t) = (n + t, 0)$ ($t \in [0, 1]$) in $\mathbb{R}^2$,
     each having $\mathcal{E}_0^{1,1,1}(\varphi_n) = 1$, yet admitting no convergent subsequence in
     $(\mathcal{C}, m)$. Assuming $\mu \neq 0$ (as recorded in `exists_subseq_tendsto_of_curvPenalizedEnergy_le`)
     gives coercivity onto a compact neighborhood of $\operatorname{supp}\mu$ and hence relative
     compactness; for $\mu = 0$, singleton curves still minimize $\mathcal{E}_0^{\lambda,\varepsilon,p}$
     unconditionally (`exists_isMinOn_curvPenalizedEnergy`).

3. **Uniform Compact Support in Lemma 2.8 (lines 1438–1443)**:
   - **Discrepancy**: Lemma 2.8 states that if compactly supported finite nonnegative measures
     $\mu_n, \mu$ on $\mathbb{R}^d$ (line 1439) satisfy $\mu_n \rightharpoonup^* \mu$ weakly-$*$,
     then $\mathcal{E}_{\mu_n}^{\lambda,\varepsilon,p} \to_\Gamma \mathcal{E}_\mu^{\lambda,\varepsilon,p}$
     on $(\mathcal{C}, m)$. Without a common compact set $K$ containing $\bigcup_n \operatorname{supp}\mu_n$,
     a vanishing fraction of mass can escape to infinity fast enough to keep the average-distance
     integral bounded below along any sequence $\varphi_n \to \delta_0$.
   - **Counterexample & Repair**:
     `Papers.arxiv_2012_14532.escapingMassSeq_refutes_gamma_without_uniform_support` shows that
     the compactly supported probability measures $\mu_n = (1 - \frac{1}{n+2})\delta_0 +
     \frac{1}{n+2}\delta_{(n+2)e_1}$ satisfy $\mu_n \rightharpoonup^* \delta_0$ weakly-$*$,
     yet $\mathcal{E}_{\mu_n}^{1,1,2}$ fails to $\Gamma$-converge to $\mathcal{E}_{\delta_0}^{1,1,2}$
     at $\varphi_0 \equiv 0$. Adding a uniform compact support hypothesis $\operatorname{supp}\mu_n
     \subseteq K$ restores $\Gamma$-convergence (`tendstoGamma_curvPenalizedEnergy_of_weakStar`).

### 3. Middle-Branch Domain in the Piecewise Homothety Competitor

- **Source location**: `curve-pen-arXiv.tex`, Eq. (3.4) (lines 1691–1708) and
  Eq. (3.10) (lines 1820–1845).
- **Discrepancy**: In the proof of Theorem 1.4, Eq. (3.4) (lines 1692–1701) defines
  $\psi : [0, L(\varphi) + \xi] \to \mathbb{R}^d$ with $\xi := |\varphi(t_1) - \varphi(t_0)|$,
  middle branch $h(\varphi((t_0 + t)/2))$ on $[t_0,\, t_0 + 2\xi]$, and third branch
  $\varphi(t - \xi) + (h(\varphi(t_1)) - \varphi(t_1))$ on $[t_0 + 2\xi,\, L(\varphi) + \xi]$.
  Whenever $\varphi$ is not a straight segment on $[t_0, t_1]$, $\xi < t_1 - t_0$, so at the
  gluing time $t = t_0 + 2\xi$ the middle branch evaluates to $h(\varphi(t_0 + \xi))$ while the
  third branch evaluates to $\varphi(t_0 + \xi) + h(\varphi(t_1)) - \varphi(t_1)$, making $\psi$
  discontinuous and misaligned with the integration limits $[t_0, t_1 + \xi]$ and
  $[t_1 + \xi, L(\varphi) + \xi]$ in Eq. (3.10)–Eq. (3.11) (lines 1820–1845).
- **Repair**: Replacing $\xi$ in the time parameterization by $\Delta := t_1 - t_0$, placing the
  middle branch on $[t_0, t_0 + 2\Delta]$ and the third branch on
  $[t_0 + 2\Delta, L(\varphi) + \Delta]$ with shift $t - \Delta$, yields a continuous,
  unit-speed, $H^2$ competitor of length $L(\varphi) + (t_1 - t_0)$ (`homothetyCompetitor`,
  `homothetyCompetitor_memH2`) satisfying the exact curvature-energy identity and distance bound
  used in the proof of Theorem 1.4.

### 4. Measure Normalization in Spatial Homothety Scaling

- **Source location**: `curve-pen-arXiv.tex`, Eq. (3.12) (lines 1880–1908).
- **Discrepancy**: Under the spatial dilation $T(x) = r x$ ($r > 0$), the pushforward measure
  $T_\# \mu = \mu.\mathrm{map}(r \cdot)$ satisfies $\int d(x, \Gamma_{\varphi_r})^p \,
  \mathrm{d}(T_\# \mu)(x) = r^p \int d(x, \Gamma_\varphi)^p \, \mathrm{d}\mu(x)$, so exact energy
  covariance $\mathcal{E}_{T_\# \mu}^{\lambda_r, \varepsilon_r, p}(\varphi_r) =
  r^p \mathcal{E}_\mu^{\lambda, \varepsilon, p}(\varphi)$ holds with $\lambda_r = r^{p-1} \lambda$
  and $\varepsilon_r = r^{p+1} \varepsilon$. The prefactor $r^{p-d}$ and exponents $\lambda_r =
  r^{p-d-1}\lambda$, $\varepsilon_r = r^{p-d+1}\varepsilon$ written at lines 1887–1906 apply to
  the density-rescaled measure $r^{-d} T_\# \mu$ rather than $T_\# \mu$, and require the
  total-mass factor $\mu(\mathbb{R}^d)$ in $Y$ since $(r^{-d} T_\# \mu)(\mathbb{R}^d) =
  r^{-d} \mu(\mathbb{R}^d)$.
- **Counterexamples & Repairs**:
  - `Papers.arxiv_2012_14532.twoPointProb_refutes_unadjusted_scale` shows that for the
    non-degenerate two-point probability measure $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_{e_0}$
    in $\mathbb{R}^2$ ($\operatorname{diam}\operatorname{supp}\mu = 1 > 0$, $r = 2$, $p = 2$,
    $\lambda = \varepsilon = 1$), both the unadjusted Lipschitz constant
    `paperDerivLipschitzBound` on $T_\# \mu$ ($\sqrt{33/2} \neq \frac{1}{2}\sqrt{18}$) and the
    $r^{p-d}$-scaled energy identity on a constant curve ($2 \neq 1/2$) fail under the
    $r^{p-d-1}\lambda$, $r^{p-d+1}\varepsilon$ parameters.
  - `curvPenalizedEnergy_map_smul_scale`, `isMinOn_map_smul_scale`, and
    `derivLipschitzBound_scale` establish exact covariance for $T_\# \mu$ with $(r^{p-1}\lambda,
    r^{p+1}\varepsilon)$, while `derivLipschitzBound_rescaled_scale` establishes exact
    covariance for $r^{-d} T_\# \mu$ with $(r^{p-d-1}\lambda, r^{p-d+1}\varepsilon)$.

### 5. Radial Integral Exponent, Confinement Bound, and Local Frame in Corollary 3.4

- **Source locations**: `curve-pen-arXiv.tex`, Corollary 3.4 (Eq. (3.15), lines 2084, 2149, 2177–2192).
- **Discrepancies**:
  1. **Radial integral over the $(d-1)$-dimensional normal ball**: At line 2092, $\omega_{d-1}$
     is defined as the $\mathcal{L}^{d-1}$ measure of the $(d-1)$-dimensional unit ball. When
     integrating $1 + |P - \varphi(t_0)| Y$ over $\{P \in \Delta_{t_0} : |P - \varphi(t_0)| \le D\}$
     (lines 2184–2192), the radial integral is written as $\int_0^D \omega_{d-1} r^{d-1}
     (1 + r Y)\,\mathrm{d}r = \omega_{d-1}\bigl(\frac{D^d}{d} + \frac{D^{d+1}}{d+1} Y\bigr)$,
     treating $\omega_{d-1}$ as the $(d-2)$-sphere surface area instead of the $(d-1)$-ball
     volume. Differentiating $\mathcal{L}^{d-1}(B_r^{d-1}) = \omega_{d-1} r^{d-1}$ gives the radial
     measure $(d-1)\omega_{d-1} r^{d-2}\,\mathrm{d}r$ (for $d \ge 2$), so the exact integral is
     $$\int_{\{P \in \Delta_{t_0} : |P - \varphi(t_0)| \le D\}} (1 + |P - \varphi(t_0)| Y)\,\mathrm{d}P
       = \omega_{d-1}\left(D^{d-1} + \frac{d-1}{d} D^d Y\right).$$
  2. **Diameter bound at line 2149**: Line 2149 writes $\sup_{x \in \operatorname{supp}\mu,\,
     y \in \Gamma_\varphi} |x - y| \le 2\mathcal{D} + \mathcal{D}^p/\lambda = D$, whereas
     line 2091 defines $D := 2\mathcal{D}$ (and for general $x \in \operatorname{supp}\mu$ and
     $y \in \Gamma_\varphi$, $|x - y|$ can exceed $2\mathcal{D}$). The proof only needs
     $|x - \pi_{\Gamma_\varphi}(x)| = d(x, \Gamma_\varphi) \le 2\mathcal{D} = D$ for
     $x \in \operatorname{supp}\mu$ (`infDist_le_supportDoubleDiam_of_mem_support`).
  3. **Moving-frame injectivity in the proof (lines 2177–2179)**: The proof evaluates the volume
     of the normal strip via a single global diffeomorphism on $[t_0, t_1] \times B_D^{d-1}$,
     whereas the normal segments of different $t \in [t_0, t_1]$ may intersect inside $B_D^{d-1}$
     when $D Y \ge 1$. Subdividing $[t_0, t_1]$ via Cousin's lemma / uniform partitions makes the
     sub-additive orthogonal-slice volume bound hold globally without assuming injectivity.
- **Counterexample & Repair**:
  - `Papers.arxiv_2012_14532.thinRectangle_refutes_paper_mass_proj` constructs the uniform
    probability measure $\mu$ on the thin rectangle $[-W/2, W/2] \times [-\delta, \delta]$ in
    $\mathbb{R}^2$ ($q = \infty$, $p = 2$, $\varepsilon = 1$, $W = 1 / 200000$, $\delta = W / 1000$,
    $\lambda = W / 20000$), for which every minimizer $\varphi$ admits an interior subinterval
    $[t_0, t_1] \subset (0, L(\varphi))$ with projected mass at least $1/5$ whereas the paper's
    unadjusted $O(D^2)$ formula evaluates to strictly less than $1/5$.
  - `Papers.arxiv_2012_14532.corollary_3_4_projectedMass_Icc_le` (and its probability-measure
    specialization `corollary_3_4_projectedMass_Icc_le_of_isProbabilityMeasure`) proves the
    repaired bound with $\omega_{d-1}(D^{d-1} + \frac{d-1}{d} D^d Y)$ for all $d \ge 2$ and
    $q \in [1, \infty]$.

### 6. Section 4 Appendix First-Variation and Planar Elastica ODE Signs

- **Source locations**: `curve-pen-arXiv.tex`, Eq. (4.1)–Eq. (4.2) (lines 2269–2321) and local
  elastica minimization (lines 2436–2440).
- **Discrepancies**:
  1. In computing $\frac{\mathrm{d}}{\mathrm{d}\eta} \lambda L(\gamma + \eta \psi)\big|_{\eta=0}$
     for a unit-speed variation (lines 2278–2288, Eq. (4.2) line 2301), a factor of $2$
     is dropped in the derivative of $|\gamma' + \eta \psi'|$ and the integration-by-parts sign is
     inverted, yielding $+\frac{\lambda}{2} \gamma''$ in Eq. (4.2) instead of
     $-\lambda \gamma''$ (i.e., $+\lambda \int_0^L \langle \gamma', \psi'\rangle\,\mathrm{d}t =
     -\lambda \int_0^L \langle \gamma'', \psi\rangle\,\mathrm{d}t$).
  2. In the planar Frenet–Serret reduction (lines 2315–2321), the term
     $+3\kappa^3 n$ coming from differentiating $|\gamma''|^2 \gamma'$ ($3(|\gamma''|^2 \gamma')'
     = 6 \kappa \kappa' T + 3 \kappa^3 n$, since $\gamma'' = \kappa n$ and $n' = -\kappa T$) is
     omitted, and combined with the $+\frac{\lambda}{2}\gamma''$ sign error yields
     $\frac{\lambda}{2} \kappa + 2\varepsilon (\kappa'' - \kappa^3) = 0$ at line 2321 instead of
     the classical planar Euler elastica equation
     $2\varepsilon \kappa'' + \varepsilon \kappa^3 - \lambda \kappa = 0$.
  3. In the local elastica minimization argument on knot-free subintervals (lines 2436–2440),
     replacing $\gamma|_{[t_0, t_1]}$ by a competitor $\sigma$ with $\sigma(0) = \gamma(t_0)$ and
     $\sigma(L(\sigma)) = \gamma(t_1)$ requires $C^1$ endpoint tangent matching
     ($\sigma'(0) = \gamma'(t_0)$ and $\sigma'(L(\sigma)) = \gamma'(t_1)$) so that the glued
     curve lies in $H^2$, as well as a competitor non-attraction condition ensuring $\sigma$ does
     not decrease the average-distance integral on $\operatorname{supp}\mu$. Accordingly,
     `local_elastica_minimization_of_knotFree` explicitly includes the tangent-matching
     hypotheses (`htan0`, `htan1`) and competitor non-attraction condition (`hknot`).
- **Counterexamples & Repairs**:
  - `Papers.arxiv_2012_14532.unitCircleLengthVariation_ne_paperFormula` verifies on the unit
    semicircle $\gamma(s) = (\cos s, \sin s)$, $s \in [0, \pi]$, with test perturbation
    $\varphi(s) = \sin^3(s)\gamma(s)$ and $\lambda = 1$, that the first variation of length equals
    $4/3 \neq -(2/3) = \frac{1}{2}\int_0^\pi \langle \gamma'', \varphi\rangle\,\mathrm{d}s$.
  - `Papers.arxiv_2012_14532.equilibriumCircle_refutes_paperElasticaODE` verifies that the
    unit circle $\gamma(s) = (\cos s, \sin s)$ ($s \in [0, 2\pi]$, $\kappa \equiv 1$,
    $\lambda = \varepsilon = 1$) is stationary for $L + \int |\kappa|^2\,\mathrm{d}s$ and
    satisfies $2\varepsilon \kappa'' + \varepsilon \kappa^3 - \lambda \kappa = 0$, whereas the
    paper's formula evaluates to $-3/2 \neq 0$.
  - `hasDerivAt_lengthAction`, `hasDerivAt_lengthAction_ibp`, `eulerLagrange_of_stationary`, and
    `planar_elastica_ode` prove the corrected first variation, vector Euler–Lagrange equation, and
    planar elastica ODE.
