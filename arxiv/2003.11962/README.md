# A Micro-Macro Markov Chain Monte Carlo Method for Molecular Dynamics Using Reaction Coordinate Proposals II: Indirect Reconstruction

Lean 4 formalization of Hannes Vandecasteele and Giovannni Samaey, *"A micro-macro Markov chain
Monte Carlo method for molecular dynamics using reaction coordinate proposals II: indirect
reconstruction"* (`arXiv:2003.11962v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`main2.tex`, `arXiv:2003.11962v1`) during formalization, together
with the corresponding Lean 4 counterexamples and amended statements in `Papers/arxiv_2003_11962/`.

1. **Missing rejection complement in the direct mM-MCMC transition kernel**
   (`main2.tex`, `\eqref{eq:mMtransitionkernel}`, lines 186–190,
   `arXiv:2003.11962v1`):
   - *Discrepancy*: The on-site $\delta_x(\mathrm{d}x')$ coefficient in `\eqref{eq:mMtransitionkernel}`
     is printed as
     $$\int_{\mathbb{R}^d} \alpha_{\mathrm{F}}(y \mid x)\,\bar{\nu}(y \mid \xi(y))\,\alpha_{\mathrm{CG}}(\xi(y) \mid \xi(x))\,q_0(\xi(y) \mid \xi(x))\,\mathrm{d}y,$$
     omitting $1 - (\cdot)$ for the combined macroscopic and microscopic rejection probability
     described in the surrounding algorithm text (lines 167 and 181). Without the $1 - (\cdot)$
     complement, the total mass of the transition kernel equals twice the acceptance probability
     rather than $1$.
   - *Counterexample & Repair*: `paperUncomplementedDirectMMMeasure_univ_ne_one_harmonic`
     (`Papers/arxiv_2003_11962/DirectBenchmarks.lean`) constructs the literal uncomplemented
     transition measure `paperUncomplementedDirectMMMeasure` on the 2D harmonic-Gaussian benchmark
     where every proposal is accepted, proving that it assigns total mass $2 \ne 1$ to
     `Set.univ` at every state $x \in \mathbb{R}^2$. `directRejectionProb` and `directMMKernel`
     (`Papers/arxiv_2003_11962/ReactionCoordinates.lean`) use the exact complement
     $1 - \int_{\mathbb{R}^d} k_{\mathrm{acc}}(y \mid x)\,\mathrm{d}y$, yielding a Markov kernel
     (`isMarkovKernel_directMMKernel`) reversible with respect to the Gibbs measure
     (`isReversible_directMMKernel`).

2. **Dimensional prefactor, $z$-marginal normalization, and state-space domain of $\eta(x, z)$**
   (`main2.tex`, `\eqref{eq:eta}`, line 407, and line 425,
   `arXiv:2003.11962v1`):
   - *Discrepancy*:
     1. Line 407 writes $\eta(x, z)$ with the one-dimensional factor $\sqrt{\beta \lambda / (2\pi)}$
        and scalar square $(z - \xi(x))^2$ for general reaction-coordinate dimension $n \ge 1$
        (, line 120). For $n = 2$, integrating that formula over
        $\mathbb{R}^d \times \mathbb{R}^2$ does not equal $1$.
     2. Line 425 writes the $z$-marginal density of $\eta$ as $\eta(z) = N_\lambda(z)$, whereas
        $\int_{\mathbb{R}^n} N_\lambda(z)\,\mathrm{d}z = Z_V$
        (`integral_indirectNormConst_eq_partitionFunction`), so the normalized marginal density is
        $Z_V^{-1} N_\lambda(z)$ whenever $Z_V \ne 1$.
     3. Line 407 restricts $z$ to $H = \mathrm{range}\,\xi$. When $H \subsetneq \mathbb{R}^n$ has
        complement of positive Lebesgue measure (for instance $\xi(x) = \lVert x\rVert^2$ with
        $H = [0, \infty)$), restricting $z$ to $H$ makes $\int_{\mathbb{R}^d \times H}
        \eta(x, z)\,\mathrm{d}x\,\mathrm{d}z < 1$, breaking unit normalization and the exact
        microscopic marginal $\mu(x)$.
   - *Counterexamples & Repair*: `Papers/arxiv_2003_11962/ExtendedStateSpace.lean` proves
     `integral_paperScalarPrefactorEta_ne_one_dim2`, `indirectNormConst_ne_marginalZ_harmonic`, and
     `setIntegral_extendedTargetPDF_range_lt_one_sq`, and defines `extendedTargetPDF` and
     `extendedTargetMeasure` on $\mathbb{R}^d \times \mathbb{R}^n$ with the $n$-dimensional
     prefactor $(\beta \lambda / (2\pi))^{n/2}$, proving unit normalization
     (`isProbabilityMeasure_extendedTargetMeasure`), exact microscopic marginal $\mu$
     (`fst_extendedTargetMeasure`), and normalized $z$-marginal $Z_V^{-1} N_\lambda(z)$
     (`snd_extendedTargetMeasure`).

3. **Support vs. pointwise positivity of $\bar{\mu}_0$ in Theorem 1**
   (`main2.tex`, , lines 409–416
   and line 452, `arXiv:2003.11962v1`):
   - *Discrepancy*: Theorem 1 assumes $\mathrm{supp}(\bar{\mu}_0) = H$, while line 452 uses
     everywhere positivity of $\alpha_{\mathrm{CG}}(z' \mid z)$ and $\alpha_{\mathrm{F}}(x' \mid
     x, z', z)$. Because closed support permits isolated zeros, a smooth normalized probability
     density $\bar{\mu}_0$ with $\mathrm{supp}(\bar{\mu}_0) = H$ and $\bar{\mu}_0(z_0) = 0$ forces
     $\alpha_{\mathrm{F}}(z' \mid z_0) = 0$ for all $z' \ne z_0$, making $(x_0, z_0)$ absorbing
     and giving a counterexample to both $\eta$-irreducibility and uniqueness of the stationary distribution.
   - *Counterexample & Repair*: `not_isIrreducible_and_not_unique_invariant_of_zero_macroPDF`
     (`Papers/arxiv_2003_11962/ExtendedLimits.lean`) constructs an explicit smooth probability density
     $\bar{\mu}_0(z) \propto \lVert z\rVert^2 \exp(-\lVert z\rVert^2)$ on $H = \mathbb{R}^1$ with
     $\mathrm{supp}(\bar{\mu}_0) = H$ and $\bar{\mu}_0(0) = 0$ for which $\delta_{(0,0)} \ne \eta$
     is invariant and $\mathcal{K}_{\mathrm{mM}}^*$ is not $\eta$-irreducible. Strengthening the
     hypothesis to pointwise positivity $\forall z,\; 0 < \bar{\mu}_0(z)$ establishes Theorem 1
     (`convergence_extendedMMKernel` in `Papers/arxiv_2003_11962/ExtendedConvergence.lean`).

4. **Diagonal-mass contradiction argument in the proof of Theorem 1(iii)**
   (`main2.tex`, lines 455–459, `arXiv:2003.11962v1`):
   - *Discrepancy*: The proof of Theorem 1(iii) argues aperiodicity by contradiction from
     $\mathcal{K}_{\mathrm{mM}}^*(\{(x, z)\} \mid x, z) = 0$ for all $(x, z)$, stating that unit
     acceptance forces $q_0$ to equal the exact effective-dynamics transition kernel. However,
     choosing $\bar{\mu}_0(z) = Z_V^{-1} N_\lambda(z)$ and $q_0(z' \mid z) = Z_V^{-1}
     N_\lambda(z')$ yields $\mathcal{K}_{\mathrm{mM}}^*(\{w\} \mid w) = 0$ at every state $w$ even
     when $q_0$ is not reversible with respect to $\mu_0$.
   - *Witness & Repair*: `diagonal_zero_extendedMMKernel_witness`
     (`Papers/arxiv_2003_11962/ExtendedLimits.lean`) verifies this explicit choice, while
     `isAperiodicGeneral_extendedMMKernel` (`Papers/arxiv_2003_11962/ExtendedConvergence.lean`)
     proves Theorem 1(iii) directly from everywhere positivity of the off-diagonal Lebesgue
     transition density `extendedAcceptedDensity`.

5. **Duplicate $(\lambda \beta / (2\pi))^{n/2}$ factor in the Gaussian-expectation formula for
   $N_\lambda(z)$** (`main2.tex`, `\eqref{eq:normalizationexp}`,
   lines 552–560, `arXiv:2003.11962v1`):
   - *Discrepancy*: `\eqref{eq:normalizationexp}` expresses $N_\lambda(z)$ as
     $\frac{Z_V}{Z_A} \left(\frac{\lambda \beta}{2\pi}\right)^{n/2}
     \mathbb{E}_{\mathcal{N}(z, (\lambda \beta)^{-1})}[\exp(-\beta A(\cdot))]$. Because the isotropic
     Gaussian law $\mathcal{N}(z, (\lambda \beta)^{-1} I_n)$ already contains the Lebesgue
     normalization constant $(\lambda \beta / (2\pi))^{n/2}$, the exact Gaussian expectation
     identity has no extra $(\lambda \beta / (2\pi))^{n/2}$ prefactor.
   - *Counterexample & Repair*: `paperGaussianNormFormula_ne_indirectNormConst_harmonic`
     (`Papers/arxiv_2003_11962/Precomputation.lean`) witnesses the discrepancy at $\beta = \lambda = 1$,
     `indirectNormConst_eq_mul_integral_gaussianReactionMeasure` and
     `indirectNormConst_eq_mul_integral_freeEnergy_gaussian` state the exact identities, and
     `paperGaussianNormFormula_div_eq_indirectNormConst_div` confirms that the constant prefactor
     cancels in all acceptance ratios $N_\lambda(z') / N_\lambda(z)$.

6. **Radial dependence and stiff-bond limit of effective drift and diffusion for the three-atom
   polar angle** (`main2.tex`, ,
   `\eqref{eq:freedriftanalytic}`, lines 634–641, `arXiv:2003.11962v1`):
   - *Discrepancy*: For the polar angle $\theta = \mathrm{atan2}(y_c, x_c)$ of the mobile atom in
     the three-atom system, line 635 states that the diffusion coefficient $\sigma(\theta)$ is
     identically $1$ because $\lVert\nabla\theta\rVert = 1$, and `\eqref{eq:freedriftanalytic}`
     gives radial-free formulas for $\sigma(\theta)$ and $b(\theta)$. In Cartesian coordinates,
     $\lVert\nabla\theta(x)\rVert = r_c^{-1} = (x_c^2 + y_c^2)^{-1/2} \ne 1$, and for every finite
     bond stiffness $\varepsilon > 0$, $\lVert\nabla\theta\rVert^2 = r_c^{-2}$ is not integrable
     against the polar Boltzmann weight $r_c \exp(-(\beta / (2\varepsilon))(r_c - 1)^2)$ near
     $r_c = 0^+$.
   - *Counterexamples & Repair*: `Papers/arxiv_2003_11962/MolecularPotentials.lean` proves
     `norm_gradient_threeAtomTheta_ne_one_witness` at $(1, 2, 0)$, establishes non-integrability
     (`lintegral_effectiveDiffusionIntegrand_threeAtom_eq_top` and
     `not_integrable_effectiveDiffusionIntegrand_threeAtom`), and proves that on radially truncated
     domains $r_c > r_{\min}$ ($0 < r_{\min} < 1$) the conditional expectation of $\lVert\nabla\theta
     \rVert^2$ converges to $1$ (`tendsto_threeAtomTruncatedDiffusionSq_one`) and the effective
     drift converges to $-2 k ((\theta - \pi/2)^2 - \delta\theta^2)(\theta - \pi/2)$
     (`tendsto_threeAtomTruncatedDrift`) in the stiff-bond limit $\varepsilon \to 0^+$.

7. **Finite-$N$ autocorrelation weights in the MCMC sample-mean variance formula**
   (`main2.tex`, `\eqref{eq:varF}` and line 582,
   `arXiv:2003.11962v1`):
   - *Discrepancy*: For a stationary MCMC chain $\{x_n\}_{n=1}^N$ with $x_0 \sim \mu$ and
     observable $F \in L^2(\mu)$ with $\sigma_F^2 = \mathrm{Var}_\mu(F) > 0$, `\eqref{eq:varF}`
     and line 582 state $\mathrm{Var}[\hat{F}_N] = \sigma_F^2 K_{\mathrm{corr}} / N$ with the
     unweighted correlation sum
     $K_{\mathrm{corr}} = 1 + \frac{2}{\sigma_F^2} \sum_{n=1}^N \mathrm{Cov}(F(x_n), F(x_0))$.
     For finite $N$, the exact variance of $\hat{F}_N = \frac{1}{N}\sum_{n=1}^N F(x_n)$ uses the
     Bartlett triangular weights $(1 - n/N)$ over $1 \le n \le N - 1$:
     $K_{\mathrm{corr}}^{\mathrm{Bartlett}}(N) = 1 + \frac{2}{\sigma_F^2}\sum_{n=1}^{N-1}\left(1 - \frac{n}{N}\right)\mathrm{Cov}(F(x_n), F(x_0))$.
     Without the $(1 - n/N)$ weights, `paperCorrelationFactor` can take negative values (whereas
     `bartlettCorrelationFactor` is always nonnegative). Both formulas converge to the same
     asymptotic correlation factor $1 + \frac{2}{\sigma_F^2}\sum_{n=1}^\infty \mathrm{Cov}(F(x_n), F(x_0))$
     as $N \to \infty$ when autocovariances are summable.
   - *Counterexample & Repair*: `paperCorrelationFactor_neg_counterexample`
     (`Papers/arxiv_2003_11962/Efficiency.lean`) constructs a reversible stationary Gaussian
     $\mathrm{AR}(1)$ Markov chain on $\mathbb{R}^1$ ($c = -3/4$, invariant standard Gaussian Gibbs
     measure for $V(x) = \frac{1}{2}\lVert x\rVert^2$ at $\beta = 1$) with observable $F(x) = x_0$,
     proving `paperCorrelationFactor μ κ F 1 = -1 / 2 < 0` and giving a counterexample to `\eqref{eq:varF}` at
     $N = 1, 2$, while `variance_mcmcSampleMean_eq_bartlett` and `tendsto_paperCorrelationFactor`
     establish the exact finite-$N$ Bartlett variance identity and $N \to \infty$ limit.

## Source & Attribution

- **Title**: *A micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction
  coordinate proposals II: indirect reconstruction*
- **Authors**: Hannes Vandecasteele, Giovannni Samaey
- **Original Paper Copyright**: Copyright (c) 2020 the author(s)
- **Identifier & URL**: `arXiv:2003.11962v1` (<https://arxiv.org/abs/2003.11962>)
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/>
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties
  pursuant to Section 5 of CC BY 4.0.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2003_11962/` (and `Papers/arxiv_2003_11962.lean`)
  together with `README.md` constitute an AI-generated formalization adapted from
  `main2.tex` (`arXiv:2003.11962v1`). No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**:
  - **Formalized**: Sections 1–5 and the analytical models of Section 6 in `main2.tex`: microscopic
    Gibbs measures, coarea-factor marginal reaction-coordinate densities, Helmholtz free energy,
    effective Langevin coefficients, and direct mM-MCMC reversibility (Sections 1–2); quadratically
    biased potentials, indirect reconstruction measures $\nu_\lambda(\cdot; z)$, normalization
    constants $N_\lambda(z)$, biased MALA kernels and burn-in convergence, and non-reversibility of
    naive microscopic indirect reconstruction (Section 3); extended-state-space target measure
    $\eta(x, z)$, Stage-2 acceptance probability $\alpha_{\mathrm{F}}$, extended transition kernel
    $\mathcal{K}_{\mathrm{mM}}^*$, detailed balance, $\eta$-irreducibility, aperiodicity,
    $L^2(\eta)$ and total-variation ergodicity, global Harris recurrence, stationary uniqueness
    (Theorem 1), finite-$K$ Algorithm 1 burn-in convergence, and $\lambda \to 0^+$ limits
    (Section 4); stiff-spring $\lambda \to \infty$ asymptotics, empirical effective drift/diffusion
    estimators, linear grid interpolation, harmonic free-energy estimators, and Gaussian-expectation
    normalization formulas (Remark 1 and Section 5); MCMC sample-mean variance, Bartlett correlation
    factors, effective sample size, and variance/runtime efficiency gain over microscopic MCMC/MALA
    (Section 6.1); the three-atom double-well angle potential, polar-angle gradient and Laplacian
    identities, radial truncation and $\varepsilon \to 0^+$ stiff-bond limits (Section 6.2); and
    the five-atom heavy-atom alanine-dipeptide backbone bonded potential and $(\phi, \psi)$
    dihedral torsion coordinates (Section 6.3).
  - **Refinements & Omissions**:
    1. Seven mathematical discrepancies in `arXiv:2003.11962v1` (the rejection complement in
       Eq. (12), the dimensional prefactor and state space of $\eta(x, z)$ in Eq. (20), pointwise
       positivity of $\bar{\mu}_0$ in Theorem 1, the diagonal-mass argument in Theorem 1(iii), the
       duplicate Gaussian prefactor in Eq. (24), the radial $r_c^{-1}$ factor in Eq. (28), and the
       finite-$N$ Bartlett autocorrelation weights in Eq. (25)) are documented with compiling Lean
       counterexamples and amended statements in `## Formalization Notes`.
    2. Following the scalar reaction-coordinate presentation of `main2.tex`, `effectiveDrift`,
       `effectiveDiffusionSq`, `approxEffectiveDrift`, `approxEffectiveDiffusionSq`,
       `empiricalEffectiveDrift`, `empiricalEffectiveDiffusionSq`, and `empiricalFreeEnergy` are
       stated for scalar reaction coordinates ($n = 1$), whereas `effectiveEMProposalPDF` and
       Sections 1–4 cover general reaction-coordinate dimension $n \ge 1$.
    3. `AlanineDipeptide.lean` models the 5-atom heavy-atom $(C_0, N_1, C_{\alpha,2}, C_3, N_4)$
       backbone of the Table 5 bonded force field (omitting carbonyl oxygens, methyl side groups,
       and hydrogens shown in Figure 7). Empirical Monte Carlo simulation plots, histograms, and
       finite-difference benchmark tables in Section 6 are out of scope.

## Module Overview

| Source Section (`main2.tex`) | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Sections 1–2 | [`ReactionCoordinates.lean`](Papers/arxiv_2003_11962/ReactionCoordinates.lean) | `gibbsMeasure`, `marginalReactionPDF`, `freeEnergy`, `effectiveDrift`, `effectiveDiffusionSq`, `directMMKernel`, `isReversible_directMMKernel`, `invariant_directMMKernel` |
| Section 2 benchmarks & Eq. (12) formalization note (`\eqref{eq:mMtransitionkernel}`) | [`DirectBenchmarks.lean`](Papers/arxiv_2003_11962/DirectBenchmarks.lean) | `harmonicPotential2D`, `harmonicGaussian_directMMKernel_benchmark`, `paperUncomplementedDirectMMMeasure`, `paperUncomplementedDirectMMMeasure_univ_ne_one_harmonic` |
| Section 3 | [`BiasedSimulation.lean`](Papers/arxiv_2003_11962/BiasedSimulation.lean) | `biasedPotential`, `indirectNormConst`, `indirectReconstructMeasure`, `biasedMALAKernel`, `tendsto_tvDist_pow_biasedMALAKernel_zero`, `not_isReversible_naiveIndirectKernel_harmonic` |
| Remark 1 & Section 5 | [`Precomputation.lean`](Papers/arxiv_2003_11962/Precomputation.lean) | `tendsto_indirectNormConst_atTop`, `tendsto_approxEffectiveDrift_atTop`, `ae_tendsto_empiricalEffectiveDrift_biasedMALA`, `linearGridInterp`, `empiricalFreeEnergy`, `indirectNormConst_eq_mul_integral_gaussianReactionMeasure` |
| Section 4.1 (, Theorem 1(i)) | [`ExtendedStateSpace.lean`](Papers/arxiv_2003_11962/ExtendedStateSpace.lean) | `extendedTargetPDF`, `extendedTargetMeasure`, `fst_extendedTargetMeasure`, `snd_extendedTargetMeasure`, `extendedMicroAcceptProb`, `extendedMMKernel`, `isReversible_extendedMMKernel`, `invariant_extendedMMKernel` |
| Section 4.2 (, Theorem 1(ii)–(iii)) | [`ExtendedConvergence.lean`](Papers/arxiv_2003_11962/ExtendedConvergence.lean) | `oneStep_pos_extendedMMKernel`, `isIrreducible_extendedMMKernel`, `isAperiodicGeneral_extendedMMKernel`, `tendsto_pow_markovOp_extendedMMKernel_zero`, `tendsto_tvDist_pow_extendedMMKernel_apply_zero`, `isHarrisRecurrent_extendedMMKernel`, `eq_extendedTargetMeasure_of_invariant_extendedMMKernel`, `convergence_extendedMMKernel` |
| Sections 4.1–4.3 | [`ExtendedLimits.lean`](Papers/arxiv_2003_11962/ExtendedLimits.lean) | `not_isIrreducible_and_not_unique_invariant_of_zero_macroPDF`, `diagonal_zero_extendedMMKernel_witness`, `extendedMMFiniteKMeasure`, `tendsto_tvDist_extendedMMFiniteKMeasure_zero`, `tendsto_indirectReconstructPDF_nhdsGT_zero`, `harmonicGaussian_extendedMMKernel_benchmark` |
| Section 6.1 | [`Efficiency.lean`](Papers/arxiv_2003_11962/Efficiency.lean) | `mcmcSampleMean`, `inherentVariance`, `markovAutocovariance`, `bartlettCorrelationFactor`, `variance_mcmcSampleMean_eq_bartlett`, `paperCorrelationFactor_neg_counterexample`, `effectiveSampleSize`, `efficiencyGain` |
| Section 6.2 Part 1 | [`ThreeAtomPotential.lean`](Papers/arxiv_2003_11962/ThreeAtomPotential.lean) | `threeAtomPotential`, double-well symmetry and minima, polar-coordinate fiber integration |
| Section 6.2 Part 2 | [`MolecularPotentials.lean`](Papers/arxiv_2003_11962/MolecularPotentials.lean) | `threeAtomTheta`, `norm_gradient_threeAtomTheta`, `laplacian_threeAtomTheta`, `not_integrable_effectiveDiffusionIntegrand_threeAtom`, `tendsto_threeAtomTruncatedDiffusionSq_one`, `tendsto_threeAtomTruncatedDrift` |
| Section 6.3 | [`AlanineDipeptide.lean`](Papers/arxiv_2003_11962/AlanineDipeptide.lean) | `AlanineBackbone`, `harmonicBondEnergy`, `harmonicAngleEnergy`, `dihedralTorsionAngle`, `torsionAngleEnergy`, `alanineBondedPotential` |
