# Constrained Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian Mechanics

Lean 4 formalization of Achilles D. Speliotopoulos, *Constrained Dynamics: Generalized Lie
Symmetries, Singular Lagrangians, and the Passage to Hamiltonian Mechanics* (`arXiv:2006.02614v1`),
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Constrained Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian Mechanics*
- **Author(s)**: Achilles D. Speliotopoulos
- **Copyright**: Copyright © 2020 Achilles D. Speliotopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.02614 (`arXiv:2006.02614v1`); DOI: https://doi.org/10.1088/2399-6528/ab923c; *J. Phys. Commun.*, 4(6) (2020) 065002
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

All declarations live inside `namespace Papers.arxiv_2006_02614` across the 24 modules under
`Papers/arxiv_2006_02614/`.

- **Carriers**: The general theory (Sections I–IV) is developed coordinate-freely on velocity phase
  spaces `E × E` and cotangent spaces `E × StrongDual ℝ E` over real normed / finite-dimensional
  spaces `E`, bridged to `TauCeti`'s Legendre, energy, fiber Hessian, Liouville, and canonical
  symplectic primitives (`TauCeti.linearLegendreMap`, `TauCeti.lagrangianEnergy`,
  `TauCeti.fiberHessian`, `TauCeti.cotangentLiouvilleForm`,
  `TauCeti.strongDualCotangentSymplecticForm`, `TauCeti.SymplecticForm.hamiltonianVectorField`,
  `TauCeti.SymplecticForm.poissonBracket`) and `PaperLib` exterior-form calculus. The three
  conformal examples in Section V are formalized over general real inner product spaces `E`, paired
  with explicit non-vacuous Euclidean witnesses on `EuclideanSpace ℝ (Fin D)`.
- **Signature and non-vacuity notes**:
  - **Section V.C ($S_3$)**: On a positive-definite real inner product space `E`, the domain
    condition $s \langle v, \Pi(q) v\rangle > 0$ with $s^2 = 1$ selects the Riemannian branch
    $s = 1$; indefinite (Lorentzian) metrics allowing $s = -1$ lie outside the positive-definite
    inner product space carrier. Moreover, `conformalReparamDomain s` is nonempty iff $s = 1$ and
    $2 \le \dim E$ (`nonempty_conformalReparamDomain_iff`, paired with
    `conformalReparamDomain_neg_one_eq_empty` and `conformalReparamDomain_eq_empty_of_finrank_le_one`),
    so `isAlmostRegularLagrangianOn_conformalReparamLagrangian` explicitly requires
    `(hdim : 2 ≤ Module.finrank ℝ E)` and `hs : s = 1`.
  - **Sections V.A–V.B ($S_1, S_2$)**: `isAlmostRegularLagrangianOn_conformalParticle` and
    `isAlmostRegularLagrangianOn_twoParticleLagrangian` require `[Nontrivial E]` so
    `conformalParticleDomain` and `twoParticleDomain` are nonempty, matching
    `IsAlmostRegularLagrangianOn` (`IsOpen U ∧ U.Nonempty ∧ ... ∧ FiniteDimensional ℝ E`).
  - **Openness, differentiability, and spanning frames**: `IsVertNullInvariantFunOn`,
    `IsVertNullNormalizerOn`, `IsOmegaLBarKerSectionOn`, `IsEulerLagrangeEnergySolutionOn`, and
    `IsSymmetryGeneratorOn` explicitly bundle `IsOpen U` and `DifferentiableOn`, and
    `exists_local_primaryConstraint_symm_bridge` certifies both linear independence and spanning of
    `vertNullSubspace L u` (and `Sum.elim P G` spanning `omegaLKer L u`).
  - **Ambient open-set hypothesis in Lemma 6 and Theorem 7**: While `IsSymmetryGeneratorOn` imposes
    $i_{\mathbf{P}}\mathbf{d}\bm{\beta}[\mathbf{X}_E] = 0$ (equivalently
    $\mathfrak{L}_{\mathbf{P}}\bm{\beta}[\mathbf{X}_E] = \mathbf{d}(i_{\mathbf{P}}\bm{\beta}[\mathbf{X}_E])$)
    on `firstOrderConstraintSet L U` ($\mathbb{P}_L^{[1]}$)—which suffices directly for the
    pointwise Lemma 6 theorem `lieBracket_mem_omegaLKer_of_isSymmetryGeneratorOn`—the full
    open-neighborhood statements of Lemma 6 (`lieBracket_isOmegaLBarKerSectionOn_of_symmetry`) and
    Theorem 7 (`flow_maps_eulerLagrangeFlowOrbit`, `flow_preserves_eulerLagrangeFlowOrbit_of_eq_zero`)
    strengthen this to the ambient hypothesis
    `hdβ : ∀ u ∈ U, ∀ Y, extDeriv (constraintOneForm L X_EL) u ![P u, Y] = 0` on all of the open
    neighborhood `U`, matching the manuscript's proof step taking Lie brackets on an open
    neighborhood.
- **Discrepancies and repairs**: Several printed equations and theorem hypotheses in
  `arXiv:2006.02614v1` require qualification or repair (notably time modulation in Lemma 1, the
  sharp `reducedForceBilin = 0` condition for $\dim(\ker \mathbf{\Omega}_L) = 2 N_0$, Lemma 5, and
  Lemma 9, the initial-point shift in Theorem 7, the sign in Eq. (65), the index in Eq. (108), and
  printed formula typos in Examples V.A–V.C). Every discrepancy is accompanied by a compiling
  counterexample and sharp repaired theorem documented in
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `LagrangeKernel.lean` | I, III.A–B | $\mathbf{\Omega}_L = \mathbf{\Omega}_F + \mathbf{\Omega}_M$, Theorems 2–3, Lemma 4, almost regularity, involutivity of $\mathcal{G}$ and $\ker\mathbf{\Omega}_L$, exact $\dim(\ker\mathbf{\Omega}_L) = 2N_0 \iff \bar{F} = 0$ |
| `RadialProjector.lean` | V | Coordinate-free algebra and Fréchet calculus of $\widehat{q}$, $\Pi(q)$, $\tau(q)$, and Euclidean witnesses |
| `PhaseSpaceDefs.lean` | III.D–F, IV.A | Shared definitions: $\bm{\beta}[\mathbf{X}_E]$, $\gamma^{[1]}$, $\overline{\ker\mathbf{\Omega}_L}$, $\overline{\mathcal{F}}$, $\mathcal{S}\mathrm{ym}$, $\mathcal{S}\mathrm{ol}$, $\overline{\mathcal{S}\mathrm{ol}}$, Legendre projectability |
| `JetSymmetry.lean` | II, III.C | Jet operator $\Delta$, prolongation identity, Lemma 1 counterexamples & sharp repair, $\mathcal{K}' = \ker\mathbf{\Omega}_L$, second-class counterexample (`secondClassAlmostRegularLagrangian`) |
| `LegendreBracketCalculus.lean` | III.E, IV.A | Lie-bracket calculus, $\overline{\ker\mathbf{\Omega}_L}$ and $\overline{\mathbf{T}\mathbb{P}_L}$ commutator identities, cutoff restrictions |
| `AdaptedLegendreChart.lean` | IV.A–B | Adapted Legendre charts via the inverse function theorem, smooth $\mathcal{G}$-sections, local primary constraints $\gamma^{[0]}$ |
| `SymmetryKernelFrames.lean` | III.E | Symplectic orthogonal pushforward, Lemma 5 ($\overline{\ker\mathbf{\Omega}_L}$ frames), normalizer algebra $\overline{\mathbf{T}\mathbb{P}_L}$ |
| `LegendreProjectability.lean` | III.E, IV.A | Theorem 8 & converse for global fiber projectability, integral-curve pushforward |
| `FirstOrderConstraints.lean` | III.D–E | $\mathbb{P}_L^{[1]}$, $\bm{\beta}[\mathbf{X}_E]$ decomposition, involutivity & quotient $\overline{\ker\mathbf{\Omega}_L}/\mathcal{G}$ |
| `EulerLagrangeSymmetry.lean` | III.E–F | Involutivity of $\mathcal{S}\mathrm{ym}$, Lemma 6, initial-point shift counterexample, Eq. (65) sign counterexample & repair, SOELVF classification |
| `SymmetryFlowOrbit.lean` | III.F | Reconciled Theorem 7 (flow action on $\mathcal{O}_{EL}(\mathfrak{u}_0)$) and local SOLVF-to-SOELVF lift existence |
| `ConstraintStep.lean` | III.G | Stabilization derivative, $\overline{\mathcal{F}}$-closure, matrix $\Gamma^{[k]}_{nm}$, constant-rank pivot splitting, single-step invariance |
| `ConstraintAlgorithm.lean` | III.G | Iterative constraint algorithm, covector rank bound $I_k \le 2D$, finite termination $n_F \le 2D$, SOELVF preservation, three-step witness |
| `HamiltonianPassage.lean` | IV.B | $H_C$, $\mathrm{Prim}$, $\mathrm{Flow}_{H_T}$, $\ker\mathcal{L}^*$, Lemma 9 (counterexample & sharp theorem), Lemma 10 ($I[Pf(\mathrm{Prim}^\flat)] = \ker\mathcal{L}^*$) |
| `HamiltonianEquivalence.lean` | IV.B | Pfaff closure, Lemma 11 ($\mathcal{L}_*(\overline{\mathbf{T}\mathbb{P}_L}/\mathcal{G}) = \mathbf{T}\mathbb{P}_C^{[0]}$), $H_T$ (index-typo counterexample & repair), $f_n\{\gamma^{[0]}_n, H_T\} = -\gamma^{[1]}_n$, Dirac–Bergmann equivalence |
| `ConformalParticle.lean` | V.A | System $S_1$, conformal invariance, $\mathbf{\Omega}_M$, $\mathbf{\Omega}_F$, almost regularity ($N_0=1$), $\mathbf{X}_L$, $\overline{\mathbf{X}}_L$, Note V.A.1 |
| `ConformalParticlePotentials.lean` | V.A | Symmetry separation $V = V_{\mathrm{Sph}} + V_{\mathrm{AS}}$, Cases 1–2, Mexican hat potential & Note V.A.2, asymmetric potential stability |
| `ConformalParticleHamiltonian.lean` | V.A | Hamiltonian passage for $S_1$, $H_C$, $\gamma^{[0]} = q\cdot p$, $H_T$, Note V.A.3, Euclidean witness for all three potential classes |
| `ConformalTwoParticle.lean` | V.B | System $S_2$, conformal invariance, $\mathbf{\Omega}_M$, $\mathbf{\Omega}_F$, almost regularity ($N_0=2$), $\gamma^{[1]}$, $\mathbf{X}_L$ (Note V.B.1), $\overline{\mathbf{X}}_L$ |
| `ConformalTwoParticleHamiltonian.lean` | V.B | Combinations $\mathbf{P}_{(\pm)}$, stability multiplier $u^{(-)}$ (Note V.B.2), $i_{\overline{\mathbf{X}}_L}\mathbf{d}\gamma^{[1]}$ (Note V.B.3), $\mathcal{S}\mathrm{ym}$ & Note V.B.4 |
| `ConformalTwoParticlePassage.lean` | V.B | Momenta $L_{1,2}$, $H_C$ (Note V.B.5), $\gamma^{[0]}_{(\pm)}$ & $\mathfrak{P}_{(\pm)}$ (Note V.B.6), $\mathfrak{X}_{H_C}$ vs. $\mathcal{L}_*\overline{\mathbf{X}}_L$ (Note V.B.7a) |
| `ConformalTwoParticleTotalHam.lean` | V.B | Note V.B.7b counterexample, $H_T$, Hamiltonian $u^{(-)}$ (Note V.B.8), Dirac–Bergmann Poisson brackets, Euclidean witness |
| `ConformalReparamParticle.lean` | V.C | System $S_3$, conformal & time-reparametrization invariance, $u$, $P_u$, $\mathbf{\Omega}_F = 0$, $\ker\mathbf{\Omega}_L$, almost regularity ($N_0=2$, $s=1$, $\dim E \ge 2$) |
| `ConformalReparamHamiltonian.lean` | V.C | $E = H_C = 0$, $\overline{\mathbf{X}}_L = 0$, SOELVF classification, $\mathcal{S}\mathrm{ym}$, $\mathfrak{P}_{(1,2)}$ (Note V.C.1), $H_T$, Euclidean witness |

## Source Correspondence for Numbered Results

Note: `CombConDyn_JOPC_PublishedVersion_20200519.tex` numbers theorems and lemmas with a shared `[theorem]` counter (`Lemma 1`, `Theorems 2–3`, `Lemmas 4–6`, `Theorems 7–8`, `Lemmas 9–11`).

| Source Result (`CombConDyn_JOPC_PublishedVersion_20200519.tex`) | Formalized Declaration(s) |
| :--- | :--- |
| Lemma 1 (Eq. (12), lines 467–476) | `repaired_lemma_GS`, `localGauge_variation_iff` (counterexamples: `freeSingular_translation_counterexample`, `linearCoupled_gauge_counterexample`) |
| Theorem 2 (Eqs. (32)–(34), lines 871–889) | `inhomogeneous_linear_solvable_iff`, `inhomogeneous_strongDual_solvable_iff` |
| Theorem 3 (Eqs. (39)–(42), lines 959–1030) | `existsUnique_vertLift`, `mem_omegaLKer_iff_decomp`, `omegaLKerEquiv`, `finrank_omegaLKer`, `finrank_omegaLKer_eq_two_mul_iff` |
| Section III.C (Eq. (43), lines 1060–1092) | `jetProjectedSymmetry_eq_omegaLKer`, `finrank_jetProjectedSymmetry_eq_two_mul_iff` (counterexample: `secondClassAlmostRegularLagrangian`) |
| Lemma 4 (lines 1221–1239) | `mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer`, `lieBracket_mem_vertSubspace_iff_mem_vertNullSubspace` |
| Lemma 5 (Eqs. (51)–(53), lines 1249–1312) | `exists_local_basis_omegaLBarKer`, `exists_local_basis_omegaLBarKer_of_almostRegular` |
| Lemma 6 (lines 1478–1497) | `lieBracket_mem_omegaLKer_of_isSymmetryGeneratorOn`, `lieBracket_isOmegaLBarKerSectionOn_of_symmetry` |
| Theorem 7 (unlabelled $\mathrm{Gr}_{\mathcal{S}\mathrm{ym}}$ on $\mathcal{O}_{EL}(\mathfrak{u}_0)$, lines 1510–1562) | `flow_maps_eulerLagrangeFlowOrbit`, `flow_preserves_eulerLagrangeFlowOrbit_of_eq_zero` (counterexample: `flow_shifts_initial_point_singularBenchmark`) |
| Section III.G (Eqs. (67)–(79), lines 1612–1807) | `stepNext_stabilizes_prev_constraints`, `constraintAlgorithm_terminates`, `constraintAlgorithm_soelvf_preservation`, `threeStepSingularLagrangian_witness` |
| Theorem 8 (Eqs. (87)–(88), lines 1938–1993) | `isLegendreProjectableVecOn_iff_isVertNullNormalizerOn`, `hasDerivAt_linearLegendreMap_comp_of_isLegendreProjectableVecOn` |
| Lemma 9 (lines 2087–2113) | `kerLegendrePullbackAt_one_eq_fiberPrimOneFormSubspace`, `exists_local_kerLegendrePullback_one_eq_primOneFormSubspace` (counterexample: `kerLstar_counterexample_secondClass`) |
| Lemma 10 (Eqs. (98)–(102), lines 2136–2177) | `pfaffIdeal_eq_kerLegendrePullbackAt`, `exists_local_kerLegendrePullback_eq_sum_wedge` |
| Lemma 11 (lines 2215–2241) | `pushforward_normalizer_eq_tangent_primaryConstraint`, `exists_vertNullNormalizer_pushforward_eq`, `exists_local_primaryConstraint_symm_bridge` |
| Section IV.B.2–3 (Eqs. (106)–(111), lines 2248–2376) | `soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian`, `mul_poissonBracket_primaryConstraint_totalHamiltonian`, `constraintStability_step_equivalence`, `singularBenchmarkLagrangian_passage_witness` |
| Section V.A ($S_1$, Eqs. (112)–(130), lines 2401–2627) | `isAlmostRegularLagrangianOn_conformalParticle`, `fullSymmetry_conformalSymmSection_iff_exists_sph_add_as`, `conformalParticle_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian`, `conformalParticlePotentials_witness` |
| Section V.B ($S_2$, Eqs. (131)–(147), lines 2628–2904) | `isAlmostRegularLagrangianOn_twoParticleLagrangian`, `twoParticleSoelvf_constraintStability_iff`, `twoParticle_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian`, `conformalTwoParticle_witness` |
| Section V.C ($S_3$, Eqs. (148)–(153), lines 2905–2986) | `isAlmostRegularLagrangianOn_conformalReparamLagrangian`, `nonempty_conformalReparamDomain_iff`, `reparam_soelvf_iff`, `reparam_soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian`, `conformalReparamParticle_witness` |

## Formalization Notes

This section records verified discrepancies found in the compiled LaTeX source of Achilles D.
Speliotopoulos, *Constrained Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the
Passage to Hamiltonian Mechanics* (`arXiv:2006.02614v1`,
`CombConDyn_JOPC_PublishedVersion_20200519.tex`, published in
*J. Phys. Commun.* 4(6) (2020) 065002). Every mathematical discrepancy below is paired with a
compiling counterexample and a sharp repaired theorem in `namespace Papers.arxiv_2006_02614`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section II, Lemma 1 (Eq. (12), lines 467–476)

- **Printed statement**: Lemma 1 asserts that if $\mathbf{g} = \rho(\mathfrak{u})\cdot\partial_q$
  is a generalized infinitesimal symmetry of $\Delta_a(q, \dot{q}, \ddot{q}) = 0$, then
  $\rho^a(\mathfrak{u}) \in \ker M_{ab}(\mathfrak{u})$ and
  $F_{ab}(\mathfrak{u})\rho^b(\mathfrak{u}) + M_{ab}(\mathfrak{u})\dot{\rho}^b(\mathfrak{u}) = 0$
  (note also the typographical repeated upper index $\dot{\rho}^a$ in line 473 for $\dot{\rho}^b$,
  cf. line 461). The preceding lines (460–465) set the constant of integration $b_a$ to zero by
  invoking $\rho(\mathfrak{u}_0) = \dot{\rho}(\mathfrak{u}_0) = 0$.
- **Discrepancy**: For an unmodulated time-independent generator $\rho(\mathfrak{u})$, vanishing of
  the prolongation variation of $\Delta_a$ does not force $\rho(\mathfrak{u}) \in \ker M$ nor
  $b_a = 0$, because rigid translations or gauge shifts need not vanish at the initial state
  $\mathfrak{u}_0$.
- **Counterexamples**:
  - `Papers.arxiv_2006_02614.freeSingular_translation_counterexample` (`JetSymmetry.lean`): on
    the globally almost regular Lagrangian $L((q_1, q_2), (v_1, v_2)) = \frac{1}{2}v_1^2$
    (`freeSingularLagrangian`), the constant shift $\rho \equiv (1, 0)$ leaves $\Delta$ invariant
    while $\rho \notin \ker M$.
  - `Papers.arxiv_2006_02614.linearCoupled_gauge_counterexample` (`JetSymmetry.lean`): on the
    globally almost regular Lagrangian $L((q_1, q_2), (v_1, v_2)) = \frac{1}{2}v_1^2 + q_1 v_2$
    (`linearCoupledAlmostRegularLagrangian`), $\rho \equiv (0, 1) \in \ker M$ leaves $\Delta$
    invariant while $F\rho + M\dot{\rho} = (-1, 0) \neq 0$.
- **Sharp repair**: For time-modulated local gauge variations $\delta q(t) = \varepsilon(t) r(t)$
  vanishing to first order at the initial time ($\varepsilon(t_1) = \dot{\varepsilon}(t_1) = 0$),
  `Papers.arxiv_2006_02614.repaired_lemma_GS` and
  `Papers.arxiv_2006_02614.localGauge_variation_iff` (`JetSymmetry.lean`) prove both
  $r \in \ker M$ and $F r + M \dot{r} = 0$.

### 2. Section III.B–C, Eq. (42) (line 1048) and $\mathcal{K}' = \ker \mathbf{\Omega}_L$ (lines 1078–1091)

- **Printed statement**: Section III.C concludes from $\dim \mathcal{K} = 2 N_0$,
  $\dim(\ker \mathbf{\Omega}_L) = N_0 + \bar{D} \le 2 N_0$, and constant rank of
  $\mathbf{\Omega}_L$ that $\bar{D} = N_0$, $\overline{\mathfrak{C}} = \mathfrak{C}$, and
  $\dim(\ker \mathbf{\Omega}_L) = 2 N_0$ everywhere on $\mathbb{P}_L$.
- **Discrepancy**: Almost regularity (constant rank of $M$ and $\mathbf{\Omega}_L$, with connected
  Legendre fibers) does not force the reduced force bilinear form $\bar{F}_{nm}$
  (`reducedForceBilin`) to vanish. Whenever $\bar{F} \neq 0$ (second-class velocity-linear
  couplings), $\bar{D} = \dim \overline{\mathfrak{C}} < N_0$ and
  $\dim(\mathcal{K}') = \dim(\ker \mathbf{\Omega}_L) < 2 N_0$.
- **Counterexample**: `Papers.arxiv_2006_02614.secondClassAlmostRegularLagrangian`
  ($L((q_1, q_2, q_3), (v_1, v_2, v_3)) = \frac{1}{2}v_1^2 + \frac{1}{2}(q_2 v_3 - q_3 v_2)$) in
  `JetSymmetry.lean` is globally almost regular with $N_0 = 2$
  (`isAlmostRegularLagrangianOn_secondClassAlmostRegularLagrangian`) and admits a 4-parameter
  family of Euler–Lagrange trajectories (`affine_isEulerLagrangeTrajectoryOn_secondClass`), yet
  satisfies `reducedForceBilin_secondClassAlmostRegularLagrangian_ne_zero`,
  `finrank_reducedHessianKer_secondClassAlmostRegularLagrangian` ($\bar{D} = 0$), and
  `finrank_jetProjectedSymmetry_secondClassAlmostRegularLagrangian`
  ($\dim \mathcal{K}' = \dim(\ker \mathbf{\Omega}_L) = 2 \neq 4 = 2 N_0$).
- **Sharp repair**: `Papers.arxiv_2006_02614.finrank_omegaLKer_eq_two_mul_iff`
  (`LagrangeKernel.lean`) and `Papers.arxiv_2006_02614.finrank_jetProjectedSymmetry_eq_two_mul_iff`
  (`JetSymmetry.lean`) prove $\dim(\ker \mathbf{\Omega}_L) = 2 N_0 \iff \bar{F} = 0$. Downstream
  results relying on $\dim(\ker \mathbf{\Omega}_L) = 2 N_0$ (including Lemma 5 in
  `SymmetryKernelFrames.lean` and Lemmas 9–10 in `HamiltonianPassage.lean`) explicitly carry the
  sharp hypothesis `reducedForceBilin L u = 0`.

### 3. Section III.F, Orbit $\mathcal{O}_{EL}(\mathfrak{u}_0)$ and Theorem 7 (lines 1500–1562)

- **Printed statement**: Theorem 7 asserts that $\mathrm{Gr}_{\mathcal{S}\mathrm{ym}}$ forms a
  group of symmetry transformations of $\mathcal{O}_{EL}(\mathfrak{u}_0)$, where
  $\mathcal{O}_{EL}(\mathfrak{u}_0)$ fixes the initial value $\mathfrak{u}(t_0) = \mathfrak{u}_0$
  (line 1505).
- **Discrepancy**: For a fixed group parameter $\epsilon \neq 0$, applying the flow
  $\sigma_{\mathbf{P}}(\epsilon, \cdot)$ of a symmetry generator $\mathbf{P} \in \mathcal{S}\mathrm{ym}$
  to an integral curve $\gamma \in \mathcal{O}_{EL}(\mathfrak{u}_0)$ yields an integral curve of
  the pushed-forward SOELVF with initial value $\sigma_{\mathbf{P}}(\epsilon, \mathfrak{u}_0)$,
  which leaves $\mathcal{O}_{EL}(\mathfrak{u}_0)$ whenever $\mathbf{P}(\mathfrak{u}_0) \neq 0$.
- **Counterexample**: `Papers.arxiv_2006_02614.flow_shifts_initial_point_singularBenchmark`
  (`EulerLagrangeSymmetry.lean`) proves that on `singularBenchmarkLagrangian`, the symmetry flow
  $\Phi_\varepsilon((q_1, q_2), v) = ((q_1, q_2 + \varepsilon), v)$ maps the constant solution
  $\gamma \equiv 0 \in \mathcal{O}_{EL}(0)$ outside $\mathcal{O}_{EL}(0)$ for every
  $\varepsilon \neq 0$.
- **Sharp repair**: `Papers.arxiv_2006_02614.flow_maps_eulerLagrangeFlowOrbit`
  (`SymmetryFlowOrbit.lean`) proves that $\Phi_s$ maps $\mathcal{O}_{EL}(\mathfrak{u}_0)$ into
  $\mathcal{O}_{EL}(\Phi_s(\mathfrak{u}_0))$, and
  `Papers.arxiv_2006_02614.flow_preserves_eulerLagrangeFlowOrbit_of_eq_zero` proves preservation
  of $\mathcal{O}_{EL}(\mathfrak{u}_0)$ whenever $\mathbf{P}(\mathfrak{u}_0) = 0$.
- **Open-neighborhood strengthening note (Lemma 6 & Theorem 7)**: While `IsSymmetryGeneratorOn`
  imposes $i_{\mathbf{P}}\mathbf{d}\bm{\beta}[\mathbf{X}_{EL}] = 0$ on `firstOrderConstraintSet L U`
  ($\mathbb{P}_L^{[1]}$) and suffices for the pointwise Lemma 6 theorem
  `Papers.arxiv_2006_02614.lieBracket_mem_omegaLKer_of_isSymmetryGeneratorOn`, the full
  open-neighborhood statements of Lemma 6
  (`Papers.arxiv_2006_02614.lieBracket_isOmegaLBarKerSectionOn_of_symmetry`) and Theorem 7
  (`Papers.arxiv_2006_02614.flow_maps_eulerLagrangeFlowOrbit`,
  `Papers.arxiv_2006_02614.flow_preserves_eulerLagrangeFlowOrbit_of_eq_zero`) strengthen this to
  the ambient hypothesis `hdβ` ($i_{\mathbf{P}}\mathbf{d}\bm{\beta}[\mathbf{X}_{EL}] = 0$) on all
  of the open neighborhood `U`, matching the paper's proof step taking Lie brackets on an open
  neighborhood.

### 4. Section III.F, Eq. (65) (line 1581) — SOLVF-to-SOELVF Lift Sign

- **Printed statement**: Eq. (65) writes
  $\mathbf{G}_{(n)} f^m(\mathfrak{u}) = -\langle \mathbf{\Theta}^{(m)}_q \mid [\mathbf{X}_L, \mathbf{G}_{(n)}] \rangle$.
- **Discrepancy**: Expanding $[\mathbf{X}_L + \sum_m f^m \mathbf{P}_{(m)}, \mathbf{G}_{(n)}]
  = [\mathbf{X}_L, \mathbf{G}_{(n)}] - \sum_m (\mathbf{G}_{(n)} f^m)\mathbf{P}_{(m)}
  + \sum_m f^m[\mathbf{P}_{(m)}, \mathbf{G}_{(n)}]$ gives a minus sign on the derivative term, so
  vanishing of the horizontal projection requires the opposite (`+`) sign:
  $\mathbf{G}_{(n)} f^m(\mathfrak{u}) = +\langle \mathbf{\Theta}^{(m)}_q \mid [\mathbf{X}_L, \mathbf{G}_{(n)}] \rangle$.
- **Counterexample**: `Papers.arxiv_2006_02614.solvf_lift_sign_counterexample_singularBenchmark`
  (`EulerLagrangeSymmetry.lean`) evaluates the literal `-` equation on `singularBenchmarkLagrangian`
  and shows $[\mathbf{X}_L + f \mathbf{P}, \mathbf{G}] \notin \mathcal{G}$.
- **Sharp repair**: `Papers.arxiv_2006_02614.lieBracket_solvf_lift_mem_vertNullSubspace_iff`
  (`EulerLagrangeSymmetry.lean`) and local existence `Papers.arxiv_2006_02614.exists_local_solvf_lift`
  (`SymmetryFlowOrbit.lean`).

### 5. Section III.G, Lines 1721 and 1725–1726 — Constraint-Invariance Notation

- **Printed statement**: Line 1721 writes $\overline{\mathbf{X}}_E^{[1]}$ in place of
  $\overline{\mathbf{X}}_{EL}^{[1]}$, and lines 1725–1726 write
  $\mathbf{G}\gamma^{[2]}_n = \mathfrak{L}_{[\mathbf{G}, \overline{\mathbf{X}}_{EL}]}\mathbf{d}\gamma^{[2]}_n = 0$
  with an extraneous exterior derivative $\mathbf{d}$ and $\gamma^{[2]}_n$ in place of
  $\gamma^{[1]}_n$ / $\overline{\mathbf{X}}_L^{[1]}$.
- **Formalization**: `Papers.arxiv_2006_02614.isVertNullInvariantFunOn_lieDeriv` and
  `Papers.arxiv_2006_02614.stepNextConstraints_smooth_and_inv` (`ConstraintStep.lean`) prove the
  exact commutator identity $\mathbf{G}(\mathbf{X}\gamma) = [\mathbf{G}, \mathbf{X}]\gamma + \mathbf{X}(\mathbf{G}\gamma) = 0$
  and preserve $\overline{\mathcal{F}}$-invariance across every step of the constraint algorithm.

### 6. Section IV.B.1, Lemma 9 (lines 2087–2113)

- **Printed statement**: Lemma 9 states that for any 1-form
  $\bm{\sigma} \in \bm{\Lambda}^1(\mathcal{L}(\mathbb{P}_L))$,
  $\bm{\sigma} \in \ker \mathcal{L}^* \iff \bm{\sigma} \in \mathrm{Prim}^\flat$.
- **Discrepancy**: While $\mathrm{Prim}^\flat \subseteq \ker \mathcal{L}^*$ holds unconditionally
  (`fiberPrimOneFormSubspace_le_kerLegendrePullbackAt`), the reverse inclusion fails when
  $\bar{F} \neq 0$, because $\dim(\ker \mathcal{L}^*) = N_0 > \bar{D} = \dim \mathrm{Prim}^\flat$
  and the Hamiltonian vector field $\mathfrak{X}$ of $\bm{\sigma} \in \ker \mathcal{L}^*$ need not
  lie in the range of $\mathcal{L}_*$ (contrary to lines 2106–2109).
- **Counterexample**: `Papers.arxiv_2006_02614.kerLstar_counterexample_secondClass`
  (`HamiltonianPassage.lean`) proves on `secondClassAlmostRegularLagrangian` that
  $\mathrm{Prim}^\flat = \bot$ while the nonzero 1-form $\bm{\sigma} = dp_2 + \frac{1}{2}dq_3$
  belongs to $\ker \mathcal{L}^*$ both pointwise and globally on `Set.univ`.
- **Sharp repair**: `Papers.arxiv_2006_02614.kerLegendrePullbackAt_one_eq_fiberPrimOneFormSubspace`
  and `Papers.arxiv_2006_02614.exists_local_kerLegendrePullback_one_eq_primOneFormSubspace`
  (`HamiltonianPassage.lean`) establish the exact equivalence under `reducedForceBilin L u = 0`,
  feeding directly into Lemma 10 (`pfaffIdeal_eq_kerLegendrePullbackAt`, which also corrects the
  printed upper summation index typo $D$ vs $2D$ in Eq. (100), line 2157).

### 7. Section IV.B.2–3, Eq. (108) (line 2279) and Line 2301

- **Printed statement**: Eq. (108) (line 2279) writes
  $H_T = H_C + \sum_{m=1}^{N_0} u^m(\mathfrak{s}) f_n(\mathfrak{s}) \gamma^{[0]}_m$ with fixed
  index $f_n$ rather than the summed index $f_m$ appearing in Eq. (107) (line 2274).
- **Counterexample**: `Papers.arxiv_2006_02614.totalHamiltonian_index_typo_counterexample`
  (`HamiltonianEquivalence.lean`) shows on $E = \mathbb{R} \times \mathbb{R}$ ($L = 0$, $N_0 = 2$,
  $f_0 = 1$, $f_1 = 2$) that the literal `f_n` formula fails Eq. (106) for either choice
  of $n \in \{0, 1\}$, whereas the corrected `f_m` sum satisfies Eq. (106).
- **Sharp repair**: `Papers.arxiv_2006_02614.totalHamiltonian` and
  `Papers.arxiv_2006_02614.soelvf_pushforward_eq_hamiltonianVectorField_totalHamiltonian`
  (`HamiltonianEquivalence.lean`).
- **Sign-convention note (line 2301)**: Section IV.B.3 writes $\{H_T, \gamma^{[0]}_n\} = 0$ for
  $d\gamma^{[0]}_n / dt$. Under the canonical symplectic bracket
  $\{F, G\} = \bm{\omega}(X_F, X_G) = dF(X_G)$, $d\gamma^{[0]}_n / dt = \{\gamma^{[0]}_n, H_T\}
  = -\{H_T, \gamma^{[0]}_n\}$; `mul_poissonBracket_primaryConstraint_totalHamiltonian` records both
  $f_n \{\gamma^{[0]}_n, H_T\} = -\gamma^{[1]}_n$ and $-f_n \{H_T, \gamma^{[0]}_n\} = -\gamma^{[1]}_n$.

### 8. Section V.A — Conformal Particle $S_1$ (Notes V.A.1–V.A.3)

- **Note V.A.1 (Eq. (119), line 2481)**: The printed Lie derivative
  $\mathfrak{L}_{\mathbf{P}_{(1)}}\bm{\beta}$ has $-\lvert q\rvert^{-2}$ in front of
  $\widehat{q}\cdot \partial_q\big(\Pi_a^{\;\;b}(q)\,\partial V/\partial\widehat{q}^b\big)\,\mathbf{d}q^a$.
  The exact coefficient is $-\lvert q\rvert^{-1}$.
  - Counterexample: `Papers.arxiv_2006_02614.lieDerivOneForm_beta_invNormSq_counterexample`
    (`ConformalParticle.lean`).
  - Sharp theorem: `Papers.arxiv_2006_02614.lieDerivOneForm_conformalSymmSection_beta`
    (`ConformalParticle.lean`).
- **Note V.A.2 (line 2576)**: For the Mexican hat potential
  $V(q) = -\frac{\lambda}{2}\lvert q\rvert^2 + \frac{\beta}{4}\lvert q\rvert^4$, the text prints
  $\lvert q\rvert = (\beta/\lambda)^{1/2}$ for the constraint surface $\gamma^{[1]} = 0$; the
  positive root of $-\lambda\lvert q\rvert + \beta\lvert q\rvert^3 = 0$ is
  $\lvert q\rvert = (\lambda/\beta)^{1/2}$.
  - Counterexample: `Papers.arxiv_2006_02614.mexicanHatPotential_radius_typo_counterexample`
    (`ConformalParticlePotentials.lean`).
  - Sharp theorem: `Papers.arxiv_2006_02614.conformalFirstConstraint_mexicanHatPotential_eq_zero_iff`
    (`ConformalParticlePotentials.lean`).
- **Note V.A.3 (Eq. (129), lines 2608–2617)**: The projected flow $\mathfrak{X}_C$ in Eq. (129)
  contains the projected force $\Pi(q)\,\partial_q V$ and equals $\mathcal{L}_*\overline{\mathbf{X}}_L$
  everywhere on `conformalParticleDomain`, whereas $\mathfrak{X}_{H_C}$ uses the full gradient
  $\partial_q V$; their difference is $(0, \gamma^{[1]} \widehat{q}^\flat)$, so
  $\mathfrak{X}_{H_C} = \mathfrak{X}_C$ holds on $\mathcal{L}(\mathbb{P}_L)$ iff $\gamma^{[1]} = 0$.
  - Counterexample: `Papers.arxiv_2006_02614.conformalParticleHamVecC_off_constraint_counterexample`
    (`ConformalParticleHamiltonian.lean`).
  - Sharp theorems: `Papers.arxiv_2006_02614.fderiv_linearLegendreMap_conformalSolvfBar_sub_hamiltonianVectorField`
    and `Papers.arxiv_2006_02614.hamiltonianVectorField_conformalParticleHamC_eq_conformalParticleHamVecC_iff`
    (`ConformalParticleHamiltonian.lean`).

### 9. Section V.B — Two-Particle Conformal System $S_2$ (Notes V.B.1–V.B.8)

- **Note V.B.1 (Eq. (138), lines 2737–2739)**: Printed $\mathbf{X}_L$ repeats
  $v_1\cdot\partial/\partial q_1 + v_1\cdot\partial/\partial q_1$ instead of
  $v_1\cdot\partial/\partial q_1 + v_2\cdot\partial/\partial q_2$.
  - Counterexamples: `Papers.arxiv_2006_02614.twoParticleSolvfTypo_not_solvf`,
    `Papers.arxiv_2006_02614.twoParticleSolvfTypo_not_energySolution`, and
    `Papers.arxiv_2006_02614.twoParticleSolvf_literal_q1_typo_refuted`
    (`ConformalTwoParticle.lean`).
  - Sharp repair: `Papers.arxiv_2006_02614.twoParticleSolvf` and
    `Papers.arxiv_2006_02614.isEnergySolutionOn_twoParticleSolvf` (`ConformalTwoParticle.lean`).
- **Note V.B.2 (Eq. (140), line 2786)**: The denominator of $u^{(-)}$ prints
  $1 - (\widehat{q}_1\cdot\widehat{q}_2)$ without squaring the dot product (cf. Eq. (142) at
  line 2809 and Eq. (147) at line 2900, which print $1 - (\widehat{q}_1\cdot\widehat{q}_2)^2$).
  - Counterexample: `Papers.arxiv_2006_02614.twoParticleMultMinus_denom_typo_counterexample`
    (`ConformalTwoParticleHamiltonian.lean`).
  - Sharp repair: `Papers.arxiv_2006_02614.twoParticleMultMinusLag` and
    `Papers.arxiv_2006_02614.twoParticleSoelvf_constraintStability_iff`
    (`ConformalTwoParticleHamiltonian.lean`).
- **Note V.B.3 (Eq. (141), lines 2799–2800)**: In $i_{\overline{\mathbf{X}}_L}\mathbf{d}\gamma^{[1]}$,
  the $\lambda/m$ bracket omits the radial scale factors $1/\lvert q_2\rvert$ and $1/\lvert q_1\rvert$
  on the two velocity terms.
  - Counterexample: `Papers.arxiv_2006_02614.fderiv_twoParticleConstraint_solvfBar_typo_counterexample`
    (`ConformalTwoParticleHamiltonian.lean`).
  - Sharp theorem: `Papers.arxiv_2006_02614.fderiv_twoParticleConstraint_solvfBar`
    (`ConformalTwoParticleHamiltonian.lean`).
- **Note V.B.4 (Eq. (142), lines 2808–2809)**: $\mathfrak{L}_{\mathbf{P}_{(-)}}\bm{\beta}$ is printed as
  the scalar $-(4\lambda/m)[1 - (\widehat{q}_1\cdot\widehat{q}_2)^2]$ rather than the 1-form
  $(4\lambda^2/m)[1 - (\widehat{q}_1\cdot\widehat{q}_2)^2]\left(\lvert q_1\rvert^{-1}\widehat{q}_1\cdot\mathbf{d}q_1 - \lvert q_2\rvert^{-1}\widehat{q}_2\cdot\mathbf{d}q_2\right)$.
  - Counterexample: `Papers.arxiv_2006_02614.lieDerivOneForm_twoParticleSymmMinus_typo_counterexample`
    (`ConformalTwoParticleHamiltonian.lean`).
  - Sharp theorem: `Papers.arxiv_2006_02614.lieDerivOneForm_twoParticleSymmMinus_beta`
    (`ConformalTwoParticleHamiltonian.lean`).
- **Note V.B.5 (line 2824)**: Printed $H_C = \lvert q_1\rvert^2 L_1^2/(2m) + \lvert q_2\rvert^2 L_2^2/(2m)$
  includes spurious $\lvert q_1\rvert^2, \lvert q_2\rvert^2$ factors; since $L_i$ already scales by
  $\lvert q_i\rvert$, the canonical Hamiltonian satisfying $H_C \circ \mathcal{L} = E_2$ is
  $H_C = (L_1^2 + L_2^2)/(2m)$.
  - Counterexample: `Papers.arxiv_2006_02614.twoParticleHamC_printed_counterexample`
    (`ConformalTwoParticlePassage.lean`).
  - Sharp theorem: `Papers.arxiv_2006_02614.twoParticleHamC_comp_linearLegendreMap`
    (`ConformalTwoParticlePassage.lean`).
- **Note V.B.6 (Eq. (145) and lines 2836–2862)**: (a) Printed $\mathfrak{P}_{(\pm)}$ writes unit vectors
  $\widehat{q}_1, \widehat{q}_2$ instead of $q_1, q_2$ in the position components; (b) printed
  $\bm{\pi}_{(-)}$ and $\gamma^{[0]}_{(-)}$ write
  $q_1\cdot p_1 - q_2\cdot p_2 + \lambda(\widehat{q}_1\cdot\widehat{q}_2)$ instead of
  $q_1\cdot p_1 - q_2\cdot p_2 + 2\lambda(\widehat{q}_1\cdot\widehat{q}_2)$.
  - Counterexample: `Papers.arxiv_2006_02614.twoParticlePrimaryConstraintMinus_and_projSymm_typo_counterexample`
    (`ConformalTwoParticlePassage.lean`).
  - Sharp theorems: `Papers.arxiv_2006_02614.image_linearLegendreMap_twoParticleLagrangian`,
    `Papers.arxiv_2006_02614.fderiv_linearLegendreMap_twoParticleSymmPlus`, and
    `Papers.arxiv_2006_02614.fderiv_linearLegendreMap_twoParticleSymmMinus`
    (`ConformalTwoParticlePassage.lean`).
- **Note V.B.7 (Eq. (146), lines 2866–2888)**: (a) $\mathcal{L}_*(\overline{\mathbf{X}}_L) = \mathfrak{X}_{H_C}$
  holds on $\mathcal{L}(\mathbb{P}_L)$ iff $\lambda\,\gamma^{[1]} = 0$; (b) even on $\gamma^{[1]} = 0$,
  the radial $\partial/\partial p_2$ numerator in line 2885 prints $L_2^2 + \lambda(\widehat{q}_2\cdot L_1)$
  instead of $L_2^2 - \lambda(\widehat{q}_2\cdot L_1)$.
  - Counterexample: `Papers.arxiv_2006_02614.twoParticleHamVecC_erratum_counterexample`
    (`ConformalTwoParticleTotalHam.lean`).
  - Sharp theorems: `Papers.arxiv_2006_02614.hamiltonianVectorField_twoParticleHamC`,
    `Papers.arxiv_2006_02614.fderiv_linearLegendreMap_twoParticleSolvfBar_sub_hamiltonianVectorField`,
    and `Papers.arxiv_2006_02614.hamiltonianVectorField_twoParticleHamC_eq_pushforward_iff`
    (`ConformalTwoParticlePassage.lean`).
- **Note V.B.8 (Eq. (147), lines 2895–2901)**: Printed $u^{(-)}$ writes
  $+\lambda(\widehat{q}_1\cdot\widehat{q}_2)(\widehat{q}_1\cdot L_2)$ in the numerator instead of
  $-(\lambda/m)(\widehat{q}_1\cdot\widehat{q}_2)(\widehat{q}_1\cdot L_2)$ (opposite sign and
  missing factor $1/m$).
  - Counterexample: `Papers.arxiv_2006_02614.twoParticleMultMinusHam_typo_counterexample`
    (`ConformalTwoParticleTotalHam.lean`).
  - Sharp theorems: `Papers.arxiv_2006_02614.twoParticleMultMinusHam_comp_linearLegendreMap` and
    `Papers.arxiv_2006_02614.poissonBracket_twoParticleConstraintHam_totalHamiltonian_eq_zero_iff`
    (`ConformalTwoParticleTotalHam.lean`).

### 10. Section V.C — Conformal and Time-Reparametrization Invariant Particle $S_3$ (Note V.C.1)

- **Note V.C.1 (Eq. (152), lines 2971–2974)**: Printed $\mathfrak{P}_{(2)}$ writes
  $(q/m)\, p\cdot \partial_q - (p^2/m)\,\widehat{\lvert q\rvert}\cdot \partial_p$, omitting the
  norm bars around $q$ in the first term and placing the unit-vector hat over $\lvert q\rvert$
  rather than $q$ in the second term. The exact pushforward
  $\mathcal{L}_*(\mathbf{U}^q_{(2)}) = (2 m \lvert q\rvert)^{-1} X_{\gamma^{[0]}_2}$ is
  $(\lvert q\rvert / m)\, p^\sharp \cdot \partial_q - (p^2 / m)\, \widehat{q}^\flat \cdot \partial_p$.
  - Counterexample: `Papers.arxiv_2006_02614.reparamProjVec₂_typo_counterexample`
    (`ConformalReparamHamiltonian.lean`).
  - Sharp theorems: `Papers.arxiv_2006_02614.reparamProjVec₂` and
    `Papers.arxiv_2006_02614.fderiv_linearLegendreMap_reparamHorizNull₂`
    (`ConformalReparamHamiltonian.lean`).
