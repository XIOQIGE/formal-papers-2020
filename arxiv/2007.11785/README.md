# Optimal management of harvested population at the edge of extinction (`arXiv:2007.11785v1`)

Lean 4 formalization of Mickaël D. Chekroun and Honghu Liu, *Optimal management of harvested
population at the edge of extinction* (`arXiv:2007.11785v1`).

## Formalization Notes

Documented statement discrepancies and formalization refinements between the compiled LaTeX
preprint `KPP_optimal_control_arXiv.tex` (`arXiv:2007.11785v1`) and the formalized theorems
under standard Lean axioms, together with compiling counterexamples on canonical objects
satisfying the paper's standing assumptions and the repaired formal statements.

---

### Note 1: Domain and Local Lipschitz Regularity of the Reaction Map `F` on `L²(Ω)`

- **Source location**: `arXiv:2007.11785v1`, Appendix B, Step 1, eq. (B.1)
  (`KPP_optimal_control_arXiv.tex`, lines 1324 and 1331).
- **Note**: Line 1324 defines $F : L^2(\Omega) \to L^2(\Omega)$ by
  $F(y) = -\nu(\cdot) y^2 - \delta \rho_\varepsilon(y)$ for all $y \in L^2(\Omega)$, and
  line 1331 asserts that $F : L^2(\Omega) \to L^2(\Omega)$ is locally Lipschitz in the sense
  of `(H3)`. However, squaring only maps $L^2(\Omega)$ into $L^1(\Omega)$, not $L^2(\Omega)$,
  so neither the untruncated map nor the modified reaction $-\nu y |y| - \delta \rho_\varepsilon(y)$
  is well-defined as an operator into $L^2(\Omega)$ on all of $L^2(\Omega)$.
- **Compiling counterexample**: In `Papers.arxiv_2007_11785.SpectralOperator`:
  - `erratum1Domain` ($\Omega = (0, 1) \subset \mathbb{R}^1$, verified smooth bounded connected
    via `isSmoothConnectedDomain_erratum1Domain`), `erratum1Sample` ($y(x) = x^{-1/3}$).
  - `erratum1_untruncated_kpphNonlin_not_memLp`: proves $y \in L^2((0, 1))$ while
    $-y^2 = -x^{-2/3} \notin L^2((0, 1))$ (since $y^4 = x^{-4/3}$ is non-integrable on $(0, 1)$).
  - `erratum1_untruncated_kpphReaction_not_memLp`: specialization to $\nu \equiv 1, \delta = 0$
    and any harvesting function $\rho$.
- **Formalization**: Define the globally $(2 M \nu_{\max} + |\delta| \mathrm{Lip}(\rho))$-Lipschitz
  $M$-truncated reaction `truncSq M s = s * min |s| M` and `kpphTruncNonlin : L²(Ω) → L²(Ω)`
  (`SpectralOperator.lean`, `isBallLipschitz_kpphTruncNonlin`), where $M$ is the uniform
  a priori $L^\infty$ bound established via Stampacchia truncation (`ControlledKPPH.lean`,
  `ae_ge_zero_of_controlled_trunc_kpph` and `ae_le_const_of_controlled_trunc_kpph`). Because
  any nonnegative controlled solution starting in $[0, M]$ stays in $[0, M]$ a.e.,
  `kpphTruncNonlin` agrees a.e. with both $-\nu y^2 - \delta\rho_\varepsilon(y)$
  (`kpphTruncNonlin_ae_eq_sq`) and $-\nu y|y| - \delta\rho_\varepsilon(y)$
  (`kpphTruncNonlin_ae_eq_mul_abs`) along all relevant trajectories, validating `(H3)` and
  `(H4)` without loss of generality for nonnegative bounded initial data.

---

### Note 2: Plateau Value and Continuity of the 1D Projected Harvesting Function `g_ε`

- **Source location**: `arXiv:2007.11785v1`, Section 4.3, eq. (4.6)
  (`KPP_optimal_control_arXiv.tex`, lines 867–874).
- **Note**: Eq. (4.6) (lines 867–872) writes the projected 1D harvesting term as
  $$g_\varepsilon(X) = \begin{cases} 1, & \text{if } X \ge \varepsilon / \min e_1, \\ \langle \rho_\varepsilon(X e_1), e_1 \rangle, & \text{if } X < \varepsilon / \min e_1, \end{cases}$$
  and lines 873–874 assert that $g_\varepsilon$ satisfies eq. (2.2) (in
  particular, $C^1$ regularity). For $X \ge \varepsilon / \min e_1$, however, $X e_1 \ge \varepsilon$
  everywhere on $\Omega$, so $\rho_\varepsilon(X e_1) \equiv 1$ and the inner product is
  $\langle \rho_\varepsilon(X e_1), e_1 \rangle = \int_\Omega e_1$. Whenever $\|e_1\|_{L^2(\Omega)} = 1$,
  Cauchy–Schwarz gives $\int_\Omega e_1 \le |\Omega|^{1/2}$; on a unit-volume domain $|\Omega| = 1$
  with non-constant $e_1$, strict inequality $\int_\Omega e_1 < 1$ holds
  (`integral_lt_one_of_sq_integral_eq_one`), creating a jump discontinuity at $X = \varepsilon / \min e_1$.
- **Compiling counterexample**: In `Papers.arxiv_2007_11785.ReducedSystem`:
  - `paperReducedHarvestFunc` captures the piecewise definition from eq. (4.6).
  - `erratum2_paperReducedHarvestFunc_not_continuous_of_lt_one`: proves discontinuity whenever
    $\int_\Omega e_1 < 1$.
  - `erratum2_paperReducedHarvestFunc_not_continuous` and
    `erratum2_paperReducedHarvestFunc_not_isHarvestingFunc`: instantiate $\Omega = (0, 1) \subset \mathbb{R}^1$
    (`unitIntervalOpen`) and the smooth positive $L^2$-normalized non-constant mode
    `erratum2WitnessMode` $e_1(x) = \sqrt{3/7}(1 + x)$ (`integral_sq_erratum2WitnessMode`,
    `integral_erratum2WitnessMode_lt_one`), showing discontinuity at $X = \varepsilon / \sqrt{3/7}$
    and violation of `IsHarvestingFunc` for every $\varepsilon > 0$ and every `IsHarvestingFunc ε ρ`.
- **Formalization**: Define `reducedHarvestFunc Ω ρ e₁ X = ∫ x in Ω, ρ (X * e₁ x) * e₁ x`
  unconditionally across all $X \in \mathbb{R}$ (`ReducedSystem.lean`), prove it is $C^1$
  (`contDiff_reducedHarvestFunc`), show it plateaus at $\int_\Omega e_1$ for
  $X \ge \varepsilon / e_{1,\min}$ (`reducedHarvestFunc_eq_integral_of_ge`), and prove that
  normalizing by $(\int_\Omega e_1)^{-1}$ restores `IsHarvestingFunc (ε / e₁Min)`
  (`isHarvestingFunc_normalized_reducedHarvestFunc`).

---

### Note 3: Sign and Missing Costate Factor in the 1D Costate ODE (4.7)

- **Source location**: `arXiv:2007.11785v1`, Section 4.3, eq. (4.7)
  (`KPP_optimal_control_arXiv.tex`, line 887).
- **Note**: Eq. (4.7) (line 887) prints the 1D PMP costate ODE as
  $$\frac{\mathrm{d} z^*}{\mathrm{d} t} = -(X^* - \langle p_{\delta'}, e_1\rangle) - z^*(a - 2bX^*) - \delta k_\varepsilon(X^*).$$
  Specializing the general Galerkin costate field in eq. (3.21) (line 672) to $N = 1$
  (with $a = -\lambda_1$, $b = -B_{11}^1$, and $k_\varepsilon(X) = \langle \rho'_\varepsilon(X e_1) e_1, e_1 \rangle$
  as in eq. (4.8)) actually yields
  $$\frac{\mathrm{d} z^*}{\mathrm{d} t} = -(X^* - \langle p_{\delta'}, e_1\rangle) - z^*(a - 2bX^*) + \delta z^* k_\varepsilon(X^*),$$
  so the printed harvesting term $-\delta k_\varepsilon(X^*)$ inverts the sign and omits the
  costate factor $z^*$. The exact discrepancy is $\delta (z + 1) k_\varepsilon(X)$
  (`reducedCostateField_sub_paperReducedCostateField`), which vanishes only at $z = -1$ (for
  $\delta > 0$, $k_\varepsilon(X) > 0$) and in particular fails at the terminal condition
  $z^*(T) = 0$.
- **Compiling counterexample**: In `Papers.arxiv_2007_11785.ReducedSystem`:
  - `paperReducedCostateField`: the formula printed in eq. (4.7).
  - `erratum3_paperReducedCostateField_ne_galerkinCostateField`: proves on $\Omega = (0, 1)$,
    $e_1 \equiv 1$, $\rho = \texttt{sinHarvestFunc }\varepsilon$ ($\varepsilon > 0$), $\delta > 0$,
    $X = \varepsilon / 2$ that `paperReducedCostateField` disagrees with `galerkinCostateField` for
    $N = 1$ at every $z \neq -1$ (including $z = 0$).
  - `erratum3_paperReducedCostateField_sub_at_one`: proves the difference equals
    $2 \delta k_\varepsilon(\varepsilon / 2) = \delta \pi / \varepsilon > 0$ at $z = 1$.
- **Formalization**: Define `reducedCostateField` with the exact $+\delta z k_\varepsilon(X)$ term, prove
  `galerkinCostateField_one_eq_reduced`, and derive the repaired 1D PMP BVP
  `reduced_pmp_bvp_necessity` directly from `galerkin_pmp_necessity`.

---

### Note 4: Sufficiency of PMP Extremality for Optimality in Remark 3.1

- **Source location**: `arXiv:2007.11785v1`, Section 3.2, Remark 3.1 (`KPP_optimal_control_arXiv.tex`,
  lines 650–657).
- **Note**: Remark 3.1 asserts that because the Galerkin cost $J_N$ in eq. (3.9) is quadratic in
  $\boldsymbol{\Gamma}$ and the Galerkin ODE in eq. (3.6) is linear in $\boldsymbol{\Gamma}$,
  every PMP extremal $(\boldsymbol{\xi}^*, \boldsymbol{z}^*, \boldsymbol{\Gamma}^*)$ solving
  eq. (3.18) is automatically the unique optimal control of eq. (3.12). However, the nonlinear
  state drift $f_i(\boldsymbol{\xi}, \boldsymbol{\Gamma})$ is non-convex in $\boldsymbol{\xi}$
  (and neither Mangasarian-type nor Arrow-type convexity holds in
  $(\boldsymbol{\xi}, \boldsymbol{\Gamma})$), so a PMP extremal satisfying eqs. (3.18), (3.27),
  and (3.28) can be trapped in a local regime and fail global optimality.
- **Compiling counterexample**: In `Papers.arxiv_2007_11785.GalerkinPMPErratum`
  (`erratum4_pmp_extremal_not_optimal`):
  - Constructs a genuine $N = K = 1$ KPPH Galerkin model on $\Omega = (0, 1) \subset \mathbb{R}^1$
    (`erratum4Domain`) with $\mu \equiv 850$, $\nu \equiv 17/2$, $\delta = 100$,
    $\rho = \texttt{sinHarvestFunc }(1/10)$ (`IsHarvestingFunc`), normalized constant Neumann
    eigenpair $e_0 \equiv 1$ (`erratum4EigW1p`, $\lambda_0 = -850$), $B_{000} = -17/2$,
    $\mathcal{M} = [[1]]$, significant steady-state target $p_0 \equiv 100$ (`erratum4TargetW1p`,
    $P = [100]$), $\xi_0 = [1/20]$, $\kappa = 1$, $C = [70] \le \delta_1$, and $[\tau, T] = [0, 2]$.
  - Using a Banach contraction fixed point on $C([0, 2], [0, 1])$, constructs a continuous
    classical PMP extremal $(\xi^*, z^*, \Gamma^*)$ satisfying eqs. (3.18), (3.27), and (3.28)
    everywhere on $(0, 2)$ and $[0, 2]$ with $\xi^*(t) \in [1/40, 3/40]$ and cost
    $J_1(\xi^*, \Gamma^*) \ge 9985$.
  - Exhibits the admissible constant control $\Gamma_{\mathrm{alt}} \equiv [70]$, whose
    trajectory $\xi_{\mathrm{alt}}(t)$ enters $[95, 100]$ on $[1/4, 2]$ and achieves strictly
    lower cost $J_1(\xi_{\mathrm{alt}}, \Gamma_{\mathrm{alt}}) \le 6172 < 9985 \le J_1(\xi^*, \Gamma^*)$.
- **Formalization**: In `GalerkinPMP.lean`, `galerkin_pmp_necessity` and
  `galerkin_pmp_necessity_continuous` formalize the true content of Section 3.2—the Pontryagin
  Maximum Principle as a **necessary** optimality condition characterizing optimal triples
  $(\boldsymbol{\xi}^*, \boldsymbol{z}^*, \boldsymbol{\Gamma}^*)$ via eqs. (3.18), (3.27), and
  (3.28)—without asserting the converse claimed in Remark 3.1.

---

### Note 5: Regularity Hypotheses for Uniform Convergence and Extinction Time (Theorem 2.1(v)–(vi) and Section 2.3)

- **Source location**: `arXiv:2007.11785v1`, Section 2.2 (Theorem 2.1(v)–(vi)) and Section 2.3
  (eqs. (2.10)–(2.11)).
- **Formalization**: In `Asymptotics.lean`, almost-everywhere time-monotonicity
  (`weakParabolicKPPH_antitone_from_p0`), strong $L^2(\Omega)$ convergence to the maximal
  stationary solution $p_\delta$ (`tendsto_L2_maximalStationaryKPPH_from_p0`), and existence of
  the warning time $\tau > 0$ satisfying $\int_\Omega y(\tau, x)\,\mathrm{d}x = P_c$
  (`exists_warningTime`) are proved unconditionally for bounded nonnegative global weak $H^1(\Omega)$
  solutions. Upgrading $L^2(\Omega)$ convergence to uniform convergence on compact $\overline{\Omega}$
  (`tendsto_uniform_maximalStationaryKPPH_from_p0`, and the uniform-convergence clauses of
  `thm_RC07_population_resilience` and `thm_RC07_population_extinction`) and the pointwise-maximum
  extinction-time characterization (`exists_extinctionTime`, `warningTime_lt_extinctionTime`) take
  explicit continuous-representative (`yCont`, `pCont`, `hyJoint`) and spatial equicontinuity
  (`hyEqui`) hypotheses on $\overline{\Omega}$, rather than invoking classical parabolic Schauder
  regularity to construct $C(\overline{\Omega})$ representatives automatically.

---

### Note 6: Truncated Galerkin Reaction, Growth Condition (A.14), and Horizon Limit in Theorem 3.1 and Remark 2.1

- **Source location**: `arXiv:2007.11785v1`, Section 2.3 (Remark 2.1), Section 3.1 (Theorem 3.1,
  eqs. (3.6), (3.13)–(3.15)), and Appendix A (Theorem A.1, eq. (A.14)).
- **Formalization**: In `KPPHConvergence.lean` (`thm_cve_KPP`) and `OptimalControlExistence.lean`
  (`exists_optimalControl_kpph`), the infinite-dimensional state map `y_sol` solves the exact
  untruncated controlled weak KPPH PDE (B.8) on the invariant box $[0, M]$ (`IsControlledWeakKPPH`),
  whereas the finite-dimensional Galerkin approximation `yN_sol` evolves under the $M$-truncated
  nonlinearity `kpphTruncNonlin` ($F_M$, from Note 1) rather than the untruncated quadratic ODE
  (3.6) (which need not preserve $[0, M]$ for finite $N$). In `thm_cve_KPP`, the control error
  estimate corresponding to eq. (3.13) makes explicit the local quadratic growth condition (A.14)
  (`σ > 0`, neighborhood `W ⊆ U_ad`, and `uNStar N ∈ W`) invoked via Appendix A, and uses the
  horizon lower limit $\int_\tau^T$ (consistent with eqs. (2.12), (2.19), and (3.12)) rather than
  the printed $\int_0^T$ in eq. (3.13).

---

### Note 7: Lower-Bound Guard in the Unconstrained Feedback Formula (Remark 3.2)

- **Source location**: `arXiv:2007.11785v1`, Section 3.2, Remark 3.2, eqs. (3.30)–(3.31).
- **Formalization**: In `GalerkinSystem.lean` (`galerkinControlLaw_eq_unconstrained`), equivalence
  between the box-constrained feedback law (3.27) and the unconstrained formula
  $-(1/\kappa)\mathcal{M}\boldsymbol{z}$ of eq. (3.31) requires
  $0 \le -(\mathcal{M}\boldsymbol{z})_j \le \kappa C_j$ for all $j$, making explicit the
  nonnegativity guard $0 \le -(\mathcal{M}\boldsymbol{z})_j$ alongside the upper bound
  $-(\mathcal{M}\boldsymbol{z})_j \le \kappa C_j$ (large $C_j$) discussed in Remark 3.2.

---

### Note 8: Explicit Small-$\varepsilon$ Bound and Principal Eigenfunction Normalization (Theorem 2.1)

- **Source location**: `arXiv:2007.11785v1`, Section 2.2, eqs. (2.3)–(2.5) and Theorem 2.1.
- **Formalization**: In `HarvestThresholds.lean` (`exists_significant_of_le_thresholdDelta1`,
  `exists_critical_harvest_threshold`) and `Asymptotics.lean`, the qualitative "sufficiently small
  $\varepsilon > 0$" assumption of Theorem 2.1 is expressed via the explicit sufficient condition
  $\varepsilon / \varphi_{1,\min} \le -\lambda_1 \varphi_{1,\min} / (\nu_{\max}(1 + \varphi_{1,\min}))$
  (`hεSmall`), and the principal Neumann eigenfunction $\varphi_1$ is supplied with its Krein–Rutman
  positivity and normalization bounds $0 < \varphi_{1,\min} \le \varphi_1 \le 1$ a.e. on $\Omega$
  (`hφlo`, `hφhi`, matching eqs. (2.4)–(2.5)).

## Source & Attribution

- **Title**: *Optimal management of harvested population at the edge of extinction*
- **Author(s)**: Mickaël D. Chekroun, Honghu Liu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2007.11785v1 (`arXiv:2007.11785v1`); arXiv math.OC (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, remarks, and counterexamples in
this formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero external axioms and zero `sorry`s.

- **Formalized mathematical content**:
  - Weak elliptic steady-state theory, critical harvesting thresholds $\delta_1 \le \delta^* \le \delta_2$,
    Stampacchia–Grönwall parabolic comparison, global well-posedness, asymptotic resilience vs.
    extinction convergence, and warning/extinction time ordering $\tau < T$ (Sections 2.1–2.3,
    Theorem 2.1).
  - Piecewise-constant spatial control bases on habitat subdomains, reserve-management
    constraints, and uniform subdomain control bounds (Sections 2.3–2.4, 4.2).
  - Spectral Neumann semigroup operator $L = D\Delta_N + M_\mu$, shifted compact symmetric
    resolvent, orthonormal eigenbasis, admissible control sets, $M$-truncated reaction $F_M$,
    Stampacchia invariant box $[0, M]$, uniform-in-control $L^2$ energy estimates, weak-to-mild
    equivalence, and abstract Galerkin convergence verification for `(H0)`–`(H4)` and `(C1)`
    (Section 3.1, Theorem 3.1, Appendices A–B).
  - Weak sequential compactness of admissible controls, Galerkin and KPPH optimal control
    existence (Section 2.3 Remark 2.1 and Section 3.1), and Pontryagin Maximum Principle (PMP)
    necessity and box-constrained / unconstrained feedback laws (Section 3.2, Remark 3.2).
  - One-dimensional ($N = 1$) reduced Galerkin model, projected harvesting function
    $g_\varepsilon$, 1D PMP BVP, phase-line separatrix dichotomy, critical safe reserve fraction
    $\underline{\alpha}$, and constraint saturation threshold $\overline{\alpha}$ (Sections 4.3
    and 4.5).
  - Explicit intended-domain non-vacuity witnesses on $\Omega = (0, 1) \subset \mathbb{R}$ for
    the Case I habitat setup (Section 4.1) and compiling counterexamples plus repairs for four
    statement discrepancies in the preprint (see `## Formalization Notes`).
- **Non-theorem numerical experiments**: Sections 4.1, 4.2, 4.4, and 4.5 also report finite-element/finite-difference
  numerical simulations (`pdepe` and finite-difference eigenvalue grids in Figures 1–6 and
  Tables 1–5) for specific parameter values; those numerical tables and simulation plots are
  empirical experiments rather than formalizable mathematical theorems, while the analytical
  formulas and qualitative statements surrounding them (eqs. (4.4), (4.10), (4.11), and
  $\overline{\alpha}$) are formalized in Lean.

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2007_11785` across the 16 modules under
`Papers/arxiv_2007_11785/`.

| Module | Paper Section / Equations | Key Declarations |
|:--- |:--- |:--- |
| `Defs` | Sec. 2.1–2.4, 3.1 (eqs. (2.1)–(2.3), (2.6)–(2.8), (2.10), (2.12), (2.14)–(2.18), (2.20), (2.22), (2.24), (3.9), (3.11), (4.2)) | `IsHarvestingFunc`, `sinHarvestFunc`, `thresholdDelta1`, `thresholdDelta2`, `IsSignificantOn`, `IsRemnantOn`, `IsWeakStationaryKPPH`, `IsWeakEigenpairKPPH`, `controlBasisLp`, `admissibleValueSet`, `admissibleControls`, `admissibleCoeffControls`, `kpphCost`, `galerkinCoordCost`, `efficiencyRatio`, `populationRatio` |
| `SteadyStates` | Sec. 2.2 (Theorem 2.1, eq. (2.9)) | `IsWeakKPPHSubsolution`, `IsWeakKPPHSupersolution`, `exists_maximal_weakStationaryKPPH_between`, `exists_unique_maximal_weakStationaryKPPH`, `maximalStationaryKPPH_antitone` |
| `HarvestThresholds` | Sec. 2.2, 2.4, 4.2 (Theorem 2.1(i)–(iv), eqs. (2.25)–(2.26), (4.4)) | `exists_significant_of_le_thresholdDelta1`, `isRemnantOn_of_gt_thresholdDelta2`, `significantHarvestSet`, `exists_critical_harvest_threshold`, `reserveControlConstraint_iff`, `reserveConst_eq_of_uniform_subdomains` |
| `ParabolicKPPH` | Sec. 2.2 (eq. (2.1), Theorem 2.1(v)–(vi)) | `IsWeakParabolicKPPH`, `IsGlobalWeakParabolicKPPH`, `parabolic_comparison_kpph`, `existsUnique_global_weakParabolicKPPH`, `weakParabolicKPPH_antitone_from_p0` |
| `Asymptotics` | Sec. 2.2–2.3 (Theorem 2.1(v)–(vi), eqs. (2.10)–(2.11)) | `thm_RC07_population_resilience`, `thm_RC07_population_extinction`, `exists_warningTime`, `exists_extinctionTime`, `warningTime_lt_extinctionTime` |
| `SpectralOperator` | App. B Steps 1–2 (eqs. (B.1), (B.3), (H0)–(H3)) | `kpphLinearOp`, `exists_kpphSemigroup`, `kpphShiftedResolvent`, `exists_kpphEigenbasis`, `isBallLipschitz_kpphControlOp`, `erratum1_untruncated_kpphNonlin_not_memLp`, `kpphTruncNonlin`, `isBallLipschitz_kpphTruncNonlin` |
| `ControlledKPPH` | App. B Step 3 (eqs. (B.5)–(B.10), (B.15), (H4) PDE) | `w1pNegPart`, `stampacchia_negPart_energy_identity`, `IsControlledWeakKPPH`, `existsUnique_controlled_weakKPPH`, `kpphStateEnergyBound`, `norm_controlled_weakKPPH_le` |
| `ControlledGalerkin` | App. B Step 3 (eqs. (A.3), (A.9), (B.18), (H4) Galerkin) | `isAbstractMildSolution_of_controlled_weakKPPH`, `kpphGalerkinField`, `kpphGalerkinSol`, `isGalerkinMildSolution_of_galerkinODE`, `kpphGalerkinEnergyBound`, `existsUnique_kpph_mild_and_galerkin_uniform_bound` |
| `KPPHConvergence` | Sec. 3.1, 4.1, App. A–B (Theorem 3.1, eqs. (3.13)–(3.15), (A.12)) | `kpphTrackingLoss`, `kpphCost_eq_abstractControlCost_shift`, `existsUnique_kpph_on_Icc`, `thm_cve_KPP_uniform_state_conv`, `thm_cve_KPP_optimalValue_tendsto`, `thm_cve_KPP_control_error_estimate`, `thm_cve_KPP`, `witness_thm_RC07_unitInterval`, `witness_thm_cve_KPP_unitInterval` |
| `GalerkinSystem` | Sec. 3.1–3.2 (eqs. (3.4)–(3.6), (3.16), (3.21), (3.27), Remark 3.2) | `galerkinCubicTensor`, `galerkinControlMatrix`, `galerkinField`, `galerkinCostateField`, `galerkinHamiltonian`, `galerkinControlLaw`, `isMinOn_galerkinHamiltonian_iff_controlLaw`, `galerkinControlLaw_eq_unconstrained` |
| `GalerkinPMP` | Sec. 3.2 (eqs. (3.18), (3.22), (3.28)) | `galerkin_pmp_necessity`, `galerkin_pmp_necessity_continuous` |
| `GalerkinPMPErratum` | Sec. 3.2 (Remark 3.1) | `erratum4Domain`, `erratum4EigW1p`, `erratum4TargetW1p`, `erratum4_pmp_extremal_not_optimal` |
| `OptimalControlCompactness` | Sec. 2.3, 3.1 (eqs. (2.18), (3.11)–(3.12), Remark 2.1) | `exists_admissibleCoeffControls_ae_eq_controlSynthesisMap`, `exists_weak_subseq_admissibleCoeffControls`, `exists_min_kpphCost_of_weak_to_strong` |
| `GalerkinExistence` | Sec. 3.1 (eqs. (3.7), (3.9), (3.12)) | `mem_galerkinSubspace_of_isGalerkinMildSolution`, `tendsto_uniform_galerkin_of_weak_tendsto`, `kpphCost_eq_kpphCost_galerkinProj_add`, `exists_optimalControl_galerkin` |
| `OptimalControlExistence` | Sec. 2.3, 3.1 (Remark 2.1, eqs. (2.19), (3.12)) | `isAbstractMildSolution_congr_control_ae`, `tendsto_uniform_kpphMild_of_weak_tendsto`, `exists_optimalControl_kpph_of_solutionMap`, `exists_optimalControl_kpph` |
| `ReducedSystem` | Sec. 4.3, 4.5 (eqs. (4.4)–(4.8), (4.10)–(4.11)) | `reducedHarvestFunc`, `reducedHarvestDeriv`, `reducedGalerkinField`, `reducedCostateField`, `reduced_pmp_bvp_necessity`, `erratum2_paperReducedHarvestFunc_not_continuous`, `erratum3_paperReducedCostateField_ne_galerkinCostateField`, `reduced_kpph_separatrix_dichotomy`, `criticalSafeAlpha`, `galerkinControlLaw_saturates_of_alpha_ge` |
