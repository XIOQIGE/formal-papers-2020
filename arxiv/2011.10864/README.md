# A Hamiltonian Description of Finite-Time Singularity in Euler's Fluid Equations

Lean 4 formalization of Philip J. Morrison and Yoshifumi Kimura, *"A Hamiltonian description of finite-time singularity in Euler's fluid equations"*, `arXiv:2011.10864v2` (`EulerSingularityArXiv_V2.tex`).

## Source & Attribution

- **Title**: *A Hamiltonian description of finite-time singularity in Euler's fluid equations*
- **Author(s)**: Philip J. Morrison, Yoshifumi Kimura
- **Copyright**: Copyright © 2020 Philip J. Morrison, Yoshifumi Kimura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.10864 (`arXiv:2011.10864v2`); arXiv physics.flu-dyn (2020, updated 2023-07-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, invariant, noncanonical Poisson bracket verification, reduction to quadrature, exact Leray finite-time singularity solution (`C₀ = 0` and `C₀ ≠ 0`), near-origin ODE analysis, and appendix calculation in Sections 2–4 and Appendices A–C of `arXiv:2011.10864v2` is formalized inside `namespace Papers.arxiv_2011_10864` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no imported megatheorems. Seven compiled formula discrepancies in `arXiv:2011.10864v2` are accompanied by explicit counterexample and repair theorems documented in [Formalization Notes](#formalization-notes). Section 5 is a prose summary of Sections 2–4.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2011_10864/Model.lean`](Papers/arxiv_2011_10864/Model.lean) | Section 2 & Section 3.2: physical constants, admissibility constraints, viscous/inviscid MK ODEs, smooth vector field, conserved Hamiltonian `H` |
| [`Papers/arxiv_2011_10864/HamiltonianBracket.lean`](Papers/arxiv_2011_10864/HamiltonianBracket.lean) | Sections 3.2–3.3 & Section 4.1: 3D cross-product bracket, `erf`/`erfi`/incomplete-gamma/Kummer coefficient `A(x)`, one-parameter `c₀` family, Casimir `C`, monotonicity/range bounds, `K[x]`, and Eq. (62) numerical bounds |
| [`Papers/arxiv_2011_10864/QuadratureAndLeray.lean`](Papers/arxiv_2011_10864/QuadratureAndLeray.lean) | Sections 4.2–4.4: general scalar quadrature Eqs. (69)–(70), exact zero-Hamiltonian Leray solutions (`C₀ = 0` and `C₀ ≠ 0`), near-origin `u = δ²/2` ODE uniqueness, equilibrium, and asymptotic Leray scaling |
| [`Papers/arxiv_2011_10864/AppendicesAndErrata.lean`](Papers/arxiv_2011_10864/AppendicesAndErrata.lean) | Appendices A–C and compiled errata: `κ = 0` non-Hamiltonian spectrum, reduced Leray 2D Hamiltonian and canonical `(q, p)` coordinates, `κ`-clock quadratures, and all seven counterexamples and repairs |

Supporting paper-independent mathematical machinery added alongside this formalization:
- `PaperLib.Analysis.SpecialFunctions.ErfKummer`: identities linking `TauCeti.Real.erf`, `Complex.erf`, `Real.erfi`, `Complex.erfi`, `TauCeti.lowerIncompleteGamma (1 / 2)`, Kummer's `₁F₁(1/2; 3/2; ·)`, and the regularized Gaussian error factor `Real.gaussianErfFactor` / `Complex.gaussianErfFactor`.
- `PaperLib.Geometry.Manifold.PoissonManifold.ThreeDimBracket`: directional derivations on open subsets of normed spaces, 3D cross-product Poisson brackets `V · (∇f × ∇g)`, Schouten–Jacobiator `V · curl V`, rank-`0`/rank-`2` characteristic distributions, and general 2D Poisson brackets `twoDimBracket`.

## Source-to-Lean Correspondence

### Section 2: The Moffatt–Kimura System
- **Constants & core parameter (Eq. (5))**: `c₁`, `c₂`, `gaussianBeta₁`, `c₁_pos`, `c₂_pos`, `two_mul_c₁_div_c₂`, `c₂_sq_div_two_mul_c₁`.
- **Admissibility & auxiliary thresholds (Eqs. (4), (10)–(12))**: `mkRatio`, `mkLambda`, `mkCriticalX`, `mkCriticalX_pos`, `mkAdmissible`, `mkPhaseOpen`, `mkLambda_pos_log`, `mkLambda_gt_of_lt`, `mkLambda_eq_half_iff`, `gaussianCriticalX_bounds`.
- **Viscous & inviscid ODEs (Eqs. (1)–(3), (6)–(9))**: `IsViscousMKSolution`, `IsMKSolution`, `isViscousMKSolution_zero_iff`, `IsMKSolution.hasDerivWithinAt_ratio`, `mkVectorField`.

### Section 3: Hamiltonian Structure
- **General 3D Poisson tensor & Jacobi/Casimir conditions (Eqs. (18)–(20))**: proved generally via `EuclideanSpace.crossBracketMatrix`, `EuclideanSpace.crossBracket`, `EuclideanSpace.isPoissonBracket_crossBracket_iff`, `EuclideanSpace.mem_poissonCenter_crossBracket_iff`.
- **Hamiltonian & level sets (Eqs. (21)–(23))**: `mkHamiltonian`, `mkHamiltonianSmooth`, `mkHamiltonian_eq_iff`, `mkHamiltonian_gt_crit`, `IsMKSolution.hasDerivWithinAt_mkHamiltonian`, `IsMKSolution.mkHamiltonian_eq_const`, `opensGrad_mkHamiltonianSmooth`.
- **Jacobi calculation & explicit coefficient `A(x)` (Eqs. (24)–(48))**: `mkGeneralV`, `crossBracketMatrix_mulVec_mkHamiltonian_grad`, `mkGeneralVSmooth`, `mkJacobi2_eq`, `mkAnsatzV₂Smooth`, `mkJacobi_ansatz_eq`, `mkPoissonCoeffA`, `contDiffOn_mkPoissonCoeffA`, `hasDerivAt_mkPoissonCoeffA`, `ode_mkPoissonCoeffA`, `mkPoissonCoeffA_eq_erf_of_gt`, `mkPoissonCoeffA_eq_lowerIncompleteGamma_of_gt`, `mkPoissonCoeffA_eq_confluentHypergeometric`, `mkPoissonCoeffA_eq_erfi_of_lt`, `mkPoissonCoeffAWithConst`, `ode_mkPoissonCoeffAWithConst`, `tendsto_mkPoissonCoeffAWithConst_iff`, `exists_continuousOn_mkPoissonCoeffAWithConst_iff`.
- **MK Poisson bracket (Eq. (35))**: `mkPoissonV`, `mkPoissonBracket`, `isPoissonBracket_mkPoissonBracket`, `mkPoissonBracket_coord_mkHamiltonianSmooth`, `neg_hamiltonianVectorField_mkHamiltonianSmooth`, `hamiltonianVectorField_neg_mkHamiltonianSmooth`, `finrank_characteristicDist_mkPoissonBracket`.
- **Casimir invariant & permissible range (Eqs. (49)–(59))**: `mkCasimirLambda`, `contDiffOn_mkCasimirLambda`, `hasDerivAt_mkCasimirLambda`, `mkCasimirLambda_eq_erf`, `mkCasimirLambda_eq_erfi`, `mkCasimir`, `mkCasimirSmooth`, `opensGrad_mkCasimirSmooth`, `mkCasimir_eq_erf`, `mkCasimirSmooth_mem_poissonCenter`, `IsMKSolution.hasDerivWithinAt_mkCasimir`, `IsMKSolution.mkCasimir_eq_const`, `strictAntiOn_mkPoissonCoeffA_div_c₁`, `strictAntiOn_mkCasimirLambda_div_c₁`, `mkF`, `mkF_eq_erf`, `strictMonoOn_mkF`, `mkF_pos_of_nonneg`, `mkCasimir_range_eq_neg_mkF` (repaired), `mkCasimir_lt_half_c₂_mul_kappa`.

### Section 4: Geometrical Solution, Quadrature, and Analysis
- **Geometrical intersection, frozen `κ`, Eq. (62) initial condition, and `K[x]` (Eqs. (60)–(64))**: `mkHamiltonian_levelSet_curve`, `mkHamiltonian_levelSet_tendsto_criticalX`, `IsFrozenKappaMKSolution`, `IsFrozenKappaMKSolution.hasDerivWithinAt_mkHamiltonian`, `IsFrozenKappaMKSolution.mkHamiltonian_eq_const`, `sic_admissible`, `sic_mkHamiltonian_bounds`, `sic_mkCasimir_bounds`, `mkK`, `mkK_eq_gaussianErfFactor`, `mkK_relation`, `tendsto_mkK_nhdsGT_criticalX`, `one_div_eq_sqrt_mkHamiltonian_div` (repaired), `mkCasimirLambdaWithConst`, `mkCasimirWithConst`, `mkCasimirWithConst_eq_sub`, `IsMKSolution.mkCasimirWithConst_eq_const`.
- **Reduction to quadrature (Eqs. (65)–(70))**: `mkCasimir_eq_erf_of_hamiltonian`, `mkCasimir_on_level_set`, `mkCasimir_on_level_set_erf`, `mkCasimir_on_level_set_complex`, `mkQuadDenom`, `mkQuadIntegrand`, `IsMKSolution.hasDerivWithinAt_delta_reduced`, `IsMKSolution.quadrature_eq`, `mkBlowupTimeGeneral`, `intervalIntegrable_mkQuadIntegrand`, `intervalIntegrable_mkQuadIntegrand_of_nonneg`, `IsMKSolution.tendsto_eq_mkBlowupTimeGeneral`, `mkLowerInequality_persists`.
- **Zero-Hamiltonian reduction & exact Leray solutions (Eqs. (71)–(90))**:
  - Reduction: `mkHamiltonian_eq_zero_iff`, `mkLambda_eq_half_of_mkHamiltonian_eq_zero`, `mkCasimir_of_mkHamiltonian_eq_zero`, `isMKSolution_zero_hamiltonian_iff`.
  - `H₀ = 0, C₀ = 0`: `lerayZeroTInf`, `lerayZeroKappa`, `lerayZeroS`, `lerayZeroDelta`, `lerayZeroS_mul_lerayZeroKappa`, `lerayZeroKappa_t₀`, `lerayZeroS_t₀`, `lerayZeroDelta_t₀`, `isMKSolution_lerayZero`, `mkHamiltonian_lerayZero`, `mkCasimir_lerayZero`, `mkAdmissible_lerayZero`, `not_mkAdmissible_lerayZero_pi_div_four`, `tendsto_lerayZeroKappa_atTop`, `tendsto_lerayZeroS_zero`, `tendsto_lerayZeroDelta_zero`.
  - `H₀ = 0, C₀ ≠ 0`: `mkLogKernel`, `hasDerivAt_mkLogKernel`, `mkLogKernel_pos`, `strictAntiOn_mkLogKernel`, `exists_mkLogKernel_eq`, `mkLogKernelInv`, `strictAntiOn_mkLogKernelInv`, `continuousOn_mkLogKernelInv`, `hasDerivAt_mkLogKernelInv`, `tendsto_mkLogKernelInv_atTop`, `lerayNonzeroTInf`, `lerayNonzeroTInf_eq_of_mkCasimir`, `lerayNonzeroKappa`, `lerayNonzeroS`, `lerayNonzeroDelta`, `mkLogKernel_lerayNonzeroKappa`, `lerayNonzero_t₀`, `isMKSolution_lerayNonzero`, `mkAdmissible_lerayNonzero`, `tendsto_lerayNonzeroKappa_atTop`, `tendsto_lerayNonzeroKappa_mul_s` (repaired), `tendsto_lerayNonzeroKappa_mul_s_sin` (repaired), `tendsto_lerayNonzeroKappa_inv_div_sqrt`, `tendsto_lerayNonzeroS_div_sqrt`, `tendsto_lerayNonzeroDelta_div_sqrt`.
- **Near-origin analysis (Eqs. (94)–(103))**: `hasDerivAt_erf_id_add_exp`, `mkSmallF`, `mkSmallG`, `mkSmallF_eq_erf`, `contDiff_mkSmallF`, `contDiff_mkSmallG`, `IsMKSolution.hasDerivWithinAt_half_delta_sq`, `mkSmallF_pos_of_lt`, `strictAntiOn_mkSmallF`, `hasDerivWithinAt_sqrt_diff_sq` (repaired), `nearOrigin_eq_of_coincide`, `mkNearOriginPhi`, `hasDerivAt_mkNearOriginPhi`, `nearOrigin_quadrature_eq`, `exists_nearOrigin_equilibrium_iff` (repaired), `nearOrigin_equilibrium_sqrt_eq` (repaired), `nearOrigin_leray_asymptotic`, `delta_leray_asymptotic`, `IsMKSolution.tendsto_delta_div_leray`.

### Appendices A–C
- **Appendix A (Eqs. (A1)–(A3))**: `mkPoissonV_eq_zero_of_kappa_zero`, `characteristicDist_mkPoissonBracket_kappa_zero`, `finrank_characteristicDist_mkPoissonBracket_kappa_ne_zero`, `mkVectorField_eq_zero_of_kappa_zero`, `mkVectorField_eq_zero_iff`, `mkRawVectorField`, `mkJacobianMatrix`, `hasFDerivAt_mkRawVectorField_kappa_zero`, `toMatrix_fderiv_mkRawVectorField`, `charpoly_mkJacobianMatrix`, `isRoot_charpoly_mkJacobianMatrix_iff`, `mkJacobianDiagP`, `mkJacobianMatrix_diagonalize`, `mkLinearSpectrumODE_sol`, `mkLinearSpectrumODE_invariants`.
- **Appendix B (Eqs. (B1)–(B10))**: `IsReducedMKSolution`, `lerayCasimir`, `IsReducedMKSolution.hasDerivWithinAt_lerayCasimir`, `IsReducedMKSolution.lerayCasimir_eq_const`, `mkCasimir_critical_eq_lerayCasimir`, `tendsto_mkCasimir_sub_lerayCasimir_levelSet`, `lerayPhaseOpen`, `lerayCoord`, `lerayBracketWeight`, `lerayPoissonBracket`, `isPoissonBracket_lerayPoissonBracket`, `lerayCasimirSmooth`, `lerayPoissonBracket_coord_lerayCasimirSmooth`, `lerayPosOpen`, `lerayCoordQ`, `lerayCoordP`, `isPoissonBracket_lerayPosBracket`, `lerayPosBracket_coordQ_coordP`, `lerayCanonicalH`, `lerayCanonicalH_eq_lerayCasimir`, `hasDerivAt_lerayCanonicalH`, `IsReducedMKSolution.hasDerivWithinAt_canonical_qp`, `IsReducedMKSolution.lerayQuadrature_eq` (repaired), `IsReducedMKSolution.tendsto_leray_scaling`.
- **Appendix C (Eqs. (C1)–(C6))**: `IsMKSolution.kappaClock_odes` (repaired), `IsMKSolution.kappaBar_quadrature_eq`, `IsMKSolution.kappa_deka_integral_eq`, `integral_exp_neg_div_rpow_three_halves`.

## Formalization Notes

During formalization of Philip J. Morrison and Yoshifumi Kimura, *"A Hamiltonian description of finite-time singularity in Euler's fluid equations"*, `arXiv:2011.10864v2` (`EulerSingularityArXiv_V2.tex`), seven minor local formula discrepancies and several typographical slips were identified. All seven discrepancies are local algebraic or sign/factor omissions whose downstream conclusions remain valid once the corresponding formulas are stated sharply; each has a genuine-carrier counterexample and a repaired theorem proved under standard Lean axioms in [`AppendicesAndErrata.lean`](Papers/arxiv_2011_10864/AppendicesAndErrata.lean) (and [`HamiltonianBracket.lean`](Papers/arxiv_2011_10864/HamiltonianBracket.lean) / [`QuadratureAndLeray.lean`](Papers/arxiv_2011_10864/QuadratureAndLeray.lean)).

### 1. Sign in the Permissible Casimir Identity (Section 3.3, Eq. (57), `EulerSingularityArXiv_V2.tex:781`)

- **Compiled statement**: In Eq. (57), the source writes
  $$\frac{s}{c_1} C - \frac{c_2}{2 c_1} \kappa s = F(\Lambda)$$
  with $F(\Lambda) = \sqrt{\pi} e^{\Lambda - 1/2} \sqrt{\Lambda - 1/2}\, \mathrm{erf}(\sqrt{\Lambda - 1/2}) + 1 > 0$ (Eq. (58)).
- **Discrepancy**: Because $\lambda(x) = -\sqrt{\pi} c_1 e^{\beta_1 - 1/2} \sqrt{\Lambda - 1/2}\, \mathrm{erf}(\sqrt{\Lambda - 1/2}) - c_1 / x$ carries negative signs on both terms, substituting $\lambda(s/\delta)$ into $C = (c_2 / 2)\kappa + \lambda(s/\delta)/\delta$ yields $-F(\Lambda)$ rather than $+F(\Lambda)$. Indeed, the downstream inequality $C < (c_2 / 2)\kappa$ (Eq. (59)) follows directly from $(s / c_1) C - (c_2 / (2 c_1)) \kappa s = -F(\Lambda) < 0$.
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2011_10864.erratum_casimir_F_sign` (at $\alpha = \pi/4$, $\beta_1 = 0.4417$, $(\delta, s, \kappa) = (1, 2, 1)$, the left-hand side is negative whereas $F(\Lambda) > 0$).
  - Repair: `Papers.arxiv_2011_10864.mkCasimir_range_eq_neg_mkF`, from which `Papers.arxiv_2011_10864.mkCasimir_lt_half_c₂_mul_kappa` establishes $C < (c_2 / 2)\kappa$.

### 2. Reciprocal in $\delta$ Formula for $K[x]$ (Section 4.1, prose after Eq. (64), `EulerSingularityArXiv_V2.tex:959`)

- **Compiled statement**: Immediately after Eq. (64), the source writes $\delta = \sqrt{H / (\Lambda - 1/2)} > 0$.
- **Discrepancy**: From the Hamiltonian definition $H = (\Lambda - 1/2) / \delta^2$, solving for $\delta > 0$ gives $1 / \delta = \sqrt{H / (\Lambda - 1/2)}$ whenever $\Lambda \neq 1/2$, not $\delta = \sqrt{H / (\Lambda - 1/2)}$ (which is the reciprocal; note also that the preceding display Eq. (64) assumes $H > 0$ for real $\sqrt{H}$, while the remark writes $H < 0$ when discussing the sign-matched ratio $H / (\Lambda - 1/2) > 0$).
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2011_10864.erratum_K_delta_reciprocal` (at the admissible state $(\delta, s, \kappa) = (2, 2 e, 0.01)$ with $\beta_1 = 0.4417$, $\delta \neq \sqrt{H / (\Lambda - 1/2)}$).
  - Repair: `Papers.arxiv_2011_10864.one_div_eq_sqrt_mkHamiltonian_div` (and `Papers.arxiv_2011_10864.mkK_relation`).

### 3. Swapped Constants in Late-Time $\kappa s$ Asymptotic (Section 4.3, prose after Eq. (90), `EulerSingularityArXiv_V2.tex:1192`)

- **Compiled statement**: For the $H_0 = 0, C_0 \neq 0$ solution, line 1192 concludes $\kappa s \sim 2 c_2 / c_1$.
- **Discrepancy**: Using Eq. (88) ($s = (2 c_1 / c_2) / (\kappa - 2 C_0 / c_2)$) as $\kappa \to +\infty$, the limit of $\kappa s$ is $2 c_1 / c_2 = 2 \sin \alpha$ (matching Eq. (75) for $C_0 = 0$); $c_1$ and $c_2$ are swapped in line 1192.
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2011_10864.erratum_kappa_s_asymptotic` (at $\alpha = \pi / 12$, $2 c_1 / c_2 = 2 \sin(\pi/12) < 1 < 2 / \sin(\pi/12) = 2 c_2 / c_1$).
  - Repair: `Papers.arxiv_2011_10864.tendsto_lerayNonzeroKappa_mul_s` ($\kappa s \to 2 c_1 / c_2$) and `Papers.arxiv_2011_10864.tendsto_lerayNonzeroKappa_mul_s_sin` ($\kappa s \to 2 \sin \alpha$).

### 4. Derivative of $D = (\sqrt{u_1} - \sqrt{u_2})^2$ (Section 4.4, Eq. (100) and prose, `EulerSingularityArXiv_V2.tex:1273`)

- **Compiled statement**: For two solutions $u_1, u_2$ of Eq. (99) ($\dot{u} = \sqrt{u} g(0) - f(0)$) that coincide at some time, the text states that $D = (\sqrt{u_1(t)} - \sqrt{u_2(t)})^2$ (Eq. (100)) satisfies $\dot{D} = 0$ for all time.
- **Discrepancy**: Differentiating along positive solutions $u_1, u_2$ of Eq. (99) gives
  $$\dot{D} = \frac{f(0)}{\sqrt{u_1 u_2}} D,$$
  which does not vanish identically when $u_1 \neq u_2$ and $f(0) \neq 0$. Uniqueness (`nearOrigin_eq_of_coincide`) nevertheless follows immediately by Gronwall's inequality on $[t_0, t]$ (or reverse time) since $f(0) / \sqrt{u_1 u_2}$ is continuous on compact subintervals away from zero and $D(t_0) = 0$.
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2011_10864.erratum_D_dot_nonzero` (the distinct positive solutions $u_1(t) = 2 - t$ and $u_2(t) = 1 - t$ on $(0, 1/2)$ with $f(0) = 1, g(0) = 0$ satisfy Eq. (99) yet have $\dot{D}(t) > 0$).
  - Repair: `Papers.arxiv_2011_10864.hasDerivAt_sqrtDiffSq`, `Papers.arxiv_2011_10864.hasDerivWithinAt_sqrt_diff_sq`, and the uniqueness theorem `Papers.arxiv_2011_10864.nearOrigin_eq_of_coincide`.

### 5. Sign Condition for Near-Origin Equilibria (Section 4.4, Eq. (101), `EulerSingularityArXiv_V2.tex:1279-1281`)

- **Compiled statement**: From $\dot{u} = \sqrt{u} g(0) - f(0)$ (Eq. (99)), the source writes $\sqrt{u_0} = f(0) / g(0) = c_1 e^{\beta_1 - 1/2} / (\sqrt{2}\, \mathring{C})$ (Eq. (101)), stating that this equilibrium exists only for $\mathring{C} > 0$.
- **Discrepancy**: By Eq. (97), $g(0) = -\sqrt{2}\, \mathring{C} e^{\beta_1 - 1/2}$ carries a minus sign, whereas $f(0) = c_1 e^{2\beta_1 - 1} > 0$. Thus $f(0) / g(0) = -c_1 e^{\beta_1 - 1/2} / (\sqrt{2}\, \mathring{C})$, so a nonnegative equilibrium $\sqrt{u_0} \ge 0$ exists if and only if $\mathring{C} < 0$; for $\mathring{C} > 0$ (and $\mathring{C} = 0$) the right-hand side $\sqrt{u} g(0) - f(0)$ is strictly negative for all $u \ge 0$.
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2011_10864.erratum_u0_sign`.
  - Repair: `Papers.arxiv_2011_10864.exists_nearOrigin_equilibrium_iff` and `Papers.arxiv_2011_10864.nearOrigin_equilibrium_sqrt_eq`.

### 6. Missing Numerator Factor $q$ in Leray Hamiltonian Quadrature (Appendix B, Eq. (B8), `EulerSingularityArXiv_V2.tex:1451`)

- **Compiled statement**: In Appendix B, setting $\mathfrak{c} = \frac{c_2}{2} e^{-p} - \frac{c_1}{q} = \mathring{\mathfrak{c}}$ in $\dot{q} = -\frac{c_2}{2} e^{-p}$, the source writes the quadrature (Eq. (B8))
  $$\int \frac{dq}{\mathring{\mathfrak{c}} q + c_1} = -\int dt.$$
- **Discrepancy**: Solving $\frac{c_2}{2} e^{-p} = \mathring{\mathfrak{c}} + \frac{c_1}{q} = \frac{\mathring{\mathfrak{c}} q + c_1}{q}$ gives $\dot{q} = -\frac{\mathring{\mathfrak{c}} q + c_1}{q}$, so separating variables introduces a factor of $q$ in the numerator:
  $$\int \frac{q\, dq}{\mathring{\mathfrak{c}} q + c_1} = -\int dt.$$
  With this numerator restored, the small-$q$ asymptotic yields $q \sim \sqrt{2 c_1 (t_\infty - t)}$ (Eq. (B9), `EulerSingularityArXiv_V2.tex:1455`).
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2011_10864.erratum_leray_quadrature_missing_q` (for $\mathring{\mathfrak{c}} = 0$, $q(t) = \sqrt{2 c_1 (1 - t)}$ satisfies $\dot{q} = -c_1 / q$, whereas the integral without numerator $q$ differentiates to $-1 / q(t) \neq -1$).
  - Repair: `Papers.arxiv_2011_10864.IsReducedMKSolution.lerayQuadrature_eq` (together with `Papers.arxiv_2011_10864.IsReducedMKSolution.tendsto_leray_scaling`).

### 7. Missing Factors $1/2$ and $x$ in $\kappa$-Clock ODEs (Appendix C, Eqs. (C1), (C3), (C6), `EulerSingularityArXiv_V2.tex:1474, 1483, 1503`)

- **Compiled statement**: In Appendix C, using $\bar{\kappa} = (c_2 / c_1)\kappa$, the source writes
  $$\frac{d\delta}{d\bar{\kappa}} = -s \delta = -x \delta^2, \qquad \frac{dx}{d\bar{\kappa}} = -\delta x (\Lambda - 1/2), \qquad \frac{dx}{d\kappa} = -\frac{c_2}{c_1} x (\Lambda(x) - 1/2) \delta(\kappa).$$
- **Discrepancy**: Dividing Eq. (6) ($\dot{\delta} = -(c_2 / 2) \kappa \delta / s$) and Eq. (9) ($\dot{x} = -(c_2 \kappa / \delta)(\Lambda - 1/2)$) by $\dot{\bar{\kappa}} = c_2 \kappa / s^2$ yields:
  $$\frac{d\delta}{d\bar{\kappa}} = -\frac{1}{2} s \delta = -\frac{1}{2} x \delta^2, \qquad \frac{dx}{d\bar{\kappa}} = -\delta x^2 (\Lambda - 1/2), \qquad \frac{dx}{d\kappa} = -\frac{c_2}{c_1} x^2 (\Lambda(x) - 1/2) \delta(\kappa).$$
  The missing factor $1/2$ in Eq. (C1) reappears correctly in Eq. (C4) (`EulerSingularityArXiv_V2.tex:1488`).
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2011_10864.erratum_kac_delta_and_x_factors` (part 1 constructs an explicit admissible $(H_0, C_0) = (0, 0)$ solution at $\alpha = \pi/12$ refuting `-s \delta`; part 2 constructs a local Picard–Lindelöf `IsMKSolution` through `(1, 2, 1)` refuting the missing `x` factor in both `dx/d\bar{\kappa}` and `dx/d\kappa`).
  - Repair: `Papers.arxiv_2011_10864.IsMKSolution.kappaClock_odes` (used by `IsMKSolution.kappaBar_quadrature_eq` and `IsMKSolution.kappa_deka_integral_eq`).

### Minor Typographical Notes

- `EulerSingularityArXiv_V2.tex:436` (Eq. (14)): `{f, g}` writes `\p g / \p z^i` instead of `\p g / \p z^j`.
- `EulerSingularityArXiv_V2.tex:440` (Eq. (15)): repeats `{f, {g, h}}` three times instead of the cyclic sum `{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = 0`.
- `EulerSingularityArXiv_V2.tex:552` (Eq. (26)): writes `\dot{s} = -c_2 \kappa \Lambda = 2 V_3 \Lambda / \delta^3` instead of `-2 V_3 \Lambda / \delta^3` (the sign in Eq. (27) matches Eq. (25)).
- `EulerSingularityArXiv_V2.tex:593` (Eq. (32)): writes `\p_k V_2` for `\p_\kappa V_2`.
- `EulerSingularityArXiv_V2.tex:690-692` (Eq. (48) and following prose): extra closing parenthesis in `M(1/2, 3/2, 1/2 - \Lambda))` and writes `\Lambda \geq 0` / `\Lambda < 0` in place of the threshold `\Lambda \geq 1/2` / `\Lambda < 1/2`.
- `EulerSingularityArXiv_V2.tex:835` and `865`: body text lists `\alpha \in \{\pi/4, \pi/6, \pi/90\}`, whereas Figure 4 is for `\alpha = \pi/9`.
- `EulerSingularityArXiv_V2.tex:936` (Figure 7 caption): omits parentheses around the Eq. (62) reference.
- `EulerSingularityArXiv_V2.tex:1255` (Figure 10 caption): sets `\bar{g} = 0.10 \times e^{-x}` alongside `f/g = \sqrt{\pi x}\mathrm{erf}(\sqrt{x}) + e^{-x}`, which differs by the plotting scale factor `0.10`.
- `EulerSingularityArXiv_V2.tex:412, 903, 1054` (Eqs. (12), (63), (72)): decimal rounding in `x^* \approx 1.0600` (`gaussianCriticalX_bounds` proves `1.059 < x^* < 1.061`) and `H_0 = 22442.9, C_0 = -6.40628` (`sic_mkHamiltonian_bounds` proves `22442.84 < H_0 < 22442.86`; `sic_mkCasimir_bounds` proves `-6.407 < C_0 < -6.405`).
