# A Moving Boundary Approach of Capturing Diffusants Penetration into Rubber (`arXiv:2012.07591v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical model, fixed-domain Landau transformation, weak formulation, spatial `P¹` Galerkin finite element discretization, parameter calibration, fitted power-law classification, and asymptotic conjecture of:

- **Authors**: Surendra Nepal, Robert Meyer, Nils Hendrik Kröger, Toyohiko Aiki, Adrian Muntean, Yosief Wondmagegne, and Ulrich Giese
- **Preprint**: *A moving boundary approach of capturing diffusants penetration into rubber: FEM approximation and comparison with laboratory measurements*, [`arXiv:2012.07591v1`](https://arxiv.org/abs/2012.07591) (submitted 2020-12-14, math.NA)
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/))

## Mathematical Scope & Verification Summary

Every formalized theorem and lemma in `Papers.arxiv_2012_07591` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and no extra axioms:

- **Sections 3 & 3.1 — Moving-Boundary PDE System & Non-Dimensionalization** ([`MovingBoundaryModel.lean`](Papers/arxiv_2012_07591/MovingBoundaryModel.lean)):
  - Moving spatial domains `penetratedRegion s t = (0, s(t))` and `diffusantFreeRegion s ℓ t = (s(t), ℓ)` (shown disjoint), non-cylindrical open space-time domain `movingDomain s T`, and closed domain `closedMovingDomain s T`.
  - Classical dimensional moving-boundary diffusion-swelling system (`SolvesDimensionalModel`): 1D diffusion equation $\partial_t m - D \partial_x^2 m = 0$, left Robin/Henry absorption boundary condition $-D \partial_x m(t, 0) = \beta (b(t) - H m(t, 0))$, right Rankine–Hugoniot Stefan condition $-D \partial_x m(t, s(t)) = s'(t) m(t, s(t))$, kinetic interface speed ODE $s'(t) = a_0 (m(t, s(t)) - \sigma(s(t)))$, and initial conditions $(m_0, s_0)$.
  - Dimensionless parameters `biotNumber` ($\mathrm{Bi} = \beta x_{\mathrm{ref}} / D$), `thieleModulus` ($A_0 = (x_{\mathrm{ref}} / D) m_{\mathrm{ref}} a_0$), and `dimensionlessTime` ($T^* = T D / x_{\mathrm{ref}}^2$), rescaled fields `rescaleConc` and `rescaleFront`, dimensionless PDE system (`SolvesDimensionlessModel`), and the exact equivalence `solvesDimensionlessModel_iff_solvesDimensionalModel`.
- **Section 3.2 — Fixed-Domain Landau Transformation** ([`LandauTransform.lean`](Papers/arxiv_2012_07591/LandauTransform.lean)):
  - Fixed cylindrical domain `fixedDomain Tstar = (0, T*) × (0, 1)` and pullback/pushforward maps `landauPullback u h τ y = u τ (y * h τ)` and `landauPushforward w h τ z = w τ (z / h τ)` implementing $y = z / h(\tau)$.
  - Fixed-domain advection-diffusion system `SolvesLandauModel` and exact equivalence `solvesLandauModel_iff_solvesDimensionlessModel` (plus unit initial profile specialization `solvesLandauModel_constOne_iff`).
- **Section 4 (Part 1) — Real `H¹(0, 1)` Weak Formulation** ([`WeakFormulation.lean`](Papers/arxiv_2012_07591/WeakFormulation.lean)):
  - Real Sobolev test space `IsRealH1UnitInterval` on `[0, 1]`, real integration-by-parts identities `integral_deriv_mul_add_mul_deriv` and `integral_secondDeriv_mul_add_deriv_mul`, and weak variational problem `SolvesWeakLandauModel`.
  - Strong–weak equivalence `solvesWeakLandauModel_iff_solvesLandauModel` for `C^{1,2}` solutions via Du Bois–Reymond (`TauCeti.eq_zero_on_Ioo_of_integral_mul_star_h1Zero`) and boundary test functions (`TauCeti.leftAffineTest`, `TauCeti.rightAffineTest`).
- **Section 4 (Part 2) — Spatial `P¹` Galerkin Finite Element Method & Semi-Discrete ODEs** ([`GalerkinFEM.lean`](Papers/arxiv_2012_07591/GalerkinFEM.lean)):
  - Uniform `(n + 2)`-node subdivision `unitUniformGrid n` ($N = n + 2 \ge 2$, mesh step $k = 1/(n+1)$) and continuous piecewise linear Lagrange hat basis `femHatBasis n` spanning the conforming finite element subspace `femSpace n`.
  - Exact closed-form tridiagonal mass (`femMassMatrix`), advection (`femAdvectionMatrix`), and stiffness (`femStiffnessMatrix`) matrices computed directly from their defining integrals over `(0, 1)`.
  - Discrete integration-by-parts identity `femAdvectionMatrix_add_transpose` ($K + K^T = \mathbf{e}_{n+1}\mathbf{e}_{n+1}^T - M$), plus symmetry, positive definiteness (`posDef_femMassMatrix`), strict diagonal dominance (`strictlyDominantDiagonal_femMassMatrix`), nonzero determinant (`det_femMassMatrix_ne_zero`), and invertibility (`isUnit_femMassMatrix`) of `M`.
  - Equivalence theorems `solvesGalerkinFEM_iff_matrixODE`, `solvesSemiDiscreteMatrixODE_iff_explicitODE`, and `solvesGalerkinFEM_iff_explicitODE` linking the finite element weak formulation `SolvesGalerkinFEM` to the implicit matrix ODE system `SolvesSemiDiscreteMatrixODE` and explicit solved ODE system `SolvesSemiDiscreteExplicitODE`.
- **Sections 5–7 — Parameter Calibration, Power-Law Exponents, Non-Vacuity & Asymptotic Conjecture** ([`CalibrationAndAsymptotics.lean`](Papers/arxiv_2012_07591/CalibrationAndAsymptotics.lean)):
  - Calibrated dense and foamed EPDM parameter sets (`denseEPDMParams`, `foamEPDMParams`) and verified dimensionless order-of-magnitude bounds (`Bi = O(10⁴)`, `A₀ = O(10⁶)`).
  - Fitted short- and large-time power-law exponent tables (`denseShortTimeExponent`, `foamShortTimeExponent`, `denseLargeTimeExponent`, `foamLargeTimeExponent` covering Tables 4–7), proving sub-diffusive (`γ < 1/2`) and super-diffusive (`γ > 1/2`) regime classifications as well as strict monotonicity in mechanical swelling stiffness `σ` and kinetic speed coefficient `a₀`.
  - Explicit joint non-vacuity witnesses: `exists_travelingWave_pde_solution` (non-constant traveling wave `m(t, x) = exp(t - x)`, `s(t) = 1 + t` jointly satisfying `SolvesDimensionalModel`, `SolvesDimensionlessModel`, `SolvesLandauModel`, and `SolvesWeakLandauModel`) and `exists_galerkinFEM_solution` (jointly satisfying `SolvesGalerkinFEM`, `SolvesSemiDiscreteMatrixODE`, and `SolvesSemiDiscreteExplicitODE` for every `n : ℕ`).
  - Open large-time asymptotic power-law conjecture Eq. (40) from Section 7 formalized in the zero-swelling non-saturating regime (`σ ≡ 0`, non-negative initial concentration `m₀`) strictly as an explicit `Prop` predicate `AsymptoticPenetrationConjecture` (never assumed as an axiom), together with `AsymptoticPenetrationConjecture.tendsto_front_atTop`.
- **Section 4 Discrepancy Counterexamples** ([`Errata.lean`](Papers/arxiv_2012_07591/Errata.lean) and `## Formalization Notes`):
  - Formal disproofs of two typographical discrepancies in the displayed advection matrix `K` and explicit ODE boundary source term Eq. (37) of `arXiv:2012.07591v1`.

**Out-of-scope components**: External Python `odeint` numerical time-integration simulations and experimental laboratory measurements on cyclohexane swelling in EPDM/foamed rubber (Sections 2, 5, 6) are empirical/numerical outside Lean, the cited weak well-posedness results of Kumazaki & Aiki (2020) are not invoked as assumptions, and the unproven Section 7 conjecture Eq. (40) is kept strictly as an explicit `Prop` hypothesis.

## Module Structure

| Paper Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2012_07591.lean`](Papers/arxiv_2012_07591/) | Re-exports all six paper modules |
| Sections 3, 3.1 | [`MovingBoundaryModel.lean`](Papers/arxiv_2012_07591/MovingBoundaryModel.lean) | `IsMovingDomainRegular`, `SolvesDimensionalModel`, `biotNumber`, `thieleModulus`, `dimensionlessTime`, `SolvesDimensionlessModel`, `solvesDimensionlessModel_iff_solvesDimensionalModel` |
| Section 3.2 | [`LandauTransform.lean`](Papers/arxiv_2012_07591/LandauTransform.lean) | `fixedDomain`, `landauPullback`, `landauPushforward`, `IsFixedDomainRegular`, `SolvesLandauModel`, `solvesLandauModel_iff_solvesDimensionlessModel` |
| Section 4 (Part 1) | [`WeakFormulation.lean`](Papers/arxiv_2012_07591/WeakFormulation.lean) | `IsRealH1UnitInterval`, `integral_secondDeriv_mul_add_deriv_mul`, `SolvesWeakLandauModel`, `solvesWeakLandauModel_iff_solvesLandauModel` |
| Section 4 (Part 2) | [`GalerkinFEM.lean`](Papers/arxiv_2012_07591/GalerkinFEM.lean) | `unitUniformGrid`, `femHatBasis`, `femSpace`, `femAnsatz`, `femMassMatrix`, `femAdvectionMatrix`, `femStiffnessMatrix`, `femAdvectionMatrix_add_transpose`, `posDef_femMassMatrix`, `isUnit_femMassMatrix`, `SolvesGalerkinFEM`, `SolvesSemiDiscreteMatrixODE`, `SolvesSemiDiscreteExplicitODE`, `solvesGalerkinFEM_iff_matrixODE`, `solvesGalerkinFEM_iff_explicitODE` |
| Sections 5, 6, 7 | [`CalibrationAndAsymptotics.lean`](Papers/arxiv_2012_07591/CalibrationAndAsymptotics.lean) | `ModelParameters`, `denseEPDMParams`, `foamEPDMParams`, `denseShortTimeExponent`, `foamShortTimeExponent`, `denseLargeTimeExponent`, `foamLargeTimeExponent`, `exists_travelingWave_pde_solution`, `exists_galerkinFEM_solution`, `HasLargeTimePowerLawBounds`, `AsymptoticPenetrationConjecture`, `AsymptoticPenetrationConjecture.tendsto_front_atTop` |
| Section 4 discrepancies | [`Errata.lean`](Papers/arxiv_2012_07591/Errata.lean) | `displayedAdvectionMatrix`, `femAdvectionMatrix_zero_eq_displayed`, `femAdvectionMatrix_ne_displayedAdvectionMatrix`, `displayedAdvectionMatrix_fails_integration_by_parts`, `inv_femMassMatrix_mulVec_single_zero_ne_one` |

## Formalization Notes

The notes below record two minor typographical discrepancies identified during the formal verification of Section 4, together with one modeling convention clarified in Section 7, of Surendra Nepal, Robert Meyer, Nils Hendrik Kröger, Toyohiko Aiki, Adrian Muntean, Yosief Wondmagegne, and Ulrich Giese, *"A moving boundary approach of capturing diffusants penetration into rubber: FEM approximation and comparison with laboratory measurements"*, [`arXiv:2012.07591v1`](https://arxiv.org/abs/2012.07591) (source file `template.tex`). The Section 4 discrepancies are purely notational in the displayed matrix/vector equations and do not affect the underlying weak formulation or qualitative results.

---

### 1. Subdiagonal and Interior Diagonal Signs in the Advection Matrix $K$

- **Compiled source location (`arXiv:2012.07591v1`, `template.tex`, Section 4, lines 505–514)**:
  For the uniform partition $0 = y_0 < y_1 < \dots < y_{N-1} = 1$ with step size $k = 1/(N-1)$ and continuous piecewise linear hat basis $\{\phi_i\}_{i=0}^{N-1}$, the advection matrix entries are defined by
  $$K_{i,j} = \int_0^1 y\,\phi_i(y)\,\phi_j^{\prime}(y)\,dy, \qquad i, j \in \{0, \dots, N-1\}.$$
- **Note**:
  Evaluating $y = y_{i-1} + (y - y_{i-1})$ on $[y_{i-1}, y_i]$ gives $\int_{y_{i-1}}^{y_i} y\,\phi_i(y)\,\phi_{i-1}^{\prime}(y)\,dy = -\frac{2k + 3 y_{i-1}}{6}$ and $\int_{y_{i-1}}^{y_i} y\,\phi_i(y)\,\phi_i^{\prime}(y)\,dy = \frac{2k + 3 y_{i-1}}{6}$. On $[y_i, y_{i+1}]$, $y = y_{i+1} - (y_{i+1} - y)$ gives $\int_{y_i}^{y_{i+1}} y\,\phi_i(y)\,\phi_i^{\prime}(y)\,dy = \frac{2k - 3 y_{i+1}}{6} = -\frac{k + 3 y_i}{6}$. Adding the two contributions yields:
  - subdiagonal ($i \ge 1$): $K_{i, i-1} = -\frac{2k + 3 y_{i-1}}{6}$ (printed as $-\frac{2k - 3 y_{i-1}}{6}$),
  - interior diagonal ($1 \le i \le N-2$): $K_{i, i} = \frac{4k + 3(y_{i-1} - y_{i+1})}{6}$ (printed as $\frac{4k - 3(y_{i-1} + y_{i+1})}{6}$),
  - bottom-right corner ($i = N-1$): $K_{N-1, N-1} = \frac{2k + 3 y_{N-2}}{6}$ (printed as $\frac{2k - 3 y_{N-2}}{6}$).

  Because $y_{i-1} - y_{i+1} = -2k$, the true interior diagonal simplifies to $K_{i,i} = -\frac{k}{3}$, and $K$ satisfies the discrete integration-by-parts identity
  $$K + K^T = \mathbf{e}_{N-1}\mathbf{e}_{N-1}^T - M.$$
- **Formal counterexample and repair (`Errata.lean`, `GalerkinFEM.lean`)**:
  - On the coarsest 2-node mesh ($N = 2$, $n = 0$), $y_{N-2} = y_0 = 0$, so `femAdvectionMatrix 0` and `displayedAdvectionMatrix 0` agree entrywise (`femAdvectionMatrix_zero_eq_displayed`).
  - For every finer mesh $N = n + 2 \ge 3$ ($n \ge 1$), $y_n = n/(n+1) > 0$, so `femAdvectionMatrix n ≠ displayedAdvectionMatrix n` (`femAdvectionMatrix_ne_displayedAdvectionMatrix`) — e.g. at $N = 3$ ($n = 1$), `femAdvectionMatrix 1 2 1 = -5/12` whereas `displayedAdvectionMatrix 1 2 1 = 1/12` (`femAdvectionMatrix_at_two_two_one`, `displayedAdvectionMatrix_at_two_two_one`) — and `displayedAdvectionMatrix n` fails $K + K^T = \mathbf{e}_{n+1}\mathbf{e}_{n+1}^T - M$ at $(n+1, n+1)$ (`displayedAdvectionMatrix_fails_integration_by_parts`).
  - The exact integral formula and discrete integration-by-parts identity are proved in `GalerkinFEM.lean` (`femAdvectionMatrix_entry`, `femAdvectionMatrix_add_transpose`).

---

### 2. Boundary Source Basis Vector Index in Eq. (37)

- **Compiled source location (`arXiv:2012.07591v1`, `template.tex`, Section 4, Eq. (37), lines 551–555)**:
  In Eq. (36) (lines 488–490), the implicit matrix ODE system correctly places the left Robin boundary inflow term along $\mathbf{e}_0 = (1, 0, \dots, 0)^T$:
  $$M \alpha^{\prime}(\tau) - \frac{h^{\prime}(\tau)}{h(\tau)} K \alpha(\tau) + \frac{1}{(h(\tau))^2} A \alpha(\tau) - \frac{1}{h(\tau)}\mathrm{Bi}\left(\frac{b(\tau)}{m_0} - H\alpha_0(\tau)\right)\mathbf{e}_0 + \frac{h^{\prime}(\tau)}{h(\tau)}\alpha_{N-1}(\tau)\mathbf{e}_{N-1} = 0.$$
  Multiplying Eq. (36) on the left by $M^{-1}$ gives the explicit source vector $M^{-1}\mathbf{e}_0$, whereas Eq. (37) prints $M^{-1}\mathbf{e}_1$ in the third term.
- **Formal counterexample and repair (`Errata.lean`, `GalerkinFEM.lean`)**:
  - Since $M$ is invertible for every $N = n + 2 \ge 2$ (`det_femMassMatrix_ne_zero n`) and $\mathbf{e}_0 \ne \mathbf{e}_1$ in $\mathbb{R}^N$, `inv_femMassMatrix_mulVec_single_zero_ne_one` proves `(femMassMatrix n)⁻¹ *ᵥ Pi.single 0 1 ≠ (femMassMatrix n)⁻¹ *ᵥ Pi.single 1 1` for all `n : ℕ`.
  - For $N = 2$ ($n = 0$), `femMassMatrix_zero_inv_e0` and `femMassMatrix_zero_inv_e1` compute $M^{-1}\mathbf{e}_0 = (4, -2)^T$ versus $M^{-1}\mathbf{e}_1 = (-2, 4)^T$.
  - The repaired explicit semi-discrete ODE system using $M^{-1}\mathbf{e}_0$ is formalized in `GalerkinFEM.lean` (`SolvesSemiDiscreteExplicitODE`, `solvesSemiDiscreteMatrixODE_iff_explicitODE`, `solvesGalerkinFEM_iff_explicitODE`).

---

### 3. Non-Saturating Specialization ($\sigma \equiv 0$) of the Section 7 Asymptotic Conjecture Eq. (40)

- **Compiled source location (`arXiv:2012.07591v1`, `template.tex`, Section 7, Eq. (40))**:
  Section 7 conjectures that, under suitable conditions, there exist positive constants $c_1, c_2$ and an exponent $\gamma > 0$ such that $c_1 t^{\gamma} \le s(t) \le c_2 t^{\gamma}$ for sufficiently large $t$.
- **Note**:
  When linear positive swelling $\sigma(s) = \kappa s$ ($\kappa > 0$) is present with constant boundary supply $b(t) \equiv b_{\mathrm{const}} > 0$, the system admits constant global equilibria $m(t, x) \equiv b_{\mathrm{const}} / H$ and $s(t) \equiv b_{\mathrm{const}} / (H\kappa)$ with $s'(t) = 0$, which saturate rather than growing like $t^{\gamma}$ for any $\gamma > 0$. Accordingly, `AsymptoticPenetrationConjecture` in `CalibrationAndAsymptotics.lean` specializes the "suitable conditions" to the non-saturating zero-swelling kinetic Stefan regime ($\sigma \equiv 0$, constant $b > 0$, $m_0 \ge 0$), where the conjecture is kept strictly as an explicit `Prop` predicate rather than an axiom.

## Source & Attribution

- **Title**: *A moving boundary approach of capturing diffusants penetration into rubber: FEM approximation and comparison with laboratory measurements*
- **Author(s)**: Surendra Nepal, Robert Meyer, Nils Hendrik Kröger, Toyohiko Aiki, Adrian Muntean, Yosief Wondmagegne, Ulrich Giese
- **Copyright**: Copyright © 2020 Surendra Nepal, Robert Meyer, Nils Hendrik Kröger, Toyohiko Aiki, Adrian Muntean, Yosief Wondmagegne, Ulrich Giese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.07591 (`arXiv:2012.07591v1`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
