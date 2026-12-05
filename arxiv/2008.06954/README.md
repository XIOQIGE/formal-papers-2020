# Semi-Analytical Solution for a Multi-Objective TEAM Benchmark Problem (`arXiv:2008.06954v1`)

## Formalization Notes

The following formalization notes record minor notation and domain-boundary discrepancies observed in the compiled source `pp_main.tex` (`arXiv:2008.06954v1`, 2020-08-16) together with how they are handled in Lean 4:

1. **Removable $0/0$ singularity at $R = 0$ in Eq. (8) (`pp_main.tex`, lines 136–141 and 153–158)**:
   - **Source statement**: Section 3 writes the axial magnetic flux density at point $P(R, Z)$ as
     $$B_z(R, Z) = \frac{1}{R}\frac{\partial [R\,A_\varphi(R, Z)]}{\partial R} = \frac{C}{R}\int_{\varphi=0}^{2\pi}\int_{r=R_1}^{R_2}\int_{z=Z_1}^{Z_2} I_2\,\mathrm{d}z\,\mathrm{d}r\,\mathrm{d}\varphi,$$
     where $I_2 = \frac{[r(r - R\cos\varphi) + (Z - z)^2]\cos\varphi}{\sqrt{[r^2 + R^2 - 2rR\cos\varphi + (Z - z)^2]^3}}$, and then evaluates the semi-analytical four-corner formula Eq. (11) across the bore including on the symmetry axis $R = 0$ (and along the vertical line $r = 0.003\,\mathrm{m}$ in Section 5).
   - **Discrepancy & formalization**: At $R = 0$, the denominator $R$ in $\frac{C}{R}\iiint I_2\,\mathrm{d}z\,\mathrm{d}r\,\mathrm{d}\varphi$ vanishes (and $\int_0^{2\pi} I_2(r, 0, \varphi, Z - z)\,\mathrm{d}\varphi = 0$), so the literal $\frac{1}{R}$ expression has a removable $0/0$ indeterminate form on the axis (evaluating to $0$ under totalized division), whereas the nonsingular Biot–Savart integral $C\iiint \frac{r - R\cos\varphi}{d^3}\,\mathrm{d}z\,\mathrm{d}r\,\mathrm{d}\varphi$ and the logarithmic four-corner formula $C\,\Delta h$ extend continuously to $R = 0$ and give $B_z(0, Z) > 0$ whenever $\mu_0 I > 0$. The Lean theorem `Papers.arxiv_2008_06954.potentialFormula_zero_radius_discrepancy` (`Papers/arxiv_2008_06954/BenchmarkOptimization.lean`) exhibits this explicitly on the unit symmetric turn $T_0 = (1, 2, -1, 1, 1)$ at $\mu_0 = 4\pi$: the literal $\frac{C}{0}\iiint I_2$ expression equals $0$, while `T₀.axialFluxDensity (4 * Real.pi) 0 0` is strictly positive. In the formalization, Eq. (8) is stated on the punctured bore $0 < R < R_1$, while the Biot–Savart integral and logarithmic formulas hold across the full bore $0 \le R < R_1$.

2. **Index-range and current-normalization conventions in Sections 2 and 5 (`pp_main.tex`, lines 82–94, 118, and 244–259)**:
   - **Source notation**:
     1. Section 2 specifies $N = 20$ circular turns symmetric about the midplane with rectangular cross section $1.5\,\mathrm{mm} \times 1.0\,\mathrm{mm}$, current density $J_\varphi = 2\,\mathrm{A/mm^2}$, and direct current $I$ in each turn; because Eq. (3) normalizes $J_\varphi(r) = I / [r(Z_2 - Z_1)\ln(R_2 / R_1)]$, the uniform-density benchmark convention corresponds to total turn current $I = J_\varphi \cdot \Delta r \cdot \Delta z = 3\,\mathrm{A}$ (`teamTurnCurrent`).
     2. Eq. (2) writes $F_2(r) = \Sigma_n R(r_q)$ (using summation index $n$ with argument $r_q$ over the $10$ independent symmetric turn pairs of the $20$-turn solenoid), and Section 5 describes a $10$-element layout vector $x$ (line 244) and compares $10$ points in text (line 254) versus $20$ points in the caption of Fig. 6 (line 259). The Lean formalization indexes the $N$ independent upper turns explicitly by `k : Fin N` (`N = 10` symmetric pairs, `20` total turns) and indexes the evaluation grid explicitly by `q : Fin np` (`0 < np`).

## Source & Attribution

- **Title**: *Semi-Analytical Solution for a Multi-Objective TEAM Benchmark Problem*
- **Author(s)**: Pavel Karban, David Pánek, Tamás Orosz, Ivo Doležel
- **Copyright**: Copyright © 2020 Pavel Karban, David Pánek, Tamás Orosz, Ivo Doležel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.06954 (`arXiv:2008.06954v1`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the analytical, numerical-quadrature, and multi-objective optimization mathematics of `arXiv:2008.06954v1` (`pp_main.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Axisymmetric Magnetostatics & Semi-Analytical Logarithmic Reduction (Section 3, Eqs. (3)–(14))**:
   - Inverse-radius azimuthal direct-current density $J_\varphi(r) = I / [r(Z_2 - Z_1)\ln(R_2 / R_1)]$ and cross-sectional current normalization $\int_{Z_1}^{Z_2}\int_{R_1}^{R_2} J_\varphi(r)\,\mathrm{d}r\,\mathrm{d}z = I$.
   - Three-dimensional Biot–Savart vector potential $\vec{A}(x)$ and magnetic flux density $\vec{B}(x)$ over a massive circular turn of rectangular meridian cross section $[R_1, R_2] \times [Z_1, Z_2]$, cylindrical decomposition $\vec{A} = A_\varphi e_\theta$ and $\vec{B} = B_r e_R + B_z e_Z$ on the bore $0 \le R < R_1$, and axisymmetric curl relations $B_r = -\partial_Z A_\varphi$ and $B_z = \frac{1}{R}\partial_R[R\,A_\varphi]$.
   - Exact analytical double integration in $(r, z)$ reducing $B_r(R, Z)$ and $B_z(R, Z)$ on $0 \le R < R_1$ (including $R = 0$) to four-corner alternating sums of the one-dimensional logarithmic angular kernels $g$ and $h$, together with closed-form on-axis evaluation ($B_r(0, Z) = 0$ and $B_z(0, Z) > 0$ for $\mu_0 I > 0$).
2. **Gauss–Legendre Angular Quadrature & Multi-Turn Solenoid Superposition (Section 3)**:
   - $(M + 1)$-point Gauss–Legendre angular quadrature approximations on $[0, 2\pi]$ for $B_r(R, Z)$ and $B_z(R, Z)$, on-axis exactness at $R = 0$ for all $M \ge 0$, quantitative order-$(2M + 2)$ derivative error bounds on $0 \le R < R_1$, and unconditional convergence as $M \to \infty$.
   - Multi-turn coaxial solenoid superposition and midplane-reflection-symmetric $2N$-turn coil assemblies, establishing odd/even axial reflection symmetry ($B_r(R, -Z) = -B_r(R, Z)$, $B_z(R, -Z) = B_z(R, Z)$), midplane radial field cancellation ($B_r(R, 0) = 0$), midplane axial doubling, and strict center positivity ($B_z(0, 0) > 0$).
3. **Multi-Objective TEAM Benchmark Optimization & Reference Layout (Sections 2 & 5, Eqs. (1)–(2))**:
   - The two-objective optimization problem minimizing the maximum magnetic flux density discrepancy $F_1(r) = \sup_q \|\vec{B}(r_q, z_q; r) - \vec{B}_0(r_q, z_q)\|_2$ and total winding mass $F_2(r)$ over the box $[R_{\min}, R_{\max}]^N$.
   - Affine linearity and strict monotonicity of $F_2(r)$, Pareto efficiency (`Multiobjective.IsEfficient`) of the unique minimum-mass design $r_{\min} = (R_{\min}, \dots, R_{\min})$, Pareto efficiency of any unique field-discrepancy minimizer, and Pareto efficiency of strictly positive weighted-sum scalarization minimizers.
   - Verification of the concrete TEAM benchmark parameters ($N = 10$ symmetric pairs / $20$ turns, $1.5\,\mathrm{mm} \times 1.0\,\mathrm{mm}$ turns, $r_k \in [5\,\mathrm{mm}, 50\,\mathrm{mm}]$, $J_\varphi = 2\,\mathrm{A/mm^2}$, $I = 3\,\mathrm{A}$, $B_0 = 2\,\mathrm{mT}$) and the Section 5 reference 10-turn layout ($x_{\mathrm{ref}}$, strict inclusion of the $r = 0.003\,\mathrm{m}$ comparison line inside the bore, exact total conductor volume, midplane radial cancellation, and center axial positivity).

*Note on empirical software sections*: Sections 4–5 of the preprint also describe the Python/Ārtap software interface, Agros-suite $hp$-adaptive finite-element runs, and stochastic NSGA-II numerical experiments (100 individuals, 100 generations, 10,000 evaluations); those software engineering descriptions and empirical solver benchmarks are non-theorem implementation details and are not formalized.

## Module Structure & Source Correspondence

| Preprint Reference (`pp_main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2008_06954.*`) |
|:--- |:--- |:--- |
| Section 3, Eqs. (3)–(9) | `Papers/arxiv_2008_06954/SemiAnalytical.lean` | `turnCurrentDensity`, `turnCurrentDensity_integral`, `turnCoilConstant`, `turnVectorPotential`, `turnVectorPotential_eq_volume_integral`, `turnRadialFlux`, `turnRadialFlux_eq_neg_deriv_Z`, `turnAxialFlux`, `turnAxialFlux_eq_one_div_mul_deriv_R`, `turnAxialFlux_eq_biotSavart_triple_integral` |
| Section 3, Eqs. (10)–(14) | `Papers/arxiv_2008_06954/SemiAnalytical.lean` | `turnRadialFlux_eq_semiAnalytical`, `turnAxialFlux_eq_semiAnalytical`, `turnRadialFlux_onAxis`, `turnAxialFlux_onAxis_pos`, `turnRadialFlux_reflectZ`, `turnAxialFlux_reflectZ` |
| Section 3, Gauss quadrature | `Papers/arxiv_2008_06954/SemiAnalytical.lean` | `turnGaussRadialFlux`, `turnGaussAxialFlux`, `turnGaussAxialFlux_onAxis_eq`, `abs_turnRadialFlux_sub_gauss_le`, `abs_turnAxialFlux_sub_gauss_le`, `tendsto_turnGaussRadialFlux`, `tendsto_turnGaussAxialFlux` |
| Section 3, Multi-turn superposition | `Papers/arxiv_2008_06954/SemiAnalytical.lean` | `solenoidRadialFlux`, `solenoidAxialFlux`, `solenoidMeridianFlux`, `solenoidConductorVolume`, `symmetricSolenoidRadialFlux`, `symmetricSolenoidAxialFlux`, `symmetricSolenoidRadialFlux_midplane_eq_zero`, `symmetricSolenoidAxialFlux_center_pos` |
| Section 2, Eqs. (1)–(2) | `Papers/arxiv_2008_06954/BenchmarkOptimization.lean` | `upperTurnOfRadius`, `feasibleRadiusBox`, `minRadiusDesign`, `designMeridianFlux`, `fieldDiscrepancyObj`, `windingMassObj`, `windingMassObj_eq_affine`, `windingMassObj_strictMono`, `minRadiusDesign_isEfficient`, `uniqueFieldMinimizer_isEfficient`, `weightedSumMinimizer_isEfficient` |
| Sections 2 & 5, Benchmark & layout | `Papers/arxiv_2008_06954/BenchmarkOptimization.lean` | `teamConductorHeight`, `teamConductorWidth`, `teamRadiusMin`, `teamRadiusMax`, `teamTurnCurrent`, `teamReferenceRadii`, `teamReferenceRadii_mem_feasibleRadiusBox`, `teamComparisonLine_lt_teamReferenceRadii`, `teamReferenceRadii_totalVolume`, `teamReferenceRadii_midplane_radial_zero`, `teamReferenceRadii_center_axial_pos` |

## Shared Mathematical Foundations (`PaperLib`)

- `PaperLib.Analysis.Magnetostatics.Cylindrical`: cylindrical coordinate map, orthonormal frame $(e_R(\theta), e_\theta(\theta), e_Z)$, 3D cross-product projections, and Lebesgue integration on solid annular rings.
- `PaperLib.Analysis.Magnetostatics.RingKernel`: chord distance positivity, periodic azimuthal integration by parts, Doležel–Karban–Šolín analytical $(r, z)$ reduction to the logarithmic kernels $g$ and $h$, reflection symmetries, and on-axis closed forms.
- `PaperLib.Analysis.Magnetostatics.CircularCoil`: `Magnetostatics.MassiveCircularTurn`, 3D Biot–Savart potentials, axisymmetric curl identities, logarithmic corner-sum evaluation, and Gauss–Legendre angular quadrature.
- `PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto`: $(M + 1)$-point Gauss–Legendre quadrature rules on $[0, 1]$ and polynomial exactness / error estimates.
- `PaperLib.Optimization.Multiobjective.Basic`: Pareto dominance and efficiency (`Multiobjective.IsEfficient`, `Multiobjective.isEfficient_of_isMinOn_weightedObj`).
