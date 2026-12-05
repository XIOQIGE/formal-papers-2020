# Formalization of *A steady stratified purely azimuthal flow representing the Antarctic Circumpolar Current* (`arXiv:2010.09389v1`)

## Formalization Notes

All governing equation reductions, explicit velocity and pressure formulas, forcing recovery relations, and vorticity formulas of *A steady stratified purely azimuthal flow representing the Antarctic Circumpolar Current* (`arXiv:2010.09389v1`) hold in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization makes the following implicit regularity, boundary, and non-degeneracy conditions explicit:

### Clarified Hypotheses & Domain Conventions

- **Regularity and non-vanishing assumptions (`AccVarDensVisc_final.tex`, Sections 2–3)**: The source text assumes smooth fields ($u, P \in C^2(\mathcal{D})$, $\rho, \nu \in C^2$) and strictly positive depth $d > 0$, density $\rho > 0$, and eddy viscosity $\nu > 0$ so that second partial derivatives commute and divisions by $\rho$ and $\nu$ are well-defined. The Lean formalization states these exact $C^2$ and positivity/non-vanishing hypotheses explicitly in `IsAzimuthalACCSolution` and Theorem 3.1 (`solution_formulas_of_isAzimuthalACCSolution`, `explicitSolution_isAzimuthalACCSolution`, `azimuthalACCSolution_iff`).
- **Remark 3.2 vorticity non-vanishing hypotheses (`AccVarDensVisc_final.tex`, Section 3, Remark 3.2)**: Remark 3.2 informally states that the vorticity vector $(0, u_z, -u_y)$ of the explicit flow (3.1) has non-vanishing second and third components. The Lean theorem `vorticity_stratified_nonvanishing` makes three sharp boundary and non-degeneracy conditions explicit:
  1. $z \in (-d, 0]$ (strictly above the flat ocean bed $z = -d$), because at the no-slip bed $z = -d$ the integral $\int_{-d}^{-d} \nu(\zeta)^{-1}\,\mathrm{d}\zeta = 0$ causes the third vorticity component $-u_y(y, -d) = \frac{\tau_0 \rho_y(y, 0)}{\rho(y, 0)^2}\int_{-d}^{-d}\frac{\mathrm{d}\zeta}{\nu(\zeta)}$ to vanish identically;
  2. non-zero surface wind stress $\tau_0 \neq 0$ (if $\tau_0 = 0$, both transverse vorticity components vanish identically throughout $\mathcal{D}$); and
  3. non-zero surface latitudinal density gradient $\rho_y(y, 0) \neq 0$ (along with $\rho(y, 0) \neq 0$ and continuous $\nu > 0$ on $[-d, 0]$; whenever $\rho_y(y, 0) = 0$, as for homogeneous or purely vertically stratified density, the third vorticity component vanishes identically by `vorticity_homogeneous_third_eq_zero` and `vorticity_const_surfaceDensity_third_eq_zero`).

## Source & Attribution

- **Title**: *A steady stratified purely azimuthal flow representing the Antarctic Circumpolar Current*
- **Author(s)**: Calin Iulian Martin, Ronald Quirchmayr
- **Copyright**: Copyright © 2020 Calin Iulian Martin, Ronald Quirchmayr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.09389 (`arXiv:2010.09389v1`); DOI: https://doi.org/10.1007/s00605-019-01332; *Monatshefte für Mathematik* 192 (2020), no. 2, 401–407
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers every mathematical definition, governing system, boundary condition, explicit closed-form solution theorem, uniqueness derivation, existence verification, and vorticity analysis of `arXiv:2010.09389v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the $f$-plane at latitude $\phi = -\pi/4$ (45th parallel south) on the fluid domain $\mathcal{D} = \mathbb{R}^2 \times [-d, 0] \subset \mathbb{R}^3$ with stratified density $\rho(y, z) > 0$, depth-dependent eddy viscosity $\nu(z) > 0$, and meridional forcing $F(y, z)$, Martin and Quirchmayr characterize steady purely azimuthal flows $\mathbf{u} = (u(y, z), 0, 0)$ satisfying no-slip at the flat bed $z = -d$ and prescribed surface pressure $P_{\mathrm{atm}}$ and wind stress $\tau_0$ at $z = 0$ via

$$u(y, z) = \frac{\tau_0}{\rho(y, 0)} \int_{-d}^z \frac{\mathrm{d}\zeta}{\nu(\zeta)}, \qquad P(y, z) = \sqrt{2}\Omega \int_0^z \rho(y, \zeta) u(y, \zeta)\,\mathrm{d}\zeta - g \int_0^z \rho(y, \zeta)\,\mathrm{d}\zeta + P_{\mathrm{atm}},$$

with forcing $F(y, z) = \frac{1}{\rho(y, z)} P_y(y, z) - \sqrt{2}\Omega u(y, z)$ and vorticity $\nabla \times \mathbf{u} = (0, u_z, -u_y)$ exhibiting both vertical and meridional shear throughout $z \in (-d, 0]$ whenever $\tau_0 \neq 0$ and $\rho_y(y, 0) \neq 0$.

## Module Map

- [`Papers/arxiv_2010_09389/Model.lean`](Papers/arxiv_2010_09389/Model.lean):
  - `fluidDomain`, `partialX`, `partialY`, `partialZ`, `partialY_partialX_eq`, `partialZ_partialX_eq`: fluid domain $\mathcal{D} = \mathbb{R}^2 \times [-d, 0]$, directional partial derivatives, and Schwarz mixed-derivative symmetry on $\mathcal{D}$ (`AccVarDensVisc_final.tex`, Section 2, line 197).
  - `windStress`, `massConservation_iff_partialX_eq_zero`, `IsAzimuthalACCSolution`: wind stress $\tau = \rho \nu u_z$, reduction of mass conservation $\mathrm{div}(\rho \mathbf{u}) = 0$ to $u_x = 0$, and the $C^2$ governing equations and boundary conditions (Section 2, equations (2.2), (2.3)–(2.6), and (2.7)–(2.9)).
  - `explicitVelocity`, `explicitPressure`, `recoveredForcing`: closed-form azimuthal velocity, pressure, and recovered meridional forcing formulas (Section 3, equations (3.1)–(3.2) and (2.4)).
- [`Papers/arxiv_2010_09389/ExplicitSolution.lean`](Papers/arxiv_2010_09389/ExplicitSolution.lean):
  - `grad_partialX_P_eq_zero`, `partialX_P_eq_zero`, `viscous_stress_eq_surface_stress`, `solution_velocity_eq`, `solution_pressure_eq`, `solution_forcing_eq`, `solution_formulas_of_isAzimuthalACCSolution`: necessity/uniqueness derivation of Theorem 3.1 (Section 3, equations (3.1)–(3.3)).
  - `explicitSolution_isAzimuthalACCSolution`, `azimuthalACCSolution_iff`: $C^2$ parametric-integral regularity, PDE/boundary-condition verification, and full equivalence characterization for Theorem 3.1.
  - `exists_stratified_acc_solution_example`: concrete non-vacuity witness with $(y, z)$-stratified density $\rho(y, z) = 2 + \frac{1}{2}\sin y + \frac{1}{2}\cos z$, depth-dependent viscosity $\nu(z) = 2 + \sin z$, and $\tau_0 = 1$.
- [`Papers/arxiv_2010_09389/Vorticity.lean`](Papers/arxiv_2010_09389/Vorticity.lean):
  - `curl3D`, `azimuthalVelocityVec`, `curl3D_azimuthalVelocityVec`: three-dimensional curl and reduction to $(0, u_z, -u_y)$ (`AccVarDensVisc_final.tex`, Section 3, Remark 3.2).
  - `partialZ_explicitVelocity`, `partialY_explicitVelocity`, `vorticity_explicitVelocity`: explicit vertical and meridional shear formulas for the stratified velocity profile.
  - `vorticity_stratified_nonvanishing`, `vorticity_homogeneous_third_eq_zero`, `vorticity_const_surfaceDensity_third_eq_zero`: non-vanishing of both transverse vorticity components on $z \in (-d, 0]$ when $\tau_0 \neq 0$ and $\rho_y(y, 0) \neq 0$, versus vanishing of the third component when $\rho_y(y, 0) = 0$.
