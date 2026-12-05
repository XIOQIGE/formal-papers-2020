# Thermodynamically Consistent Physics-Informed Neural Networks for Hyperbolic Systems

Formalization in Lean 4 (under standard Lean axioms) of the mathematical formulation, PDE and integral balance theory, control-volume physics-informed neural network (cvPINN) losses, complete equations of state, hyperbolic benchmarks, and inverse finite-difference analysis from Patel, Manickam, Trask, Wood, Lee, Tomas, and Cyr (`arXiv:2012.05343v1`, 2020-12-09).

## Formalization Notes

The notes below record three statement/formula discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2012.05343v1`, submitted 2020-12-09; stopping at `\end{document}` on line 899), together with Lean 4 counterexamples constructed under the paper's standing assumptions and proved amended statements.

---

### 1. Section 4, Equation (21) (line 399): $\gamma > 0$ vs. $\gamma > 1$ for Perfect-Gas Thermodynamic Admissibility

- **Source location**: `main.tex`, Section 4, lines 387–399 (Equations (20)–(21), `arXiv:2012.05343v1`).
- **Source statement**: For $s(\rho, e) = \log(\max(\epsilon, e)^{1/(\gamma - 1)} / \max(\epsilon, \rho))$, line 399 states:
  > *"It is easy to see that this model satisfies Eqns. (19) for $\gamma>0$, and therefore will always provide a well-posed model."*
- **Note**: On positive thermodynamic states $\rho > 0, e > 0$ (and $\varepsilon < \min(\rho, e)$ for the stabilized model), the exact derivatives of Equations (20)–(21) are:
  $$\partial_e s = \frac{1}{(\gamma - 1)e}, \qquad \partial_e^2 s = -\frac{1}{(\gamma - 1)e^2}, \qquad \partial_\rho(\rho^2 \partial_\rho s) = -1,$$
  with Gibbs temperature $T = (\gamma - 1)e$, pressure $p = (\gamma - 1)\rho e$, and acoustic sound speed squared $c^2 = \gamma(\gamma - 1)e$. Thus Equation (19) holds if and only if $\gamma > 1$. When $0 < \gamma < 1$, both $\partial_e s > 0$ and $\partial_e^2 s \le 0$ fail, temperature and pressure become negative, and $c^2 < 0$ renders the 1D Euler flux Jacobian elliptic (complex eigenvalues $u \pm i\sqrt{-c^2}$ at $u = 0$). At $\gamma = 1$, the exponent $1/(\gamma - 1)$ is singular (and under real totalized division yields $\partial_e s = 0$, failing $\partial_e s > 0$). (On the clamped region $\rho < \varepsilon$ or $e < \varepsilon$ with $\varepsilon > 0$, partial derivatives vanish identically, which also fails the strict inequalities in Equation (19).)
- **Formalized disproofs & repair** (`Papers/arxiv-2012.05343/CompleteEOS.lean`):
  - `not_isThermoAdmissibleAt_perfectGasEntropy_of_le_one`: for every $\rho > 0$, $e > 0$, and $\gamma \le 1$, `perfectGasEntropy γ` fails `IsThermoAdmissibleAt`.
  - `perfectGasEntropy_nonphysical_of_pos_lt_one`: proves $\partial_e s < 0$, $\partial_e^2 s > 0$, $T < 0$, $p < 0$, and $c^2 < 0$ for all $0 < \gamma < 1$ and $\rho, e > 0$.
  - `counterexample_perfectGasEntropy_half`: explicit positive-state counterexample ($\gamma = 1/2 > 0$, $\varepsilon = 1/4$, $\rho = 1$, $e = 1$, $U = (1, 0, 1)$) violating `IsThermoAdmissibleAt` for both `perfectGasEntropy` and `stabilizedPerfectGasEntropy`, with $c^2 = -1/4$ and purely imaginary Euler Jacobian eigenvalues $\pm \frac{1}{2}i$.
  - `isThermoAdmissibleAt_perfectGasEntropy_iff` and `isThermoAdmissibleAt_stabilizedPerfectGasEntropy_iff`: exact repaired equivalences showing admissibility holds if and only if $1 < \gamma$.

---

### 2. Section 5.1, Equation (25) (lines 434 & 443–456): Reversed `(u_L, u_R) = (1, 0)` vs. `(0, 1)` for Burgers Rarefaction Shock

- **Source location**: `main.tex`, Section 5.1, lines 434 and 443–456 (Equation (25), `arXiv:2012.05343v1`).
- **Source statement**: Line 434 states that for Burgers' equation when $u_L < u_R$ one can recover a nonphysical rarefaction shock violating Equation (3) ($\partial_t \eta + \nabla\cdot q \le 0$). Equation (25) then initializes the test profile as:
  $$u = \begin{cases} u_L = 1 & \text{if } x < \frac{1}{2}t, \\ u_R = 0 & \text{if } x \ge \frac{1}{2}t. \end{cases}$$
- **Note**: With $(u_L, u_R) = (1, 0)$, one has $u_R < u_L$ rather than $u_L < u_R$. For a Rankine–Hugoniot step wave of Burgers' equation moving at speed $s = (u_L + u_R)/2 = 1/2$ with quadratic entropy $(\eta, q) = (u^2, \frac{2}{3}u^3)$, the space-time cell boundary entropy integral over any Cartesian cell $c_{i,n}$ equals
  $$\int_{\partial c_{i,n}} \hat{\bm{q}}\cdot d\bm{A} = -\frac{(u_L - u_R)^3}{6} \int_{t_n}^{t_{n+1}} \mathbf{1}_{x_i < s t \le x_{i+1}}\,dt.$$
  Consequently, $(u_L, u_R) = (1, 0)$ is a physical entropy-dissipative Lax shock satisfying $\int_{\partial c_{i,n}} \hat{\bm{q}}\cdot d\bm{A} \le 0$ on every cell and $\mathcal{L}_{\mathrm{ent}} = 0$. The intended rarefaction shock violating the entropy condition is $(u_L, u_R) = (0, 1)$ (which retains $s = 1/2$, satisfies $u_L < u_R$, achieves $\mathcal{L}_{\mathrm{cvPINN}} = 0$, and incurs $\mathcal{L}_{\mathrm{ent}} > 0$).
- **Formalized disproofs & repair** (`Papers/arxiv-2012.05343/Benchmarks.lean`):
  - `burgers_eq25_literal_satisfies_entropy`: proves that on `symTwoByOneMesh` (`[-1, 1] × [0, 1]`), the literal profile $(u_L, u_R) = (1, 0)$ has $s = 1/2$, $u_R < u_L$, `cvPINNLoss = 0`, and `entropyPenaltyLoss = 0`.
  - `entropyPenaltyLoss_burgers_laxShock_eq_zero`: proves `entropyPenaltyLoss = 0` on every `CartesianSpaceTimeMesh` whenever $u_R \le u_L$.
  - `entropyPenaltyLoss_burgers_rarefactionShock_pos`: proves $0 < \int_{\partial c_{i,n}} \hat{\bm{q}}\cdot d\bm{A}$ and $0 < \mathcal{L}_{\mathrm{ent}}$ whenever $u_L < u_R$ on any cell crossed by the shock line.
  - `burgers_eq25_corrected_violates_entropy`: verifies that $(u_L, u_R) = (0, 1)$ on `symTwoByOneMesh` preserves $s = 1/2$, $u_L < u_R$, and `cvPINNLoss = 0`, while yielding cell entropy integral $1/6 > 0$ and `0 < entropyPenaltyLoss`.

---

### 3. Appendix C, Equation (32) (lines 887–894): Omitted $\Delta t$, Flux-Difference Sign, and Viscous Stencil Indices

- **Source location**: `main.tex`, Appendix C, lines 885–894 (Equation (32), `arXiv:2012.05343v1`).
- **Source statement**: For solving the Euler equations $\partial_t \bm{u} + \partial_x \bm{F}(\bm{u}) = 0$ on grid points $\{x_i\}$ with spacing $\Delta x$ and timestep $\Delta t$, Equation (32) prints:
  $$\bm{u}_{i,n+1} = \bm{u}_{i,n} + \frac{1}{2\Delta x}\bigl(\bm{F}(\bm{u})_{i+1,n} - \bm{F}(\bm{u})_{i-1,n}\bigr) + \frac{\nu}{\Delta x^2}\bigl(\bm{u}_{i,n+1} - 2\bm{u}_{i,n} + \bm{u}_{i,n-1}\bigr).$$
- **Note**: Three typographical slips appear in Equation (32):
  1. Both right-hand-side increments omit the time-step factor $\Delta t$ (required for dimensional consistency and convergence to the time derivative $\partial_t \bm{u}$).
  2. The centered flux difference carries $+$ instead of $-$, which corresponds to $\partial_t \bm{u} - \partial_x \bm{F}(\bm{u}) = 0$ rather than $\partial_t \bm{u} + \partial_x \bm{F}(\bm{u}) = 0$.
  3. The viscous term writes the temporal stencil $(\bm{u}_{i,n+1} - 2\bm{u}_{i,n} + \bm{u}_{i,n-1})$ instead of the spatial Laplacian stencil $(\bm{u}_{i+1,n} - 2\bm{u}_{i,n} + \bm{u}_{i-1,n})$, breaking spatial diffusion and discrete mass/momentum/energy conservation across grid cells.
  The standard explicit viscously regularized centered difference (FTCS) repair is
  $$\bm{u}_{i,n+1} = \bm{u}_{i,n} - \frac{\Delta t}{2\Delta x}\bigl(\bm{F}(\bm{u})_{i+1,n} - \bm{F}(\bm{u})_{i-1,n}\bigr) + \frac{\nu\Delta t}{\Delta x^2}\bigl(\bm{u}_{i+1,n} - 2\bm{u}_{i,n} + \bm{u}_{i-1,n}\bigr).$$
- **Formalized disproofs & repair** (`Papers/arxiv-2012.05343/InverseBenchmarks.lean`):
  - `IsLiteralAppCFDStep` vs. `repairedAppCFDStep`: literal Equation (32) vs. repaired conservative FTCS viscous step.
  - `literalAppCFDStep_fails_vs_repaired`: provides an explicit counterexample to `IsLiteralAppCFDStep` on the exact smooth Argon contact wave `eulerContactWave argonGamma` (where `repairedAppCFDStep` is exact across every stencil cell), and constructs uniform positive Euler states over `ZMod 3` satisfying `IsLiteralAppCFDStep` whose discrete total mass fails to be conserved ($\sum_i (\bm{u}_{\mathrm{next}})_i^0 \ne \sum_i (\bm{u}_{\mathrm{curr}})_i^0$).
  - `appCFD_const_preservation`, `sum_repairedAppCFDStep_zmod`, `repairedAppCFDStep_eulerContactWave`, `tendsto_repairedAppCFD_residual`, and `tendsto_repairedAppCFD_residual_inviscid`: prove constant preservation, exact periodic discrete conservation over `ZMod N`, exact propagation of `eulerContactWave`, second-order Taylor consistency to $\partial_t \bm{u} + \partial_x \bm{F}(\bm{u}) - \nu_0 \partial_x^2 \bm{u}$, and vanishing-viscosity convergence.

## Source & Attribution

- **Title**: *Thermodynamically consistent physics-informed neural networks for hyperbolic systems*
- **Author(s)**: Ravi G. Patel, Indu Manickam, Nathaniel A. Trask, Mitchell A. Wood, Myoungkyu Lee, Ignacio Tomas, Eric C. Cyr
- **Copyright**: Copyright © 2020 Ravi G. Patel, Indu Manickam, Nathaniel A. Trask, Mitchell A. Wood, Myoungkyu Lee, Ignacio Tomas, Eric C. Cyr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.05343 (`arXiv:2012.05343v1`, submitted 2020-12-09); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All Lean declarations are exported via [`Papers.arxiv_2012_05343`](Papers/arxiv_2012_05343/) and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

The formalization covers all analytical, variational, thermodynamic, and finite-difference mathematical results in `main.tex` (Sections 2–6 and Appendices B–C, together with the inverse penalty weights from Appendix A Table 6; Equations (1)–(32) and Tables 6–8), including concrete `NeuralNetwork.ANN` forward and inverse witnesses and explicit counterexamples/repairs for three statement discrepancies documented in `## Formalization Notes`.

Certain empirical, architectural, and geometric details of the preprint are outside the formalized scope: numerical Adam optimization trajectories, multi-trial MSE plots, `64×8`/`4×4` training setups, and the empirical hyperparameter tables in Appendix A (Tables 1–5; general smoothness and quadrature convergence theorems hold for arbitrary `NeuralNetwork.ANN`, while concrete witnesses use 1- and 2-layer networks); composite Gaussian quadrature in Section 3.2 (composite midpoint and trapezoidal quadrature are formalized); general curved piecewise-smooth boundaries in Equation (5) and `pyGMSH` unstructured triangular mesh generation in Section 5.4 (Gauss divergence integral balances are proved for affine parallelepiped and 1D Cartesian space-time control volumes); and SPARTA DSMC Argon or LAMMPS molecular dynamics copper simulations.

## Section-to-Module Map

| Source section | Equations / Tables | Module | Highlights |
|:--- |:--- |:--- |:--- |
| §2 (Part 1) | Eqns. (1)–(4) (`eq:pde`, `eq:limpde`, `eq:pdie`, `spacetimeClaw`) | [`SpaceTimePDE.lean`](Papers/arxiv_2012_05343/SpaceTimePDE.lean) | Space-time generalized divergence, extended flux $\hat{\bm{F}}$ and entropy flux $\hat{\bm{q}}$, smooth conservation, convex-entropy viscous dissipation, $\varepsilon \to 0^+$ weak entropy inequality |
| §2 (Part 2) | Eqns. (4)–(5) (`spacetimeClawint`) | [`SpaceTimeBalance.lean`](Papers/arxiv_2012_05343/SpaceTimeBalance.lean) | Facet boundary integrals on affine parallelepipeds, exact Gauss divergence theorem (`cellBoundaryFluxInt_eq_integral_spaceTimeDiv`), 1D Cartesian cells, Burgers rarefaction check |
| §3.1–3.2 | Eqns. (6)–(8) (`eq:oldpinn`, `sec:cvpinns`, `eq:cvPINNloss`) | [`ControlVolumePINN.lean`](Papers/arxiv_2012_05343/ControlVolumePINN.lean) | Scattered RMS $\ell_2(\mathcal{D})$ norm, classical PINNs (`NeuralNetwork.ANN`), general and 1D Cartesian cvPINN losses, telescoping conservation, composite midpoint & trapezoidal $O(M^{-2})$ convergence |
| §3.2 | Eqns. (9)–(15) (`eq:avisc`, `spacetimeClawVisc`, `eq:eres`, `TVDbound`, `eq:pderesTVD`) | [`ControlVolumePINNPenalties.lean`](Papers/arxiv_2012_05343/ControlVolumePINNPenalties.lean) | Reisner–Serencsa–Shkoller artificial viscosity flux, entropy inequality penalty, distributional and discrete 1D TVD penalties, forward cvPINN loss minimization and `ANN` witness |
| §4 (Euler) | Eqns. (17)–(19) (`eq:euler`, `eq:eulerEnt`, `eq:EOSconst`) | [`EulerCompleteEOS.lean`](Papers/arxiv_2012_05343/EulerCompleteEOS.lean) | 1D Euler system closed by complete EOS via Gibbs relations, Harten entropy pair $(-\rho s, -Ms)$ compatibility & strict convexity, admissibility constraints, sound speed $c^2$, hyperbolicity vs. ellipticity |
| §4 (EOS & Inv.) | Eqns. (16), (19)–(23) (`inverse`, `eq:eosPgas`, `eq:eosIdeal`, `eq:resIR`, `eq:resR`) | [`CompleteEOS.lean`](Papers/arxiv_2012_05343/CompleteEOS.lean) | Perfect-gas & $\varepsilon$-stabilized EOS, sharp $\gamma > 1$ admissibility vs. $0 < \gamma \le 1$ counterexample, regularized inverse loss $\mathcal{L}_{\mathrm{inv}}$, `tanh` `ANN` EOS realizations |
| §5 | Eqns. (24)–(29) (`sec:ent`, `eq:rareshock`, `eq:riemann`, `eq:burgers`) | [`Benchmarks.lean`](Papers/arxiv_2012_05343/Benchmarks.lean) | Burgers quadratic entropy, Lax shock vs. rarefaction shock (`eq:rareshock` disproof/repair), centered Burgers rarefaction global balance & TVD, Sod initial data, Buckley–Leverett non-convexity & Kivva pair |
| §6, App. A–C | Eqns. (30)–(32), Tables 6–8 (`tab:inv`, `tab:dsmc`, `tab:lammps`, `app:fd`) | [`InverseBenchmarks.lean`](Papers/arxiv_2012_05343/InverseBenchmarks.lean) | DSMC Argon ($\gamma = 5/3$) admissibility/hyperbolicity, LAMMPS copper IBVP & wall ghost flux, literal Eqn. (32) disproof vs. repaired FTCS conservation & consistency, joint `ANN` Argon inverse witness |
