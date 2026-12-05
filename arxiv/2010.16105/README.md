# Mixed Platoon Control of Automated and Human-Driven Vehicles at a Signalized Intersection (`arXiv:2010.16105`)

Lean 4 formalization (under standard Lean axioms) of the dynamical modeling, open-loop stability and controllability theory, green-phase equilibrium throughput optimization, constrained Bolza fuel-optimal control framework, event-triggered green-window control algorithm, and travel-time delay bounds from `arXiv:2010.16105`.

## Formalization Notes

Source preprint: Chaoyi Chen, Jiawei Wang, Qing Xu, Jianqiang Wang, and Keqiang Li, *"Mixed platoon control of automated and human-driven vehicles at a signalized intersection: dynamical analysis and optimal control"*, `arXiv:2010.16105` (https://arxiv.org/abs/2010.16105; compiled LaTeX source `elsarticle-template_revised_v2.tex`).

Below we record five statement discrepancies encountered in `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`), together with their compiling Lean 4 counterexamples on physical car-following carriers and the corresponding amended theorems in `namespace Papers.arxiv_2010_16105`.

---

### 1. Open-Loop Lyapunov Stability of the Full $(2n + 2)$-State Platoon vs. Subsystem and Velocity-Headway Quotient

- **Source location**: Section 3.1, Theorem 1 (, lines 431–434), post-proof discussion (line 470), and Appendix A (, lines 1209–1268) of `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`).
- **Note**: Theorem 1 and line 470 state that under zero external control input $u(t) = 0$, the full $(2n + 2)$-dimensional linearized mixed-platoon system $\dot{X}(t) = A X(t)$ (, lines 308–369) is Lyapunov stable (Definition 1, , lines 418–421) if and only if $\alpha_1 > 0$ and $\alpha_2 > 0$. In `platoonMatrixA`, the top-left $2 \times 2$ open-loop leading-CAV block is $C_1 = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ ($\dot{x}_0 = v_0, \dot{v}_0 = 0$), which is a non-semisimple Jordan block at eigenvalue $\lambda = 0$ ($C_1 \neq 0, C_1^2 = 0$). Any small nonzero initial CAV velocity perturbation $v_0(0) = \eta \neq 0$ produces unbounded linear position drift $x_0(t) = x_0(0) + \eta t$, so the origin of $\mathbb{R}^{2n+2}$ is never Lyapunov stable for $\dot{X} = A X$ for any platoon size $n \in \mathbb{N}$ or sensitivity parameters $(\alpha_1, \alpha_2, \alpha_3) \in \mathbb{R}^3$.
- **Compiling counterexamples** (`Papers/arxiv_2010_16105/Stability.lean`):
  - `Papers.arxiv_2010_16105.not_isLyapunovStableAt_platoonMatrixA` (counterexample to `IsLyapunovStableAt` for all $n \in \mathbb{N}$ and all $\alpha_1, \alpha_2, \alpha_3 \in \mathbb{R}$),
  - `Papers.arxiv_2010_16105.table2OVM_equilibrium_and_not_isLyapunovStableAt` (instantiates the disproof at the calibrated Table 2 OVM uniform-flow equilibrium, where $F_{\mathrm{OVM}}$ is $C^\infty$ and satisfies $\alpha_1 > 0, \alpha_2 > 0$).
- **Amended statements** (`Papers/arxiv_2010_16105/Stability.lean`):
  1. **Following-HDV $2n$-state subsystem** (`hdvSubsystemMatrixA`): for $n \ge 1$, the $2n \times 2n$ HDV perturbation subsystem is asymptotically (Hurwitz) stable if and only if $\alpha_1 > 0 \wedge \alpha_2 > 0$, independent of $n$ and $\alpha_3$ (`isHurwitzStable_hdvSubsystemMatrixA_iff`, `isAsymptoticallyStableAt_hdvSubsystemMatrixA_iff`).
  2. **Spectral characterization of `platoonMatrixA`**: for $n \ge 1$, `platoonMatrixA` has characteristic polynomial $X^2 (X^2 + \alpha_2 X + \alpha_1)^n$ (`charpoly_platoonMatrixA`), with root multiplicity $2$ at $0$ and strictly negative real parts for all $2n$ nonzero complex roots if and only if $\alpha_1 > 0 \wedge \alpha_2 > 0$ (`rootMultiplicity_zero_and_re_neg_platoonMatrixA_iff`).
  3. **Velocity-headway $(2n + 1)$-state quotient** (`reducedPlatoonMatrixA`): dropping only the cyclic absolute CAV position $x_0$ yields a $(2n + 1) \times (2n + 1)$ matrix with a simple (semisimple) zero eigenvalue that **is** Lyapunov stable at $0$ whenever $\alpha_1 > 0$ and $\alpha_2 > 0$, with every open-loop trajectory converging exponentially to the uniform-speed equilibrium subspace (`isLyapunovStableAt_reducedPlatoonMatrixA`, `tendsto_reducedPlatoonTrajectory_proj`).

---

### 2. Omitted Nonvanishing Headway-Sensitivity Condition $\alpha_1 \neq 0$ in Controllability ($n \ge 1$)

- **Source location**: Section 3.2, Theorem 2 (, , lines 496–549) of `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`).
- **Note**: Theorem 2 states that the $1 + n$ mixed-platoon system $(A, B)$ is controllable whenever $\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$. In the Popov–Belevitch–Hautus proof (lines 513–540), substituting $\lambda \rho_{11} = \alpha_1 \rho_{12}$ into $\rho_{01} + \rho_{11} + \alpha_3 \rho_{12} = 0$ by multiplying by $\alpha_1$ and concluding $\rho_{01} = 0$ from $-\lambda \rho_{01} = 0$ implicitly drops the zero-eigenvalue case $\lambda = 0, \alpha_1 = 0$. Whenever $\alpha_1 = 0$ and $n \ge 1$, the nonzero real vector $\rho = [\alpha_2 - \alpha_3, 0, -\alpha_2, 1, 0, \ldots, 0]^{\top} \in \mathbb{R}^{2n+2}$ satisfies $\rho^{\top} A = 0$ and $\rho^{\top} B = 0$, and the linear functional $(\alpha_2 - \alpha_3) x_0(t) - \alpha_2 \tilde{d}_1(t) + \tilde{v}_1(t)$ is conserved along every controlled trajectory regardless of $u(t)$, even when $\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 = -\alpha_2 \alpha_3 + \alpha_3^2 \neq 0$.
- **Compiling counterexamples** (`Papers/arxiv_2010_16105/Controllability.lean`):
  - `Papers.arxiv_2010_16105.not_isContinuousTimeControllable_platoon_of_alpha1_eq_zero` and `Papers.arxiv_2010_16105.platoon_zeroAlpha1_invariant_eq_init`,
  - `Papers.arxiv_2010_16105.not_isContinuousTimeControllable_zeroStiffnessCF` (exhibits the $C^\infty$, strictly headway-increasing equilibrium car-following law `zeroStiffnessCF` $F(d, \dot{d}, v) = (d - d^*)^3 + 2\dot{d} - (v - v^*)$, which has $\alpha_1 = 0, \alpha_2 = 3, \alpha_3 = 2$ and $\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 = -2 \neq 0$, yet is uncontrollable for every $n \ge 1$).
- **Amended statements** (`Papers/arxiv_2010_16105/Controllability.lean`):
  - At $n = 0$, $(A, B)$ is unconditionally controllable (`isContinuousTimeControllable_platoon_zero`).
  - For $n \ge 1$, $(A, B)$ is controllable if and only if $\alpha_1 \neq 0 \wedge \alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$ (`isControllable_platoon_iff`, `isContinuousTimeControllable_platoon_iff`), which simplifies to $\alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$ under positive headway stiffness $\alpha_1 > 0$ (`isContinuousTimeControllable_platoon_iff_of_alpha1_pos`) and holds unconditionally on the calibrated Table 2 OVM (`isContinuousTimeControllable_table2OVMPlatoon`).

---

### 3. Inverse Hyperbolic Tangent $\mathrm{artanh}$ Written as $\arctan$ in OVM Equilibrium Headway

- **Source location**: Section 3.3.2, Equation (25) (, line 759) of `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`).
- **Note**: Substituting the equilibrium condition $\dot{v}_i = \kappa(V_{\mathrm{des}}(d_i) - v_i) = 0$ into $V_{\mathrm{des}}(d_i) = V_1 + V_2 \tanh(C_1(d_i - L_{\mathrm{veh}}) - C_2)$ (, line 287) is written in Equation (25) with the circular inverse tangent $\arctan\left(\frac{v_i - V_1}{V_2}\right)$ instead of the inverse hyperbolic tangent $\mathrm{artanh}\left(\frac{v_i - V_1}{V_2}\right)$. Because $\tanh(\arctan x) = x$ holds over $\mathbb{R}$ if and only if $x = 0$, the literal $\arctan$ expression satisfies $F_{\mathrm{OVM}}(d_i, 0, v_i) = 0$ only at $v_i = V_1$, and its resulting green-phase passing count $v T_{\mathrm{Green}} / d(v)$ grows without bound as $v \to +\infty$ rather than attaining a finite maximum.
- **Compiling counterexamples** (`Papers/arxiv_2010_16105/TerminalVelocity.lean`):
  - `Papers.arxiv_2010_16105.isCarFollowingEquilibrium_ovmHeadwayArctan_iff` and `Papers.arxiv_2010_16105.not_isCarFollowingEquilibrium_table2_ovmHeadwayArctan_ten` (disproving equilibrium at $v_i = 10\,\mathrm{m/s}$ under the calibrated Table 2 OVM parameters),
  - `Papers.arxiv_2010_16105.tendsto_throughputOfHeadway_table2_ovmHeadwayArctan_atTop` and `Papers.arxiv_2010_16105.not_isMaxOn_throughputOfHeadway_table2_ovmHeadwayArctan`.
- **Amended statements** (`Papers/arxiv_2010_16105/TerminalVelocity.lean`):
  - Replacing $\arctan$ with $\mathrm{artanh}$ on $(V_1 - V_2, V_1 + V_2)$ (`ovmEquilibriumHeadway`) characterizes OVM equilibria $F_{\mathrm{OVM}}(d_i, 0, v_i) = 0$ exactly (`isCarFollowingEquilibrium_ovm_iff`) and yields a unique global green-phase throughput maximizer $v^* \in (V_1, V_1 + V_2)$ (`isMaxOn_throughputOfHeadway_ovm_iff`, `isOptimalEquilibriumVelocity_table2_nonneg_iff`, with $12 < v^* < 13$ on Table 2 in `table2OptimalVelocity_mem_Ioo_twelve_thirteen`).

---

### 4. Upstream Distance Sign Orientation in Safety and Stop-Line Constraints

- **Source location**: Section 3.3.3, Equation (30) (, line 804) and Equation (33) (, line 817) vs. Section 2.2 (lines 229, 241, 301) and Figure 4 (line 872) of `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`).
- **Note**: Section 2.2 defines forward longitudinal kinematics $\dot{x}_i(t) = v_i(t) \ge 0$ with headway $d_i(t) := x_{i-1}(t) - x_i(t)$ and stopping line at $x = 0$, whereas Equations (30) and (33) write $x_i(t) - x_{i-1}(t) - L_{\mathrm{veh}} \ge d_{\mathrm{safe}}$ and $0 \le x_0(t_{\mathrm{f}}) \le x_0^{\max}(t_{\mathrm{f}})$ (treating $x_i$ as upstream distance $D_i = -x_i$ to the stopping line). Under Section 2.2's standing definition $d_i = x_{i-1} - x_i$ and upstream control zone $x \in [-L_{\mathrm{ctrl}}, 0]$, literal Equation (30) forces negative inter-vehicle headway $d_i(t) \le -(L_{\mathrm{veh}} + d_{\mathrm{safe}}) < 0$ (excluding all nonnegative-speed OVM equilibria), and literal Equation (33) places the relaxed terminal interval downstream of the stop line ($x_0(t_{\mathrm{f}}) \ge 0$), which is unreachable on short horizons starting at $x_0(0) = -L_{\mathrm{ctrl}}$.
- **Compiling counterexamples** (`Papers/arxiv_2010_16105/OptimalControl.lean`):
  - `Papers.arxiv_2010_16105.not_exists_nonneg_ovmEquilibrium_reversedHeadway` (counterexample to literal Equation (30) on calibrated Table 2 OVM),
  - `Papers.arxiv_2010_16105.table2_shortHorizon_hard_and_literalTerminal_infeasible_and_relaxed_feasible` (counterexample to literal Equation (33) $0 \le x_0(10) \le d_{0,\max}$ across all velocity-bounded trajectories starting at $x_0(0) = -L_{\mathrm{ctrl}} = -300\,\mathrm{m}$ under calibrated Table 2 OVM + Table 4 parameters while establishing feasibility of the repaired upstream-distance constraint).
- **Amended statements** (`Papers/arxiv_2010_16105/OptimalControl.lean`):
  - Defining upstream stop-line distance `stopLineDist pos = -pos` (`stopLineDist_sub_stopLineDist_eq_headwayDist`), `IsSafePlatoonHeadwayOn` expresses Equation (30) consistently as $d_i(t) - L_{\mathrm{veh}} = D_i(t) - D_{i-1}(t) - L_{\mathrm{veh}} \ge d_{\mathrm{safe}}$ and `IsRelaxedStopLineTerminal` expresses Equation (33) as $0 \le D_0(t_{\mathrm{f}}) = -x_0(t_{\mathrm{f}}) \le d_{0,\max}$, jointly satisfied for all $n \in \mathbb{N}$ on the calibrated Table 2 + Table 4 equilibrium trajectory (`isFeasiblePlatoonTrajectory_table2_optimalEquilibrium`).

---

### 5. Minimization vs. $\arg\max$ Notation in the Bolza Optimal Control Problem

- **Source location**: Section 3.3.4, Equation (34) (, line 833) vs. Section 3.3.1 (lines 615, 628, 652) of `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`).
- **Note**: Equation (34) displays $\mathop{\arg\max}_{u(t)} J = \varphi(X(t_{\mathrm{f}})) + \int_{t_0}^{t_{\mathrm{f}}} L(X(t), u(t))\,\mathrm{d}t$, whereas Section 3.3.1 specifies $J$ as the Bolza sum of quadratic terminal tracking penalties and Akcelik platoon fuel consumption to be minimized. Maximizing $J$ over feasible trajectories strictly prefers trajectories with large terminal tracking deviations and excess fuel consumption over exact equilibrium cruising.
- **Compiling counterexample** (`Papers/arxiv_2010_16105/OptimalControlAlgorithm.lean`):
  - `Papers.arxiv_2010_16105.exists_feasible_strictly_larger_bolzaCost_table2_ovm` (on a calibrated $1 + 1$ nonlinear OVM platoon using Table 1, Table 2, and Table 4 parameters, constructs a feasible braking trajectory from the same initial state as the zero-terminal-error equilibrium trajectory whose `platoonBolzaCost` strictly exceeds the equilibrium cruise cost).
- **Amended statement** (`Papers/arxiv_2010_16105/OptimalControl.lean`):
  - `Papers.arxiv_2010_16105.IsOptimalPlatoonTrajectory` formalizes optimal platoon control as Bolza cost minimization over `IsFeasiblePlatoonTrajectory`, with terminal-relaxation dominance established in `bolzaCost_optimal_relaxed_le_hard`.

## Source & Attribution

- **Title**: *Mixed platoon control of automated and human-driven vehicles at a signalized intersection: dynamical analysis and optimal control*
- **Author(s)**: Chaoyi Chen, Jiawei Wang, Qing Xu, Jianqiang Wang, Keqiang Li
- **Copyright**: Copyright © 2020 Chaoyi Chen, Jiawei Wang, Qing Xu, Jianqiang Wang, Keqiang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.16105 (`arXiv:2010.16105`, compiled manuscript `elsarticle-template_revised_v2.tex`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Formalized analytical scope**: Covers Sections 2.2, 3.1, 3.2, 3.3 (Sections 3.3.1–3.3.4 and Tables 1, 2, and 4), 3.4 (Sections 3.4.1–3.4.2), Section 4.1 (Average Travel Time Delay), Section 4.4 (stochastic OVM sensitivity-gain dynamics), and Appendix A.
- **Out-of-scope empirical simulations**: Large-scale SUMO microscopic traffic simulations and numerical GPOPS / SNOPT nonlinear-programming runs in Section 4 (including Table 3 solver settings and Appendix B empirical simulation tables) are numerical benchmark experiments rather than formal theorems.
- **Source statement notes**: Five compiled-source statement discrepancies (leading-CAV Jordan drift in Theorem 1, omitted $\alpha_1 \neq 0$ in Theorem 2 for $n \ge 1$, $\arctan$ vs. $\mathrm{artanh}$ in Equation (25), upstream distance sign convention in Equations (30) & (33), and $\arg\max$ vs. $\arg\min$ in Equation (34)) are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

---

## Section-to-Module Mapping

| Paper Section | Mathematical Content | Lean 4 Module |
|:--- |:--- |:--- |
| Section 2.2, Table 2, Section 4.4 | Longitudinal platoon kinematics (`headwayDist`, `relVelocity`), nonlinear car-following dynamics (`IsNonlinearPlatoonTrajectory`), uniform-flow equilibria (`IsCarFollowingEquilibrium`), multivariable Fréchet linearization and $o(\cdot)$ remainder (`cfAlpha1`–`cfAlpha3`, `hasFDerivAt_carFollowing_error`, `isLittleO_carFollowing_error`), Optimal Velocity Model (`ovmDesiredVelocity`, `ovmCarFollowing`, `ovmAlpha1`), calibrated Table 2 constants, and stochastic OVM (`stochasticOVMCarFollowing`) | `Papers/arxiv_2010_16105/PlatoonModel.lean` |
| Section 2.2, Appendix A | Elementary $2 \times 2$ and $2 \times 1$ state/input blocks (`blockA1`, `blockA2`, `blockB1`, `blockB2`, `blockC1`), $(2n + 2)$-state platoon matrices (`platoonStateVec`, `platoonMatrixA`, `platoonMatrixB`), $2n$-state HDV subsystem (`hdvSubsystemMatrixA`), $(2n + 1)$-state velocity-headway quotient (`reducedPlatoonMatrixA`), block-triangular `Matrix.fromBlocks` recursions, and ODE tail projections | `Papers/arxiv_2010_16105/PlatoonStateSpace.lean` |
| Section 3.1, Appendix A | Lyapunov and asymptotic stability on `EuclideanSpace ℝ ι` (`IsLyapunovStableAt`, `IsAsymptoticallyStableAt`, Hurwitz equivalence), single-HDV stability (`isAsymptoticallyStableAt_blockA1_iff`), closed-form characteristic polynomials (`charpoly_platoonMatrixA`, `charpoly_hdvSubsystemMatrixA`, `charpoly_reducedPlatoonMatrixA`), full-platoon Jordan-drift disproof (`not_isLyapunovStableAt_platoonMatrixA`), and sharp repaired stability theorems for the $2n$-state HDV subsystem, full spectrum, and $(2n + 1)$-state velocity-headway quotient (`isLyapunovStableAt_reducedPlatoonMatrixA`, `tendsto_reducedPlatoonTrajectory_proj`) | `Papers/arxiv_2010_16105/Stability.lean` |
| Section 3.2 | Continuous-time steering controllability (`IsContinuousTimeControllable`) and Kalman Gramian equivalence (`isContinuousTimeControllable_iff_isControllable`), Popov–Belevitch–Hautus left-eigenvector and rank criteria, $\alpha_1 = 0$ uncontrollability and trajectory conservation law (`platoon_zeroAlpha1_invariant_eq_init`, `not_isContinuousTimeControllable_zeroStiffnessCF`), and complete classification $\alpha_1 \neq 0 \wedge \alpha_1 - \alpha_2 \alpha_3 + \alpha_3^2 \neq 0$ for $n \ge 1$ (`isContinuousTimeControllable_platoon_iff`) | `Papers/arxiv_2010_16105/Controllability.lean` |
| Section 3.3.2 | Steady-state green-phase passing count (`equilibriumPassingCount`), optimal equilibrium velocity (`IsOptimalEquilibriumVelocity`, `throughputOfHeadway`), green-phase-duration invariance and stationarity $d(v^*) - d'(v^*) v^* = 0$ (`equilibrium_headway_stationarity`), $\arctan$ disproof and exact $\mathrm{artanh}$ OVM headway (`ovmEquilibriumHeadway`, `isCarFollowingEquilibrium_ovm_iff`), global unimodality, and unique calibrated maximizer `table2OptimalVelocity ∈ (12, 13)` (`isMaxOn_throughputOfHeadway_table2_iff`) | `Papers/arxiv_2010_16105/TerminalVelocity.lean` |
| Sections 3.3.1, 3.3.3, 3.3.4, Tables 1 & 4 | Quadratic terminal penalty (`platoonTerminalCost`, `stateVecTerminalCost_platoonStateVec`), Akcelik drive power and transient fuel model (`akcelikDrivePower`, `akcelikFuelRate`, `platoonFuelRate`), Bolza objective (`platoonBolzaCost`, `platoonBolzaCost_eq_bolzaCost`), upstream stop-line coordinates (`stopLineDist`), safety/kinematic/terminal constraints (`IsSafePlatoonHeadwayOn`, `IsFeasiblePlatoonTrajectory`, `IsOptimalPlatoonTrajectory`), terminal-relaxation dominance (`bolzaCost_optimal_relaxed_le_hard`), and calibrated feasibility for all $n \in \mathbb{N}$ (`isFeasiblePlatoonTrajectory_table2_optimalEquilibrium`) | `Papers/arxiv_2010_16105/OptimalControl.lean` |
| Sections 3.3.4, 3.4.1, 3.4.2, 4.1 | Nonlinear $1 + 1$ OVM ODE disproof of $\arg\max$ (`exists_feasible_strictly_larger_bolzaCost_table2_ovm`), PCC and PCC+ green-phase velocity windows and shockwave distance (`pccVelocityWindow`, `mem_pccVelocityWindow_iff_arrival_in_green`, `pccPlusAdjustedDistance`), slacked mixed-platoon window bridged to `table2OptimalVelocity` (`mixedPlatoonVelocityWindow_contains_table2OptimalVelocity`), 4-state event-triggered CAV controller (`CAVControlMode`, `nextCAVControlMode`, `cavEventTriggeredAccel`), and Mean-Value-Theorem nonnegativity of Average Travel Time Delay (`averageTravelTimeDelay_nonneg_of_trajectories`) | `Papers/arxiv_2010_16105/OptimalControlAlgorithm.lean` |
| Umbrella | Re-exports all seven leaf modules under `namespace Papers.arxiv_2010_16105` | `Papers/arxiv_2010_16105.lean` |
