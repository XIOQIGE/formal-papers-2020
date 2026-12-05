# *The Switch Point Algorithm* (`arXiv:2011.10022`)

## Formalization Notes

Three compiled-source formula discrepancies in `paper.tex` (`arXiv:2011.10022`, dated January 26, 2021, revised April 28, 2021, Mahya Aghaee and William W. Hager) were identified during formalization, proved false via explicit counterexamples on genuine carriers under the paper's standing hypotheses, and formalized in amended form under standard Lean axioms.

---

### 1. Section 4: Unrescaled Boundary Time in Case 2 Free-Terminal-Time Costate (`T` vs `1`)

- **Source location**: `paper.tex`, Section 4, unnumbered display on lines 1379 and 1381:
  \[
    \m{y}_1(T) = \nabla C(\m{\bar{x}}(T)), \qquad \m{y}_2(T) = \m{0}.
  \]
- **Note**: After applying the time rescaling $t = \tau T$ to `[0, 1]` (`(4.1)`, `(4.3)` and `(4.7)`), the terminal boundary condition of the rescaled Case 2 generalized costate ODE (`(4.5)` for Case 1 uses $\m{p}(1) = \nabla C[\m{\bar{x}}(1)]$) must also be imposed at $\tau = 1$, i.e. $\m{y}_1(1) = \nabla C(\m{\bar{x}}(1))$ and $\m{y}_2(1) = \m{0}$. Writing $T$ instead of $1$ leaves $\m{y}$ defined on $[0, \bar{T}]$ rather than $[0, 1]$, so the derivative identity $\left.\frac{dC}{dT}\right|_{T=\bar{T}} = \int_0^1 \C{H}(\m{\bar{x}}(\tau), \m{\bar{p}}(\tau), \m{y}(\tau), \tau)\,d\tau$ (lines 1389–1394) does not hold as written whenever $\bar{T} \ne 1$.
- **Counterexample and formalization**: In [`Papers/arxiv-2011.10022/FreeTerminalTime.lean`](Papers/arxiv_2011_10022/FreeTerminalTime.lean), theorem [`erratum_unrescaled_case2_terminalTime_boundary`](Papers/arxiv_2011_10022/FreeTerminalTime.lean#L826-L889) exhibits an explicit 1D problem on `E = ℝ` with $\bar{T} = 2$, $f_0(x, p, \tau) = x$, $x_0 = 1$, $C(x) = x$ (where $x_T(\tau) = e^{T\tau}$ and $\left.\frac{dC}{dT}\right|_{T=2} = e^2$): the literal terminal condition $y_1(2) = 1$ yields $\int_0^1 \C{H}\,d\tau = e^4 \ne e^2$, whereas the amended condition $y_1(1) = 1$ (`IsFreeTimeCase2GenCostateSol` and `hasDerivAt_cost_case2_terminalTime`) yields $e^2$.

---

### 2. Section 5: Lower Summation Limit in Smooth Discrete TV Objective (`j = 1` vs `j = 0`)

- **Source location**: `paper.tex`, Section 5, Eq. `(5.2)` (lines 1437–1448):
  \[
    \min C(\m{x}_N) + \rho \sum_{i=1}^m \sum_{j = 1}^{N-2} v_{ij} + w_{ij}, \qquad \m{u}_{l+1} - \m{u}_l = \m{v}_l - \m{w}_l,\; \m{v}_l, \m{w}_l \ge \m{0}\quad (0 \le l \le N - 2).
  \]
- **Note**: Line 1437 starts the inner penalty sum at $j = 1$ ($\sum_{j=1}^{N-2}$) instead of $j = 0$ ($\sum_{j=0}^{N-2}$, matching $0 \le l \le N - 2$ in lines 1443 and 1448 and the $N - 1$ difference terms $\sum_{l=0}^{N-2} \lVert \m{u}_{l+1} - \m{u}_l \rVert_1$ in `(5.1)`). Omitting the $j = 0$ penalty term allows $\m{u}_1 - \m{u}_0$ to vary without TV penalty cost, breaking equivalence between `(5.1)` and `(5.2)` whenever $\rho > 0$ and $\m{u}_1 \ne \m{u}_0$.
- **Counterexample and formalization**: In [`Papers/arxiv-2011.10022/EulerRegularization.lean`](Papers/arxiv_2011_10022/EulerRegularization.lean), theorem [`erratum_literalSmoothEulerTV_min_lt_eulerTV_min`](Papers/arxiv_2011_10022/EulerRegularization.lean#L355-L420) constructs an explicit linear-dynamics discrete control problem on `E = ℝ × ℝ` with $N = 2$, $m = 1$, $\rho = 2 > 0$, closed bounded constraints $u_j \in [0, 1]$, and terminal cost $C(x_1, x_2) = 2x_2 - x_1$: the exact discrete TV objective `(5.1)` (`eulerTVObjective`) attains minimum $0$, whereas the literal lower limit $j = 1$ (`literalSmoothEulerTVObjective`) attains strictly smaller minimum $-1$ (at $u_0 = 0, u_1 = 1$). Summing over all $l \in \{0, \dots, N - 2\}$ (`Fin (N - 1)`) yields `smoothEulerTVObjective`, restoring exact `IsLeast` and `sInf` equivalence ([`isLeast_smoothEulerTVObjective_iff`](Papers/arxiv_2011_10022/EulerRegularization.lean#L573-L591), [`sInf_smoothEulerTVObjective_eq`](Papers/arxiv_2011_10022/EulerRegularization.lean#L614-L637)).

---

### 3. Section 6.4: Goddard's Rocket Gravity Parenthesization and Singular Drag Exponent

- **Source location**: `paper.tex`, Section 6.4 (lines 1900 and 1959).
- **Discrepancies**:
  1. Line 1959 prints $u_{\mathrm{sing}}(t) = \sigma v^2(t) e^{h(t)/h_0} + mg + \cdots$ with $+h(t)/h_0$ instead of $-h(t)/h_0$ (whereas drag on line 1900 is $\sigma v^2 e^{-h(t)/h_0}$). Theorem [`erratum_goddard_singular_thrust_pos_exp`](Papers/arxiv_2011_10022/SingularArcBenchmarks.lean#L957-L969) proves this discrepancy at $h = h_0 = 1, v = 1, m = 2$, whereas [`goddard_secondDeriv_eq_zero_iff`](Papers/arxiv_2011_10022/SingularArcBenchmarks.lean#L888-L953) proves $\ddot{\C{S}} = 0 \iff u = u_{\mathrm{sing}}$ with $e^{-h/h_0}$.
  2. Line 1900 prints $\dot{v}(t) = \frac{1}{m}[u(t) - \sigma v^2 e^{-h(t)/h_0} - g]$ placing $-g$ inside $\frac{1}{m}[\cdots]$ instead of $\frac{1}{m}[u(t) - \sigma v^2 e^{-h(t)/h_0}] - g$. Theorem [`erratum_goddard_literal_bracketed_gravity`](Papers/arxiv_2011_10022/SingularArcBenchmarks.lean#L974-L982) proves that at $m = 2$, the literal bracketed right-hand side disagrees with standard gravity $\frac{u - D}{m} - g$ required by the $mg$ terms in lines 1959–1960.

## Source & Attribution

- **Title**: *The Switch Point Algorithm*
- **Author(s)**: Mahya Aghaee, William W. Hager
- **Copyright**: Copyright © 2021 Mahya Aghaee, William W. Hager (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.10022 (`arXiv:2011.10022`, dated January 26, 2021, revised April 28, 2021; `updated_date: 2021-06-26`); DOI: https://doi.org/10.1137/21M1393315; SIAM Journal on Control and Optimization, 59 (2021), 2570-2593
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Mathematical scope**: All compiled mathematical definitions, lemmas, propositions, theorems, remarks, analytical derivations, and singular-arc test problem models (Sections 1–6) of `arXiv:2011.10022` are formalized in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.AbsolutelyContinuousOnInterval`, `ODE.IsCaratheodoryLipschitzOn`, `ContinuousLinearMap`, `EuclideanSpace ℝ (Fin n)`). Empirical MATLAB ODE45/PASA timing tables and plots (Tables 1–3 and Figures 1–5) are outside formal theorem proving; Section 6 analytical problem formulations, switching-function derivatives, singular feedback laws, switching equations, and multi-dimensional Theorem 2.4 / Theorem 4.1 instantiations are formalized in full. Three minor compiled-source formula discrepancies in Sections 4, 5, and 6.4 are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

Root import: [`Papers/arxiv-2011.10022.lean`](Papers/arxiv_2011_10022/) (all declarations inside `namespace Papers.arxiv_2011_10022`).

| Module | Source Section | Mathematical Content |
|:--- |:--- |:--- |
| [`MayerProblem.lean`](Papers/arxiv_2011_10022/MayerProblem.lean) | Sections 1–2 (`(1.1)`–`(1.2)`, Lemma 2.1, Lemma 2.2) | Mayer optimal control problem, Pontryagin minimum principle, box-constrained switching structure, higher singular-arc derivatives, Rademacher/Lipschitz derivative lemma, Gronwall inequality |
| [`SwitchedODE.lean`](Papers/arxiv_2011_10022/SwitchedODE.lean) | Section 2 (`(2.1)`, Corollary 2.3) | Switched nonlinear Carathéodory IVPs, radial ball retraction, piecewise ODE splicing, tube stability and uniqueness |
| [`SwitchedAdjoint.lean`](Papers/arxiv_2011_10022/SwitchedAdjoint.lean) | Section 2 (Case 1 costate, linearized defect, adjoint pairing) | Switched forward linear IVPs, backward dual costate ODEs, homogeneous vanishing, bilinear adjoint pairing |
| [`StateRegularity.lean`](Papers/arxiv_2011_10022/StateRegularity.lean) | Sections 2–3 (`HasStateRegularity`, `(3.1)`) | Case 1 feedback reduction, `switchedHamiltonian`, `perturbSwitch`, extended `stateTube`, Case 1 regularity & costate existence, Case 2 coupled field & generalized costate definitions |
| [`PerturbedFlow.lean`](Papers/arxiv_2011_10022/PerturbedFlow.lean) | Section 2 (`(2.12)`–`(2.14)`) | Uniform Banach tube bounds, perturbed switched flow existence, switch-jump linear approximation, `switchedTrajectory` |
| [`Case1Derivative.lean`](Papers/arxiv_2011_10022/Case1Derivative.lean) | Section 2 (Theorem 2.4, `(2.9)`–`(2.10)`, Remark 2.1) | Case 1 two-sided switch-point objective derivative, Banach initial-state Fréchet gradient (`∇_{x₀} C = p(0)`), control-affine costate discrepancy identity |
| [`Case2Derivative.lean`](Papers/arxiv_2011_10022/Case2Derivative.lean) | Section 3 (`(3.2)`–`(3.4)`, Remark 3.1) | Generalized State Regularity reduction to coupled Case 1 regularity, generalized costate `(y₁, y₂)` existence & uniqueness, Case 2 switch-point derivative, state-only reduction |
| [`Case2Sensitivity.lean`](Papers/arxiv_2011_10022/Case2Sensitivity.lean) | Section 3 (`(3.5)`–`(3.7)`) | Coupled defect integral, adjoint integration by parts, initial-costate Fréchet gradient (`∇_{p₀} C = y₂(0)`), 2D witness |
| [`FreeTerminalTime.lean`](Papers/arxiv_2011_10022/FreeTerminalTime.lean) | Section 4 (`(4.1)`, Theorem 4.1, Remark 4.1, `(4.7)`) | Horizon rescaling `t = τ T`, piecewise Hamiltonians, Case 1 & Case 2 free-terminal-time objective derivatives, vanishing Hamiltonian optimality, Section 4 boundary discrepancy counterexample |
| [`EulerRegularization.lean`](Papers/arxiv_2011_10022/EulerRegularization.lean) | Section 5 (`(5.1)`–`(5.2)`) | Explicit Euler rollout, discrete total-variation penalty, positive-negative increment split, `(5.2)` lower-index counterexample, repaired equivalence |
| [`DiscreteCostate.lean`](Papers/arxiv_2011_10022/DiscreteCostate.lean) | Section 5 | Discrete KKT backward costate recursion and Fréchet sensitivity wrt initial state |
| [`CatalystMixing.lean`](Papers/arxiv_2011_10022/CatalystMixing.lean) | Section 6.1 (`(6.1)`–`(6.4)`) | Catalyst Mixing problem on `EuclideanSpace ℝ (Fin 2)`, switching derivatives, Case 2 singular law, Jackson's constant singular control & switching times `s₁, s₂`, SPA1 switch derivative |
| [`SingularArcBenchmarks.lean`](Papers/arxiv_2011_10022/SingularArcBenchmarks.lean) | Sections 6.2–6.4 (`(6.5)`–`(6.6)`) | Jacobson problem & IVT switch root in `(1.41, 1.42)`, Bressan problem (`s₁ = T/3` via Theorem 2.4 & Pontryagin optimality), Goddard mass monotonicity, penalty `(6.5)`, singular thrust & formalization notes, Theorem 4.1 instantiation |

## Verification

Build and audit under Lean `v4.36.0` (`module` system):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2011_10022'
lake exe axioms --module 'Papers.arxiv_2011_10022'
```
