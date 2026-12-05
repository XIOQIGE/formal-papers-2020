# Optimum Production for a Heaped Stock-Dependent Breakable Item (`arXiv:2006.01740v1`)

Lean 4 formalization of J. N. Roul, K. Maity, S. Kar, and M. Maiti, *"Optimum Production for a heaped stock dependent breakable item through variational principle"* (`arXiv:2006.01740v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line numbers and compiled equation numbers below refer to `PAPER_05_300617.tex` (`arXiv:2006.01740v1`). Compiling counterexamples on valid parameter instances (`benchmarkProblem`, satisfying all standing assumptions of Section 2.1) are provided in [`Papers/arxiv_2006_01740/Errata.lean`](Papers/arxiv_2006_01740/Errata.lean).

### 1. Missing Factor `1 / (2 \beta_{10})` in the General Model-1 Euler–Lagrange ODE — Equation (10) (line 165)

- **Source statement**: Dividing the Euler–Lagrange condition (Equation (9), line 161) by `2 \beta_{10}`, Equation (10) writes
  $$\frac{d^2 x}{dt^2} - b_1^2 \gamma x^{2\gamma - 1} - \left(c_{10} + \frac{s_2}{T} + 2\beta_{10} d(t)\right) b_1 \gamma x^{\gamma - 1} = \frac{1}{2\beta_{10}}\left(h(t) - 2\beta_{10}(d_2 + 2 d_3 t)\right),$$
  omitting the divisor `2 \beta_{10}` on the full bracket `(c_{10} + s_2 / T + 2 \beta_{10} d(t))`.
- **Formalization note**: When `\beta_{10} \ne 0` and `x(t) > 0`, dividing Equation (9) by `2 \beta_{10}` yields `((c_{10} + s_2 / T) / (2 \beta_{10}) + d(t)) b_1 \gamma x^{\gamma - 1}` (which matches the authors' subsequent specialization in the prose following Equation (18), line 236, where `b_1 c_{10} + b_1 s_2 / T + 2 \beta_{10} b_1 d_1` sits inside `a_{11} / (2 \beta_{10})`). Formalized as `model1_euler_lagrange_ode_repaired` in [`Papers/arxiv_2006_01740/Model1.lean`](Papers/arxiv_2006_01740/Model1.lean), with counterexample `erratum_eq10_counterexample` in [`Papers/arxiv_2006_01740/Errata.lean`](Papers/arxiv_2006_01740/Errata.lean).

### 2. Omitted Exponent `\gamma` in the General Model-1 Control Formula — Equation (12) (line 176)

- **Source statement**: Equation (12) expresses the production rate from Equation (1) as
  $$u(t) = \frac{d}{dt}(x(t)) + d_1 + d_2 t + d_3 t^2 + b_1 x(t),$$
  writing `b_1 x(t)` instead of `B(x(t)) = b_1 x(t)^\gamma` from Equation (2) (line 106).
- **Formalization note**: Formalized with `B(x(t)) = b_1 x(t)^\gamma` in `control_eq_of_state_eq_general` ([`Papers/arxiv_2006_01740/Model1.lean`](Papers/arxiv_2006_01740/Model1.lean)), with counterexample `erratum_eq12_counterexample` for `\gamma = 2` in [`Papers/arxiv_2006_01740/Errata.lean`](Papers/arxiv_2006_01740/Errata.lean).

### 3. Algebraic Discrepancies in the Model-1a Closed-Form Profit Formula — Equations (23)–(24) (lines 267–279)

- **Source statement**: In Equation (24) (line 276), the exponential coefficient in `u(t)` is written `M_3 = -2 A_1 b_1 e^{b_1 T}`, and Equation (23) (line 272) evaluates the quadratic control integral `-\beta_{10} \int_0^T u(t)^2 \, dt` as
  $$-\beta_{10}\left(M_1^2 T + M_2^2 \frac{T^2}{2} + M_3^2 \frac{e^{2 b_1 T} - 1}{2 b_1} + M_1 M_2 T^2 - 2 M_2 M_3 \left(\frac{T}{b_1} e^{b_1 T} + \frac{1}{b_1^2}(1 - e^{b_1 T})\right) - 2 M_1 M_3 \frac{e^{b_1 T} - 1}{b_1}\right).$$
- **Formalization note**: Since `u(t) = 2 A_1 b_1 e^{b_1 t} - M_1 - M_2 t = -(M_1 + M_2 t + M_3 e^{b_1 t})`, the coefficient is `M_3 = -2 A_1 b_1` (without the factor `e^{b_1 T}`), the quadratic term integrates to `M_2^2 T^3 / 3` rather than `M_2^2 T^2 / 2`, and the cross-product terms inside the bracket carry `+2 M_2 M_3 (\dots) + 2 M_1 M_3 (\dots)` before multiplication by `-\beta_{10}`. Formalized in `closedFormProfit1a` and `model1a_profit_closed_form` ([`Papers/arxiv_2006_01740/Model1a.lean`](Papers/arxiv_2006_01740/Model1a.lean)), with counterexample `erratum_eq23_24_counterexample` in [`Papers/arxiv_2006_01740/Errata.lean`](Papers/arxiv_2006_01740/Errata.lean).

### 4. Sign Discrepancy in the Model-1b Boundary Constant `B` — Prose After Equation (27) (line 302)

- **Source statement**: Enforcing `x(0) = x(T) = 0` on `x(t) = A + B t - (2 d_3 - \frac{b}{2\beta_{10}})\frac{t^3}{6} + (\frac{a}{2\beta_{10}} - d_2)\frac{t^2}{2}` (Equation (27), line 299), the inline prose immediately after Equation (27) (line 302) states `A = 0` and
  $$B = \left(2 d_3 - \frac{b}{2\beta_{10}}\right)\frac{T^2}{6} + \left(\frac{a}{2\beta_{10}} - d_2\right)\frac{T}{2}.$$
- **Formalization note**: Solving `x(T) = 0` requires a minus sign on the second term:
  $$B = \left(2 d_3 - \frac{b}{2\beta_{10}}\right)\frac{T^2}{6} - \left(\frac{a}{2\beta_{10}} - d_2\right)\frac{T}{2}.$$
  On the Table 1 benchmark (`benchmarkProblem 0`), the published sign yields `x(12) = -144 \ne 0`, whereas the amended constant `B1b` satisfies `x(12) = 0` and reproduces the trajectory values in Table 3. Formalized in `B1b`, `model1b_x1b_T`, and `model1b_ode_unique` ([`Papers/arxiv_2006_01740/Model1b.lean`](Papers/arxiv_2006_01740/Model1b.lean)), with counterexample `erratum_model1b_B_counterexample` in [`Papers/arxiv_2006_01740/Errata.lean`](Papers/arxiv_2006_01740/Errata.lean).

### 5. Algebraic Discrepancies in the Model-1b Closed-Form Profit Formula — Equation (29) (line 314)

- **Source statement**: When integrating `\int_0^T u(t)^2 \, dt` for `u(t) = B + d_1 + \frac{a}{2\beta_{10}} t + \frac{b}{2\beta_{10}} \frac{t^2}{2}` (Equation (28), line 306), Equation (29) (line 314) writes `(B + d_1)^2` instead of `(B + d_1)^2 T` and writes the final cross term as `\frac{a b}{4\beta_{10}^2} \frac{T^4}{8}` (`= \frac{a b}{32\beta_{10}^2} T^4`) instead of `\frac{a b}{16\beta_{10}^2} T^4` inside the `-\beta_{10}(\dots)` bracket. On `benchmarkProblem 0`, the verbatim Equation (29) expression evaluates to `62482233 / 250 = 249928.932` (and Section 3.2, line 339 separately reports `$247007.30`), whereas the exact integral `J_{\max}` is `118396445 / 625 = 189434.312` (a difference of `3024731 / 50 = 60494.62`).
- **Formalization note**: Formalized in `closedFormProfit1b`, `model1b_profit_closed_form` ([`Papers/arxiv_2006_01740/Model1b.lean`](Papers/arxiv_2006_01740/Model1b.lean)), and `benchmark_model1b_profit_exact` ([`Papers/arxiv_2006_01740/Benchmark.lean`](Papers/arxiv_2006_01740/Benchmark.lean)), with counterexample `erratum_eq29_counterexample` in [`Papers/arxiv_2006_01740/Errata.lean`](Papers/arxiv_2006_01740/Errata.lean).

## Source & Attribution

- **Title**: *Optimum Production for a heaped stock dependent breakable item through variational principle*
- **Author(s)**: J. N. Roul, K. Maity, S. Kar, M. Maiti
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2006.01740v1 (`arXiv:2006.01740v1`, submitted 2020-06-02); arXiv math.OC (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

The paper formulates a single-period finite-horizon (`t \in [0, T]`) deterministic optimal control model for a breakable inventory item whose breakage rate `B(x) = b_1 x^\gamma` depends on accumulated stock stress, with quadratic market demand `d(t) = d_1 + d_2 t + d_3 t^2`, time-dependent holding cost `h(t) = a + b t^n`, production-rate-dependent unit production cost `c_u(u) = c_{10} + c_d(l)/u + \beta_{10} u`, and production-rate-dependent set-up cost `s(u) = (s_1 + s_2 u)/T`, subject to fixed boundary conditions `x(0) = x(T) = 0`.

This formalization covers all analytical derivations, global optimality proofs, breakability sensitivity results, numerical benchmark admissibility/profit evaluations, and source formula repairs under standard Lean axioms:

- **General Model-1 Variational Formulation (Section 2.3)**: Control elimination `u(t) = \dot{x}(t) + d(t) + B(x(t))`, partial derivatives `\partial L / \partial x` and `\partial L / \partial \dot{x}` of the reduced Lagrangian, cancellation of the cross-derivative term `\dot{x} x^{\gamma - 1}`, and the second-order Euler–Lagrange ordinary differential equation.
- **Model-1a Closed-Form Solution & Global Optimality (Section 2.4.1)**: Exact exponential-polynomial extremal stock trajectory `x_{1a}(t)` (Equation (20)) and production rate `u_{1a}(t)` (Equations (21)–(22)) for `n = 1, \gamma = 1, b_1 \ne 0`; boundary-value uniqueness on `[0, T]`; strict global variational optimality of `(x_{1a}, u_{1a})` over all `C^1` trajectories satisfying `x(0) = x(T) = 0` when `\beta_{10} > 0`; and exact closed-form evaluation of `J_{\max}` (Equations (23)–(24)).
- **Model-1b Zero-Breakability Limit (Section 2.4.2 & Sections 4–5)**: Exact polynomial extremal trajectory `x_{1b}(t)` (Equation (27)) and production rate `u_{1b}(t)` (Equation (28)) for `n = 1, b_1 = 0`; boundary-value uniqueness; strict global variational optimality when `\beta_{10} > 0`; exact closed-form evaluation of `J_{\max}` (Equation (29)); and proof that removing breakability (`b_1 = 0`) strictly increases optimal profit whenever cumulative inventory is positive.
- **Breakability Sensitivity & Benchmark Verification (Sections 3–5)**: One-dimensional elliptic maximum principle ensuring non-negative inventory trajectories `x(t) \ge 0`; proof that optimal Model-1a profit strictly decreases as `b_1 > 0` increases; trajectory admissibility (`x(t) \ge 0`, `u(t) \ge 0`) on the Table 1 numerical benchmarks (`b_1 \in \{0, 0.02, 0.11\}`); and exact profit ordering `J_{\max}(0.11) < J_{\max}(0.02) < J_{\max}(0)`.

## Module Map

- [`Papers/arxiv_2006_01740/Defs.lean`](Papers/arxiv_2006_01740/Defs.lean): `ProductionInventoryProblem` parameter record, cost and demand rates, profit functionals, reduced Lagrangians, `IsAdmissibleTrajectory`, and `benchmarkProblem`.
- [`Papers/arxiv_2006_01740/Model1.lean`](Papers/arxiv_2006_01740/Model1.lean): Control elimination and general `(n, \gamma)` Euler–Lagrange differential equation (Section 2.3).
- [`Papers/arxiv_2006_01740/Model1a.lean`](Papers/arxiv_2006_01740/Model1a.lean): Closed-form solution, boundary-value uniqueness, global optimality, and closed-form profit for Model-1a (Section 2.4.1).
- [`Papers/arxiv_2006_01740/Model1b.lean`](Papers/arxiv_2006_01740/Model1b.lean): Closed-form solution, boundary-value uniqueness, global optimality, closed-form profit, and breakability comparison for Model-1b (Section 2.4.2 and Sections 4–5).
- [`Papers/arxiv_2006_01740/Sensitivity.lean`](Papers/arxiv_2006_01740/Sensitivity.lean): One-dimensional elliptic maximum principle and strict anti-monotonicity of optimal profit in `b_1` (Sections 4–5).
- [`Papers/arxiv_2006_01740/Benchmark.lean`](Papers/arxiv_2006_01740/Benchmark.lean): Admissibility proofs and exact profit comparisons for the Table 1 benchmark parameters (Sections 3–5).
- [`Papers/arxiv_2006_01740/Errata.lean`](Papers/arxiv_2006_01740/Errata.lean): Machine-checked counterexamples witnessing the source equation discrepancies documented in `## Formalization Notes`.
- `## Formalization Notes`: Detailed list of algebraic and sign discrepancies in the compiled preprint and their exact repairs.
