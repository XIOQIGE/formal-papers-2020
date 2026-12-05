# Addition Theorems for $\mathcal{C}^k$ Real Functions and Applications in Ordinary Differential Equations

Lean 4 formalization of the mathematical definitions, theorems, corollaries, Taylor expansions,
convergence bounds, and analytic ordinary differential equation benchmarks in Francisco Crespo,
Salomón Rebollo-Perdomo, and Jorge L. Zapata, *Addition Theorems for $\mathcal{C}^k$ real
functions and applications in Ordinary Differential Equations* (`arXiv:2012.04168v1`).

## Source & Attribution

- **Title**: *Addition theorems for Ck real functions and applications in ordinary differential equations*
- **Author(s)**: Francisco Crespo, Salomón Rebollo-Perdomo, Jorge L. Zapata
- **Copyright**: Copyright © 2020 Francisco Crespo, Salomón Rebollo-Perdomo, Jorge L. Zapata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.04168v1 (`arXiv:2012.04168v1`); arXiv math.CA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every mathematical definition, theorem, corollary, remark, Taylor derivative formula (orders $0$
through $10$), duplication algorithm error estimate, and analytic ODE example in Sections 1–4 and
Appendix A of `AdditionTheoremsCrespoRebolloZapataArXiv.tex` (`arXiv:2012.04168v1`) is formalized
in `Papers.arxiv_2012_04168`. Two compiled statements in `arXiv:2012.04168v1` require side
conditions or algebraic corrections as written; both are documented below with compiling
standard-Lean-axioms counterexamples and repaired theorems:

### 1. Duplication Algorithm Convergence for Fixed Taylor Orders (Section 3.2, Theorem 3.4)

- **Compiled location**: `AdditionTheoremsCrespoRebolloZapataArXiv.tex:708–791` (`arXiv:2012.04168v1`,
  Theorem *Duplication Algorithm Convergence*).
- **Compiled statement**: For an analytic initial value problem $\dot{x} = f(x)$, $x(0) = x_0$
  and a compact interval $D = [a, b] \subset I_M$ of length $r = b - a$, the theorem asserts that
  the family $\{P_n^{m_1, m_2}\}_{m_1, m_2, n \in \mathbb{N}}$ of polygonal interpolants defined by
  $$P_n^{m_1, m_2}(t) = R_{m_2}^n\left(x_{m_1}(t_i / 2^n)\right)\frac{t - t_{i+1}}{t_i - t_{i+1}} + R_{m_2}^n\left(x_{m_1}(t_{i+1} / 2^n)\right)\frac{t_i - t}{t_i - t_{i+1}}$$
  converges uniformly to $x(t)$ on $D$ as $n \to \infty$ with
  $$\lvert P_n^{m_1, m_2}(t) - x(t) \rvert \le O\left[(r / 2^n)^2\right] \qquad \forall\, t \in D,$$
  without restricting $m_1, m_2 \in \mathbb{N}$ or scaling $(m_1, m_2)$ with $n$.
- **Mathematical analysis**: In the proof (`AdditionTheoremsCrespoRebolloZapataArXiv.tex:752–766`),
  substituting the single-point expansion $x(\hat{t}) = R_{m_2}^n(x_{m_1}(\hat{t}/2^n)) + O((\hat{t}/2^n)^m)$
  (Eq. `(19)`, line 638) into the $n$-step recursion treats the implied $O(\cdot)$
  constant as independent of $n$. Because $R'(x_0) = 2$ (Eq. `(14)`, line 577), iterating $R_{m_2}$
  $n$ times amplifies the initial $O((r/2^n)^{m_1+1})$ truncation error by a factor of order
  $L_R^n \approx 2^n$ and accumulates per-step Taylor truncation errors $\varepsilon_R$ weighted by
  $\sum_{k=0}^{n-1} L_R^k$. The first term $L_R^n O((r/2^n)^{m_1+1})$ decays exponentially whenever
  $L_R < 2^{m_1+1}$ (and achieves $O((r/2^n)^2)$ once $m_1 \ge 2$ and $L_R \le 2^{m_1 - 1}$), while
  the second term $(\sum_{k < n} L_R^k)\varepsilon_R$ fails to decay for fixed $m_2$ whenever
  $R_{m_2} \ne R$ because outer duplication steps evaluate $R_{m_2}$ at $O(1)$-distant points
  $x(t/2)$ away from $x_0$.
- **Counterexample**: `Papers.arxiv_2012_04168.duplicationPolygonalApprox_counterexample` (with
  standing-hypothesis verifications
  `Papers.arxiv_2012_04168.counterexample_isDoubleAngleFormula` and
  `Papers.arxiv_2012_04168.counterexample_standing_hypotheses` in
  [`DuplicationAlgorithm.lean`](Papers/arxiv_2012_04168/DuplicationAlgorithm.lean)) instantiates the paper's First
  Example $\dot{x} = x^2$, $x(0) = 1$, with exact solution $x(t) = 1 / (1 - t)$ on $(-\infty, 1)$
  and exact double-angle formula $R(u) = u / (2 - u)$ on $(-\infty, 2)$. On $D = [0, 1/2]$ with
  fixed Taylor orders $(m_1, m_2) = (1, 1)$, we have $x_1(s) = 1 + s$ and $R_1(u) = 2u - 1$, so
  $R_1^{[n]}(u) = 1 + 2^n(u - 1)$ and at $t = 1/2$:
  $$P_n^{1, 1}(1/2) = R_1^{[n]}\left(1 + \frac{1}{2^{n+1}}\right) = 1 + 2^n \cdot \frac{1}{2^{n+1}} = \frac{3}{2} \qquad \forall\, n \in \mathbb{N},$$
  whereas $x(1/2) = 2$. Hence $\lvert P_n^{1, 1}(1/2) - x(1/2) \rvert = 1/2$ for all $n \in \mathbb{N}$
  and uniform convergence on $[0, 1/2]$ fails. (For fixed $n \in \mathbb{N}$ as $t \to 0$,
  `Papers.arxiv_2012_04168.duplicationApprox_fixed_n_isBigO` verifies the pointwise asymptotic
  bound $x(t) - R_{m_2}^n(x_{m_1}(t/2^n)) = O((t/2^n)^{\min(m_1+1, m_2+1)})$ of Eq. `(19)`.)
- **Repaired statements (in [`DuplicationAlgorithm.lean`](Papers/arxiv_2012_04168/DuplicationAlgorithm.lean))**:
  - `Papers.arxiv_2012_04168.exactPolygonalInterp_sub_le` and
    `Papers.arxiv_2012_04168.tendstoUniformlyOn_exactPolygonalInterp`: the auxiliary nodal
    polygonal interpolant $P_n$ satisfies $\lvert P_n(t) - x(t) \rvert \le (M_2 / 8)(r / 2^n)^2$
    on $[a, b]$ and converges uniformly to $x$.
  - `Papers.arxiv_2012_04168.exactDuplicationPolygonalApprox_converges`: when $R$ is exact
    ($\varepsilon_R = 0$), $m_1 \ge 1$, and $L_R^n (r / 2^n)^{m_1 + 1} \le C (r / 2^n)^2$, the
    exact-$R$ duplication interpolant converges uniformly to $x$ on $[a, b]$ at rate
    $O((r / 2^n)^2)$.
  - `Papers.arxiv_2012_04168.duplicationPolygonalApprox_joint_converges` and
    `Papers.arxiv_2012_04168.duplicationPolygonalApprox_converges_of_two_pow_le`: when $m_1 \ge 1$,
    $L_R^n (r / 2^n)^{m_1 + 1} \le C_0 (r / 2^n)^2$ (for instance, $m_1 \ge 2$ and
    $L_R \le 2^{m_1 - 1}$), and $m_2 = m_2(n)$ grows with $n$ so that
    $(\sum_{k < n} L_R^k)\varepsilon_R(n) \le C_1 (r / 2^n)^2$, $P_n^{m_1, m_2(n)}$ converges
    uniformly to $x$ on $[a, b]$ at rate $O((r / 2^n)^2)$ (witnessed on `Real.exp` in
    `Papers.arxiv_2012_04168.exp_duplicationPolygonalApprox_witness` and on $x(t) = 1/(1-t)$ in
    `Papers.arxiv_2012_04168.toy_exactDuplicationPolygonalApprox_witness`).

### 2. Printed Double-Angle Formula for the Shifted Weierstrass / Jacobi `dn` ODE (Section 4.2, Eq. (25))

- **Compiled location**: `AdditionTheoremsCrespoRebolloZapataArXiv.tex:879–887` (`arXiv:2012.04168v1`,
  Eq. `(25)`).
- **Compiled statement**: For the initial value problem
  $$\dot{x} = \sqrt{4x^3 - \frac{13}{12}x - \frac{35}{216}}, \qquad x(0) = x_0 = -\frac{5}{12} + \epsilon,$$
  with explicit solution $x(t) = \frac{7}{12} - \mathrm{dn}(t + \delta_\epsilon \mid 1/4)^2$ where
  $\mathrm{dn}(\delta_\epsilon \mid 1/4)^2 = 1 - \epsilon$, Eq. `(25)` prints
  $$R_{\mathrm{printed}}(x) = \frac{7}{12} - \left(\frac{\alpha P_2 (P_2 - 6 P_3)}{P_2^2 - 96\epsilon P_1^2} + \frac{\beta P_1}{P_2^2 - 96\epsilon P_1^2}\right)^2,$$
  where $\alpha = \sqrt{1 - \epsilon}$, $\beta = 2\sqrt{6\epsilon - 24\epsilon^2}$, and
  $$P_1 = \sqrt{(864x^3 - 234x - 35)(144x^2 - 168x - 59)^2}, \quad P_2 = 144x^2 + 120x - 11, \quad P_3 = 12x - 7.$$
- **Mathematical analysis**: Expanding $\mathrm{dn}(2t + \delta_\epsilon \mid 1/4) = \mathrm{dn}(2u - \delta_\epsilon \mid 1/4)$
  with $u = t + \delta_\epsilon$ and modulus $k = 1/2$ via the Jacobi $\mathrm{dn}$ addition identity
  yields
  $$\mathrm{dn}(2u \mid 1/4) = -\frac{P_2(x) - 6P_3(x)}{P_2(x)}, \qquad 1 - \frac{1}{4}\mathrm{sn}^2(2u)\mathrm{sn}^2(\delta_\epsilon) = \frac{P_2(x)^2 - 96\epsilon(864x^3 - 234x - 35)}{P_2(x)^2}.$$
  Relative to this identity, Eq. `(25)` has two algebraic discrepancies:
  1. **Numerator sign**: Eq. `(25)` prints $+\alpha P_2(x)(P_2(x) - 6P_3(x))$ in the numerator
     instead of $-\alpha P_2(x)(P_2(x) - 6P_3(x))$ (at $\epsilon = 0$, where $\beta = 0$, the outer
     square absorbs this sign, but for $\epsilon \ne 0$ the cross-term with $\beta P_1$ flips sign).
  2. **Denominator factor**: Eq. `(25)` prints $P_1(x)^2 = (864x^3 - 234x - 35)(144x^2 - 168x - 59)^2$
     as the factor multiplying $96\epsilon$ in the denominator instead of the cubic
     $864x^3 - 234x - 35$.
- **Counterexamples**:
  - `Papers.arxiv_2012_04168.printed_weierstrassDoubleAngle_ne` (with standing hypotheses
    `Papers.arxiv_2012_04168.printed_weierstrassDoubleAngle_standing_hyps` in
    [`Examples.lean`](Papers/arxiv_2012_04168/Examples.lean)) chooses $\delta = K(1/2)/2$ and
    $\epsilon = 1 - \mathrm{dn}(\delta \mid 1/4)^2 = 1 - \sqrt{3}/2$. At $t = 0$,
    $x(0) = 7/12 - \sqrt{3}/2$ satisfies $144x(0)^2 - 168x(0) - 59 = 0$, so $P_1(x(0)) = 0$ while
    $P_2(x(0)) \ne 0$, $\alpha^2 = \sqrt{3}/2$, and $((P_2 - 6P_3)/P_2)^2 = 3/4$. The printed
    expression evaluates to
    $$R_{\mathrm{printed}}(x(0)) = \frac{7}{12} - \left(\frac{\alpha P_2(x(0))(P_2(x(0)) - 6P_3(x(0)))}{P_2(x(0))^2}\right)^2 = \frac{7}{12} - \frac{3\sqrt{3}}{8},$$
    whereas $x(2 \cdot 0) = x(0) = 7/12 - \sqrt{3}/2 \ne 7/12 - 3\sqrt{3}/8$.
  - `Papers.arxiv_2012_04168.exists_small_printed_weierstrassDoubleAngle_ne` shows that the
    discrepancy at $t = 0$ persists for arbitrarily small $\epsilon > 0$ ($\forall \eta > 0$, there
    exists $\delta \in (0, K(1/2)/2)$ with $0 < \epsilon < \eta$ where the printed formula
    differs from $x(2 \cdot 0)$ while `weierstrassDoubleAngleExact` matches).
- **Repaired statements (in [`Examples.lean`](Papers/arxiv_2012_04168/Examples.lean))**:
  `Papers.arxiv_2012_04168.weierstrassDoubleAngleExact`,
  `Papers.arxiv_2012_04168.weierstrassDoubleAngleExact_eq`,
  `Papers.arxiv_2012_04168.weierstrassDoubleAngleZero_eq`,
  `Papers.arxiv_2012_04168.weierstrassDoubleAngleExact_nonvacuous`,
  `Papers.arxiv_2012_04168.weierstrassDoubleAngleExact_eq_at_half_legendreK`,
  `Papers.arxiv_2012_04168.weierstrassDoubleAngleExact_local_of_mem_Ioo`,
  `Papers.arxiv_2012_04168.weierstrassDoubleAngleExact_local_of_mem_Ico`, and
  `Papers.arxiv_2012_04168.weierstrassDoubleAngleExact_local_of_eps` prove that with
  $-\alpha P_2(x)(P_2(x) - 6P_3(x))$ in the numerator and
  $P_2(x)^2 - 96\epsilon(864x^3 - 234x - 35)$ in the denominator, $R(x(t)) = x(2t)$ holds
  identically whenever $\mathrm{dn}(\delta \mid 1/4)^2 = 1 - \epsilon$ and the branch signs
  $\mathrm{sn}(\delta), \mathrm{cn}(\delta), \mathrm{sn}(t+\delta), \mathrm{cn}(t+\delta), 144x(t)^2 - 168x(t) - 59 \ge 0$
  match the positive square roots.

### 3. Numerical Simulation Plots (Section 4, Figures 1–7)

- Empirical *Wolfram Mathematica* CPU timing measurements and floating-point simulation error plots in
  Section 4 (`AdditionTheoremsCrespoRebolloZapataArXiv.tex:798–951`, Figures 1–7) are numerical
  experiments rather than mathematical theorems and are not formalized.

## Module Map

All declarations live in `namespace Papers.arxiv_2012_04168`:

- [`Papers/arxiv_2012_04168.lean`](Papers/arxiv_2012_04168/): Root umbrella importing all five
  submodules below.
- [`AdditionDomain.lean`](Papers/arxiv_2012_04168/AdditionDomain.lean): Direct addition and double-angle theory (Section 1
  Eq. (1), Section 2.1, and Corollary 3.1). Defines `IsAdditionFormulaOn`,
  `IsImplicitAdditionFormulaOn`, `IsDoubleAngleFormulaOn`, the maximal addition domain
  `additionDomain` ($\mathcal{D}_I$), `directAdditionFormula`, `doubleAngleDomain`, and
  `directDoubleAngleFormula`; proves Theorem 2.1 (`direct_addition_theorem`), Remark 2.2
  emptiness/nonemptiness criteria, Remark 2.3 domain characterization and uniqueness, and Corollary
  3.1 (`direct_doubleAngle_theorem`, `direct_doubleAngle_theorem_of_additionDomain`), verified on
  `Real.exp` and `fun t ↦ Real.exp (a * t)` (`a ≠ 0`).
- [`InverseProblem.lean`](Papers/arxiv_2012_04168/InverseProblem.lean): Inverse problem of addition theorems (Section 2.2).
  Defines partial derivative operators `partialX` and `partialY`; proves Theorem 2.4
  (`necessary_conditions`, including non-vanishing of $\dot{\phi}(0)$ from discrete critical points),
  Corollary 2.5 (`additionFormula_pde_and_ivp`, `additionFormula_pde_and_ivp_of_isOpen`), and
  Theorem 2.7 (`sufficient_conditions_ivp`, `sufficient_conditions_ivp_of_eq`, on nested intervals
  $0 < \delta' \le \delta$), verified on $R(x, y) = x y$ and `Real.exp`.
- [`DoubleAngleTaylor.lean`](Papers/arxiv_2012_04168/DoubleAngleTaylor.lean): Double-angle functional equation and Taylor
  coefficients (Section 3.1 and Appendix A). Proves $R(x_0) = x_0$ and
  $2 f(R(y)) = R'(y) f(y)$ near $x_0$ (`doubleAngleFunctionalEq_near`,
  `doubleAngleFunctionalEq_of_isDoubleAngleFormulaOn`), the Taylor polynomial recurrence
  (`doubleAngle_taylorPoly_coeff_eq_zero`), and explicit formulas for `iteratedDeriv m R x₀` for
  $m = 0, 1, \dots, 10$ (`doubleAngle_iteratedDeriv_zero` through `doubleAngle_iteratedDeriv_ten`),
  with concrete witness `toy_doubleAngle_taylor_witness`.
- [`DuplicationAlgorithm.lean`](Papers/arxiv_2012_04168/DuplicationAlgorithm.lean): Duplication algorithm and convergence
  analysis (Section 3.2, Theorem 3.4). Defines `dyadicGrid`, `piecewiseLinearOnGrid`,
  `exactPolygonalInterp` ($P_n$), `duplicationPolygonalApprox` ($P_n^{m_1, m_2}$), and
  `exactDuplicationPolygonalApprox`; proves the $O((r / 2^n)^2)$ nodal polygonal error bound
  (`exactPolygonalInterp_sub_le`), $n$-fold duplication (`iterate_doubleAngle_eq`), fixed-$n$
  asymptotic (`duplicationApprox_fixed_n_isBigO`), Lipschitz error propagation
  (`iterate_lipschitz_error_bound`), uniform convergence under exact $R$
  (`exactDuplicationPolygonalApprox_converges`) and under coupled Taylor-order growth
  (`duplicationPolygonalApprox_joint_converges`, `duplicationPolygonalApprox_converges_of_two_pow_le`),
  concrete witnesses (`exp_duplicationPolygonalApprox_witness`,
  `toy_exactDuplicationPolygonalApprox_witness`), and the counterexample for fixed
  $(m_1, m_2) = (1, 1)$ (`duplicationPolygonalApprox_counterexample`,
  `counterexample_standing_hypotheses`).
- [`Examples.lean`](Papers/arxiv_2012_04168/Examples.lean): Benchmark ODEs and explicit formulas (Sections 3 and 4).
  Verifies equilibrium solutions (`equilibrium_addFormula`, `equilibrium_isAdditionFormulaOn`),
  superlinear and sublinear power-law ODEs (`powerLawSuperlinearAdd_eq`,
  `isAdditionFormulaOn_powerLawSuperlinearAdd`, `powerLawSublinearAdd_eq`,
  `isAdditionFormulaOn_powerLawSublinearAdd`), the quadratic Riccati equation $\dot{x} = x^2$
  (`hasDerivAt_toySol`, `toyAddFormula_eq`, `toyDoubleAngle_eq`, `isAdditionFormulaOn_toyAddFormula`,
  `isDoubleAngleFormulaOn_toyDoubleAngle`), and the shifted Weierstrass / Jacobi $\mathrm{dn}$
  equation $\dot{x} = \sqrt{4x^3 - \frac{13}{12}x - \frac{35}{216}}$
  (`hasDerivAt_weierstrassExampleSol`, `weierstrassDoubleAngleZero_eq`,
  `weierstrassDoubleAngleExact_eq`, `weierstrassDoubleAngleExact_local_of_mem_Ico`,
  `weierstrassDoubleAngleExact_local_of_eps`, `printed_weierstrassDoubleAngle_ne`,
  `printed_weierstrassDoubleAngle_standing_hyps`, `exists_small_printed_weierstrassDoubleAngle_ne`).
