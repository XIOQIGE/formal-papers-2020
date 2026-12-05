# Symmetric Boundary Control of a Diffusion Problem via Total Mass (`arXiv:2002.01536v1`)

Formalization in Lean 4 of Mohamed Salman, *"The utilization of total mass to determine the switching points in the symmetric boundary control of a diffusion problem"*, `arXiv:2002.01536v1` (February 4, 2020).

All definitions, intermediate lemmas, propositions, and theorems are formalized inside `namespace Papers.arxiv_2002_01536` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Formalization Notes

The notes below record typographical omissions and a parameter-domain clarification identified against the compiled LaTeX source (`control.TEX`, `arXiv:2002.01536v1`, February 4, 2020) of Mohamed Salman, *"The utilization of total mass to determine the switching points in the symmetric boundary control of a diffusion problem"*, together with formal counterexamples and repairs in [`Papers/arxiv_2002_01536/ErrataCounterexamples.lean`](Papers/arxiv_2002_01536/ErrataCounterexamples.lean).

---

### 1. Missing Boundary-Kernel Factor $2$ in Equation (2.2)

- **Source location**: `control.TEX`, Section 2, Equation `(2.2)` (explicitly labeled `2.2` in `control.TEX`, with $\theta(x, t)$ in Equation `(2.3)`, labeled `2.3`).
- **Source statement**: For $u_t = u_{xx}$ on $(0, 1) \times (0, \infty)$ with $u(x, 0) = 0$ and symmetric Dirichlet boundary data $u(0, t) = u(1, t) = \phi(t)$, Equation `(2.2)` writes
  $$u(x, t) = \int_0^t \left[ \frac{\partial\theta}{\partial x}(x - 1, t - \tau) - \frac{\partial\theta}{\partial x}(x, t - \tau) \right] \phi(\tau)\,d\tau,$$
  where $\theta(x, t) = \frac{1}{2} + \sum_{n=1}^\infty e^{-n^2 \pi^2 t}\cos(n\pi x)$ in Equation `(2.3)`.
- **Note**: Because $\frac{\partial\theta}{\partial x}(x - 1, s) - \frac{\partial\theta}{\partial x}(x, s) = 2\sum_{k=0}^\infty \lambda_{2k+1} e^{-\lambda_{2k+1}^2 s} \sin(\lambda_{2k+1} x)$ with $\lambda_{2k+1} = (2k+1)\pi$ and $\int_0^1 \lambda_{2k+1}\sin(\lambda_{2k+1} x)\,dx = 2$, integrating the literal expression in Equation `(2.2)` over $x \in [0, 1]$ yields
  $$\int_0^1 u_{\mathrm{raw}}(x, t)\,dx = 4 \int_0^t \phi(\tau)\left(\sum_{k=0}^\infty e^{-\lambda_{2k+1}^2(t-\tau)}\right)d\tau = \frac{1}{2}\mu(t),$$
  which differs by a factor of $2$ from Equations `(2.4)` and `(2.5)` ($\mu(t) = \int_0^1 u(x, t)\,dx = 8\int_0^t \phi(\tau)\sum_{k=0}^\infty e^{-\lambda_{2k+1}^2(t-\tau)}\,d\tau$), as well as from Cannon's standard theta-kernel representation (J. R. Cannon, *The One-Dimensional Heat Equation*, 1984).
- **Counterexample and formalization**: For the admissible switching boundary control $\phi(\tau) = \mathbf{1}_{[0, 1/2)}(\tau)$ (`erratumTestControl`) at $t = 1$, `Papers.arxiv_2002_01536.rawEq22Solution_erratum_counterexample` proves
  $$\int_0^1 u_{\mathrm{raw}}(x, 1)\,dx = \frac{1}{2}\mu(1) \ne \mu(1).$$
  Multiplying the boundary integral by $2$ (`Papers.arxiv_2002_01536.heatSolution`) restores $\int_0^1 u(x, t)\,dx = \mu(t)$, proved for `erratumTestControl` at $t = 1$ in `Papers.arxiv_2002_01536.heatSolution_erratum_repair` (complementing the general kernel integral `Papers.arxiv_2002_01536.integral_thetaDerivKernel`).

---

### 2. Missing Time-Scaling Factor $1/\pi^2$ in Equations (4.8)–(4.9)

- **Source location**: `control.TEX`, Section 4, Equations `(4.8)` and `(4.9)` (unlabeled numbered display equations in `control.TEX`).
- **Source statement**: Following Equations `(4.6)` and `(4.7)`, which express the higher-order switching points as $t_n = \frac{1}{\pi^2}\ln(\cdots)$ (with $\lambda_1^2 = \pi^2$), Equations `(4.8)` and `(4.9)` state
  $$t_{2n} - t_{2n-1} = \ln\frac{1 - \alpha}{\beta}, \qquad t_{2n+1} - t_{2n} = \ln\frac{1 - \beta}{\alpha}.$$
- **Note**: Taking logarithms of the ratios of Equations `(4.6)` and `(4.7)` yields $\lambda_1^2 (t_{2n} - t_{2n-1}) = \ln\frac{1-\alpha}{\beta}$ and $\lambda_1^2 (t_{2n+1} - t_{2n}) = \ln\frac{1-\beta}{\alpha}$; dividing by $\lambda_1^2 = \pi^2$ introduces the factor $\frac{1}{\pi^2}$ omitted in Equations `(4.8)`–`(4.9)`. The sentence immediately following Equation `(4.9)` in `control.TEX` confirms this factor by noting that when $\alpha = \beta$, both expressions reduce to Section 3's interval $\frac{1}{\pi^2}\ln\frac{1-\alpha}{\alpha}$.
- **Counterexample and formalization**: For the admissible parameters $\alpha = \beta = 1/4$ ($\alpha > 0$, $\beta > 0$, $\alpha + \beta = 1/2 < 1$) and $n = 1$, `Papers.arxiv_2002_01536.higherOrderSwitchTime_erratum_counterexample` proves
  $$t_2 - t_1 = \frac{1}{\pi^2}\ln 3 \ne \ln 3, \qquad t_3 - t_2 = \frac{1}{\pi^2}\ln 3 \ne \ln 3.$$
  The general formulas with the factor $\frac{1}{\pi^2}$ restored are proved in `Papers.arxiv_2002_01536.higherOrderSwitchTime_even_sub_odd` and `Papers.arxiv_2002_01536.higherOrderSwitchTime_odd_sub_even`.

---

### 3. Parameter-Domain Condition $\alpha + \beta < 1$ in Section 4

- **Source location**: `control.TEX`, Section 4, parameter setup preceding Equation `(4.1)`.
- **Source statement**: For the asymmetric mass thresholds $M = 1 - \frac{8}{\pi^2}\alpha$ and $m = \frac{8}{\pi^2}\beta$, `control.TEX` specifies positive numbers $\alpha, \beta > 0$ chosen so that $0 < m < M$ holds.
- **Note**: Because $\frac{8}{\pi^2} \approx 0.8106 < 1$, the threshold inequality $0 < m < M$ is equivalent to $\alpha + \beta < \frac{\pi^2}{8} \approx 1.2337$. However, positivity of the switching intervals $t_{2n} - t_{2n-1} = \frac{1}{\pi^2}\ln\frac{1-\alpha}{\beta}$ and $t_{2n+1} - t_{2n} = \frac{1}{\pi^2}\ln\frac{1-\beta}{\alpha}$ (and strict monotonicity $0 = t_0 < t_1 < t_2 < \cdots$) requires $\alpha + \beta < 1$ in addition to $\alpha, \beta > 0$. When $1 \le \alpha + \beta < \frac{\pi^2}{8}$ (for example $\alpha = \beta = 3/5$, where $0 < m < M < 1$ still holds), $\frac{1-\alpha}{\beta} < 1$ makes $t_2 - t_1 < 0$.
- **Formalization**: `Papers.arxiv_2002_01536.higherOrderThresholds_ordered` and `Papers.arxiv_2002_01536.higherOrderSwitchTime_strictMono` explicitly assume $\alpha > 0$, $\beta > 0$, and $\alpha + \beta < 1$, aligning Section 4 with Section 3's symmetric hypothesis $0 < \alpha < \frac{1}{2}$.

---

### 4. Trapezoidal Quadrature Formula Typos in Equation (5.2)

- **Source location**: `control.TEX`, Section 5, Equation `(5.2)` (unlabeled numbered display equation in `control.TEX`).
- **Source statement**: With spatial mesh width $\Delta x = 1/J$ ($j = 0, \dots, J$) and temporal step size $\Delta t = T/N$ ($n = 0, \dots, N$), Equation `(5.2)` prints the trapezoidal total-mass approximation at time level $n + 1$ as
  $$\mu_n = \frac{h}{2}\sum_{j=0}^{N-1} \left( U_j^{n+1} + U_{j+1}^n \right).$$
- **Note & formalization**: Three typographical slips appear in the displayed expression: the spatial mesh width is $\Delta x = 1/J$ (`spatialStep J`) rather than $h$, the spatial grid sum runs over $j = 0, \dots, J - 1$ rather than $N - 1$, and both summand endpoints lie at time level $n + 1$, giving $U_j^{n+1} + U_{j+1}^{n+1}$. Accordingly, `Papers.arxiv_2002_01536.trapezoidalMass` implements $\frac{\Delta x}{2}\sum_{j=0}^{J-1}(U_j^{n+1} + U_{j+1}^{n+1})$ (`NumericalScheme.lean`), satisfying additivity, scaling, non-negativity, and constant-exactness (`trapezoidalMass_add`, `trapezoidalMass_smul`, `trapezoidalMass_nonneg`, `trapezoidalMass_const`).

---

## Source & Attribution

- **Title**: The utilization of total mass to determine the switching points in the symmetric boundary control of a diffusion problem
- **Author**: Mohamed Salman
- **E-print**: `arXiv:2002.01536v1` (submitted February 4, 2020) — <https://arxiv.org/abs/2002.01536>
- **Source License**: Creative Commons Zero v1.0 Universal (`CC0 1.0`) — <https://creativecommons.org/publicdomain/zero/1.0/> (legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Provenance & Adaptation Notice**: The source LaTeX manuscript (`control.TEX`) is dedicated to the public domain under `CC0 1.0`. This Lean 4 formalization and accompanying documentation are an adapted formalization of the mathematical definitions, proofs, and numerical-scheme analysis in `arXiv:2002.01536v1` (with source typographical repairs and the Section 4 parameter-domain clarification documented in `## Formalization Notes`), provided without warranty and without endorsement by the original author.

---

## Scope & Main Results

This formalization covers all analytical and numerical-scheme definitions, propositions, and theorems in Sections 1–5 of `arXiv:2002.01536v1`:

1. **Theta-Kernel Representation & Total Mass Series (Sections 1–2, `Defs.lean`)**:
   - Eigenvalues $\lambda_k = k\pi$ (`eigenval`) and odd eigenvalues $\lambda_{2k+1} = (2k+1)\pi$ (`oddEigenval`).
   - Jacobi theta function $\theta(x, t) = \frac{1}{2} + \sum_{n=1}^\infty e^{-n^2\pi^2 t}\cos(n\pi x)$ (`theta`) and its identity with Mathlib's `jacobiTheta₂` (`two_mul_theta_eq_jacobiTheta₂`).
   - Spatial derivative kernel (`thetaDerivKernel`, defined directly by its Fourier sine series $2\sum_{k=0}^\infty \lambda_{2k+1} e^{-\lambda_{2k+1}^2 s} \sin(\lambda_{2k+1} x)$ without proving a formal termwise `HasDerivAt` bridge from `theta`), repaired boundary-integral representation $u(x, t)$ (`heatSolution`), total mass $\mu(t) = 8\int_0^t \phi(\tau)\sum_{k=0}^\infty e^{-\lambda_{2k+1}^2(t-\tau)}\,d\tau$ (`totalMass`), and the steady-state identity $8\sum_{k=0}^\infty \lambda_{2k+1}^{-2} = 1$ (`eight_mul_tsum_inv_oddEigenval_sq`).
   - Symmetric switching boundary control $\phi(t)$ (`switchingControl`).

2. **Existence, Uniqueness & Total-Mass Invariance (Section 2, `Existence.lean`)**:
   - Stage series formulas `evenStageMass` and `oddStageMass` on $[t_{2n}, t_{2n+1})$ and $[t_{2n+1}, t_{2n+2})$, continuity, strict monotonicity/antitonicity, and asymptotic limits ($1$ and $0$ as $t \to \infty$).
   - Inductive existence and uniqueness of the strictly increasing switching sequence $0 = t_0 < t_1 < t_2 < \dots$ for any $0 < m < M < u_0$ (`exists_unique_switchingSequence`), unbounded divergence $t_n \to \infty$ (`tendsto_switchingSequence_atTop`), total-mass invariance $m \le \mu(t) \le M$ for all $t \ge t_1$ (`totalMass_mem_Icc_of_ge_t1`), and uniqueness of the Cannon boundary-integral representation `heatSolution (switchingControl u₀ t)` induced by the unique switching sequence (`exists_unique_heatSolution_switchingSequence`, matching Section 2's invocation of Cannon 1984 rather than formalizing PDE $u_t = u_{xx}$ regularity and uniqueness).

3. **First-Term Approximation (Section 3, `FirstTermApprox.lean`)**:
   - Leading-mode truncated mass $\tilde{\mu}(t) = 8\int_0^t \phi(\tau) e^{-\lambda_1^2(t-\tau)}\,d\tau$ (`firstTermMass`) and symmetric thresholds $M = \frac{8}{\pi^2}(1 - \alpha)$, $m = \frac{8}{\pi^2}\alpha$ for $0 < \alpha < \frac{1}{2}$ (`firstTermUpper`, `firstTermLower`).
   - Closed-form switching points $\tilde{t}_n = \frac{1}{\pi^2}\ln\frac{(1-\alpha)^{n-1}}{\alpha^n}$ (`firstTermSwitchTime`, `exp_neg_pi_sq_firstTermSwitchTime`), constant switching intervals $\tilde{t}_{n+1} - \tilde{t}_n = \frac{1}{\pi^2}\ln\frac{1-\alpha}{\alpha}$ (`firstTermSwitchTime_sub_succ`), uniqueness (`firstTermSwitchTime_unique`), and the lower-bound inequality $\tilde{\mu}(t) \le \mu(t)$ (`firstTermMass_le_totalMass_switching`).

4. **Higher-Order Approximation (Section 4, `HigherOrderApprox.lean`)**:
   - Asymmetric thresholds $M = 1 - \frac{8}{\pi^2}\alpha$ and $m = \frac{8}{\pi^2}\beta$ for $\alpha, \beta > 0$, $\alpha + \beta < 1$ (`higherOrderUpper`, `higherOrderLower`, `higherOrderThresholds_ordered`), obtained by retaining the full steady-state series $8\sum_{k=0}^\infty \lambda_{2k+1}^{-2} = 1$ (`higherOrderUpper_eq_series`).
   - Closed-form switching points $t_n$ (`higherOrderSwitchTime`), verification of the truncated switching equations (`higherOrderEvenMass_switch`, `higherOrderOddMass_switch`), strict monotonicity (`higherOrderSwitchTime_strictMono`), and alternating intervals $t_{2n} - t_{2n-1} = \frac{1}{\pi^2}\ln\frac{1-\alpha}{\beta}$ and $t_{2n+1} - t_{2n} = \frac{1}{\pi^2}\ln\frac{1-\beta}{\alpha}$ (`higherOrderSwitchTime_even_sub_odd`, `higherOrderSwitchTime_odd_sub_even`), reducing to the Section 3 interval when $\alpha = \beta$ (`higherOrderSwitchTime_intervals_eq_of_eq`).

5. **Numerical Scheme Well-Posedness (Section 5, `NumericalScheme.lean`)**:
   - Backward implicit finite-difference tridiagonal matrix $A$ (`backwardEulerMatrix`), right-hand side vector (`backwardEulerRhs`), unique linear-system step solvability (`backwardEuler_step_exists_unique`), and repaired spatial trapezoidal quadrature (`trapezoidalMass`).
   - Strict diagonal dominance (`backwardEulerMatrix_strictly_diagonally_dominant`), coercivity $\langle v, A v\rangle \ge \|v\|_2^2$ (`sum_sq_le_dotProduct_backwardEulerMatrix`), strict positive definiteness (`dotProduct_backwardEulerMatrix_pos`), matrix nonsingularity (`backwardEulerMatrix_isUnit_det`), and linearity, non-negativity, and constant-exactness of trapezoidal quadrature (`trapezoidalMass_add`, `trapezoidalMass_smul`, `trapezoidalMass_nonneg`, `trapezoidalMass_const`).

6. **Counterexamples & Repairs for Source Notes (`ErrataCounterexamples.lean`, `## Formalization Notes`)**:
   - Explicit counterexamples and repairs for the omitted factor $2$ in Equation `(2.2)` (`rawEq22Solution_erratum_counterexample`, plus `heatSolution_erratum_repair` verifying Fubini mass equality specifically for `erratumTestControl` at $t = 1$) and the omitted factor $1/\pi^2$ in Equations `(4.8)`–`(4.9)` (`higherOrderSwitchTime_erratum_counterexample`).

*Note on empirical simulation tables/figures*: Section 5's floating-point numerical simulation runs (Tables 1–2 and Figures 1–8) are numerical experiment outputs rather than mathematical theorems and are outside the scope of theorem formalization.

---

## Module Map

| Module | Source Section | Description |
|:--- |:--- |:--- |
| [`Papers/arxiv_2002_01536/Defs.lean`](Papers/arxiv_2002_01536/Defs.lean) | Sections 1–2 | Eigenvalues, Jacobi theta kernel, solution representation, total mass series, and switching control |
| [`Papers/arxiv_2002_01536/Existence.lean`](Papers/arxiv_2002_01536/Existence.lean) | Section 2 | Existence, uniqueness, divergence, and mass invariance of switching points |
| [`Papers/arxiv_2002_01536/FirstTermApprox.lean`](Papers/arxiv_2002_01536/FirstTermApprox.lean) | Section 3 | One-term truncated mass, closed-form switching sequence, constant intervals, and mass bound |
| [`Papers/arxiv_2002_01536/HigherOrderApprox.lean`](Papers/arxiv_2002_01536/HigherOrderApprox.lean) | Section 4 | Asymmetric thresholds, higher-order switching points, and alternating switching intervals |
| [`Papers/arxiv_2002_01536/NumericalScheme.lean`](Papers/arxiv_2002_01536/NumericalScheme.lean) | Section 5 | Backward implicit tridiagonal system well-posedness and trapezoidal quadrature |
| [`Papers/arxiv_2002_01536/ErrataCounterexamples.lean`](Papers/arxiv_2002_01536/ErrataCounterexamples.lean) | `## Formalization Notes` | Formal counterexamples and repairs for Equation `(2.2)` and Equations `(4.8)`–`(4.9)` |
