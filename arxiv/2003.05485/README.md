# `arxiv-2003.05485` — A Non-Iterative Transformation Method for a Class of Free Boundary Value Problems Governed by ODEs

Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), of `arXiv:2003.05485v1`:

> Riccardo Fazio and Salvatore Iacono, *"A Non-Iterative Transformation Method for a Class of Free
> Boundary Value Problems Governed by ODEs"*, `arXiv:2003.05485v1` (`2020-03-11`).

## Formalization Notes

The notes below record two minor typographical discrepancies encountered while formalizing Riccardo Fazio
and Salvatore Iacono, *"A Non-Iterative Transformation Method for a Class of Free Boundary Value
Problems Governed by ODEs"*, `arXiv:2003.05485v1` (`FazioNTMFree2019.tex`).
In both cases, the paper's underlying mathematical method and reported numerical convergence tables
(`TAB1.tex`–`TAB3.tex`) use the intended formulas; only the two prose/display expressions noted
below contain typographical slips.

---

### 1. Linear-Interpolation Event-Locator Abscissa (Section 2, p. 4, line 155)

- **Source location**: `arXiv:2003.05485v1`, Section 2 (`FazioNTMFree2019.tex`, lines 150–155,
  immediately following equation `(2.12)`).
- **Source statement**: After detecting a sign change of $E(x^*) - A_3 = A_1 u^*(x^*) + A_2
  \frac{\mathrm{d}u^*}{\mathrm{d}x^*}(x^*) - A_3$ between $x_{k-1}^*$ and $x_k^*$ and repeating the
  last step from $x_{k-1}^*$ with the linearly interpolated step size
  $$\Delta x_0^* = \Delta x^* \frac{A_3 - E(x_{k-1}^*)}{E(x_k^*) - E(x_{k-1}^*)},$$
  line 155 writes: *"As a consequence, we have that $x_0^* \approx x_k^* - \Delta x_0^*$."*
- **Note**:
  - Under the signed backward step convention $\Delta x^* = x_k^* - x_{k-1}^* < 0$ used in
    equation `(2.12)` and Tables 1–3 (`TAB1.tex`–`TAB3.tex`, where $\Delta x = -0.1, -0.05, \dots$),
    $\Delta x_0^* \in (\Delta x^*, 0)$ is negative, and advancing from $x_{k-1}^*$ by $\Delta x_0^*$
    locates the root of the secant interpolant at
    $$x_0^* \approx x_{k-1}^* + \Delta x_0^* = x_k^* - \Delta x^* + \Delta x_0^*,$$
    whereas $x_k^* - \Delta x_0^* = x_{k-1}^* + (1 - \theta)\Delta x^*$ reflects the interpolation
    fraction $\theta = \frac{A_3 - E(x_{k-1}^*)}{E(x_k^*) - E(x_{k-1}^*)} \mapsto 1 - \theta$
    whenever $\theta \neq \frac{1}{2}$.
  - Equivalently, if $\Delta x^* = |x_k^* - x_{k-1}^*| > 0$ denotes the positive step magnitude so
    that $\Delta x_0^* > 0$, repeating the backward step from $x_{k-1}^*$ gives
    $x_{k-1}^* - \Delta x_0^* \in (x_k^*, x_{k-1}^*)$, whereas $x_k^* - \Delta x_0^* < x_k^*$ steps
    below the bracket $[x_k^*, x_{k-1}^*]$ (subscript $k$ printed in place of $k - 1$).
- **Lean counterexample & sharp amended statements** (`Papers/arxiv_2003_05485/EventLocator.lean`):
  - Counterexample on the genuine autonomous auxiliary IVP $\frac{\mathrm{d}^2 u^*}{\mathrm{d}x^{*2}}
    = 0$, $u^*(1) = 0$, $\frac{\mathrm{d}u^*}{\mathrm{d}x^*}(1) = -1$ ($u^*(x^*) = 1 - x^*$) with
    left condition $u(0) = \frac{3}{4}$ ($A_1 = 1, A_2 = 0, A_3 = \frac{3}{4}$, satisfying
    $E(1) = 0 < \frac{3}{4}$) and step $\Delta x^* = -1$ ($x_0^* = 1, x_1^* = 0$):
    `Papers.arxiv_2003_05485.eventLiteralSubPoint_counterexample` proves that
    `IsAuxBackwardIVPSol` holds, the exact root is $x_0^* = \frac{1}{4}$,
    `eventLocatedPoint` ($x_{k-1}^* + \Delta x_0^*$) recovers $\frac{1}{4}$ identically, whereas
    `eventLiteralSubPoint` ($x_k^* - \Delta x_0^*$) evaluates to $\frac{3}{4} \neq \frac{1}{4}$ under
    signed step $\Delta x^* = -1$ and $-\frac{3}{4} \notin [0, 1]$ under positive magnitude $h = 1$.
  - Amended statements: `Papers.arxiv_2003_05485.secantInterpolant_eventLocatedPoint`,
    `Papers.arxiv_2003_05485.eventLocatedPoint_neg_step_eq_sub`,
    `Papers.arxiv_2003_05485.contDiffOn_two_secant_eventLocator_error`, and
    `Papers.arxiv_2003_05485.tendsto_ntmRK4EventLocator_of_transverse_ne_zero`.

---

### 2. Numerical Display of Exact String Free Boundary at $\theta = 0.1, u_0 = 1$ (Section 3, eq. (3.4), line 196)

- **Source location**: `arXiv:2003.05485v1`, Section 3, equation `(3.4)`
  (`FazioNTMFree2019.tex`, lines 194–198).
- **Source statement**: Evaluating the exact closed-form formulas `(3.2)`–`(3.3)` at $\theta = 0.1$
  and $u_0 = 1$, lines 195–198 state:
  $$s = 4.356825433 \ , \qquad \frac{\mathrm{d}u}{\mathrm{d}x}(0) = -0.458257569 \ ,$$
  *"that are correct to the ninth decimals."*
- **Note**: Substituting $\theta = \frac{1}{10}$ and $u_0 = 1$ into equation `(3.2)`,
  $$s = \theta^{-1} \ln\!\left[\theta u_0 + 1 + \sqrt{(\theta u_0 + 1)^2 - 1}\right]
      = 10 \ln\!\left(\frac{11 + \sqrt{21}}{10}\right) = 4.43568254385\dots,$$
  so the value rounded to nine decimal places is `4.435682544` (matching the numerical convergence
  column in Table 1, `TAB1.tex`, which reaches `4.435682504` at $\Delta x = -0.0015625$). The
  display `4.356825433` in equation `(3.4)` omits the first tenths digit `4`, differing from $s$ by
  approximately $0.07886$. (The companion initial slope $\frac{\mathrm{d}u}{\mathrm{d}x}(0) =
  -\frac{\sqrt{21}}{10} = -0.45825756949\dots$ is accurate to nine decimal places as printed.)
- **Lean counterexample & sharp amended statements** (`Papers/arxiv_2003_05485/StringObstacle.lean`):
  - Discrepancy proof on the exact Section 3 solution ($\theta = \frac{1}{10} > 0$, $u_0 = 1 > 0$):
    `Papers.arxiv_2003_05485.stringBenchmark_freeBoundary_printed_discrepancy` proves
    `|stringExactFreeBoundary (1 / 10) 1 - 4.356825433| > 7 / 100`.
  - Sharp nine-decimal enclosures:
    `Papers.arxiv_2003_05485.stringBenchmark_freeBoundary_bounds` proves
    `4.435682543 < stringExactFreeBoundary (1 / 10) 1 ∧ stringExactFreeBoundary (1 / 10) 1 < 4.435682544`,
    `Papers.arxiv_2003_05485.stringBenchmark_freeBoundary_approx` proves
    `|stringExactFreeBoundary (1 / 10) 1 - 4.435682544| < 5e-10`, and
    `Papers.arxiv_2003_05485.stringBenchmark_initSlope_approx` proves
    `|stringExactInitSlope (1 / 10) (stringExactFreeBoundary (1 / 10) 1) - (-0.458257569)| < 5e-10`.

## Source & Attribution

- **Title**: *A Non-Iterative Transformation Method for a Class of Free Boundary Value Problems Governed by ODEs*
- **Author(s)**: Riccardo Fazio, Salvatore Iacono
- **Copyright**: Copyright © 2020 Riccardo Fazio, Salvatore Iacono (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.05485 (`arXiv:2003.05485v1`, `arXiv:2003.05485`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, group-invariance reduction, event-locator construction, coupled
fourth-order Runge–Kutta convergence property, benchmark free boundary value problem, analytical
existence/uniqueness/multiplicity property, and concluding extension/limitation in Sections 1–6 of
`arXiv:2003.05485v1` is formalized inside `namespace Papers.arxiv_2003_05485` in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero imported
megatheorems or conditional conjecture hypotheses.

Floating-point convergence runs reported in Tables 1–4 (`TAB1.tex`–`TAB4.tex`) are formalized
analytically via:
1. the exact closed-form and first-integral reference values together with rigorous decimal bounds
   (`stringBenchmark_initSlope_approx`, `stringBenchmark_freeBoundary_approx`,
   `meyerInitVelocity_bounds`, `naInitSpeed_paper_approx`, `tubularReactor_benchmark_spec`), and
2. quadratic $O(|\Delta x^*|^2)$ secant event-locator error bounds and rigorous $\Delta x^* \to 0^-$
   convergence of the coupled classical fourth-order Runge–Kutta + secant event-locator scheme
   (`contDiffOn_two_secant_eventLocator_error`,
   `tendsto_ntmRK4EventLocator_of_transverse_ne_zero`).

Two minor typographical slips in the source text (the subscript/sign in the prose event-locator
abscissa on line 155 and an omitted tenths digit `4` in display `(3.4)` on line 196) are documented
with counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Content |
|:--- |:--- |:--- |
| Section 2 (lines 98–137) | `Papers/arxiv_2003_05485/TransformationMethod.lean` | Second-order autonomous free BVPs (`IsSecondOrderFreeBVPSol`), translation group action & invariance (`translateProfile`, `isRightFreeBoundaryODESol_translateProfile_iff`), auxiliary backward IVP (`IsAuxBackwardIVPSol`), non-iterative transformation method equivalence (`isSecondOrderFreeBVPSol_ntmReconstruct`, `exists_isSecondOrderFreeBVPSol_iff_exists_auxBackwardIVPSol`), locally Lipschitz backward uniqueness, and independence from $s^*$ (`ntmReconstruct_independent_of_sStar`). |
| Section 2 (lines 140–165) | `Papers/arxiv_2003_05485/EventLocator.lean` | Secant final-step formula (`eventStepFraction`, `eventLastStep`), strict step reduction $|\Delta x_0^*| < |\Delta x^*|$ in both crossing directions, sign-convention reconciliation (`eventLocatedPoint`), line-155 discrepancy counterexample (`eventLiteralSubPoint_counterexample`), and $C^2$ quadratic $O(|\Delta x^*|^2)$ secant root/residual error bounds (`contDiffOn_two_secant_eventLocator_error`). |
| Section 2 (lines 154–168) | `Papers/arxiv_2003_05485/RK4EventLocatorConvergence.lean` | Classical fourth-order Runge–Kutta coupled with the secant event locator (`ntmRK4Step`, `ntmRK4Trajectory`, `ntmRK4FirstCrossingIdx`, `ntmRK4LocatedFreeBoundary`, `ntmRK4TerminalState`), multi-step error bounds on locally Lipschitz autonomous vector fields, and full $\Delta x^* \to 0^-$ convergence (`tendsto_ntmRK4EventLocator_of_transverse_ne_zero`). |
| Section 3 (lines 170–217, Table 1) | `Papers/arxiv_2003_05485/StringObstacle.lean` | String obstacle problem (`stringObstacleOmega`), exact catenary profile and logarithmic free boundary (`stringExactProfile`, `stringExactFreeBoundary`), global existence & uniqueness (`existsUnique_isSecondOrderFreeBVPSol_stringObstacle`), physical string length slack inequality $u_0^2 + b^2 < L^2$ (`stringTotalLength_sq_gt`), and nine-decimal benchmark enclosures at $\theta = 0.1, u_0 = 1$ (`stringBenchmark_initSlope_approx`, `stringBenchmark_freeBoundary_approx`). |
| Section 4 (lines 218–250, Table 2) | `Papers/arxiv_2003_05485/ObstacleAndDynamical.lean` | Meyer's nonlinear dynamical free BVP (`meyerDynamicalOmega`), integrating-factor conservation (`meyerEnergy_conserved`), global existence & uniqueness (`existsUnique_isSecondOrderFreeBVPSol_meyerDynamical`), exact initial velocity $\sqrt{\frac{3}{2}e^2 - \frac{1}{2}}$ (`meyerDynamical_initSlope_eq`); Na's exponential-force free BVP (`naExponentialOmega`), exact initial velocities $\pm\sqrt{2 - 4e^{-1}}$ (`naExponential_initSlope_eq_or_neg`, `naInitSpeed_paper_approx`), and countably infinite solution multiplicity (`countable_and_infinite_naExponential_freeBoundaries`). |
| Sections 5 & 6 (lines 251–329, Tables 3–4) | `Papers/arxiv_2003_05485/ReactorAndSystems.lean` | Tubular flow chemical reactor free BVP (`IsTubularReactorSol`), differential & integral Danckwerts mass balance (`IsTubularReactorSol.mass_balance_integral`), global existence & uniqueness iff $\tau \in (0, 1)$ (`existsUnique_isTubularReactorSol`, `exists_isTubularReactorSol_iff_mem_Ioo`), strict spatial decay & length bounds (`IsTubularReactorSol.length_bounds`), benchmark specialization $N_{\mathrm{Pe}} = 6, R = 2, n = 2, \tau = 0.1$ (`tubularReactor_benchmark_spec`); first-order autonomous system free BVP (`IsFirstOrderSystemFreeBVPSol`), non-iterative TM equivalence, invertible $d = 2$ Robin phase embedding (`isSecondOrderFreeBVPSol_iff_robinFirstOrderSystem`), and characterization of translation-invariant $C^1$ second-order ODEs (`isTranslationInvariantSecondOrderODE_iff_autonomous`). |

## Verification

Build and check scoped targets from the package root:

```bash
lake build --no-ansi -q Papers_arxiv_2003_05485
```
