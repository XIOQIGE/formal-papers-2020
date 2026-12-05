# Inverse Cubic Iteration (`arXiv:2007.06571v1`)

Lean 4 formalization of Robert M. Corless, *"Inverse Cubic Iteration"* (`arXiv:2007.06571v1`),
verifying the derivation of two-point inverse cubic Hermite rootfinding, its numerically stable
Newton--secant averaging formulation, its fourth-derivative asymptotic error expansion, its local
convergence order $1 + \sqrt{3} \approx 2.732$, its evaluation and dyadic iteration-count bounds
relative to Newton's method, and its Q-linear convergence and residual-ratio divergence at double
roots.

## Formalization Notes

Formalization notes documenting five mathematical discrepancies between the compiled LaTeX source
(`InverseCubicIteration.tex`, `arXiv:2007.06571v1`) and exact
mathematical analysis, together with compiling Lean counterexamples and amended statements in
`Papers/arxiv_2007_06571/ErrataWitnesses.lean`.

---

### 1. Section 4 Asymptotic Error Coefficient (Equation `(5)`, line 121)

- **Source location**: `InverseCubicIteration.tex`, Section 4 (*The order of the method*),
  Equation `(5)` (`\eqref{eq:errorformula}`, line 121).
- **Printed statement**:
  \[
    x_{n+1} = r + (\varepsilon_{n-1}\varepsilon_n)^2
    \frac{f^{(iv)}(r)f''(r) - 10 f'(r)f''(r)f'''(r) + 15(f''(r))^3}{4!(f'(r))^3} + \cdots
  \]
- **Note**: The leading numerator term prints $f^{(iv)}(r) f''(r)$ instead of
  $f^{(iv)}(r) (f'(r))^2$. Because the iteration step $\Phi_{\mathrm{ICI}}(f, f'; x_0, x_1)$ is
  invariant under nonzero scalar rescaling $f \mapsto c f$ ($c \neq 0$), its asymptotic error
  coefficient must be homogeneous of degree $0$ in $f$; the printed leading term has degree $2$ in
  the numerator against degree $3$ in the denominator, whereas the remaining numerator terms have
  degree $3$. From the fourth derivative of the local inverse $g = f^{-1}$ at $0$,
  \[
    g^{(4)}(0) = \frac{-f^{(iv)}(r)(f'(r))^2 + 10 f'(r)f''(r)f'''(r) - 15(f''(r))^3}{(f'(r))^7},
  \]
  and the Hermite--Genocchi remainder $-(y_0 y_1)^2 g^{(4)}(0)/24$ with $y_k \sim f'(r)\varepsilon_k$,
  the true leading numerator term is $f^{(iv)}(r) (f'(r))^2$.
- **Lean witness and amended statement (`Papers/arxiv_2007_06571/ErrataWitnesses.lean`)**:
  - `quarticPerturbedLinear x = x + x ^ 4` has a simple root at $r = 0$ with $f'(0) = 1$ and
    $f''(0) = 0$. `printedAsymptoticErrorCoeff quarticPerturbedLinear 0 = 0`, whereas
    `asymptoticErrorConst quarticPerturbedLinear 0 = 1` and `erratum_asymptoticCoeff_disproof` proves
    that $(x_{n+1} - 0) / (x_{n-1} x_n)^2 \to 1 \neq 0$.
  - `printedAsymptoticErrorCoeff_not_scale_invariant` demonstrates that rescaling
    $f(x) = x + x^2 + x^4 \mapsto 2 f(x)$ changes the printed formula from $7$ to $6$, while
    `asymptoticErrorConst_scale_invariant` proves exact scale invariance of the amended constant.
  - `iciStep_sub_div_sq_tendsto` (in `LocalConvergence.lean`) proves the repaired expansion with
    numerator $f^{(iv)}(r) (f'(r))^2 - 10 f'(r) f''(r) f'''(r) + 15 (f''(r))^3$, and
    `iciPairOrbit_quarticPerturbedLinear_exact_order` verifies full convergence with exact Q-order
    and R-order $1 + \sqrt{3}$ on `quarticPerturbedLinear`.

---

### 2. Section 4 Residual Error Denominator Remark (line 123)

- **Source location**: `InverseCubicIteration.tex`, Section 4 (*The order of the method*),
  line 123 (and numerical residual ratios $y_k / (y_{k-1} y_{k-2})^2$ on line 127).
- **Printed statement**:
  *"The error in the residual, which is what we will actually measure, is ever so slightly
  different: $y(x_k) = f(r + \varepsilon_k) = f(r) + f'(r)\varepsilon_k$ and so we can remove one
  $f'(r)$ factor from the denominator term above."*
- **Note**: Since $y_{n+1} \sim f'(r)\varepsilon_{n+1}$ and
  $(y_{n-1} y_n)^2 \sim (f'(r))^4 (\varepsilon_{n-1}\varepsilon_n)^2$, normalizing the residual
  $y_{n+1}$ by $(y_{n-1} y_n)^2$ divides by $(f'(r))^4$ while multiplying by $f'(r)$, introducing
  **three additional** factors of $f'(r)$ in the denominator to give $24 (f'(r))^6$ rather than
  removing one factor of $f'(r)$ to give $24 (f'(r))^2$. (Removing one factor of $f'(r)$ to obtain
  $24 (f'(r))^2$ describes the mixed ratio $y_{n+1} / (\varepsilon_{n-1}\varepsilon_n)^2$ rather
  than the residual ratio $y_{n+1} / (y_{n-1} y_n)^2$.)
- **Lean witness and amended statement (`Papers/arxiv_2007_06571/ErrataWitnesses.lean`)**:
  - `scaledQuarticWitness x = 2 * x + x ^ 4` satisfies $f(0) = 0$ and $f'(0) = 2$.
  - `erratum_residualDenominator_disproof` proves that the residual-to-residual ratio
    $f(x_{n+1}) / (f(x_{n-1}) f(x_n))^2$ converges to `residualErrorConst scaledQuarticWitness 0 = 1 / 16`
    (with denominator $24 \cdot 2^6 = 1536$), whereas replacing $(f'(0))^3$ by $(f'(0))^2$ yields
    $24 \cdot 2^2 = 96$ (ratio $1$ rather than $1/16$).
  - `tendsto_scaledQuarticWitness_residual_div_eps_sq` verifies the mixed limit
    $f(x_{n+1}) / (x_{n-1} x_n)^2 \to 1$, and `iciStep_residual_ratio_tendsto` (in
    `LocalConvergence.lean`) proves the general limit with denominator $24 (f'(r))^6$.

---

### 3. Section 4 Exponential Benchmark Formula vs. Figure 1 Caption (lines 127 and 131)

- **Source location**: `InverseCubicIteration.tex`, Section 4 (*The order of the method*),
  prose line 127 vs. Figure 1 caption line 131.
- **Printed statements**:
  - Line 127 prose: *"Consider the function $f(x) = (x^2+1)\exp(-x) - 1/3$. This has two places
    where $f'(x)=0$, namely $x = (1 \pm \sqrt{5})/2$."*
  - Line 131 Figure 1 caption: *"Convergence to a root of $f(x) = (x^2+x)\exp(-x) - 1/3$."*
- **Note**: For the prose function $f_{\mathrm{prose}}(x) = (x^2 + 1)e^{-x} - 1/3$,
  the derivative is $f'_{\mathrm{prose}}(x) = -(x - 1)^2 e^{-x}$, which vanishes solely at $x = 1$
  and is nonzero at $(1 \pm \sqrt{5})/2$. The critical points $x = (1 \pm \sqrt{5})/2$ belong
  instead to the Figure 1 caption function `expBenchmarkFun x = (x ^ 2 + x) * Real.exp (-x) - 1 / 3`,
  whose derivative is $-(x^2 - x - 1)e^{-x}$.
- **Lean witness (`Papers/arxiv_2007_06571/ErrataWitnesses.lean`)**:
  - `erratum_expBenchmark_criticalPoints` proves that `deriv proseBenchmarkFun x = 0 ↔ x = 1`
    (and `deriv proseBenchmarkFun ((1 ± √5) / 2) ≠ 0`), whereas
    `deriv expBenchmarkFun x = 0 ↔ x = (1 + √5) / 2 ∨ x = (1 - √5) / 2`.

---

### 4. Section 5 Error-Exponent Indexing for Initial Error $2^{-1}$ (line 138)

- **Source location**: `InverseCubicIteration.tex`, Section 5 (*The cost of the method*),
  line 138.
- **Printed statement**:
  *"If instead the initial guess is only accurate to $2^{-1}$, not $2^{-2}$, then Newton takes six
  iterations while ICI also takes six: $\varepsilon_0 = 2^{-1}$, $\varepsilon_1=2^{-2}$,
  $\varepsilon_3 = 2^{-6}$, $\varepsilon_4 = 2^{-16}$, $\varepsilon_5 = 2^{-44}$."*
- **Note**: The displayed list omits $\varepsilon_2$ and shifts subsequent
  indices by $1$. Under the unit-constant error recurrence $\varepsilon_{n+1} = (\varepsilon_{n-1}
  \varepsilon_n)^2$ initialized with $\varepsilon_0 = 2^{-1}$ and Newton step
  $\varepsilon_1 = 2^{-2}$, the exact error sequence is
  \[
    \varepsilon_0 = 2^{-1}, \quad
    \varepsilon_1 = 2^{-2}, \quad
    \varepsilon_2 = 2^{-6}, \quad
    \varepsilon_3 = 2^{-16}, \quad
    \varepsilon_4 = 2^{-44}, \quad
    \varepsilon_5 = 2^{-120},
  \]
  which surpasses IEEE binary64 precision $2^{-52}$ at iteration $5$ ($2^{-120} < 2^{-52}$) rather
  than requiring $6$ iterations.
- **Lean witness (`Papers/arxiv_2007_06571/ErrataWitnesses.lean`)**:
  - `erratum_halfInit_exponent_indexing` verifies $(a_0, a_1, a_2, a_3, a_4, a_5) =
    (1, 2, 6, 16, 44, 120)$ for `dyadicIciExponent 1`, and `erratum_halfInit_doublePrecision_step`
    proves $a_4 \le 52 < a_5$ and $2^{-a_5} < 2^{-52}$.

---

### 5. Section 7 Double-Root Ten-Iteration Error Estimate (line 163)

- **Source location**: `InverseCubicIteration.tex`, Section 7 (*Multiple roots and
  infinite derivatives*), line 163.
- **Printed statement**:
  *"I tried this, on $f(x) = (x-2)^2$, with $x_0 = 0.5$, and this expectation is correct. The method
  did converge in ten iterations to the double root $x=2$, with an error of about $10^{-14}$, but
  note that Newton's method also converges linearly for this problem."*
- **Note**: From $x_0 = 0.5$ on $f(x) = (x - 2)^2$, the initial error is
  $|x_0 - 2| = 1.5$, the first Newton step gives $x_1 = 1.25$ ($|x_1 - 2| = 0.75$), and every
  subsequent ratio $r_n = |x_{n+1} - 2| / |x_n - 2|$ lies in $[2/5, 1/2]$, oscillating around and
  converging to the unique positive root $r_* \approx 0.42444$ of $2r(1+r)^3 = 1 + 3r + r^2$.
  Consequently, after $10$ iterations the exact error satisfies
  \[
    |x_{10} - 2| \ge \frac{3}{2}\left(\frac{2}{5}\right)^{10}
    = \frac{1536}{9765625} \approx 1.5729 \times 10^{-4} > 10^{-4}
  \]
  (in fact $|x_{10} - 2| \approx 3.2423 \times 10^{-4}$), whereas reaching $|x_n - 2| \le 10^{-14}$
  requires $39$ iterations ($|x_{38} - 2| \approx 1.23 \times 10^{-14}$,
  $|x_{39} - 2| \approx 5.22 \times 10^{-15}$) and reaching residual $(x_n - 2)^2 \le 10^{-14}$
  requires $20$ iterations ($(x_{19} - 2)^2 \approx 2.10 \times 10^{-14}$,
  $(x_{20} - 2)^2 \approx 3.79 \times 10^{-15}$).
- **Lean witness (`Papers/arxiv_2007_06571/ErrataWitnesses.lean` and `MultipleRoots.lean`)**:
  - `doubleRootTwo_half_error_bounds` establishes
    $(3/2)(2/5)^n \le |x_n - 2| \le (3/2)(1/2)^n$ for every $n \in \mathbb{N}$.
  - `erratum_doubleRootTwo_ten_iterations` proves
    $(3/2)(2/5)^{10} \le |x_{10} - 2|$ and $10^{-4} < |x_{10} - 2|$.

## Source & Attribution

- **Title**: *Inverse Cubic Iteration*
- **Author(s)**: Robert M. Corless
- **Copyright**: Copyright © 2020 Robert M. Corless (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.06571 (`arXiv:2007.06571v1`, latest non-withdrawn version); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All definitions, theorems, lemmas, and counterexamples in this formalization are verified **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom axioms.

- **Formalized mathematical content**:
  - **Sections 1--2 (Direct and inverse two-point cubic Hermite interpolation)**: explicit
    dimensionless-coordinate cubic Hermite polynomial (`cubicHermitePoly`), nodal value and derivative
    conditions, degree bound, uniqueness via `Lagrange.hermiteInterpolant`, Rolle's theorem
    horizontal-tangent obstruction when $f(a) = f(b)$, inverse cubic Hermite polynomial
    (`invCubicHermitePoly`), and evaluation at $y = 0$ (`invCubicHermiteZero`).
  - **Section 3 & Footnote 1 (Newton--secant averaging, cost, and cubic benchmark)**:
    equivalence of the $y = 0$ inverse cubic interpolant with the weighted average `iciStep` of two
    Newton steps and one secant step, unit weight sum, strict positivity of all three weights on
    opposite-sign brackets $y_{n-1} y_n < 0$, Footnote 1's incremental update form, root
    preservation, nonzero scalar rescaling invariance, one-step exactness on nonconstant affine
    maps, single-guess orbit evaluation (`iciOrbit`) and its cached single-evaluation transition
    (`iciCachedAdvance`, `iciCachedIter`, `iciCachedIter_eq_iciOrbit`) requiring one new function and
    derivative evaluation per step, and exact rational/real verification of Newton's benchmark
    $x^3 - 2x - 5$ from $x_0 = 1$ ($> 10$ decimal digits at $x_7$ and $> 29$ decimal digits at $x_8$).
  - **Section 4 (Order of convergence $1 + \sqrt{3}$ and exponential benchmark)**: repaired
    fourth-derivative asymptotic error expansion (Equation `(5)`) on $\mathbb{R}$ and $\mathbb{C}$
    via the Hermite--Genocchi divided-difference integral remainder and fourth-order inverse chain
    rule, residual-to-iterate and residual-to-residual asymptotic limits, backward-error property
    $f(x_k) - y_k = 0$, closed-form Binet solution and ratio limit $1 + \sqrt{3}$ for the
    logarithmic error recurrence, unconditional single-guess and two-point local convergence on
    $\mathbb{R}$ and $\mathbb{C}$ with Q-order and R-order equal to $1 + \sqrt{3}$ (plus an
    explicit non-vacuity instantiation `iciPairOrbit_quarticPerturbedLinear_exact_order`), and
    existence, uniqueness, derivative sign, and local order $1 + \sqrt{3}$ convergence for the
    exponential benchmark $(x^2 + x)\exp(-x) - 1/3$ on $(2, 5)$.
  - **Section 5 (Dyadic error-exponent comparison with Newton's method)**: exact dyadic exponent
    recurrence and comparison for initial errors $2^{-2}$, $2^{-1}$, and $2^{-3}$ against IEEE
    binary64 precision $2^{-52}$, plus a general proof that ICI never takes more iterations than
    Newton's method in the unit-constant model and strictly leads from step $3$ onward.
  - **Sections 7--8 (Double roots, residual-ratio divergence, coincident residuals, and higher-order remarks)**:
    translation equivariance and exact Q-linear convergence with step error ratios in $[2/5, 1/2]$ on
    $f(x) = (x - 2)^2$, exact error envelopes from $x_0 = 0.5$, divergence of the normalized
    residual ratio $y_k / (y_{k-1} y_{k-2})^2 \to +\infty$, coincident-residual denominator vanishing
    ($f(x_0) = f(x_1)$) and guarded non-degeneracy (`guardedIciStep`, `exists_ball_guardedIciOrbit_nondegenerate`),
    and the characteristic equation and bounds for inverse quintic order $(3 + \sqrt{21})/2 \approx 3.79$.
  - **Compiled-source discrepancies**: five mathematical discrepancies in the compiled preprint
    are documented in `## Formalization Notes` with compiling counterexamples and
    amended theorems in `Papers/arxiv_2007_06571/ErrataWitnesses.lean`.
- **Outside scope**: non-mathematical historical remarks, `%`-commented draft lines in the TeX
  source, the 1000-digit Maple floating-point table in Section 4, and the numerical/graphical
  plots in Figures 1--4 (Section 6's fractal basin-of-attraction grids for $z^3 - 1$ and Figure 4's
  Kepler-equation grid, whose PNG files are not included in the arXiv source archive).

## Module Inventory and Section Correspondence

| Source Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Top-level re-export | `Papers/arxiv_2007_06571.lean` | Re-exports `Derivation`, `LocalConvergence`, `MultipleRoots`, and `ErrataWitnesses` in `Papers.arxiv_2007_06571` |
| Sections 1--3, Footnote 1 | `Papers/arxiv_2007_06571/Derivation.lean` | `rolle_horizontal_tangent_of_eq`, `invCubicHermitePoly`, `invCubicHermiteZero`, `iciStep`, `iciWeightLeft_add_right_add_secant`, `iciWeights_pos_of_bracket`, `iciStep_eq_eval_zero_invCubicHermitePoly`, `iciStep_eq_footnote_incremental`, `iciOrbit`, `iciCachedAdvance`, `iciCachedIter_eq_iciOrbit`, `iciOrbit_newtonCubic_seven_accuracy`, `iciOrbit_newtonCubic_eight_accuracy` |
| Sections 4--5, Figure 1 | `Papers/arxiv_2007_06571/LocalConvergence.lean` | `asymptoticErrorConst`, `residualErrorConst`, `iciStep_sub_div_sq_tendsto`, `iciStep_residual_ratio_tendsto`, `iciOrbit_backward_error`, `log_error_recurrence_solution`, `guardedIciStep`, `guardedIciOrbit`, `iciOrbit_local_convergence`, `iciPairOrbit_exact_order`, `existsUnique_expBenchmarkFun_root`, `expBenchmarkFun_local_ici_convergence`, `dyadicNewtonExponent_lt_dyadicIciExponent`, `dyadic_comparison_init_quarter` |
| Sections 7--8 | `Papers/arxiv_2007_06571/MultipleRoots.lean` | `doubleRootTwo`, `iciOrbit_sub_const_eq`, `doubleRootTwo_iciOrbit_linear_convergence`, `doubleRootTwo_half_error_bounds`, `doubleRootTwo_residual_ratio_tendsto_atTop`, `iciWeight_denom_eq_zero_of_eq`, `exists_ball_guardedIciOrbit_nondegenerate`, `inverseQuinticOrder`, `inverseQuinticOrder_sq` |
| Sections 4--5, Figure 1, Section 7 (discrepancies) | `Papers/arxiv_2007_06571/ErrataWitnesses.lean` | `printedAsymptoticErrorCoeff`, `erratum_asymptoticCoeff_disproof`, `iciPairOrbit_quarticPerturbedLinear_exact_order`, `erratum_residualDenominator_disproof`, `erratum_expBenchmark_criticalPoints`, `erratum_halfInit_exponent_indexing`, `erratum_halfInit_doublePrecision_step`, `erratum_doubleRootTwo_ten_iterations` |
| Reusable library theory | `PaperLib/NumericalAnalysis/NonlinearEquations/CubicHermite.lean` | `cubicHermitePoly`, `natDegree_cubicHermitePoly_le`, `eval_cubicHermitePoly_left`, `eval_cubicHermitePoly_right`, `eval_derivative_cubicHermitePoly_left`, `eval_derivative_cubicHermitePoly_right`, `cubicHermitePoly_eq_hermiteInterpolant` |
| Reusable library theory | `PaperLib/NumericalAnalysis/NonlinearEquations/TwoStepRecurrence.lean` | `newtonScalarStep`, `secantScalarStep`, `twoStepOrder`, `twoStepConjugate`, `linearRecurrenceTwo_eq_binet`, `tendsto_linearRecurrenceTwo_div_succ`, `exists_decay_of_mul_sq_recurrence`, `tendsto_log_div_of_mul_sq_asymptotic`, `tendsto_rpow_neg_log_of_mul_sq_asymptotic` |
| Reusable library theory | `PaperLib/NumericalAnalysis/NonlinearEquations/InverseChainRule.lean` | `iteratedDeriv_one_localInverse` through `iteratedDeriv_four_localInverse`, `exists_localInverse_contDiff4` |
| Reusable library theory | `PaperLib/NumericalAnalysis/NonlinearEquations/HermiteGenocchi.lean` | `divDiff1` through `divDiff4`, `divDiff4_self`, `sub_cubicHermitePoly_eval_eq_divDiff4`, `sub_hermiteInterpolant_eval_eq_divDiff4`, `norm_sub_cubicHermitePoly_eval_le`, `tendsto_divDiff4_diag` |
