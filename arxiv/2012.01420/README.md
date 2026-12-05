# Constructing Segmented Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial Functions (`arXiv:2012.01420v1`)

- **Authors**: Ananth Goyal
- **Title**: *Constructing Segmented Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial Functions*
- **Source**: `arXiv:2012.01420v1` (`Template.tex`)
- **Umbrella module**: [`Papers/arxiv_2012_01420.lean`](Papers/arxiv_2012_01420/)

## Formalization Notes

The notes below record verified statement and coefficient discrepancies encountered while formalizing Ananth Goyal, *Constructing Segmented Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial Functions* (`arXiv:2012.01420v1`, staged in `Template.tex`). Every counterexample below is formalized on genuine polynomial, real-interval, and convex-analytic carriers in [`Errata.lean`](Papers/arxiv_2012_01420/Errata.lean).

---

### 1. Segment Count and Final Subinterval Overlap in Piecewise Constructions (`Theorem 2.3`, `Eq. (2.10)`, and `Eq. (2.40)`)

#### Source Location
- `Template.tex`, Section 2.2, `Eq. (2.10)` (lines 151–159), and Section 2.4, `Theorem 2.3` (line 304) and `Eq. (2.40)` (lines 309–316) of `arXiv:2012.01420v1`.

#### Discrepancy Analysis
1. **Segment count**: `Theorem 2.3` states that given $n$ values of $x \in \mathbb{R}$ and their outputs, a piecewise quadratic $F(x)$ is constructed using $\frac{n}{2}$ segments produced by $3$ values defined over $2$ values. For the sliding construction in `Eq. (2.10)` and `Eq. (2.40)` on $n + 1$ strictly increasing nodes $x_0 < x_1 < \dots < x_n$ with segments $[x_1, x_2], [x_2, x_3], \dots, [x_{n-1}, x_n]$, there are $n - 1$ distinct quadratic segments rather than $\frac{n}{2}$ whenever $n \ge 4$ (whereas the non-overlapping 3-point macro construction on $2m + 1$ nodes has $m = \frac{2m}{2}$ macro-segments).
2. **Final subinterval overlap**: In `Eq. (2.40)` (line 314), the last branch is printed with domain $x_{n-2} \le x \le x_n$ rather than $x_{n-1} \le x \le x_n$. Because the penultimate branch covers $[x_{n-2}, x_{n-1}]$ and adjacent sliding segment polynomials generally disagree on the interior of $[x_{n-2}, x_{n-1}]$, the printed cases overlap on $[x_{n-2}, x_{n-1}]$. (Similarly, `Eq. (2.10)` line 154 prints $y_4$ in the constant term of the $[x_2, x_3]$ branch instead of $y_3$, and `Eq. (2.20)` line 207 prints $b_0 \le x \le b_2$ instead of $b_1 \le b \le b_2$.)

#### Compiling Lean Counterexamples and Repaired Formalization
- `errata_theorem_2_3_segment_count` ([`Errata.lean`](Papers/arxiv_2012_01420/Errata.lean)): For $n = 4$ ($5$ strictly increasing nodes $x = ![0, 1, 2, 3, 4]$ and cubic data $y = ![0, 1, 8, 27, 64]$), the sliding construction has $n - 1 = 3 \ne 4 / 2$ pairwise distinct segment polynomials whose closed subintervals cover $[x_1, x_4]$.
- `errata_eq_2_40_last_interval_overlap` ([`Errata.lean`](Papers/arxiv_2012_01420/Errata.lean)): For $x = ![0, 1, 2, 3]$ and $y = ![0, 1, 8, 27]$, the point $3 / 2$ belongs to $[x_1, x_2] \subseteq [x_1, x_3]$, yet the two adjacent segment polynomials `slidingSegPoly x y 0` and `slidingSegPoly x y 1` take distinct values at $3 / 2$.
- **Amended formalization**: [`PiecewiseQuadratic.lean`](Papers/arxiv_2012_01420/PiecewiseQuadratic.lean) formalizes both the $(n - 1)$-segment sliding spline `slidingSegmentedQuadratic` (with partition $[x_{k+1}, x_{k+2}]$ for $k \in \mathrm{Fin}(n - 1)$, global continuity `theorem_2_3_sliding_continuous`, and interior-knot differentiability characterization `differentiableAt_sliding_knot_iff`) and the non-overlapping $m$-segment macro-spline `macroSegmentedQuadratic` on $2m + 1$ nodes (`theorem_2_3_macro_continuous`, `differentiableAt_macro_knot_iff`).

---

### 2. Upper Summation Index in the Single-Segment Lagrange–Secant Average (`Eq. (2.7)`)

#### Source Location
- `Template.tex`, Section 2.2, `Eq. (2.7)` (line 142), and Section 2.3.1, `Eqs. (2.18)–(2.19)` (lines 190–196) of `arXiv:2012.01420v1`.

#### Discrepancy Analysis
`Eq. (2.7)` writes the 3-point Lagrange contribution to a single quadratic segment over $(x_j, x_k)$ with upper summation limit $k = j + 3$ (four nodes $x_j, x_{j+1}, x_{j+2}, x_{j+3}$), which produces a cubic polynomial of degree $3$ rather than a quadratic polynomial (compare `Eq. (2.8)`, line 146, which writes $k = j + 2$).

#### Compiling Lean Counterexample and Repaired Formalization
- `errata_eq_2_7_cubic_upper_limit` ([`Errata.lean`](Papers/arxiv_2012_01420/Errata.lean)): On $x = ![0, 1, 2, 3]$ and $y = ![0, 1, 8, 27]$, the 4-point Lagrange interpolant ($k = j + 3$) equals $X^3$ and has `natDegree = 3`, whereas the 3-point Lagrange interpolant ($k = j + 2$) on the first three nodes has `natDegree ≤ 2`.
- **Amended formalization**: [`LagrangeAndSecant.lean`](Papers/arxiv_2012_01420/LagrangeAndSecant.lean) defines `segmentQuadPoly` using the 3-point quadratic Lagrange interpolant `quadLagrangePoly` ($k = j + 2$) averaged with `secantPoly`, proving `segmentQuadPoly_natDegree_le` ($\deg \le 2$), `segmentQuadPoly_eq_quadratic`, and the second-divided-difference formula `segmentQuadPoly_coeff_two`.

---

### 3. Coefficient Sign Restrictions and Non-Degeneracy in the Concavity Proof (`Theorem 2.4`, `Eqs. (2.42)–(2.43)`)

#### Source Location
- `Template.tex`, Section 2.4, `Theorem 2.4` and proof, `Eqs. (2.42)–(2.43)` (lines 328–344) of `arXiv:2012.01420v1`.

#### Discrepancy Analysis
1. **Linear and constant coefficient signs**: `Eq. (2.42)` (line 337) asserts that on any upward-concave (strictly convex) segment $(x_j, x_k)$, the quadratic $F_x(x) = a x^2 + b x + c$ satisfies $(a > 0) \wedge (b > 0) \wedge (c > 0)$. In fact, strict convexity on $(x_j, x_k)$ depends solely on $a > 0$; the lower-order coefficients $b$ and $c$ can be negative (for instance, on the exponential table entries from Section 3.2).
2. **Non-degeneracy condition $a \ne 0$**: `Theorem 2.4` states that the graphical concavity of any segmented quadratic $F(x) = a x^2 + b x + c$ is determined by the sign of $a$, and `Eq. (2.43)` (line 341) writes $\int_{x_j}^{x_k} \frac{\partial^2 F}{\partial x^2} = \frac{a}{\lvert a \rvert} \left\lvert \int_{x_j}^{x_k} \frac{\partial^2 F}{\partial x^2} \right\rvert$. When the three interpolation nodes are collinear, the second divided difference vanishes ($a = 0$), so $F$ is an affine function—neither strictly convex nor strictly concave—and $\frac{a}{\lvert a \rvert}$ is undefined in standard real arithmetic.

#### Compiling Lean Counterexamples and Repaired Formalization
- `errata_theorem_2_4_negative_coeff` ([`Errata.lean`](Papers/arxiv_2012_01420/Errata.lean)): For nodes $(2, 4), (3, 8), (4, 16)$ from $2^x$, `Q := segmentQuadPoly 2 4 3 8 4 16` equals $X^2 + X - 4$, which has $a = 1 > 0$ and is strictly convex on $[3, 4]$ while $c = -4 < 0$, and `L := quadLagrangePoly 2 4 3 8 4 16` equals $2X^2 - 6X + 8$, which has $a = 2 > 0$ while $b = -6 < 0$.
- `errata_theorem_2_4_collinear_zero_a` ([`Errata.lean`](Papers/arxiv_2012_01420/Errata.lean)): For collinear nodes $(0, 0), (1, 1), (2, 2)$, `Q := segmentQuadPoly 0 0 1 1 2 2` has $a = 0$ and is neither strictly convex nor strictly concave on $[1, 2]$.
- **Amended formalization**: [`ConcavityAndAccuracy.lean`](Papers/arxiv_2012_01420/ConcavityAndAccuracy.lean) proves the exact equivalences `0 < a ↔ StrictConvexOn ℝ (Set.Icc x_j x_k) ...` (`theorem_2_4_strictConvexOn_iff`), `a < 0 ↔ StrictConcaveOn ℝ (Set.Icc x_j x_k) ...` (`theorem_2_4_strictConcaveOn_iff`), non-strict characterizations (`theorem_2_4_convexOn_iff`, `theorem_2_4_concaveOn_iff`), discrete secant-slope criteria (`segmentQuadPoly_strictConvexOn_iff_slope`, `segmentQuadPoly_strictConcaveOn_iff_slope`), and the integral sign identity under explicit $a \ne 0$ and $x_j \le x_k$ hypotheses (`theorem_2_4_secondDeriv_sign_integral`).

---

### 4. Rational Coefficient Discrepancies in Tabulated Non-Polynomial Approximations (`Table 2` and Section 4.2)

#### Source Location
- `Template.tex`, Section 3.2, `Table 2` (lines 409 and 424), and Section 4.2 (line 472) of `arXiv:2012.01420v1`.

#### Discrepancy Analysis
1. **First segment of $\log_2 x$ (line 409)**: On $[8, 16]$ (constructed from dyadic nodes $(4, 2), (8, 3), (16, 4)$), `Table 2` prints $-\frac{1}{196}x^2 + \frac{1}{4}x + \frac{4}{3}$. Evaluating the Lagrange–secant average gives $-\frac{1}{192}x^2 + \frac{1}{4}x + \frac{4}{3}$ (since $a_0 = -\frac{1}{3 \cdot 4^3} = -\frac{1}{192}$). The printed $-\frac{1}{196}$ polynomial fails to interpolate $(8, 3)$ and $(16, 4)$, is discontinuous with the printed $[16, 32]$ segment $-\frac{1}{768}x^2 + \frac{1}{8}x + \frac{7}{3}$ at $x = 16$, and violates the $a_{k+1} = a_k / 4$ recurrence stated in Section 4.2 (line 472), whereas $-\frac{1}{192} / 4 = -\frac{1}{768}$.
2. **First segment of $\frac{x - 1}{x}$ (line 424)**: On $[2, 4]$ (constructed from dyadic nodes $(1, 0), (2, 1/2), (4, 3/4)$), `Table 2` prints $-\frac{1}{16}x^2 + \frac{1}{2}x + \frac{1}{4}$ with constant term $+\frac{1}{4}$ instead of $-\frac{1}{4}$ (from $c_k = 1 - \frac{5}{4 \cdot 2^k}$ at $k = 0$). The printed $+\frac{1}{4}$ polynomial fails to interpolate $(2, 1/2)$ and $(4, 3/4)$ and is discontinuous with the printed $[4, 8]$ segment $-\frac{1}{128}x^2 + \frac{1}{8}x + \frac{3}{8}$ at $x = 4$.

#### Compiling Lean Counterexamples and Repaired Formalization
- `errata_table2_log2_seg1` ([`Errata.lean`](Papers/arxiv_2012_01420/Errata.lean)): Proves that $-\frac{1}{196}X^2 + \frac{1}{4}X + \frac{4}{3}$ differs from `segmentQuadPoly 4 2 8 3 16 4 = -1/192 X^2 + 1/4 X + 4/3`, fails to interpolate $(8, 3)$ and $(16, 4)$, is discontinuous with the $[16, 32]$ segment at $x = 16$, and violates the $a / 4$ recurrence.
- `errata_table2_rational_seg1` ([`Errata.lean`](Papers/arxiv_2012_01420/Errata.lean)): Proves that $-\frac{1}{16}X^2 + \frac{1}{2}X + \frac{1}{4}$ differs from `segmentQuadPoly 1 0 2 (1 / 2) 4 (3 / 4) = -1/16 X^2 + 1/2 X - 1/4`, fails to interpolate $(2, 1/2)$ and $(4, 3/4)$, and is discontinuous with the $[4, 8]$ segment at $x = 4$.
- **Amended formalization**: [`ModelsAndAsymptotics.lean`](Papers/arxiv_2012_01420/ModelsAndAsymptotics.lean) derives the general closed-form dyadic formulas `dyadicLog2SegPoly_eq` and `dyadicRationalSegPoly_eq`, proves the exact Table 2 segments (`table2_log2_seg0_eq`, `table2_rational_seg0_eq`), proves the exact dyadic recurrences (`dyadicLog2SegPoly_recurrence`, `dyadicRationalSegPoly_recurrence`), and establishes global continuity (`continuous_dyadicLog2Piecewise`), the uniform $1/3$ approximation bound (`dyadicLog2Piecewise_sub_logb_bounds`), $\Theta(\log_2 x)$ asymptotic equivalence (`theorem_dyadicLog2Piecewise_isTheta`), and Table 2 integral accuracy (`table2_log2_symmetricAccuracy` and `table2_rational_symmetricAccuracy`).

## Source & Attribution

- **Title**: *Constructing Segmented Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial Functions*
- **Author(s)**: Ananth Goyal
- **Copyright**: Copyright © 2020 Ananth Goyal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.01420 (`arXiv:2012.01420v1`); arXiv cs.CC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory formalizes Ananth Goyal's preprint `arXiv:2012.01420v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero custom axioms and zero imported megatheorems**.

- **Canonical carriers**: Polynomials, Lagrange interpolants, piecewise splines, derivatives, convexity/concavity predicates, interval integrals, and asymptotic equivalence are modeled directly on Mathlib carriers (`ℝ`, `ℝ[X]`, `Fin n → ℝ`, `Lagrange.basis`, `Lagrange.interpolate`, `StrictConvexOn`, `StrictConcaveOn`, `ConvexOn`, `ConcaveOn`, `HasDerivAt`, `HasDerivWithinAt`, `ContDiffOn`, `intervalIntegral`, `Asymptotics.IsTheta`, `Real.logb`, `Real.cos`).
- **Formalized scope**: All four numbered results (`Theorem 2.1`, `Lemma 2.2`, `Theorem 2.3`, `Theorem 2.4`), the underlying Lagrange–secant average quadratic construction, multivariable additive separability and slice reconstruction, the segment integral-mean quadratic characterization, second-derivative concavity criteria, the symmetric integral accuracy metric, the exact Table 1 and Table 2 polynomial families, dyadic and translation recurrences, global continuity, the uniform $1/3$ approximation bound and $\Theta(\log_2 x)$ asymptotic equivalence on $[8, \infty)$, and the Table 2 integral accuracy bounds (`> 99.96%` for $\log_2 x$, `99.33%–99.34%` for $(x - 1)/x$, and `98.92%–98.93%` for $2^x$) are proved in full. Informal empirical timing remarks and unmodelled black-box execution-timer approximations (`\approx` in Sections 2.2, 2.3, and 3.1) are represented through their exact mathematical counterparts (additive separability, slice error bounds, integral-mean existence, and $\Theta$ scaling/translation invariance).
- **Statement and coefficient discrepancies**: Five verified algebraic, indexing, and numerical discrepancies in `Template.tex` (`arXiv:2012.01420v1`)—including the sliding segment count (`n - 1` vs `n / 2` in `Theorem 2.3`), overlapping final interval `[x_{n-2}, x_n]` vs `[x_{n-1}, x_n]` (`Eq. (2.40)`), 4-point upper summation limit `k = j + 3` (`Eq. (2.7)`), sign/non-degeneracy assumptions in `Theorem 2.4`'s concavity proof (`Eqs. (2.42)–(2.43)`), and Table 2 first-segment coefficients for $\log_2 x$ and $(x - 1)/x$—are documented with compiling Lean counterexamples in [`Errata.lean`](Papers/arxiv_2012_01420/Errata.lean) and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Source Labels & Equations | Module | Main Formalized Results |
|:--- |:--- |:--- |:--- |
| **Section 2, 2.1 & 2.4** (Secant line, Lagrange basis, `Lemma 2.2`, single-segment average) | `Eqs. (2.1)–(2.7)`, `Lemma 2.2`, `Eqs. (2.37)–(2.39)`, `Eq. (2.41)`, unnumbered FTC display (lines 103–105) | [`LagrangeAndSecant.lean`](Papers/arxiv_2012_01420/LagrangeAndSecant.lean) | `secantPoly`, `quadLagrangePoly`, `lagrangeBasis`, `lagrangeInterpolant`, `lemma_2_2_lagrange_interpolation`, `lemma_2_2_lagrange_interpolation_unique`, `segmentQuadPoly`, `segmentQuadPoly_eq_explicit`, `segmentQuadPoly_eval_left`, `segmentQuadPoly_eval_right`, `segmentQuadPoly_eq_quadratic`, `segmentQuadPoly_coeff_two`, `segmentQuadPoly_ftc` |
| **Section 2 & 2.3** (Multivariable separability, `Theorem 2.1`, segment integral mean, $\Theta$ invariance) | `Theorem 2.1`, `Eqs. (2.11)–(2.20)`, `Eqs. (2.25)–(2.31)`, inline display (line 108) | [`MultivariableSeparability.lean`](Papers/arxiv_2012_01420/MultivariableSeparability.lean) | `IsAdditivelySeparableOn`, `IsAdditivelySeparable`, `theorem_2_1_separable_iff_translation`, `theorem_2_1_non_translation_not_separable`, `additive_slice_reconstruction`, `additive_piecewise_error_bound`, `log2AddRuntime_separable`, `log2DivRuntime_not_separable_pos`, `log2DivRuntime_zero_ne`, `exists_quadratic_eq_segmentMean`, `discriminant_segmentMean_nonneg`, `quadratic_eq_segmentMean_iff_formula`, `isTheta_const_mul_atTop`, `isTheta_const_mul_add_of_tendsto` |
| **Section 2.2, 2.3.1 & 2.4** (`Theorem 2.4` concavity, Simpson's rule, uniform averages, accuracy metric) | `Theorem 2.4`, `Eq. (2.9)`, `Eqs. (2.23)–(2.24)`, `Eqs. (2.42)–(2.44)` | [`ConcavityAndAccuracy.lean`](Papers/arxiv_2012_01420/ConcavityAndAccuracy.lean) | `secondDeriv_quadFun`, `theorem_2_4_secondDeriv_sign_integral`, `theorem_2_4_strictConvexOn_iff`, `theorem_2_4_strictConcaveOn_iff`, `theorem_2_4_convexOn_iff`, `theorem_2_4_concaveOn_iff`, `segmentQuadPoly_strictConvexOn_iff`, `segmentQuadPoly_strictConcaveOn_iff`, `segmentQuadPoly_coeff_two_pos_iff`, `segmentQuadPoly_coeff_two_neg_iff`, `segmentAverage_quadFun_eq_simpson`, `segmentAverage_segmentQuadPoly`, `uniform_segmentAverage_sum_eq_globalAverage`, `accuracyRatio`, `symmetricAccuracy`, `symmetricAccuracy_eq_min_div_max`, `symmetricAccuracy_comm` |
| **Section 2.2 & 2.4** (`Theorem 2.3` piecewise continuity, interior-knot non-differentiability, FTC) | `Theorem 2.3`, `Eqs. (2.8)–(2.10)`, `Eq. (2.22)`, `Eqs. (2.40)–(2.41)` | [`PiecewiseQuadratic.lean`](Papers/arxiv_2012_01420/PiecewiseQuadratic.lean) | `slidingSegPoly`, `slidingSegmentedQuadratic`, `slidingSegmentedQuadraticDeriv`, `slidingSegmentedQuadratic_eqOn_Icc`, `slidingSegmentedQuadratic_at_node`, `theorem_2_3_sliding_continuous`, `theorem_2_3_sliding_smooth_on_segments`, `slidingSegmentedQuadratic_ftc`, `differentiableAt_sliding_knot_iff`, `exists_non_differentiable_sliding_knot`, `macroSegPoly`, `macroSegmentedQuadratic`, `macroSegmentedQuadratic_at_node`, `theorem_2_3_macro_continuous`, `theorem_2_3_macro_smooth_on_segments`, `differentiableAt_macro_knot_iff`, `exists_non_differentiable_macro_knot` |
| **Section 3 & 4** (Table 1 runtime models, Table 2 non-polynomials, dyadic recurrences, asymptotics) | Tables 1–2, Section 4.1–4.2 | [`ModelsAndAsymptotics.lean`](Papers/arxiv_2012_01420/ModelsAndAsymptotics.lean) | `dyadicLog2SegPoly`, `table2_log2_seg0_eq`, `table2_log2_seg1_eq`, `table2_log2_seg2_eq`, `dyadicLog2SegPoly_recurrence`, `dyadicLog2Piecewise`, `continuous_dyadicLog2Piecewise`, `dyadicLog2Piecewise_sub_logb_bounds`, `theorem_dyadicLog2Piecewise_isTheta`, `table2_log2_symmetricAccuracy`, `dyadicRationalSegPoly`, `dyadicRationalSegPoly_recurrence`, `table2_rational_symmetricAccuracy`, `exp2LagrangeSegPoly`, `exp2LagrangeSegPoly_recurrence`, `exp2LagrangeSegPoly_transitions`, `table2_exp2_symmetricAccuracy`, `cosPiApproxPiecewise`, `continuous_cosPiApproxPiecewise`, `table1LogSegPoly`, `table1XLogXSegPoly`, `table1XLogXSegPoly_transition_100`, `table1LinearMSegPoly`, `table1LogLogBSegPoly`, `table1LogLogBSegPoly_transition_505`, `predicted_log_isTheta`, `predicted_x_log_isTheta` |
| **Formalization notes & Counterexamples** | Compiled discrepancies in `Template.tex` | [`Errata.lean`](Papers/arxiv_2012_01420/Errata.lean) | `errata_theorem_2_3_segment_count`, `errata_eq_2_40_last_interval_overlap`, `errata_eq_2_7_cubic_upper_limit`, `errata_theorem_2_4_negative_coeff`, `errata_theorem_2_4_collinear_zero_a`, `errata_table2_log2_seg1`, `errata_table2_rational_seg1` |
