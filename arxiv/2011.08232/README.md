# Formalization of `arXiv:2011.08232v3`: Conversion Between Cubic Bézier Curves and Catmull–Rom Splines

Lean 4 (`v4.36.0`) formalization of Soroosh Tayebi Arasteh and Adam Kalisz, *"Conversion Between Cubic Bezier Curves and Catmull-Rom Splines"* (`arXiv:2011.08232v3`).

## Source & Attribution

- **Title**: *Conversion Between Cubic Bezier Curves and Catmull-Rom Splines*
- **Author(s)**: Soroosh Tayebi Arasteh, Adam Kalisz
- **Copyright**: Copyright © 2020 Soroosh Tayebi Arasteh, Adam Kalisz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08232 (`arXiv:2011.08232v3`); DOI: https://doi.org/10.1007/s42979-021-00770-x; SN COMPUT. SCI. 2, 398 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All definitions, identities, conversion theorems, uniqueness results, and numerical/graphical checks are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

- **Canonical Carriers**: Bézier curves are built directly on Mathlib's `bernsteinPolynomial` (`Mathlib.RingTheory.Polynomial.Bernstein`) and `bernstein` (`Mathlib.Analysis.SpecialFunctions.Bernstein`), bridged to `PaperLib`'s `NumericalAnalysis.bezierEval`, `Bezier.evalCurve`, and `Bezier.blossom`; cubic Bézier curves, Catmull–Rom splines, characteristic matrices, and exact conversion maps are defined in `PaperLib.NumericalAnalysis.Approximation.CatmullRomSpline.{Basic,BezierConversion}` and recalled in `Papers/arxiv_2011_08232/`. Matrix identities use `Matrix (Fin 4) (Fin 4)`; finite-dimensional concrete examples use `EuclideanSpace ℝ (Fin d)`.
- **Generality**: Core algebraic identities (`bezierCurve`, `deCasteljau`, `cubicBezier`, `catmullRom`, matrix conversions, and control-point conversions) hold over arbitrary characteristic-zero fields `K` and arbitrary `K`-modules `V` (hence in arbitrary dimension). Differential and convex-hull properties hold over arbitrary real normed spaces and real vector spaces.
- **Repaired Source Discrepancies**: Several typographical and numerical discrepancies in `arXiv:2011.08232v3` (`template.tex`) — notably entry `(2, 2)` of Eq. (12), the placement of `τ` in Eqs. (14)–(15), the `τ = 0` vs `τ = 1` tension convention in Section 3, and arithmetic values in Sections 5.1.2 and 5.2 — are documented under `## Formalization Notes` below alongside compiling counterexamples and repaired theorems. In Section 5.2, the formalization verifies the exact analytic conversion identities across all `t : ℝ` and the 1000-step sampling grid rather than the noisy `.csv` plot tables bundled with the LaTeX source.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2011_08232/Defs.lean](Papers/arxiv_2011_08232/Defs.lean) | Sections 2–3 (and Section 6 de Casteljau discussion): general degree-`n` `bezierCurve` and `deCasteljau` equivalence (`bezierCurve_eq_deCasteljau`), `cubicBezier`, `cubicBezierMatrix`, Bernstein/matrix equivalence, convex hull, derivatives, `catmullRomMatrix`, `catmullRom`, footnote 6 (Eq. 5) `τ = 1` matrix, endpoint interpolation, zero-tension line-segment containment, tangent monotonicity, and `C¹`-concatenation. |
| [Papers/arxiv_2011_08232/Conversion.lean](Papers/arxiv_2011_08232/Conversion.lean) | Section 4: monomial power-basis uniqueness (`powerBasisVec_sum_eq_iff`), Eqs. (6) and (10) curve-matrix equivalence, Eq. (11) `cubicBezierInvMatrix` and determinant `9`, repaired Eq. (12) matrix `catmullRomToBezierMatrix`, repaired Eqs. (14)–(15) `catmullRomToBezierPoints` and `cubicBezier_catmullRomToBezierPoints`, Eq. (16) and general `τ ≠ 0` inverse `bezierToCatmullRomPoints` / `catmullRom_bezierToCatmullRomPoints`, bundled linear equivalence `catmullRomToBezierEquiv`, uniqueness, `C¹`-concatenation under conversion, zero-tension degeneracy, and cubic Hermite uniqueness. |
| [Papers/arxiv_2011_08232/Examples.lean](Papers/arxiv_2011_08232/Examples.lean) | Sections 5 and 7 (Conclusion) & `## Formalization Notes`: `EuclideanSpace ℝ (Fin d)` arbitrary-dimension instantiations, Section 5.1.1 and repaired Section 5.1.2 3D numerical checks, Section 5.2 2D graphical fitting checks on 1000-step grids, and explicit counterexamples for the five source discrepancies. |

## Formalization Notes

All notes below refer to the compiled LaTeX source `template.tex` of `arXiv:2011.08232v3` (*"Conversion Between Cubic Bezier Curves and Catmull-Rom Splines"*, Soroosh Tayebi Arasteh and Adam Kalisz). Equation numbers below follow the compiled numbering of `template.tex` (where footnote 6 contains displayed Eq. (5) and Section 4 includes three intermediate unlabeled `dmath` equations, Eqs. (7)–(9), between Eq. (6) and Eq. (10)). Each discrepancy has a compiling counterexample and a verified sharp repair in `Papers/arxiv_2011_08232/`.

1. **Entry `(2, 2)` of the conversion matrix in Eq. (12) (`template.tex:492-499`, row 2 at line `496`)**
   - **Source statement**: Eq. (12) prints the third row (0-indexed row `2`) of $6A$ as $\begin{bmatrix} 0 & \tau & 0 & -\tau \end{bmatrix}$.
   - **Discrepancy**: Computing $M_{\mathrm{Bez}}^{-1} M'(\tau)$ from Eq. (11) yields row `2` equal to $\begin{bmatrix} 0 & \tau & 6 & -\tau \end{bmatrix}$ (so entry `(2, 2)` of $A$ is $1$, not $0$). With `0` at `(2, 2)`, $M_{\mathrm{Bez}} A$ fails to equal $M'(\tau)$ at entry `(2, 2)`.
   - **Formalization & counterexample**: `Papers.arxiv_2011_08232.catmullRomToBezierMatrix` (`Conversion.lean`) uses the repaired matrix satisfying `cubicBezierInvMatrix_mul_catmullRomMatrix` and `cubicBezierMatrix_mul_catmullRomToBezierMatrix`. Counterexamples against the literal Eq. (12) matrix are proved in `erratum_eq8_matrix_ne` and `erratum_eq8_curve_ne` (`Examples.lean`).

2. **Tension placement in Eqs. (14)–(15) and control-point label swaps (`template.tex:388-394, 518-558, 562-573`)**
   - **Source statement**: Eq. (14) (`template.tex:538-539`) and Eq. (15) (`template.tex:555-556`) write $\mathbf{P}_1 + \frac{\mathbf{P}_2 - \mathbf{P}_0}{6\tau}$ and $\mathbf{P}_2 - \frac{\mathbf{P}_3 - \mathbf{P}_1}{6\tau}$, placing $\tau$ in the denominator and using unprimed labels $\mathbf{P}_i$ on the right-hand side despite taking $\mathbf{P}'_i$ as inputs on the left-hand side of Eq. (15). Similarly, Eq. (6) and Eqs. (13)–(14) write $\mathbf{P}_i$ after $A$, and Eq. (16) (`template.tex:569-572`) writes $\mathbf{P}'_i$ on the right-hand side instead of the input $\mathbf{P}_i$.
   - **Discrepancy**: Multiplying $A(\tau)$ by $\mathbf{P}'$ places $\tau$ in the *numerator*:
     $$\mathbf{P}_1 = \mathbf{P}'_1 + \frac{\tau}{6}(\mathbf{P}'_2 - \mathbf{P}'_0), \qquad \mathbf{P}_2 = \mathbf{P}'_2 - \frac{\tau}{6}(\mathbf{P}'_3 - \mathbf{P}'_1).$$
     This agrees with $\frac{1}{6\tau}$ at $\tau = \pm 1$, but fails for general $\tau$ (e.g. $\tau = 2$ or $\tau = 0$).
   - **Formalization & counterexample**: `Papers.arxiv_2011_08232.catmullRomToBezierPoints` (`Conversion.lean`) implements the repaired numerator $\frac{\tau}{6}$ formula, proved for all $\tau$ in `cubicBezier_catmullRomToBezierPoints`. A counterexample at $\tau = 2$ is proved in `erratum_eq11_curve_ne` (`Examples.lean`).

3. **Tension parameter convention in Section 3 (`template.tex:307-310`)**
   - **Source statement**: Section 3 states that *"the higher the tensions, the shorter the tangents at the departure and arrival points"* (`template.tex:307`) and that *"When tension is set to 1 (as it often is), the resulting segments between control points will be straight lines"* (`template.tex:310`), immediately before defining $M'(\tau)$ in Eq. (4) (`template.tex:315-331`) and giving its $\tau = 1$ matrix in footnote 6 (`template.tex:332-348`, Eq. (5)).
   - **Discrepancy**: In the Eq. (4) matrix parametrization `catmullRomMatrix`, straight-line segments between $\mathbf{P}'_1$ and $\mathbf{P}'_2$ occur at $\tau = 0$, whereas $\tau = 1$ yields the standard curved Catmull–Rom spline with half-chord tangents $\frac{1}{2}(\mathbf{P}'_2 - \mathbf{P}'_0)$ and $\frac{1}{2}(\mathbf{P}'_3 - \mathbf{P}'_1)$, and endpoint tangent lengths grow linearly with $\tau \ge 0$ (the prose describes the complementary cardinal-spline tension parameter $c = 1 - \tau$).
   - **Formalization & counterexample**: `catmullRom_zero_tension` and `catmullRom_zero_tension_mem_segment` establish straight-line segments at $\tau = 0$, while `norm_tangent_catmullRom_lt_of_lt` and `norm_tangent_catmullRom_one_lt_of_lt` establish departure and arrival tangent-norm monotonicity (`Defs.lean`). Counterexamples at $\tau = 1$ and $\tau = 2$ on `catmullRom` and its endpoint derivatives are proved in `erratum_sec3_tau_one_not_collinear` and `erratum_sec3_tangent_longer_at_larger_tau` (`Examples.lean`).

4. **Arithmetic values in Section 5.1.2 (`template.tex:711-813`)**
   - **Source statement**: Starting from $\mathbf{P}' = ((1,1,1), (2,2,2), (3,3,3), (4,4,4))$ at $\tau = 1$, Section 5.1.2 lists converted Bézier control points $\mathbf{P}_0 = (2,2,2)$, $\mathbf{P}_1 = (1,1,1)$, $\mathbf{P}_2 = (2,2,2)$, $\mathbf{P}_3 = (3,3,3)$ and curve evaluations `2.5411` at $t = 0.45$ and `2.3527` at $t = 0.32$.
   - **Discrepancy**: The Catmull–Rom-to-Bézier formula gives $\mathbf{P}_1 = (7/3, 7/3, 7/3)$ and $\mathbf{P}_2 = (8/3, 8/3, 8/3)$, and the spline evaluates to $(2 + t)(1,1,1)$, giving `2.45` at $t = 0.45$ and `2.32` at $t = 0.32$ (the printed scalars equal $2 + t + t^3$ rounded to four decimal places).
   - **Formalization & counterexample**: Repaired results are proved in `sec512_conversion`, `sec512_eval_045`, and `sec512_eval_032`; counterexamples are proved in `erratum_sec512_points_ne` and `erratum_sec512_eval_ne` (`Examples.lean`).

5. **First control point in Section 5.2, Fig. 3(b) (`template.tex:847, 896`)**
   - **Source statement**: Converting $\mathbf{P}_0 = (70.650, 40.045)$, $\mathbf{P}_1 = (65.354, 15.054)$, $\mathbf{P}_2 = (60.253, 100.754)$, $\mathbf{P}_3 = (100.234, 95.287)$ via Eq. (16) reports $\mathbf{P}'_0 = (130.010, 245.233)$.
   - **Discrepancy**: Eq. (16) yields $x$-coordinate $100.234 + 6(70.650 - 65.354) = 132.010$, so $\mathbf{P}'_0 = (132.010, 245.233)$.
   - **Formalization & counterexample**: Repaired conversion and curve equality are proved in `sec52_fig3_conversion`, `sec52_fig3_eq_all`, and `sec52_fig3_grid`; counterexamples for the printed `(130.010, 245.233)` value are proved in `erratum_sec52_fig3_curve_ne` (`Examples.lean`).
