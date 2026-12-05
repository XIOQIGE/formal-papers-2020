# General Adaptive Rational Interpolation with Maximum Order Close to Discontinuities

- **Authors:** Francesc Aràndiga and Dionisio F. Yáñez
- **Source:** `arXiv:2010.00867v1` (2020); *Applied Mathematics and Computation* 416 (2022), 126795 (`DOI: 10.1016/j.amc.2021.126795`)
- **Lean module root:** `Papers.arxiv_2010_00867` (`Papers/arxiv_2010_00867/`)
- **Axiom footprint:** standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no custom axioms, external pillar axioms, or open-conjecture hypotheses.

## Formalization Notes

**Paper:** F. Aràndiga and D. F. Yáñez, *General adaptive rational interpolation with maximum order close to discontinuities*, `arXiv:2010.00867v1` (2020), published in *Applied Mathematics and Computation* 416 (2022), 126795.

All line numbers below refer to the compiled LaTeX source `rational_order_weno_ad.tex` of `arXiv:2010.00867v1`. Each item records a typographical or index-range discrepancy in a compiled display or statement together with a compiling Lean counterexample on canonical real-analytic carriers and the corresponding amended statement.

---

### 1. Resolution-Level Symbol in Centered Midpoint Weight Product (Section 2, after Eq. (2), lines 193–195)

- **Source location:** `rational_order_weno_ad.tex`, Section 2, unnumbered display immediately following Eq. (2) (lines 193–195 of `arXiv:2010.00867v1`).
- **Discrepancy:** The product formula for the centered `(2r)`-point Lagrange midpoint weight `\beta_\xi^{2r-1}` prints `(2j + 1) / (i - j)` in the factor denominator, writing the resolution-level symbol `i` introduced on line 181 in place of the stencil node offset `\xi`. For any resolution level `i \ge 1`, evaluating the literal `(i - m)` denominator at `r = 1` on the constant function `f = 1` yields `(-1 / 2) * (1 / i - 1 / (i + 1)) \le 0 \ne 1 = p_0^1(x_{j - 1/2})`.
- **Lean counterexample:** `Papers.arxiv_2010_00867.printedCenteredLinearWeight_sum_ne_one` in `Papers/arxiv_2010_00867/OptimalWeights.lean`.
- **Amended formulation:** Replacing `i - j` by `\xi - m` yields `Papers.arxiv_2010_00867.centeredLinearWeight`, proved to expand `p_{r-1}^{2r-1}(x_{j - 1/2})`, satisfy reflection symmetry `\beta_{-\xi}^{2r-1} = \beta_{\xi - 1}^{2r-1}`, and sum to `1` in `Papers.arxiv_2010_00867.stencilPoly_centered_eval_midpoint`, `Papers.arxiv_2010_00867.centeredLinearWeight_symm`, and `Papers.arxiv_2010_00867.sum_centeredLinearWeight` (`Papers/arxiv_2010_00867/StencilInterpolation.lean`).

---

### 2. Grid-Index Typo in Second Carrato–Ramponi Weight Family (Section 3, Eq. (11), line 355)

- **Source location:** `rational_order_weno_ad.tex`, Section 3, Eq. (11) (line 355 of `arXiv:2010.00867v1`).
- **Discrepancy:** The numerator of `\omega_{2,0}` prints `(f_{j-1} - f_{j+1})^2 + (f_i - f_{j+1})^2`, writing `f_i` instead of `f_j`, whereas the denominator sums `(f_{j-1} - f_{j+1-3s})^2 + (f_j - f_{j+1-3s})^2` for `s \in \{0, 1\}`. Using a fixed grid index `i` (such as `i = 0`) in place of `j` on the smooth linear function `f(x) = x` over `[0, 1]` with `\alpha = 1` violates both `\omega_{2,0} + \omega_{2,1} = 1` and the `O(h^2)` midpoint accuracy stated in Eq. (12) (line 361).
- **Lean counterexample:** `Papers.arxiv_2010_00867.carratoRamponiRawWeight2Zero_not_sum_one_and_not_isBigO` in `Papers/arxiv_2010_00867/SmoothnessAndLowOrder.lean`.
- **Amended formulation:** Replacing `f_i` with `f_j` in `Papers.arxiv_2010_00867.carratoRamponiWeight2` restores `\omega_{2,0} + \omega_{2,1} = 1` and `O(h^2)` smooth midpoint accuracy for every parameter `\alpha \in \mathbb{R}` (`Papers.arxiv_2010_00867.carratoRamponiWeight2_sum_eq_one_of_nonneg` and `Papers.arxiv_2010_00867.carratoRamponiApprox2_isBigO` in `Papers/arxiv_2010_00867/SmoothnessAndLowOrder.lean`).

---

### 3. Summation Index Range for `(a, b)`-Optimal Weights (Section 3.1, Definition 3.1, lines 445–450)

- **Source location:** `rational_order_weno_ad.tex`, Section 3.1, Definition 3.1 (lines 445–450 of `arXiv:2010.00867v1`).
- **Discrepancy:** For `r \le a \le 2r - 1` and `a - r \le b \le r - 1`, Definition 3.1 writes the midpoint decomposition of `p_b^a(x_{j - 1/2})` over the unshifted index range `k = 0, \dots, a - r`. While this coincides with the active sub-stencils when `b = a - r`, in general the `(r + 1)`-point sub-stencils `S_k^r` contained in `S_b^a` are those with `b - (a - r) \le k \le b` (as written by the authors immediately below on line 459 for `(r, a, b) = (3, 4, 2)`, where `p_2^4(x_{j-1/2}) = C_{2,1}^4 p_1^3(x_{j-1/2}) + C_{2,2}^4 p_2^3(x_{j-1/2})`). Whenever `b > a - r`, the node `x_{j+b} \in S_b^a` lies outside `S_0^r \cup \dots \cup S_{a-r}^r`, so no real constants `c_0, \dots, c_{a-r}` can represent `p_b^a(x_{j - 1/2})` across all smooth functions `f`.
- **Lean counterexample:** `Papers.arxiv_2010_00867.not_exists_unshifted_optimalWeight_r3_a4_b2` in `Papers/arxiv_2010_00867/OptimalWeights.lean` (for `(r, a, b) = (3, 4, 2)` and any `h > 0`, using a smooth degree-5 polynomial vanishing on `{x_{j-3}, \dots, x_{j+1}}`).
- **Amended formulation:** Summing over `k \in [b - (a - r), b]` (or over `0 \le k \le r - 1` with `C_{b, k}^a = 0` outside `[b - (a - r), b]`) gives a unique positive partition of unity reproducing `p_b^a(x_{j - 1/2})`, formalized in `Papers.arxiv_2010_00867.optimalWeight`, `Papers.arxiv_2010_00867.stencilPoly_eval_midpoint_eq_sum_optimalWeight_Icc`, `Papers.arxiv_2010_00867.stencilPoly_eval_midpoint_eq_sum_optimalWeight`, and `Papers.arxiv_2010_00867.eq_optimalWeight_of_eval_midpoint` (`Papers/arxiv_2010_00867/OptimalWeights.lean`).

---

### 4. Adjacent-Interval Weight Regimes for `r = 3` (Section 3.1, Eq. (19), lines 560–568)

- **Source location:** `rational_order_weno_ad.tex`, Section 3.1, item 4, Eq. (19) (lines 560–568 of `arXiv:2010.00867v1`).
- **Discrepancy:** Item 4 states a single asymptotic display (`\omega_2 = 1 + O(h^t)` and `\omega_0, \omega_1 = O(h^t)`) under the disjunctive condition that `f` has a discontinuity in `[x_j, x_{j+1}]` or `[x_{j-2}, x_{j-1}]`. That display describes the left-adjacent case `[x_{j-2}, x_{j-1}]`; when the discontinuity lies in `[x_j, x_{j+1}]`, only the leftmost sub-stencil `S_0^3` avoids the jump, so `\omega_0 = C_{0,0}^3 + O(h^t) = 1 + O(h^t)` and `\omega_1, \omega_2 = O(h^t)` (as subsequently used on line 678 of the proof of Theorem 3.1).
- **Lean counterexample:** `Papers.arxiv_2010_00867.not_adaptiveRationalWeight_r3_rightAdjJump_printed` in `Papers/arxiv_2010_00867/SpecializationsAndExamples.lean` (showing `\omega_2 - 1 \to -1` and `\neg(\omega_2 - 1 = O(h^5))` when a unit jump lies in `(x_j, x_{j+1})`).
- **Amended formulation:** Both adjacent regimes are proved separately in `Papers.arxiv_2010_00867.adaptiveRationalWeight_r3_leftAdj_isBigO` (`[x_{j-2}, x_{j-1}]`, `\omega_2 = 1 + O(h^t)`) and `Papers.arxiv_2010_00867.adaptiveRationalWeight_r3_rightAdj_isBigO` (`[x_j, x_{j+1}]`, `\omega_0 = 1 + O(h^t)`) in `Papers/arxiv_2010_00867/SpecializationsAndExamples.lean`.

---

### 5. Boundary Parameter Bounds in Theorem 4.1 (Section 4, Theorem 4.1 / Eq. (21), lines 693–703)

- **Source location:** `rational_order_weno_ad.tex`, Section 4, Theorem 4.1, Eq. (21) (lines 693–703 of `arXiv:2010.00867v1`).
- **Discrepancy:** Theorem 4.1 states both binomial formulas (`b = l - 1` and `b = l`) uniformly for `1 \le l \le r` and `0 \le k \le l`. In Definition 3.1, the `(a, b)`-optimal weights require `b \le r - 1`, so the `b = l` branch requires `l \le r - 1` (at `l = r`, the denominator `r - k` vanishes at `k = r`, and for `r = 3, l = 3` the weights over `k \in \{0, 1, 2\}` equal `0, 7/16, 21/40`, summing to `77 / 80 \ne 1`). Similarly, the `b = l - 1` branch carries the factor `(l - k) / (r - k)` and requires `k < r` to avoid the indeterminate `0 / 0` form at `l = k = r` (where the sub-stencil index `k` also leaves the valid range `0 \le k \le r - 1`).
- **Lean witness:** `Papers.arxiv_2010_00867.sum_optimalWeight_r3_a5_b3_ne_one` in `Papers/arxiv_2010_00867/OptimalWeights.lean` (verifying `\sum_{k=0}^{2} C_{3, k}^{5} = 77 / 80 \ne 1`).
- **Amended formulation:** `Papers.arxiv_2010_00867.optimalWeight_sub_one_eq` (`1 \le l \le r`, `k \le l`, `k < r`) and `Papers.arxiv_2010_00867.optimalWeight_self_step_eq` (`1 \le l \le r - 1`, `k \le l`) in `Papers/arxiv_2010_00867/OptimalWeights.lean`.

---

### 6. Intermediate Aitken–Neville Numerator in the Proof of Theorem 4.1 (Section 4, Eq. (22), lines 714–722)

- **Source location:** `rational_order_weno_ad.tex`, Section 4, Eq. (22) inside the proof of Theorem 4.1 (lines 716–717 of `arXiv:2010.00867v1`).
- **Discrepancy:** For `\xi \in \{1, 2\}`, line 716 writes the second Aitken–Neville numerator as `x_{j - 1/2} - x_{j - r}` rather than `x_{j - 1/2} - x_{j - r + \xi - 1}` (and line 717 writes `(j + \xi + 1)h` in the first numerator rather than `(j + \xi)h`), before simplifying to the accurate weights `(2\xi + 1) / (2(r + 1))` and `(2(r - \xi) + 1) / (2(r + 1))` on line 719. At `r = 3, \xi = 2` on `f = 1`, the literal line-716 expression evaluates to `5 / 4 \ne 1`.
- **Lean counterexample:** `Papers.arxiv_2010_00867.printedAitkenStep_r3_xi2_ne` in `Papers/arxiv_2010_00867/OptimalWeights.lean`.
- **Amended formulation:** `Papers.arxiv_2010_00867.stencilPoly_eval_midpoint_aitken` in `Papers/arxiv_2010_00867/StencilInterpolation.lean` establishes the exact Aitken–Neville midpoint identity for all `1 \le a`, `1 \le b`, and `h \ne 0`.

---

### 7. Optimal-Weight Superscript in Left-Discontinuity Asymptotics (Section 4, Proposition 4.4, line 902; Proposition 4.5, line 942)

- **Source location:** `rational_order_weno_ad.tex`, Section 4, Proposition 4.4 (line 902) and Proposition 4.5 (lines 936–947 of `arXiv:2010.00867v1`).
- **Discrepancy:** When the discontinuity lies in `[x_{j - l_0 - 1}, x_{j - l_0}]` (`1 \le l_0 \le r - 1`), Proposition 4.5 (line 942) prints the limiting optimal weight for `r - l_0 \le k \le r - 1` as `C_{r-1, k}^{r - l_0 - 1} + O(h^t)` with superscript `r - l_0 - 1` instead of `r + l_0 - 1` (setting `-r + 1 + l = -l_0` in Eq. (28) gives `2r - l - 2 = r + l_0 - 1`, matching Corollary 4.7 on lines 1147–1149; similarly, line 902 of Proposition 4.4 prints `l_0 \le k \le r` for `l_0 \le k \le r - 1`, matching its proof on line 931).
- **Lean counterexample:** `Papers.arxiv_2010_00867.not_adaptiveRationalWeight_leftJump_printed_superscript` in `Papers/arxiv_2010_00867/AdaptiveRationalWeights.lean` (for `r = 4, l_0 = 2, k = 2, t = 7` on a piecewise-constant jump in `(x_{-3}, x_{-2})`, `\omega_2 \to 7 / 10 = C_{3,2}^5` whereas `optimalWeight 4 (4 - 2 - 1) 3 2 = 0`).
- **Amended formulation:** `Papers.arxiv_2010_00867.adaptiveRationalWeight_leftJump_isBigO` and `Papers.arxiv_2010_00867.adaptiveRationalWeight_leftJump_maxOrder_isBigO` (with right-jump companion `Papers.arxiv_2010_00867.adaptiveRationalWeight_rightJump_isBigO`) in `Papers/arxiv_2010_00867/AdaptiveRationalWeights.lean`.

---

### 8. Transposed Right-Hand Intervals in Order-8 Accuracy Corollary (Section 4.1, Corollary 4.8 / Eq. (32), lines 1154–1166)

- **Source location:** `rational_order_weno_ad.tex`, Section 4.1, Corollary 4.8 / Eq. (32) (lines 1154–1166 of `arXiv:2010.00867v1`).
- **Discrepancy:** Specializing Theorem 4.6 (`O(h^{r + l_0})`) to `r = 4` yields `O(h^7)` at `l_0 = 3` (`\Omega = [x_{j-4}, x_{j-3}]` or `[x_{j+2}, x_{j+3}]`) and `O(h^6)` at `l_0 = 2` (`\Omega = [x_{j-3}, x_{j-2}]` or `[x_{j+1}, x_{j+2}]`). Lines 1160–1161 swap the two right-hand intervals `[x_{j+1}, x_{j+2}]` and `[x_{j+2}, x_{j+3}]`, claiming `O(h^7)` when `\Omega = [x_{j+1}, x_{j+2}]` and `O(h^6)` when `\Omega = [x_{j+2}, x_{j+3}]`. When `\Omega = [x_{j+1}, x_{j+2}]`, the adaptive rational scheme concentrates onto the 6-point degree-5 interpolant `p_1^5` (Corollary 4.7, line 1145), whose truncation error on degree-6 polynomials is `\Theta(h^6)` rather than `O(h^7)`.
- **Lean counterexample:** `Papers.arxiv_2010_00867.not_adaptiveRationalApprox_r4_isBigO_pow7_of_jump_one_two` in `Papers/arxiv_2010_00867/SpecializationsAndExamples.lean` (for `g(x) = x^6` on `x \le 0` and `x^6 + 1` on `x > 0` over `[-2, 2]` with the jump strictly inside `(x_{j+1}, x_{j+2})`, `\hat{g}_{j-1/2} - g(x_{j-1/2}) = -(315 / 64) h^6 + O(h^7)` is not `O(h^7)`).
- **Amended formulation:** `Papers.arxiv_2010_00867.adaptiveRationalApprox_r4_outerJump_isBigO` (`O(h^7)` on `[x_{j-4}, x_{j-3}]` or `[x_{j+2}, x_{j+3}]`) and `Papers.arxiv_2010_00867.adaptiveRationalApprox_r4_midJump_isBigO` (`O(h^6)` on `[x_{j-3}, x_{j-2}]` or `[x_{j+1}, x_{j+2}]`) in `Papers/arxiv_2010_00867/SpecializationsAndExamples.lean`.

## Source & Attribution

- **Title**: *General adaptive rational interpolation with maximum order close to discontinuities*
- **Author(s)**: Francesc Aràndiga, Dionisio F. Yáñez
- **Copyright**: Copyright © 2020 Francesc Aràndiga, Dionisio F. Yáñez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.00867 (`arXiv:2010.00867v1`); DOI: https://doi.org/10.1016/j.amc.2021.126795
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

This directory formalizes the mathematical theory of `arXiv:2010.00867v1`, which generalizes point-value adaptive rational interpolation to arbitrary even order `2r` and constructs explicit nonlinear weights achieving progressive maximum accuracy `O(h^{r + l_0})` (`1 \le l_0 \le r - 1`) in smooth intervals adjacent to an isolated jump discontinuity, while retaining full `O(h^{2r})` accuracy on smooth `(2r)`-point stencils.

Every mathematical definition, proposition, theorem, corollary, and worked `r = 3` / `r = 4` specialization in the compiled paper is formalized and proved under standard Lean axioms. In Section 5 (*Numerical experiments*), the empirical order formula and both piecewise-smooth benchmark functions (`f_1` and `f_2`) are formalized together with rigorous asymptotic convergence theorems instantiating all smooth and near-discontinuity accuracy regimes (standing in analytically for the floating-point error tables in Tables 1–4). Minor typographical and index-range discrepancies in the compiled source are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

| Paper section | Lean module | Key mathematical contents |
|:--- |:--- |:--- |
| Sections 2 & 4 (grid & polynomial foundations) | [`StencilInterpolation.lean`](Papers/arxiv_2010_00867/StencilInterpolation.lean) | Uniform grids `gridNode`, cell midpoints `gridMidpoint`, dyadic refinement, Lagrange stencil polynomials `stencilPoly`, centered `(2r)`-point linear weights `centeredLinearWeight`, Aitken–Neville midpoint recurrence `stencilPoly_eval_midpoint_aitken`, Taylor–Lagrange `O(h^{a+1})` and `O(h^{2r})` midpoint error bounds, `wenoPoly` / `wenoApprox`, and piecewise-`C^n` isolated jump predicate `HasIsolatedStencilJump` |
| Sections 2, 3.1 & 4 (optimal weights) | [`OptimalWeights.lean`](Papers/arxiv_2010_00867/OptimalWeights.lean) | General `(a, b)`-optimal weights `optimalWeight` (`C_{b, k}^a`), Aitken–Neville recurrence, midpoint decomposition over `[b - (a - r), b]` and `[0, r - 1]`, uniqueness over `C^\infty` functions, centered binomial formula `(2r choose (2k + 1)) / 2^{2r - 1}`, smooth-zone `O(h^{r + m + 1})` WENO accuracy, closed-form binomial identities for `b = l - 1, l`, reflection symmetry `C_{l-1, k}^{r+l-1} = C_{r-1, r-1-k}^{r+l-1}`, and explicit `r = 3, 4` values |
| Sections 2 & 3 (smoothness indicators & low-order schemes) | [`SmoothnessAndLowOrder.lean`](Papers/arxiv_2010_00867/SmoothnessAndLowOrder.lean) | Point-value integral smoothness indicators `smoothnessIndicator` (`I_k^{r,j}`), unit-grid reformulation, smooth `O(h^2)` and jump `\Theta(1)` bounds, exact `r = 3` and `r = 4` quadratic forms, indicator WENO weights, Carrato–Ramponi second-order weights and `O(h^2)` accuracy for all `\alpha \in \mathbb{R}`, and Aràndiga fourth-order (`r = 2`) weights |
| Section 4 (general order-`2r` adaptive rational method) | [`AdaptiveRationalWeights.lean`](Papers/arxiv_2010_00867/AdaptiveRationalWeights.lean) | Powered cell-jump indicators `cellJumpIndicator` (`J_\xi`), general unnormalized/normalized weights `adaptiveRationalAlpha` and `adaptiveRationalWeight`, column-sum identity `1 + h^{-t} \sum (J_l + J_{-l})`, block-matrix `(A^r \mid \tilde A^r)` and `\ell^1`-normalized vector equations, `O(h^t)` smooth and left/right jump weight asymptotics, and the central `O(h^{2r})` / `O(h^{r + l_0})` progressive accuracy theorems (`adaptiveRationalApprox_smooth_isBigO`, `adaptiveRationalApprox_rightJump_isBigO`, `adaptiveRationalApprox_leftJump_isBigO`, and open-cell variants) |
| Sections 3.1, 4.1 & 5 (`r = 3, 4` specializations & benchmarks) | [`SpecializationsAndExamples.lean`](Papers/arxiv_2010_00867/SpecializationsAndExamples.lean) | Explicit `r = 3` (`3 \times 4`) and `r = 4` (`4 \times 6`) matrices and weight vectors, complete `r = 3` (`O(h^6)`–`O(h^4)`) and `r = 4` (`O(h^8)`–`O(h^5)`) weight-asymptotic tables and progressive accuracy corollaries, empirical order `empiricalOrder`, and instantiations on the piecewise-exponential (`exampleFun1`) and piecewise degree-9 polynomial (`exampleFun2`) benchmark functions |

## Verification Commands

From the package root:

```bash
lake build --no-ansi -q
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2010_00867.StencilInterpolation \
  --module Papers.arxiv_2010_00867.OptimalWeights \
  --module Papers.arxiv_2010_00867.SmoothnessAndLowOrder \
  --module Papers.arxiv_2010_00867.AdaptiveRationalWeights \
  --module Papers.arxiv_2010_00867.SpecializationsAndExamples
```
