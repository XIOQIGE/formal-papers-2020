# Beta Critical for the Schrödinger Operator with Delta Potential (`arXiv:2003.03475v1`)

> **Important Scope & Refutation Notice:** All verified positive results and disproofs in this formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or `sorry`. While Section 2 (Theorems 2.1 and 2.2), the Yang–Chu modified Bessel double inequality (Lemma 3.2, Equation (13)), and the positivity claim `β_{cr} > 0` of Theorem 3.1 (`beta_critical.tex:256–263`, `arXiv:2003.03475v1`) are true and proved unconditionally via the exact threshold `β_{cr} = 1 / ((1 + a) * log (1 + a))`, the second conclusion `β ∈ (0, 1/2)` of Theorem 3.1 (`beta_critical.tex:256–263`, `arXiv:2003.03475v1`) is **refuted** (see `## Refuted Key Results` below and `## Formalization Notes`). Section 1 (Theorems 1.1 and 1.2) states background results cited from Puri–Vainberg `[PV]` that are not proved in this paper.

## Formalization Notes

This document records mathematical discrepancies found in the compiled LaTeX source
`beta_critical.tex` (`arXiv:2003.03475v1`, Rajan Puri,
*Beta Critical for the Schrodinger Operator with Delta Potential*) together with their
verified Lean 4 disproofs and repairs under standard Lean axioms in
`Papers/arxiv_2003_03475/ErrataCounterexamples.lean`, `OneDimDelta.lean`, and `TwoDimCritical.lean`.

---

### 1. Section 3, Theorem 3.1 (`beta_critical.tex:256–263`): Claim `\beta \in (0, 1/2)` and Proof Steps (`lines 271–360`)

### 1a. Refuted Conclusion `\beta \in (0, 1/2)` (`beta_critical.tex:262, 357`)

**Source statement:** Theorem 3.1 asserts that for the 2D exterior Dirichlet problem
`-\Delta y - \beta \delta_{1+a} y = \lambda y` (`y(1) = 0`, `\lambda = -k^2 < 0`, `a > 0`), both
`\beta_{cr} > 0` and `\beta \in (0, 1/2)` hold.

**Mathematical status:**
- The positivity claim `0 < \beta_{cr}` is **true**: the exact critical coupling is
  `\beta_{cr}(a) = 1 / ((1 + a) \log(1 + a)) > 0`
  (`Papers.arxiv_2003_03475.hasTwoDimCircleNegEigen_iff_gt`,
  `Papers.arxiv_2003_03475.betaCritical_twoDimCircle`,
  `Papers.arxiv_2003_03475.betaCritical_twoDimCircle_pos`).
- The bound `\beta \in (0, 1/2)` is **false** under all standing assumptions:
  1. For every `a > 0` and every `M : ℝ`, there exist `\beta \ge M` and `k > 0` admitting a
     genuine radial `H^1_0` weak eigenfunction at eigenvalue `-k^2`
     (`Papers.arxiv_2003_03475.exists_twoDimCircleEigen_coupling_ge`,
     `Papers.arxiv_2003_03475.not_twoDimCircleEigen_coupling_lt_half`), because the exact
     radial coupling `trueCircleCoupling a k` satisfies `k < trueCircleCoupling a k`
     (`Papers.arxiv_2003_03475.lt_trueCircleCoupling`).
  2. When `a = 1`, `\beta_{cr}(1) = 1 / (2 \log 2) \approx 0.7213 > 1/2`
     (`Papers.arxiv_2003_03475.not_betaCritical_twoDimCircle_lt_half`), so no coupling
     `\beta \in [0, 1/2]` produces any negative eigenvalue at all
     (`Papers.arxiv_2003_03475.not_hasTwoDimCircleNegEigen_one_of_le_half`).

### 1b. Sign Discrepancy in Equation (10) and Inner Ansatz (`beta_critical.tex:272–283`)

**Source statement:** Passing Equation (9) (`-\Delta y - \beta \delta_{1+a} y = \lambda y`) to
polar coordinates, Equation (10) writes `y'' + y'/r - \beta \delta_{1+a} y = \lambda y`
(dropping the overall minus sign in `-\Delta y = -(y'' + y'/r)`), and constructs the inner profile
`y_1(r)` (`lines 278–283`) out of `J_0(kr)` and `Y_0(kr)`.

**Verification:** Because Bessel functions satisfy `(J_0(kr))'' + r^{-1}(J_0(kr))' = -k^2 J_0(kr)`
and similarly for `Y_0(kr)`, the lifted inner ansatz `Papers.arxiv_2003_03475.paperInnerAnsatz`
satisfies `-\Delta u = +k^2 u` on `twoDimInnerAnnulus a` rather than `-\Delta u = -k^2 u`
(`Papers.arxiv_2003_03475.laplacian_paperInner_wrong_sign`). The valid negative-eigenvalue radial
eigenmodes on `[1, 1+a]` use the modified Bessel functions `I_0(kr)` and `K_0(kr)`
(`Papers.arxiv_2003_03475.radialCircleInner`, `Papers.arxiv_2003_03475.twoDimCircleEigen`).

### 1c. Claim `g(k, a) = -1` (`beta_critical.tex:295`)

**Source statement:** Setting
`g(k, a) = (-Y_0(k) J_1(k(1+a)) + J_0(k) Y_1(k(1+a))) / (Y_0(k) J_0(k(1+a)) - J_0(k) Y_0(k(1+a)))`,
the text writes: "It seems that `g(k, a) = -1` for all the values of `a` as shown in the figure
below."

**Verification:** For every `k > 0`, the denominator satisfies `paperG2 k 0 = 0` and
`(paperG2 k)'(0) = -2 / \pi < 0`, while `paperG1 k 0 = -2 / (\pi k) < 0` via the Bessel Wronskian
`J_0(k) Y_1(k) - J_1(k) Y_0(k) = -2 / (\pi k)`. Hence `paperG k a \to +\infty` as `a \to 0^+`
(`Papers.arxiv_2003_03475.tendsto_paperG_nhdsGT_zero_atTop`), so there exist `a > 0` with
`1 < paperG k a` and `paperG k a \ne -1` (`Papers.arxiv_2003_03475.paperG_ne_neg_one`).

### 1d. Reduced Dispersion Equation (12) (`beta_critical.tex:335–337, 351–359`)

**Source statement:** Substituting `g(k, a) = -1` into Equation (11) yields Equation (12):
`-1 + K_1(k(1+a)) / K_0(k(1+a)) = \beta / k`, from which `lines 351–357` conclude `\beta_{cr} > 0`
and `\beta \in (0, 1/2)`.

**Verification:** While the double inequality (Lemma 3.2, Equation (13)) of Yang–Chu `[mbf]` is
true and formalized (`Real.besselK_one_div_zero_double_ineq_iff` and
`Papers.arxiv_2003_03475.paperReducedCoupling_bounds`), the reduced curve
`paperReducedCoupling a k = k (-1 + K_1(k(1+a)) / K_0(k(1+a)))` satisfies
`0 < paperReducedCoupling a k < 1 / (2 (1 + a)) < 1/2` (`paperReducedCoupling_lt_half`) and
`paperReducedCoupling a k \to 0` as `k \to 0^+` (`tendsto_paperReducedCoupling_nhdsGT_zero`), so
its critical coupling infimum is `0` (`betaCritical_paperReducedCoupling_eq_zero`), not positive.
Using the exact jump equation `trueCircleCoupling a k = \beta` with `I_0, K_0` yields the true
limit `1 / ((1 + a) \log(1 + a)) > 0` (`tendsto_trueCircleCoupling_nhdsGT_zero`).

---

### 2. Section 2, Theorem 2.1 Robin Boundary Condition Proof (Equation (7), `beta_critical.tex:236`)

**Source statement:** In the proof of Theorem 2.1 for the Robin condition
`y'(0^+) + y(0) = 0` (Equation (7)), `line 236` writes
`e^{-2A} = (2A^2 - 2Aa - AB + Ba)/(AB + Ba) \ge 0` (`A = ka, B = \beta a`) and asserts:
"After solving this inequality, we get the following relation `\beta / 2 \le k`, which tells us
that `\beta^2 / 4 \le k^2`."

**Mathematical discrepancy and repair:** Factoring the numerator gives
`(2A - B)(A - a) = a^2 (2k - \beta)(k - 1)`. Thus `(2k - \beta)(k - 1) > 0`:
- When `1 \le k`, the claim `\beta / 2 \le k` (and `-(k^2) \le -\beta^2 / 4`) holds and is proved in
  `Papers.arxiv_2003_03475.robin_le_of_one_le` (and `robin_exp_eq`).
- When `0 < k < 1`, the sign of `(k - 1)` reverses, so `\beta / 2 > k`. Explicitly, at `a = 2` and
  `k = 1/2`, `robinProfile1D 2 (1/2)` is a genuine 1D Robin eigenfunction with eigenvalue `-(1/2)^2`
  and coupling `\beta = robinCoupling1D 2 (1/2) > 1`
  (`Papers.arxiv_2003_03475.isHalfLineRobinEigen_two_half`), satisfying `1/2 < \beta / 2` and
  `-\beta^2 / 4 < -(1/2)^2` (`Papers.arxiv_2003_03475.robin_half_coupling_gt_of_lt_one`).

The conclusion `\beta_{cr} = 0` of Theorem 2.1 still holds unconditionally: `k = 1`
(`y(x) = e^{-x}`) gives a negative eigenvalue at `\beta = 0` (`robin_at_zero`), and the branch
`1 < k` sweeps out all `\beta > 0` (`robin_coupling_of_gt_one`, `hasRobinNegEigen_of_nonneg`,
`betaCritical_robin`).

---

### 3. Section 2, Theorem 2.2 Dirichlet Threshold Boundary (Equation (8), `beta_critical.tex:251`)

**Source statement:** In the proof of Theorem 2.2 (Equation (8)), `line 251` states: "However, if
we have the case `1/B \le 1` then we would have a solution of Equation (5). It tells us that when
`1/a \le \beta`, we will have the existence of negative eigenvalues."

**Mathematical discrepancy and repair:** Equation (5) is `e^{-z} = 1 - z/B` with
`z = 2ka > 0`. Since `e^{-z} > 1 - z` for all `z > 0`, a solution `z > 0` exists if and only if
`1 < B`, i.e., strictly `1/a < \beta`. At `B = 1` (`\beta = 1/a`), no negative Dirichlet eigenvalue
exists (`Papers.arxiv_2003_03475.not_hasDirichletNegEigen_one_div`). The sharp characterization
`hasDirichletNegEigen a \beta \leftrightarrow 1/a < \beta` is proved in
`Papers.arxiv_2003_03475.hasDirichletNegEigen_iff_gt`, leaving `\beta_{cr} = 1/a` and
`\beta_{cr}(a_n) \to +\infty` (`dirichlet_tendsto_atTop`) intact.

## Source & Attribution

- **Title**: *Beta Critical for the Schrodinger Operator with Delta Potential*
- **Author(s)**: Rajan Puri
- **Copyright**: Copyright © 2020 Rajan Puri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.03475 (`arXiv:2003.03475v1`); arXiv math-ph (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

In Section 3 of `arXiv:2003.03475v1` (`beta_critical.tex:256–263`), Theorem 3.1 asserts both `β_{cr} > 0` and `β ∈ (0, 1/2)` for negative eigenvalues `λ = -k² < 0` (`k > 0`) of the 2D exterior Dirichlet problem `-Δ u - β δ_{1+a} u = λ u` on `{x ∈ ℝ² | 1 < ‖x‖}` (`a > 0`). While `0 < β_{cr} = 1 / ((1 + a) * log (1 + a))` is true and proved unconditionally (see `## Formalization Scope & Literature Background`), the coupling bound `β ∈ (0, 1/2)` and the intermediate Section 3 proof steps used to derive it are refuted under all standing paper hypotheses by public, zero-`sorry` Lean disproof theorems under standard Lean axioms (detailed in `## Formalization Notes`):

- **Theorem 3.1 (`beta_critical.tex:256`, `arXiv:2003.03475v1`)**: claims `β ∈ (0, 1/2)` for negative eigenvalues; disproved for every `a > 0` by `Papers.arxiv_2003_03475.not_twoDimCircleEigen_coupling_lt_half` (via `Papers.arxiv_2003_03475.exists_twoDimCircleEigen_coupling_ge`) and at `a = 1` by `Papers.arxiv_2003_03475.not_betaCritical_twoDimCircle_lt_half` (`1 / 2 < 1 / (2 * Real.log 2)`) and `Papers.arxiv_2003_03475.not_hasTwoDimCircleNegEigen_one_of_le_half` (no `β ∈ [0, 1/2]` admits a negative eigenvalue). The intermediate Section 3 proof steps (Equation (10) at `beta_critical.tex:272`, `g(k, a) = -1` at `beta_critical.tex:295`, and Equation (12) at `beta_critical.tex:335`) are likewise disproved by `Papers.arxiv_2003_03475.laplacian_paperInner_wrong_sign`, `Papers.arxiv_2003_03475.paperG_ne_neg_one`, `Papers.arxiv_2003_03475.tendsto_paperG_nhdsGT_zero_atTop`, `Papers.arxiv_2003_03475.paperReducedCoupling_lt_half`, `Papers.arxiv_2003_03475.tendsto_paperReducedCoupling_nhdsGT_zero`, and `Papers.arxiv_2003_03475.betaCritical_paperReducedCoupling_eq_zero`; logged in `## Formalization Notes`.

Downstream results not formalized (depend on refuted Theorem 3.1): None (Theorem 3.1 is the final numbered theorem of `beta_critical.tex`).

## Standing-Hypothesis Non-Vacuity

The 1D and 2D standing hypotheses and eigenfunction predicates are jointly inhabited on concrete parameters under standard Lean axioms by `Papers.arxiv_2003_03475.standing_hypotheses_nonvacuous_1d` (`a = 1, β = 2`) and `Papers.arxiv_2003_03475.standing_hypotheses_nonvacuous_2d` (`a = 1, k = 1, β = trueCircleCoupling 1 1`).

## Formalization Scope & Literature Background

- **Section 1 (Theorems 1.1 and 1.2, `beta_critical.tex:110–122`)**: Introductory literature quotes summarizing results of Puri and Vainberg (`[PV]`, *Applicable Analysis*, 2020) for higher-dimensional smooth potentials. They are not proved in `arXiv:2003.03475v1` and are not dependencies of Sections 2–3.
- **Section 2 (Theorems 2.1 and 2.2, `beta_critical.tex:123–254`)**: Fully formalized for 1D half-line `L²([0, ∞))` solutions of `-y'' - β δ(x - a) y = λ y` (`a > 0, β ≥ 0`) under Dirichlet (`y(0) = 0`), Neumann (`y'(0⁺) = 0`), and Robin (`y'(0⁺) + y(0) = 0`) boundary conditions (`Papers.arxiv_2003_03475.theorem_thm1`, `Papers.arxiv_2003_03475.dirichlet_tendsto_atTop`), with repaired Section 2 proof inequalities documented in `## Formalization Notes` (`Papers.arxiv_2003_03475.robin_half_coupling_gt_of_lt_one` for Equation (7) at `beta_critical.tex:236`, repaired for `1 ≤ k` in `Papers.arxiv_2003_03475.robin_le_of_one_le`, and `Papers.arxiv_2003_03475.not_hasDirichletNegEigen_one_div` for Theorem 2.2 / Equation (8) at `beta_critical.tex:251`, with sharp characterization `1 / a < β` in `Papers.arxiv_2003_03475.hasDirichletNegEigen_iff_gt`).
- **Section 3 (Theorem 3.1 and Lemma 3.2, `beta_critical.tex:255–360`)**:
  - The Yang–Chu double inequality (Lemma 3.2, Equation (13), cited from `[mbf]`) is formalized in full generality as `Real.besselK_one_div_zero_double_ineq_iff` in `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.YangChuRatio` and specialized to `Papers.arxiv_2003_03475.paperReducedCoupling_bounds`.
  - The true 2D exterior Dirichlet problem `-Δ u - β δ_{1+a} u = λ u` on `{x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖}` is formalized via the radial modified Bessel modes `I₀, K₀`, verified as genuine `H¹₀` weak eigenfunctions (`isCircleDeltaDirichletEigen_twoDimCircleEigen`), and proved to satisfy `hasTwoDimCircleNegEigen a β ↔ 1 / ((1 + a) * Real.log (1 + a)) < β` (`hasTwoDimCircleNegEigen_iff_gt`), giving `betaCritical (hasTwoDimCircleNegEigen a) = 1 / ((1 + a) * Real.log (1 + a)) > 0` (`betaCritical_twoDimCircle`, `betaCritical_twoDimCircle_pos`).

## Module Map

- **`PaperLib.Analysis.SpecialFunctions.ModifiedBessel.YangChuRatio`** (`PaperLib/Analysis/SpecialFunctions/ModifiedBessel/YangChuRatio.lean`): reusable modified Bessel ratio bounds (`Real.besselK_one_div_zero_double_ineq_iff`), small-argument asymptotics of `K₀`, and quotient/difference limits (`Real.tendsto_besselK_zero_sub_mul_nhdsGT_zero`, `Real.tendsto_besselK_zero_div_mul_nhdsGT_zero`).
- **`Papers.arxiv_2003_03475.Defs`** (`Papers/arxiv_2003_03475/Defs.lean`): `IsCriticalCoupling`, `betaCritical`, 1D half-line eigenfunction predicates, 2D exterior weak formulation (`IsCircleDeltaDirichletEigen`), `trueCircleCoupling`, and the Section 3 auxiliary functions `paperG1`, `paperG2`, `paperG`, `paperReducedCoupling`.
- **`Papers.arxiv_2003_03475.OneDimDelta`** (`Papers/arxiv_2003_03475/OneDimDelta.lean`): weak formulation (`IsHalfLineDeltaEq.weak_eq`), ODE classification, Dirichlet/Neumann/Robin dispersion equivalences, `theorem_thm1`, and `dirichlet_tendsto_atTop`.
- **`Papers.arxiv_2003_03475.TwoDimRadial`** (`Papers/arxiv_2003_03475/TwoDimRadial.lean`): modified Bessel radial profiles (`radialCircleInner`, `radialCircleOuter`, `twoDimCircleEigen`), polar Laplacian identity (`laplacian_comp_norm_euclid`), derivative jump (`deriv_radialCircleProfile_inner_sub_outer`), and strong exterior PDEs.
- **`Papers.arxiv_2003_03475.TwoDimWeakEigen`** (`Papers/arxiv_2003_03475/TwoDimWeakEigen.lean`): `L²` and `H¹` integrability, polar integration by parts, and `isCircleDeltaDirichletEigen_twoDimCircleEigen`.
- **`Papers.arxiv_2003_03475.TwoDimVariational`** (`Papers/arxiv_2003_03475/TwoDimVariational.lean`): cutoff approximation for the global energy identity (`energy_eq_of_isCircleDeltaDirichletEigen`) and logarithmic radial Hardy inequality yielding `one_div_add_mul_log_lt_of_isCircleDeltaDirichletEigen`.
- **`Papers.arxiv_2003_03475.TwoDimCritical`** (`Papers/arxiv_2003_03475/TwoDimCritical.lean`): `lt_trueCircleCoupling`, continuity, asymptotics (`tendsto_trueCircleCoupling_nhdsGT_zero`, `tendsto_trueCircleCoupling_atTop`), `hasTwoDimCircleNegEigen_iff_gt`, `betaCritical_twoDimCircle`, `betaCritical_twoDimCircle_pos`, and `paperReducedCoupling_bounds`.
- **`Papers.arxiv_2003_03475.ErrataCounterexamples`** (`Papers/arxiv_2003_03475/ErrataCounterexamples.lean`): non-vacuity theorems and disproofs for all Section 2 and Section 3 discrepancies.
- **`Papers.arxiv_2003_03475`** (`Papers/arxiv_2003_03475.lean`): root module re-exporting the formalization.
