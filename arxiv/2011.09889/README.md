# Dynamically Consistent Approximate Rational Solutions to the Thomas-Fermi Equation

Lean 4 formalization of Ronald E. Mickens and Isom H. Herron, *"Dynamically Consistent Approximate Rational Solutions to the Thomas-Fermi Equation"* (`arXiv:2011.09889v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 5, lines 499–508 (`Mickens_HerronApproxRatSolns2.tex`, `arXiv:2011.09889v1`) — Fractional percentage error $E_2$**:
   - **Printed statement**: For $B = 1.588071$ and $B_2 = 1.592931$, the paper prints
     $$E_2 = \left(\frac{B - B_2}{B}\right) \cdot 100 = -0.27\%.$$
   - **Note**: Substituting the stated values $B = 1.588071$ and $B_2 = 1.592931$ into the defining formula gives
     $$E_2 = \frac{1.588071 - 1.592931}{1.588071} \cdot 100 = -\frac{486000}{1588071} \approx -0.30603\% \approx -0.31\%,$$
     which differs from $-0.27\%$ by more than $0.036\%$ (exceeding two-decimal rounding error).
   - **Lean verification**:
     - Disproof of the printed value: `Papers.arxiv_2011_09889.fractionalPercentageError_B2_ne_printed` (`Papers/arxiv_2011_09889/CrossingComparison.lean`).
     - Exact repaired value and bound: `Papers.arxiv_2011_09889.fractionalPercentageError_B2_exact` (`Papers/arxiv_2011_09889/CrossingComparison.lean`).

## Source & Attribution

- **Title**: *Dynamically Consistent Approximate Rational Solutions to the Thomas-Fermi Equation*
- **Author(s)**: Ronald E. Mickens, Isom H. Herron
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2011.09889 (`arXiv:2011.09889v1`); arXiv math.CA (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2011_09889` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Section 1 — Thomas-Fermi Differential Equation and Boundary Conditions (Eqs. 1.1–1.2)**:
   - The nonlinear second-order ordinary differential equation $y''(x) = y(x)^{3/2} / x^{1/2}$ on $(0, \infty)$ (`thomasFermiRHS`, `IsThomasFermiSolutionOn`, `IsThomasFermiSolution`) and the neutral-atom boundary conditions $y(0) = 1$, $\lim_{x \to \infty} y(x) = 0$ (`SatisfiesThomasFermiBoundaryConditions`, `IsThomasFermiBVPSolution`).

2. **Section 2(a)–(f) — Exact Singular Solution, Qualitative Theory, and Small-$x$ Expansions (Eqs. 2.1–2.9, 2.16–2.24)**:
   - Exact verification that the singular Sommerfeld profile $y_s(x) = 144 / x^3$ (`singularSolution`) satisfies $y_s''(x) = y_s(x)^{3/2} / x^{1/2} = 1728 / x^5$ on $(0, \infty)$ (`isThomasFermiSolution_singularSolution`), obeys $\lim_{x \to \infty} x^3 y_s(x) = 144$ (`hasSommerfeldAsymptotics_singularSolution`), blows up as $x \to 0^+$ (`tendsto_singularSolution_nhdsGT_zero`), and vanishes as $x \to \infty$ (`tendsto_singularSolution_atTop`).
   - Unconditional large-$x$ Sommerfeld asymptotics (Eq. 2.2 and Section 3 Condition (iii), Eq. 3.3): every positive BVP solution satisfies $\lim_{x \to \infty} x^3 y(x) = 144$ via the Emden–Fowler transformation $u(t) = e^{3t} y(e^t)$ (`hasSommerfeldAsymptotics_of_isThomasFermiBVPSolution`).
   - Separation property of $y_s$ (Section 2(b), Figure 1): every positive BVP solution satisfies $y(x) \le 144 / x^3$ on $(0, \infty)$ via the elliptic maximum principle (`le_singularSolution_of_isThomasFermiBVPSolution`), with the sharp inverse-quartic derivative bound $-2304 / x^4 \le y'(x) < 0$ (`deriv_ge_neg_div_pow_four_of_isThomasFermiBVPSolution`), while any solution on or above $y_s$ diverges to $+\infty$ as $x \to 0^+$ (`tendsto_atTop_nhdsGT_zero_of_ge_singularSolution`).
   - Qualitative properties of positive solutions to the boundary-value problem on $[0, \infty)$ (Eqs. 2.3–2.6): strict upward concavity $y''(x) > 0$ on $(0, \infty)$, strict monotonicity of $y'$ on $[0, \infty)$, proof that $y'(0) < y'(x) < 0$ and $0 < y(x) < y(0) = 1$ for all $x > 0$, vanishing limits $\lim_{x \to \infty} y'(x) = \lim_{x \to \infty} x y(x) = \lim_{x \to \infty} x y'(x) = \lim_{x \to \infty} x^2 y'(x) = 0$, and the near-origin curvature bound $y''(x) = O(1/\sqrt{x})$ as $x \to 0^+$ (`iteratedDeriv_two_isBigO_inv_sqrt`).
   - The small-$x$ Picard iteration scheme (Eqs. 2.16–2.24) producing $y_1(x) = 1 - Bx + \frac{4}{3} x^{3/2}$ and $y_2(x) = 1 - Bx + \frac{4}{3} x^{3/2} - \frac{2B}{5} x^{5/2}$, together with the unconditional pointwise enclosure $y_2(B, x) \le y(x) \le y_1(B, x)$ (`picardIterate2_le_of_isThomasFermiBVPSolution`, `le_picardIterate1_of_isThomasFermiBVPSolution`), the asymptotic error bounds $y(x) - y_1(B, x) = O(x^{5/2})$ (`sub_picardIterate1_isBigO`), Condition (v) (`hasSmallXFractionalForm_of_isThomasFermiBVPSolution`), and the 8-term Baker small-$x$ representation (`bakerExpansion`, Eq. 2.9) with its exact second derivative (`iteratedDeriv_two_bakerExpansion`), $O(x^3)$ ODE residual (`bakerExpansion_ode_residual_isBigO`), $O(x^5)$ solution approximation error (`sub_bakerExpansion_isBigO`), and $O(x^3)$ error for $y_2$ (`sub_picardIterate2_isBigO`).

3. **Section 2(g) & Section 5 — Integral Sum-Rules (Eqs. 2.10–2.15)**:
   - Pointwise differential identities (Eq. 2.14) and improper Bochner integration by parts on $(0, \infty)$ (`Set.Ioi 0`), proving automatic integrability and all four exact sum-rules directly from `IsThomasFermiBVPSolution y` (and $y'(0) = -B$ where $B$ appears) with no additional decay or integrability assumptions (declaration suffixes `sum_rule_2_9`–`sum_rule_2_12` and `integration_by_parts_2_14` match the author's source keys corresponding to compiled Eqs. (2.10)–(2.15)):
     - Eq. (2.10): $\int_0^\infty \sqrt{x} \, y(x)^{3/2} \, dx = 1$ (`sum_rule_2_9`)
     - Eq. (2.11): $\int_0^\infty y(x) \, dx = \frac{1}{2} \int_0^\infty x^{3/2} y(x)^{3/2} \, dx$ (`sum_rule_2_10`)
     - Eq. (2.12): $\int_0^\infty \left[(y'(x))^2 + \frac{y(x)^{5/2}}{\sqrt{x}}\right] dx = B$ (`sum_rule_2_11`, `energySumRuleIntegral_eq`)
     - Eq. (2.13): $\int_0^\infty \frac{y(x)^{3/2}}{\sqrt{x}} \, dx = B$ (`sum_rule_2_12`)
     - Eq. (2.15): $-y(0) y'(0) - \int_0^\infty (y'(x))^2 \, dx = \int_0^\infty \frac{y(x)^{5/2}}{\sqrt{x}} \, dx$ (`integration_by_parts_2_14`).

4. **Sections 3, 4 & 5 — Dynamic Consistency and Rational Approximations $y_a^{(1)}$ and $y_a^{(2)}$ (Eqs. 3.1–3.4, 4.1–4.4)**:
   - Formalization of dynamic consistency (`IsDynamicallyConsistent`, `IsDynamicallyConsistentWith`) and the five Thomas-Fermi dynamic consistency conditions (i)–(v) (`SatisfiesInitialConditions`, `SatisfiesMonotonicityBounds`, `HasSommerfeldAsymptotics`, `IsRationalInX`, `IsRationalInSqrtX`, `HasSmallXLinearForm`, `HasSmallXFractionalForm`).
   - Proof that both rational ansatzes
     $$y_a^{(1)}(x) = \frac{1}{1 + Bx + \frac{1}{144} x^3} \quad \text{and} \quad y_a^{(2)}(x) = \frac{1}{1 + Bx - \frac{4}{3} x^{3/2} + \frac{B^2}{2} x^2 + \frac{1}{144} x^3}$$
     satisfy all five dynamic consistency conditions (`isDynamicallyConsistentApprox1_approxSol1`, `isDynamicallyConsistentApprox2_approxSol2`), instantiated at both $B = 1.588071$ (`isDynamicallyConsistentApprox1_B_paper`, `isDynamicallyConsistentApprox2_B_paper`) and $B = 1.588071022611375$ (`isDynamicallyConsistentApprox1_B_highPrec`, `isDynamicallyConsistentApprox2_B_highPrec`), and bridged directly to any exact Thomas-Fermi BVP solution with respect to Conditions (i)–(iii) for $y_a^{(1)}$ (`isDynamicallyConsistentWith_bvp_approxSol1`) and Conditions (i)–(iii), (v) for $y_a^{(2)}$ (`isDynamicallyConsistentWith_bvp_approxSol2`).
   - Exact crossing analysis at $x_0 = \left(\frac{4}{3C}\right)^2 = \frac{64}{9 B^4} \approx 1.118$ (Eq. 4.4), proving $y_a^{(1)}(x) < y_a^{(2)}(x)$ on $(0, x_0)$, $y_a^{(1)}(x_0) = y_a^{(2)}(x_0)$, and $y_a^{(2)}(x) < y_a^{(1)}(x)$ on $(x_0, \infty)$.
   - Verification of the Table 1 analytical evaluations at $x \in \{0, 0.5, 1, 2, 4, 5, 10, 25, 40\}$ (`table1_approxSol1_bounds`, `table1_approxSol2_bounds`) and the Section 5 fractional percentage error formula (`fractionalPercentageError_B1_approx`, `fractionalPercentageError_B2_exact`, with the arithmetic discrepancy in the printed value of $E_2$ documented in `## Formalization Notes` and `fractionalPercentageError_B2_ne_printed`). Note that external numerical Runge-Kutta table values cited from Ref. [12] and numerical quadrature outputs $B_1, B_2$ are recorded as stated inputs rather than re-integrated numerically in Lean.

## Section-to-Module Mapping

| Paper Section / Equations | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Sections 1–5 definitions | `Papers/arxiv_2011_09889/Defs.lean` | `thomasFermiRHS`, `IsThomasFermiSolution`, `IsThomasFermiBVPSolution`, `singularSolution`, `HasSommerfeldAsymptotics`, `picardIterate1`, `picardIterate2`, `bakerExpansion`, `IsDynamicallyConsistentApprox1`, `IsDynamicallyConsistentApprox2`, `approxSol1`, `approxSol2`, `crossingPoint`, `energySumRuleIntegral`, `fractionalPercentageError` |
| Section 2(a)–(f), Eqs. (2.1)–(2.9), (2.16)–(2.24) | `Papers/arxiv_2011_09889/ExactResults.lean` | `isThomasFermiSolution_singularSolution`, `hasSommerfeldAsymptotics_singularSolution`, `tendsto_singularSolution_nhdsGT_zero`, `le_singularSolution_of_isThomasFermiBVPSolution`, `deriv_ge_neg_div_pow_four_of_isThomasFermiBVPSolution`, `strictMonoOn_deriv_of_isThomasFermiBVPSolution`, `deriv_neg_of_isThomasFermiBVPSolution`, `pos_and_lt_zero_val_of_isThomasFermiBVPSolution`, `deriv_zero_lt_and_neg_of_isThomasFermiBVPSolution`, `tendsto_deriv_atTop_zero_of_isThomasFermiBVPSolution`, `iteratedDeriv_two_isBigO_inv_sqrt`, `isPicardIterateStep_zero_one`, `iteratedDeriv_two_picardIterate2`, `iteratedDeriv_two_bakerExpansion` |
| Section 2(a), (f) & Section 3, Eqs. (2.2), (2.9), (2.17), (2.24), (3.3)–(3.4) | `Papers/arxiv_2011_09889/Asymptotics.lean` | `hasSommerfeldAsymptotics_of_isThomasFermiBVPSolution`, `le_picardIterate1_of_isThomasFermiBVPSolution`, `picardIterate2_le_of_isThomasFermiBVPSolution`, `sub_picardIterate1_isBigO`, `hasSmallXFractionalForm_of_isThomasFermiBVPSolution`, `bakerExpansion_ode_residual_isBigO`, `sub_bakerExpansion_isBigO`, `sub_picardIterate2_isBigO` |
| Section 2(g) & Section 5, Eqs. (2.10)–(2.15) | `Papers/arxiv_2011_09889/SumRules.lean` | `mul_iteratedDeriv_two_eq_potentialEnergyDensity`, `integrableOn_energySumRuleIntegrand`, `sum_rule_2_11`, `energySumRuleIntegral_eq`, `integration_by_parts_2_14`, `integrableOn_thomasFermiRHS`, `sum_rule_2_12`, `integrableOn_sqrt_mul_rpow_three_halves`, `sum_rule_2_9`, `integrableOn_of_isThomasFermiBVPSolution`, `sum_rule_2_10` |
| Sections 3 & 4(a)–(b), Eqs. (3.1)–(3.4), (4.1)–(4.3) | `Papers/arxiv_2011_09889/ApproximateSolutions.lean` | `isRationalInSqrtX_of_isRationalInX`, `isDynamicallyConsistentApprox1_approxSol1`, `isDynamicallyConsistentApprox1_B_paper`, `isDynamicallyConsistentApprox1_B_highPrec`, `isDynamicallyConsistentApprox2_approxSol2`, `isDynamicallyConsistentApprox2_B_paper`, `isDynamicallyConsistentApprox2_B_highPrec` |
| Section 4(c) & Section 5, Eq. (4.4), Table 1 | `Papers/arxiv_2011_09889/CrossingComparison.lean` | `denom2_sub_denom1_eq_crossingPoint`, `crossingPoint_B_paper_bounds`, `approxSol1_lt_approxSol2`, `approxSol1_eq_approxSol2_crossingPoint`, `approxSol2_lt_approxSol1`, `C_param_B_paper_approx`, `table1_approxSol1_bounds`, `table1_approxSol2_bounds`, `fractionalPercentageError_B1_approx`, `fractionalPercentageError_B2_exact`, `fractionalPercentageError_B2_ne_printed`, `isDynamicallyConsistentWith_bvp_approxSol1`, `isDynamicallyConsistentWith_bvp_approxSol2` |
