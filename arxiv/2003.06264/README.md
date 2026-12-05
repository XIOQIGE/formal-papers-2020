# A Non-Iterative Transformation Method for an Extended Blasius Problem (`arXiv:2003.06264v1`)

Lean 4 formalization of Riccardo Fazio, *A Non-Iterative Transformation Method for an Extended
Blasius Problem* (`arXiv:2003.06264v1`, *Mathematical Methods in the Applied Sciences*, DOI:
`10.1002/mma.6902`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Riccardo Fazio, *A Non-Iterative Transformation Method for an Extended Blasius Problem*,
`arXiv:2003.06264v1` (`ExBlasius2020.tex`, DOI: `10.1002/mma.6902`).

1. **Omitted independent variable in the classical Blasius coordinate scaling (Equation (2), line 81)**
   - **Compiled source statement**: In Section 1 (`ExBlasius2020.tex`, lines 80–83), the classical
     Blasius scaling group is printed as
     $$\eta^* = \lambda^{-\alpha}, \qquad f^* = \lambda^{\alpha} f.$$
   - **Note**: The right-hand side of $\eta^* = \lambda^{-\alpha}$ omits the independent
     variable $\eta$, making $\eta \mapsto \lambda^{-\alpha}$ a constant map rather than the
     intended linear coordinate rescaling $\eta^* = \lambda^{-\alpha}\eta$.
   - **Formalization & counterexamples (`Papers/arxiv_2003_06264/ScalingInvariance.lean`)**:
     - `blasiusLiteralTypoCoord_not_injective` and `blasiusLiteralTypoCoord_zero_ne_zero` show that
       the literal constant map `blasiusLiteralTypoCoord α lam` is non-injective and fails to map `0`
       to `0`.
     - `blasiusLiteralTypoCoord_pullback_not_isBlasiusIVP` shows that for any genuine solution `u`
       of the unit classical Blasius initial value problem (`IsBlasiusIVP 1 u`) and any `0 < lam`,
       the pullback `η ↦ u (blasiusLiteralTypoCoord α lam η)` fails `IsBlasiusIVP c` for every
       `c : ℝ` because `u(λ^(-α)) > 0`.
     - Using the intended scaling $\eta^* = \lambda^{-\alpha}\eta$ (`blasiusScaleCoord` and
       `blasiusScaleFun`), `isBlasiusODESolution_blasiusScaleFun_iff` and
       `isBlasiusOriginBC_blasiusScaleFun_iff` prove full invariance of the classical Blasius ODE
       and origin boundary conditions for all `0 < lam`.

2. **Richardson extrapolation denominator under dyadic RK4 mesh refinement (Equation (9), lines 199–203)**
   - **Compiled source statement**: In Section 3 (`ExBlasius2020.tex`, lines 199–203), the
     extrapolation recurrence for grid approximations $U_{g, k}$ computed by the classical
     fourth-order Runge–Kutta method under uniform step-halving ($\Delta\eta_{g+1} = \Delta\eta_g / 2$)
     is written as
     $$U_{g+1,k+1} = U_{g+1,k} + \frac{U_{g+1,k} - U_{g,k}}{4 - 1},$$
     with the text stating that "$4$ is the true order of the discretization error for the classical
     Runge-Kutta method."
   - **Note**: For a method of asymptotic order $p$ under step-halving ratio $r = 2$, the
     Richardson extrapolation denominator eliminating the leading $O(\Delta\eta^p)$ error term is
     $r^p - 1 = 2^p - 1$. At fourth order ($p = 4$), the denominator is $2^4 - 1 = 15$, whereas
     $4 - 1 = 3 = 2^2 - 1$ is the second-order ($p = 2$) Romberg/Simpson denominator.
   - **Formalization & counterexamples (`Papers/arxiv_2003_06264/NumericalScheme.lean`)**:
     - `fazio_rk4_wrong_denom_residual` and `fazio_rk4_wrong_denom_ne` prove that applying
       `fazioExtrapTableau` (constant denominator `4 - 1 = 3`) to a fourth-order dyadic sequence
       `uStar + c * (h₀ / 2^m)^4` leaves a nonzero residual `-(1 / 4) * c * h₀^4` at `(1, 1)`
       whenever `c ≠ 0` and `0 < h₀`.
     - `rk4_first_step_exact_elim` proves exact elimination (`= uStar`) using the fourth-order
       schedule `PaperLib.NumericalAnalysis.rk4ScheduleDenom` (`rk4ScheduleDenom 0 = 2^4 - 1 = 15`).
     - `fazio_first_order_mode_contraction` and `fazio_first_order_mode_diag` explain why the
       constant-denominator `d = 3` tableau nonetheless contracts first-order ($O(\Delta\eta^1)$)
       truncation errors by `2 / 3` per extrapolation column and `(1 / 3)^g` along the main
       diagonal.

## Source & Attribution

- **Title**: *A Non-Iterative Transformation Method for an Extended Blasius Problem*
- **Author(s)**: Riccardo Fazio
- **Copyright**: Copyright © 2020 Riccardo Fazio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.06264v1 (`arXiv:2003.06264v1`); *Mathematical Methods in the Applied Sciences*, DOI: https://doi.org/10.1002/mma.6902
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled equations, qualitative properties, analytical multiplicities, scaling-group
characterizations, non-iterative transformation reductions, and numerical extrapolation results in
`ExBlasius2020.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`); empirical floating-point RK4 simulation plots (Figure 1) and raw ODE integration
outputs are not re-executed (Table 1 values are ingested verbatim to verify Table 2):

- **Classical Blasius problem (Section 1, Equation (1))**:
  - Existence and uniqueness of solutions to the shooting initial value problem `IsBlasiusIVP c`
    and the semi-infinite boundary value problem `IsBlasiusBVP` on `[0, ∞)` (Serrin/Meyer),
    constructed via globally bounded Picard iteration and an integrating-factor identity.
  - Qualitative properties due to Weyl (1942): strict positivity (`0 < f''(η)`), strict
    antitonicity (`StrictAntiOn f'' (Set.Ici 0)`), and vanishing at infinity (`f''(η) → 0`) of the
    second derivative, together with `0 ≤ f'(η) < 1` and `0 < f(η) < η` for `0 < η`, and Töpfer's
    skin-friction formula `f''(0) = L^(-3/2)`.
- **Extended Blasius problem and Liao's critical exponent `P = 2` (Section 2, Equation (3))**:
  - Exact specialization of `IsExtendedBlasiusODESolution P` and `IsExtendedBlasiusBVP P` across
    `P = 1`, `1 < P < 2`, and `P = 2`.
  - Analytical proof of Liao's (2005) multiplicity result at `P = 2`: factorization
    `(f''' + (1 / 2) f) f'' = 0`, explicit oscillatory analytical basis `liaoUnitMode`, an
    uncountable family of global `C^∞` `P = 2` IVP solutions, and an infinite family of
    piecewise-analytic `C^2([0, ∞))` solutions of the `P = 2` boundary value problem.
- **Scaling invariance and Non-ITM reduction (Section 2.1, Equations (4)–(8))**:
  - Invariance of the classical and extended Blasius equations and origin boundary conditions under
    their respective one-parameter scaling groups, together with necessity and sufficiency of the
    exponent relation `δ = (2 - P) / (1 - 2 P)` for `1 ≤ P < 2`.
  - Exact BVP-to-IVP reduction on both semi-infinite `[0, ∞)` and truncated `[0, η*_∞]` domains via
    `λ = (df*/dη*(η*_∞))^(1 / (1 - δ))`, exact recovery of the missing initial curvature
    `f''(0) = λ^(2 δ - 1) (d^2 f*/dη*^2)(0)`, and proof of domain expansion `η*_∞ < η_∞` when
    `1 ≤ P < 2` and `1 < s*`.
- **Richardson extrapolation and numerical tables (Section 3, Equation (9), Tables 1 & 2)**:
  - General algebraic, asymptotic error-elimination, remainder-stability, and constant-denominator
    contraction theory in `PaperLib.NumericalAnalysis.Approximation.RichardsonExtrapolation`.
  - Exact verification of Fazio's extrapolation recurrence, stagnation stopping criterion,
    fixed-column convergence preservation, and the rational entries of Tables 1 and 2, together
    with the `10⁻⁵` bound across all of row `g = 7` (`fazioTable2_row7_five_decimal_bound`) and
    six-decimal-place agreement (`< 10⁻⁶` from `0.469055` and `|U_{7, 7} - U_{7, 6}| < 10⁻⁶`) on
    the finest entries `k ∈ {6, 7}` (`fazioTable2_row7_six_decimal_agreement`).
  - Two compiled source discrepancies documented with formal Lean counterexamples and repaired
    statements in `## Formalization Notes`.

## Module Map

| Source section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| Equations (1), (3), (4)–(8) | `Papers/arxiv_2003_06264/Defs.lean` | `IsBlasiusBVP`, `IsExtendedBlasiusBVP`, `IsTruncatedExtendedBlasiusBVP`, `IsPiecewiseExtendedBlasiusBVP`, `extendedScaleFun`, `scalingExponent`, `nonItmLambda`, `nonItmMissingInitialCondition`, `nonItmRecoverFun`, `nonItmRescaledBoundary` |
| Section 1 (Equation (1), Weyl 1942, Serrin/Meyer) | `Papers/arxiv_2003_06264/ExistenceUniqueness.lean` | `exists_isBlasiusIVP_one`, `exists_isBlasiusBVP`, `isBlasiusBVP_unique_on_Ici`, `topfer_skin_friction_formula`, `IsBlasiusBVP.iteratedDerivWithin_two_pos`, `IsBlasiusBVP.strictAntiOn_iteratedDerivWithin_two`, `IsBlasiusBVP.tendsto_iteratedDerivWithin_two_zero` |
| Section 2 (`P = 2`, Liao 2005) | `Papers/arxiv_2003_06264/LiaoCriticalCase.lean` | `extendedBlasiusResidual_two_eq_mul`, `liaoUnitMode`, `infinite_extendedBlasiusIVP_two`, `liaoMatchedBVP`, `exists_isPiecewiseExtendedBlasiusBVP_two`, `infinite_isPiecewiseExtendedBlasiusBVP_two` |
| Section 1 (Equation (2)) & Section 2.1 (Equations (4)–(8)) | `Papers/arxiv_2003_06264/ScalingInvariance.lean` | `isBlasiusODESolution_blasiusScaleFun_iff`, `blasiusLiteralTypoCoord_pullback_not_isBlasiusIVP`, `isExtendedBlasiusODESolution_extendedScaleFun_iff`, `extendedScaleFun_invariance_exponent_iff`, `isExtendedBlasiusBVP_nonItmRecoverFun`, `isTruncatedExtendedBlasiusBVP_nonItmRecoverFun`, `nonItmRecoverFun_one_recovers_blasiusBVP` |
| Section 3 (Equation (9), Tables 1 & 2) | `Papers/arxiv_2003_06264/NumericalScheme.lean` | `fazioGridStep`, `fazioExtrapTableau`, `fazioExtrapTableau_stagnation_iff`, `tendsto_fazioExtrapTableau`, `fazio_rk4_wrong_denom_ne`, `rk4_first_step_exact_elim`, `fazio_first_order_mode_diag`, `fazioTable1`, `fazioTable2_row7_five_decimal_bound`, `fazioTable2_row7_six_decimal_agreement` |
| Shared Richardson extrapolation foundation | `PaperLib/NumericalAnalysis/Approximation/RichardsonExtrapolation.lean` | `PaperLib.NumericalAnalysis.richardsonExtrapStep`, `PaperLib.NumericalAnalysis.richardsonTableau`, `PaperLib.NumericalAnalysis.richardsonScheduleDenom`, `PaperLib.NumericalAnalysis.richardsonTableau_asymptotic_sum_elim`, `PaperLib.NumericalAnalysis.norm_richardsonTableau_sub_le_of_asymptotic_bound`, `PaperLib.NumericalAnalysis.constDenomTableau`, `PaperLib.NumericalAnalysis.rk4ScheduleDenom` |
