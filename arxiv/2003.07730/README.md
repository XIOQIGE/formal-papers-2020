# The Non-Iterative Transformation Method (`arXiv:2003.07730v1`)

Lean 4 formalization of Riccardo Fazio, *The Non-Iterative Transformation Method*
(`arXiv:2003.07730v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The items below record statement discrepancies and clarified hypotheses identified while
formalizing the compiled LaTeX source `Fazio2019.tex` (`arXiv:2003.07730v1`). Each statement
discrepancy includes a compiling Lean 4 counterexample on genuine mathematical objects and the
repaired theorem proved in the formalization.

### 1. ODE Normalization Mismatch Between Eq. (5) and Eq. (18), and Teorema 1 (Section 4, lines 394–477)

- **Source location**: `Fazio2019.tex` (`arXiv:2003.07730v1`), Section 4, Eq. (18) (lines
  394–400), Teorema 1 / Eq. (20) (lines 411–416), Eq. (21) (lines 422–425), Eq. (24) (lines
  442–445), and Eq. (27) (lines 474–477).
- **Note**: In Section 2.1, Eq. (5) (lines 236–243) defines the Blasius differential equation with
  coupling factor $1/2$:
  $$f'''(\eta) + \frac{1}{2} f(\eta) f''(\eta) = 0.$$
  In Section 4, Eq. (18) (lines 394–400) switches to Rubel's normalization without the $1/2$
  factor:
  $$f_M'''(\eta) + f_M(\eta) f_M''(\eta) = 0,$$
  while Eq. (24) (line 443) writes $f_M(\eta) = \lambda f(\lambda \eta)$ for the Blasius solution
  $f$ of Eq. (5). Under the scaling $g(\eta) = \lambda f(\lambda \eta)$ with $\lambda > 0$, $g$
  preserves the coupling constant $c_0$ of $f$: if $f''' + \frac{1}{2} f f'' = 0$, then
  $g''' + \frac{1}{2} g g'' = 0$, so $g''' + g g'' = \frac{1}{2} \lambda^4 f(\lambda\eta)
  f''(\lambda\eta) > 0 \neq 0$ whenever $f(\lambda\eta), f''(\lambda\eta) > 0$. Moreover, for a
  general coupling constant $c_0 > 0$ in $f''' + c_0 f f'' = 0$, the first-integral tail bound
  (Eq. (27)) is $\lambda^2 - 1 \le c_0^{-1} f_M''(M)[f_M(M)]^{-1}$, giving error constant $1$ when
  $c_0 = 1$ (Eq. (18)) and $2$ when $c_0 = 1/2$ (Eq. (5)).
  In addition, the proof outline makes use of Weyl's convexity result $f''(\eta) > 0$ for
  $\eta > 0$ (Eq. (21), line 422, citing Weyl 1942) and uniqueness of the truncated BVP Eq. (18)
  (line 445). The formalization states Weyl's convexity explicitly as a hypothesis, proves
  existence and uniqueness of Eq. (18) on $[0, \infty)$ via Grönwall's inequality
  (`blasius_ivp_unique`, `exists_unique_rubel_truncated_bvp_solution`), and proves Teorema 1
  universally for every solution $f_M$ of Eq. (18) without requiring any additional assumption on
  $\lim_{\eta \to \infty} f''(\eta)$.
- **Counterexample**: `Papers.arxiv_2003_07730.erratum_p7_ode_mismatch_counterexample` in
  `Papers/arxiv_2003_07730/RubelError.lean` proves that for any solution $f$ of
  `IsBlasiusODE (1 / 2) f` with $\lambda > 0$, $\eta > 0$, $f(\lambda \eta) > 0$, and
  $f''(\lambda \eta) > 0$, the rescaled function $g(\eta) = \lambda f(\lambda \eta)$ violates
  `IsBlasiusODE 1 g`.
- **Formalized statements**: `Papers.arxiv_2003_07730.rubel_error_estimate` proves the sharp bound
  $|f(\eta) - f_M(\eta)| \le c_0^{-1} M f_M''(M) [f_M(M)]^{-1}$ for every $c_0 > 0$ and every
  solution $f_M$ of `IsRubelTruncatedBVPSolution c₀ M`, specializing to
  `rubel_error_estimate_rubel_norm` ($c_0 = 1$, matching Eq. (18)) and
  `rubel_error_estimate_blasius_norm` ($c_0 = 1/2$, matching Eq. (5));
  `exists_unique_rubel_truncated_bvp_solution` establishes existence and uniqueness of $f_M$ on
  $[0, \infty)$.

### 2. Necessary $\delta \neq 0$ Guard for Wall Boundary-Condition Scaling Invariance (Section 5, lines 501–506)

- **Source location**: `Fazio2019.tex` (`arXiv:2003.07730v1`), Section 5, Eqs. (28)–(29) and line
  505–506.
- **Note**: Line 505 requires $\delta \neq 1$ (so the asymptotic condition $f'(\eta) \to d$ is not
  invariant) and line 506 states that scaling invariance of the wall boundary conditions in Eq. (28)
  under Eq. (29) requires $a = b = c = 0$. Under $f^* = \lambda f$ and $\eta^* = \lambda^\delta
  \eta$, the boundary parameters transform as $a^* = \lambda a$, $b^* = \lambda^{1-\delta} b$, and
  $c^* = \lambda^\delta c$. When $\delta = 0$ (which satisfies $\delta \neq 1$), $c^* = \lambda^0
  c = c$ is invariant for every $c \in \mathbb{R}$, so $c = 0$ is only forced under the additional
  guard $\delta \neq 0$ (which is also implicitly needed for the $1/\delta$ exponents in Eq. (30)).
- **Counterexample**: `Papers.arxiv_2003_07730.general_bc_scaling_invariance_delta_zero_counterexample`
  in `Papers/arxiv_2003_07730/SimilarityExtensions.lean` verifies that at $\delta = 0$, $c = 1 \neq 0$
  satisfies $c = \lambda^0 c$ and preserves the wall boundary condition $f(0) = 0, f'(0) = 1 \cdot
  f''(0)$ under `generalScaleForward lam 0 f` for every $\lambda > 0$ and every $C^3$ function $f$.
- **Formalized statement**: `Papers.arxiv_2003_07730.general_bc_scaling_invariance` proves
  $a = b = c = 0$ under the explicit guards $\delta \neq 0$ and $\delta \neq 1$.

### 3. Scaling Exponents in General Third-Order ODE Representation Eq. (30) and Eq. (31) (Section 5, lines 507–520)

- **Source location**: `Fazio2019.tex` (`arXiv:2003.07730v1`), Section 5, Eq. (30) (lines 507–510)
  and Eq. (31) (lines 516–520).
- **Note**: Under the scaling group Eq. (29) ($f^* = \lambda f$, $\eta^* = \lambda^\delta \eta$,
  $\delta \notin \{0, 1\}$, $\lambda > 0$), the derivatives transform as $(f^*)' = \lambda^{1-\delta}
  f'$, $(f^*)'' = \lambda^{1-2\delta} f''$, and $(f^*)''' = \lambda^{1-3\delta} f'''$. Eqs. (30)
  and (31) print
  $$\phi(\eta, f, f', f'') = \eta^{1-3\delta} \Phi\left(\eta^{1/\delta} f, \,
    \eta^{(1-\delta)/\delta} f', \, \eta^{(1-2\delta)/\delta} f''\right),$$
  which omits division by $\delta$ in the outer prefactor $\eta^{1-3\delta}$ and inverts the signs
  of the three exponents inside $\Phi$. Under $\eta^* = \lambda^\delta \eta$ and $f^* = \lambda f$,
  the invariant combinations are $\eta^{-1/\delta} f$, $\eta^{(\delta-1)/\delta} f'$, and
  $\eta^{(2\delta-1)/\delta} f''$, and the outer prefactor matching $\lambda^{1-3\delta}$ is
  $\eta^{(1-3\delta)/\delta}$:
  $$\phi(\eta, f, f', f'') = \eta^{(1-3\delta)/\delta} \Phi\left(\eta^{-1/\delta} f, \,
    \eta^{(\delta-1)/\delta} f', \, \eta^{(2\delta-1)/\delta} f''\right).$$
  At $\delta = -1$ and $\Phi(u_0, u_1, u_2) = -\frac{1}{2} u_0 u_2$, this corrected formula
  specializes to $\eta^{-4}(-\frac{1}{2}(\eta f)(\eta^3 f'')) = -\frac{1}{2} f f''$, the Blasius
  right-hand side.
- **Counterexample**: `Papers.arxiv_2003_07730.erratum_eq_condition_counterexample` in
  `Papers/arxiv_2003_07730/SimilarityExtensions.lean` proves that at $\delta = -1$,
  $\Phi(u_0, u_1, u_2) = 1$, $\lambda = 2$, and $\eta = 1$, the printed formula
  `paperPrintedRHSFromReduced (-1) Φ` fails scaling invariance ($1/16 \neq 16$).
- **Formalized statements**: `Papers.arxiv_2003_07730.invariantRHSFromReduced_isScalingInvariant`,
  `Papers.arxiv_2003_07730.isScalingInvariantRHS_iff_exists_reduced`, and
  `Papers.arxiv_2003_07730.general_noniterative_bvp_from_ivp` establish scaling invariance,
  characterization, and non-iterative IVP-to-BVP recovery for `invariantRHSFromReduced`.

### 4. Scaling Parameter Cross-Reference for Slip-Flow Problem (Section 6.2, Eq. (44), line 677)

- **Source location**: `Fazio2019.tex` (`arXiv:2003.07730v1`), Section 6.2, Eq. (44) (lines
  673–676) and line 677.
- **Note**: Under the extended slip-flow scaling group Eq. (44) ($f^* = \lambda f$,
  $\eta^* = \lambda^{-1} \eta$, $c^* = \lambda^{-1} c$, i.e. $\delta = -1$), the first derivative
  transforms as $(f^*)' = \lambda^2 f'$. Thus recovering $f'(\infty) = 1$ from $L = (f^*)'(\infty)
  > 0$ requires $\lambda = L^{1/2}$ (matching Eq. (33) at $\delta = -1, d = 1$ and Eq. (48)). Line
  677 instead cites Eq. (16) ($\lambda = L^{-3/2}$, which applies to Töpfer's scaling Eq. (12)
  where $f^* = \lambda^{-1/3} f$, $\eta^* = \lambda^{1/3} \eta$). The numerical values in
  `Tab_Blasius_Slip.tex` follow the exact formula $\lambda = L^{1/2}$ (for example, at $c^* = 1$
  and $L = 2.440648$, $c = \lambda c^* = L^{1/2} \approx 1.562257$ and $f'(0) = L^{-1} \approx
  0.409727$).
- **Counterexample**: `Papers.arxiv_2003_07730.slip_flow_lambda_ref_counterexample` in
  `Papers/arxiv_2003_07730/SimilarityExtensions.lean` verifies at $L = 4$ that
  `toepferLambdaFromSlope 4 = 4 ^ (-3 / 2)` yields rescaled asymptotic slope $\lambda^{-2} L =
  256 \neq 1$ under Eq. (44), whereas $\lambda = 4^{1/2} = 2$ gives $\lambda^{-2} L = 1$.
- **Formalized statement**: `Papers.arxiv_2003_07730.slip_flow_noniterative_bvp_from_ivp` proves
  non-iterative IVP-to-BVP recovery for Eq. (42) under Eq. (44) with $\lambda = L^{1/2}$.

### 5. Sign and Exponent in Surface Gasification Initial Value Eq. (49) (Section 7, line 759)

- **Source location**: `Fazio2019.tex` (`arXiv:2003.07730v1`), Section 7, Eq. (49) (lines
  758–760).
- **Note**: For the surface gasification problem Eq. (45) (lines 723–732), the wall boundary
  condition is $f(0) = -s f''(0)$, the extended scaling group Eq. (46) (lines 742–745) is
  $f^* = \lambda f$, $\eta^* = \lambda^{-1} \eta$, $s^* = \lambda^{-2} s$, and the auxiliary IVP
  Eq. (47) (lines 748–750) sets $f^*(0) = -s^*$ and $(f^*)''(0) = 1$. Eq. (49) (line 759) prints
  $f(0) = \lambda^{-2} s^*$, which has the wrong sign and exponent of $\lambda$. From
  $f(0) = \lambda^{-1} f^*(0)$ and $f^*(0) = -s^*$, the exact rescaled initial value is
  $$f(0) = -\lambda^{-1} s^*,$$
  which also agrees with $-s f''(0) = -(\lambda^2 s^*)(\lambda^{-3}) = -\lambda^{-1} s^*$ and with
  the column heading $-f(0)$ in `Tab_Gas.tex`.
- **Counterexample**: `Papers.arxiv_2003_07730.erratum_eq_MICs_gas_counterexample` in
  `Papers/arxiv_2003_07730/SimilarityExtensions.lean` verifies at $s^* = 1$ and $\lambda = 2$ that
  `generalScaleInverse 2 (-1) fStar 0 = -1 / 2`, whereas `2 ^ (-2 : ℝ) * 1 = 1 / 4`.
- **Formalized statement**: `Papers.arxiv_2003_07730.surface_gasification_noniterative_bvp_from_ivp`
  proves the non-iterative IVP-to-BVP recovery with the exact relation $f(0) = -\lambda^{-1} s^*$.

## Source & Attribution

- **Title**: *The Non-Iterative Transformation Method*
- **Author(s)**: Riccardo Fazio
- **Copyright**: Copyright © 2020 Riccardo Fazio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.07730 (`arXiv:2003.07730v1`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical reductions, power-series recurrences, truncated-boundary error bounds, similarity
transformations, parameter-extended non-iterative IVP-to-BVP correspondences, and scaling
impossibility proofs from Sections 2–8 of `Fazio2019.tex` (`arXiv:2003.07730v1`) are formalized in
Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**:
  - Steady 2D boundary-layer PDE (Eq. (1)), stream-function formulation (Eqs. (2)–(3)), and
    Blasius similarity reduction (Eqs. (4)–(5), Section 2).
  - Blasius power-series recurrence, explicit coefficients $C_0, \dots, C_{11}$, index-modulo-3
    vanishing, $\lambda$-homogeneity, and Töpfer's non-iterative IVP/BVP correspondence
    (Eqs. (6)–(17), Section 3).
  - Rubel's truncated-boundary BVP (Eq. (18)), existence and uniqueness on $[0, \infty)$
    (Eq. (24)), scaling parameter $\lambda > 1$ (Eq. (23)), mean-value bound (Eq. (26)),
    first-integral tail estimate (Eq. (27)), and universal Teorema 1 error bound (Eq. (20),
    Section 4).
  - General third-order BVP scaling characterization and non-iterative IVP-to-BVP recovery
    (Eqs. (28)–(34), Section 5).
  - Na's parameter-extended scaling group (Eq. (35)), moving-wall and Sakiadis flows
    (Eqs. (36)–(40), Section 6.1), and slip-flow boundary conditions (Eqs. (41)–(44), Section 6.2).
  - Surface gasification BVP and non-iterative recovery (Eqs. (45)–(49), Section 7).
  - Falkner–Skan residual scaling identity, linear exponent system, biconditional necessity of
    $\alpha_1 = \alpha_2 = \alpha_3 = 0$ for ODE scaling invariance, and BVP scaling impossibility
    (Eqs. (50)–(52), Section 8).
- **Excluded**: Floating-point Runge–Kutta numerical tables (`Tab_PMwall.tex`,
  `Tab_Blasius_Slip.tex`, `Tab_Gas.tex`) and illustrative plots (`Blasius.eps`, `TopferB.eps`,
  `Mwall_c.eps`, `Sakiadis_Mwall*.eps`, `Blasius_Slip.eps`, `pplot_slip_c.eps`,
  `Blasius_gas_P1_c.eps`, `pplot_gas_c.eps`), which illustrate numerical experiments rather than
  analytical theorems.
- **Statement discrepancies**: Five statement discrepancies and clarified guards in
  `Fazio2019.tex` (Section 4 Eq. (18)/Teorema 1, Section 5 $\delta \neq 0$, Section 5
  Eqs. (30)–(31), Section 6.2 Eq. (16)/Eq. (44) cross-reference, and Section 7 Eq. (49)) are
  documented with compiling Lean counterexamples and repaired theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`Fazio2019.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(5)) | `Papers.arxiv_2003_07730.Defs`, `Papers.arxiv_2003_07730.BlasiusToepfer` | `IsBoundaryLayerPDESolution`, `IsStreamFunctionSolution`, `IsBlasiusBVPSolution`, `stream_function_satisfies_continuity`, `stream_function_to_pde`, `blasius_similarity_reduction` |
| Section 3 (Eqs. (6)–(17)) | `Papers.arxiv_2003_07730.Defs`, `Papers.arxiv_2003_07730.BlasiusToepfer` | `blasiusSeriesCoeff`, `blasiusSeriesCoeff_five`, `blasiusSeriesCoeff_eight`, `blasiusSeriesCoeff_eleven`, `blasiusSeriesCoeff_eq_zero_of_mod_three_ne_two`, `blasiusSeriesCoeff_scaling`, `toepfer_forward_ivp_of_bvp`, `toepfer_bvp_of_auxiliary_ivp` |
| Section 4 (Eqs. (18)–(27), Teorema 1) | `Papers.arxiv_2003_07730.Defs`, `Papers.arxiv_2003_07730.RubelError` | `IsRubelTruncatedBVPSolution`, `blasius_ivp_unique`, `exists_rubel_scaling_param`, `rubel_scaling_param_gt_one`, `rubel_truncated_bvp_eq_scaled`, `exists_unique_rubel_truncated_bvp_solution`, `rubel_error_le_mul_sq_sub_one`, `rubel_tail_bound`, `rubel_error_estimate`, `rubel_error_estimate_rubel_norm`, `rubel_error_estimate_blasius_norm`, `erratum_p7_ode_mismatch_counterexample` |
| Section 5 (Eqs. (28)–(34)) | `Papers.arxiv_2003_07730.Defs`, `Papers.arxiv_2003_07730.SimilarityExtensions` | `IsGeneralThirdOrderBVPSolution`, `IsScalingInvariantRHS`, `invariantRHSFromReduced`, `general_bc_scaling_invariance`, `general_bc_scaling_invariance_delta_zero_counterexample`, `isScalingInvariantRHS_iff_exists_reduced`, `general_noniterative_bvp_from_ivp`, `erratum_eq_condition_counterexample` |
| Section 6 (Eqs. (35)–(44)) | `Papers.arxiv_2003_07730.Defs`, `Papers.arxiv_2003_07730.SimilarityExtensions` | `naScaledParams`, `na_boundary_condition_invariance`, `moving_wall_noniterative_bvp_from_ivp`, `sakiadis_case_of_zero_asymptotic_slope`, `slip_flow_noniterative_bvp_from_ivp`, `slip_flow_lambda_ref_counterexample` |
| Section 7 (Eqs. (45)–(49)) | `Papers.arxiv_2003_07730.Defs`, `Papers.arxiv_2003_07730.SimilarityExtensions` | `IsSurfaceGasificationBVPSolution`, `IsSurfaceGasificationAuxiliaryIVPSolution`, `surface_gasification_noniterative_bvp_from_ivp`, `erratum_eq_MICs_gas_counterexample` |
| Section 8 (Eqs. (50)–(52)) | `Papers.arxiv_2003_07730.Defs`, `Papers.arxiv_2003_07730.SimilarityExtensions` | `IsFalknerSkanODE`, `IsFalknerSkanBVPSolution`, `IsFalknerSkanExponentInvariant`, `falkner_skan_residual_scaling`, `falkner_skan_exponent_system_unique_zero`, `falkner_skan_ode_scaling_invariance`, `falkner_skan_ode_scaling_invariance_iff_zero`, `falkner_skan_bvp_no_nontrivial_scaling` |
