# Nonlinear Tikhonov Regularization in Hilbert Scales with Oversmoothing Penalty

Formalization in Lean 4 of:

> Bernd Hofmann, Christopher Hofmann, Peter Mathé, and Robert Plato,
> *Nonlinear Tikhonov regularization in Hilbert scales with oversmoothing penalty: inspecting
> balancing principles*,
> `arXiv:2012.11216v1` (`v1`, 2020-12-21), DOI `10.1201/9781003050575-4`
> (compiled LaTeX source in `hhmp.tex`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Nonlinear Tikhonov regularization in Hilbert scales with oversmoothing penalty: inspecting balancing principles*
- **Author(s)**: Bernd Hofmann, Christopher Hofmann, Peter Mathé, Robert Plato
- **Copyright**: Copyright © 2020 Bernd Hofmann, Christopher Hofmann, Peter Mathé, Robert Plato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11216 (`arXiv:2012.11216v1`); DOI: https://doi.org/10.1201/9781003050575-4; Published (`math.NA`, DOI `10.1201/9781003050575-4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, constructions, lemmas, propositions, theorems, corollaries,
and analytical examples in Sections 1, 2, 3, and 4.1 of `hhmp.tex`
(`arXiv:2012.11216v1`), together with the theoretical specification of the modified balancing
principle and benchmark targets in Section 4.2, are formalized unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or
imported megatheorems. All declarations live strictly inside `namespace Papers.arxiv_2012_11216`.

- **Scope notes**:
  - In Section 4.1, the fractional Hilbert scale spaces $X_p = \mathcal{R}((J^* J)^{p/2})$ ($0 < p \le 1$)
    are formalized via the spectral continuous functional calculus of $J^* J$ (`scaleSubmodule` /
    `scaleSubmodule_volterraB_eq_range_rpow`) rather than Gorenflo–Yamamoto's fractional Sobolev
    interpolation identification $H^p(0, 1)$ (, Lemma 8 of Gorenflo–Yamamoto
    1999); for $p = 1$, $X_1 = \mathcal{D}(B) = \mathcal{R}(J^*)$ with the boundary condition
    $x(1) = 0$ is proved directly (`volterraB_domain_eq_range_adjoint`,
    `exists_ae_eq_integral_to_one_of_mem_volterraB_domain`), and the exact scale memberships
    $x^\dagger \equiv 1 \in X_p \iff p < 1/2$ and $\hat{x}^\dagger(t) = -(t - 1/2)^2 + 1/4 \in X_p$
    ($0 < p < 3/2$) are proved explicitly via the cosine eigenbasis of $J^* J$.
  - In Section 4.2, the MATLAB `fmincon` discretization experiments, regression fits, Table 1, and
    Figures 1–3 are empirical numerical visualizations rather than mathematical theorems; the
    modified balancing rule $H_\delta^{\mathrm{mod}}$ and its
    exact equivalence with the first balancing principle (`balancingParamMod_eq_balancingParamFirst`,
    `expGrowth_balancingParamMod_holder_isBigO`) are formalized rigorously.

## Module Overview

Entry point: `Papers.arxiv_2012_11216` (`Papers/arxiv_2012_11216.lean`).

| Module | Paper Section | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2012_11216/IndexFunction.lean` | Sections 2.1–2.2, 3.2 | Index functions (`IsIndexFunction`, `IsSublinearIndexFunction`), concave sufficiency (`of_concaveOn`), Mathé–Pereverzev qualification (`qualification_rpow_mul_bound`), `noiseLambda`, `powerIndex` (Ex. 1), `logIndex` (Ex. 2). |
| `Papers/arxiv_2012_11216/HilbertScale.lean` | Section 1.1 | Strictly positive self-adjoint generators `IsHilbertScaleGenerator`, unboundedness characterization, bounded inverse `invCLM`, fractional powers `invPow`, scale spaces `scaleSubmodule` / `scaleNorm`, and interpolation inequality. |
| `Papers/arxiv_2012_11216/TikhonovFunctional.lean` | Sections 1.2–1.3 | Weak sequential continuity, `tikhonovValue` / `tikhonovEReal`, oversmoothing value `⊤` (`\infty`), Tonelli existence of minimizers (`exists_isTikhonovMinimizer`), and two-sided condition `ObeysTwoSidedCondition`. |
| `Papers/arxiv_2012_11216/ProximalAuxiliary.lean` | Sections 1.3, 2.1 | Auxiliary operator `G = B^{-(2a+2)}`, resolvent, unique proximal auxiliary minimizer `auxElement`, spectral operator `spectralIndexOp`, and `ℓ²(ℕ, ℝ)` non-vacuity witness. |
| `Papers/arxiv_2012_11216/ErrorDecomposition.lean` | Section 2.2 | Qualification bound , Theorem 1, Example 1, Example 2, and Example 3 bias decomposition & convergence without smoothness. |
| `Papers/arxiv_2012_11216/QuasiOptimality.lean` | Sections 3–3.2 | `worstCaseError`, `IsConvergentParameterChoice`, `IsUniformlyConvergentOnClass`, `IsQuasiOptimal` (Def. 2), Prop. 1 (`quasiOptimal_rate_guarantee`, `quasiOptimal_tendsto_zero`), Lemma 1 (`oracle_bound_of_two_sided`), `geomGrid`, `oracleSet`. |
| `Papers/arxiv_2012_11216/BalancingSets.lean` | Section 3.2 | Three balancing sets/rules (`balancingParamFirst`/`Std`/`Third`), `Ĥ_δ ⊆ H_δ ∩ H̃_δ`, Lemma 2, and preparation step estimates. |
| `Papers/arxiv_2012_11216/BalancingPrinciples.lean` | Sections 3.2–3.3 | Corollary 1 (`balancingParam*_le_oracleInfOn`), Theorem 2, and Remark 3 for all three balancing variants. |
| `Papers/arxiv_2012_11216/BalancingConstants.lean` | Section 3.3 | Proposition 2, optimal parameter constants (`τ_{L,opt}=3`, `c_{2,opt}=16`, `2(2q^\varkappa+1) \to 6`, `τ_L=4 \implies 6q^\varkappa`), and Remark 4 balancing-point equivalence. |
| `Papers/arxiv_2012_11216/ExponentialOperator.lean` | Section 4.1 | `UnitL2 = L²(0, 1)`, Volterra operator `volterraJ` (compact, injective, adjoint), forward map `expGrowthF` (injective, weakly sequentially continuous, Fréchet differentiable), and Lemma 3. |
| `Papers/arxiv_2012_11216/ExponentialIllPosed.lean` | Section 4.1 | Local two-sided `J`-bounds, Prop. 4, Remark 5 (missing local `L²` and global `X_{-1}` lower bounds), and Prop. 5 preimage explosion. |
| `Papers/arxiv_2012_11216/ExponentialScale.lean` | Sections 4.1–4.2 | Generator `volterraB = (J^*J)^{-1/2}`, `X_1 = \mathcal{R}(J^*)` with `x(1)=0`, Prop. 3, cosine eigenbasis, `constOne` vs. `parabolicTarget` scale regularity, and `balancingParamMod`. |
| `Papers/arxiv_2012_11216/OversmoothingBalancing.lean` | Section 3.4 & Section 4 | Corollary 2 Hölder/logarithmic rates and source-free convergence for all three balancing principles, interval-containment rate transfer, and end-to-end exponential-growth instantiations. |

## Source Correspondence

| Compiled Source Item (`hhmp.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1.1 (, lines 221–235) | `IsUnboundedLinearPMap`, `IsHilbertScaleGenerator`, `IsHilbertScaleGenerator.invCLM`, `invLinearPMap`, `IsHilbertScaleGenerator.invPow`, `IsHilbertScaleGenerator.scaleSubmodule`, `IsHilbertScaleGenerator.scaleNorm`, `IsHilbertScaleGenerator.norm_le_scaleNorm_neg_rpow_mul_norm_apply_rpow` |
| Section 1.2 (, , lines 239–266) | `IsWeakSeqContinuousOn`, `tikhonovValue`, `tikhonovEReal`, `tikhonovEReal_eq_top_of_not_mem_domain`, `IsTikhonovMinimizer`, `exists_isTikhonovMinimizer`, `exists_mem_domain_and_isTikhonovMinimizer` |
| Section 1.3 (, , lines 281–303) | `ObeysTwoSidedCondition`, `IsHilbertScaleGenerator.auxOperatorG`, `IsHilbertScaleGenerator.auxElement`, `auxFunctionalValue`, `auxFunctionalValue_eq_add_sq`, `existsUnique_isMin_auxFunctionalValue` |
| Section 2.1, Def. 1 (, , lines 376–389) | `IsIndexFunction`, `IsSublinearIndexFunction`, `IsHilbertScaleGenerator.spectralIndexOp` |
| Section 2.2, Theorem 1 (, , , lines 396–459) | `oversmoothingK2`, `oversmoothingLambda`, `IsHilbertScaleGenerator.rpow_auxOperatorG_auxResolvent_bound`, `tikhonov_oversmoothing_error_estimate` |
| Section 2.2, Example 1 (, , , lines 468–487) | `powerIndex`, `isSublinearIndexFunction_powerIndex_oversmoothing`, `IsHilbertScaleGenerator.spectralIndexOp_powerIndex`, `tikhonov_oversmoothing_holder_error_estimate`, `tikhonov_apriori_holder_rate`, `tikhonov_apriori_holder_isBigO` |
| Section 2.2, Example 2 (, , lines 491–506) | `logIndex`, `isSublinearIndexFunction_logIndex_rpow`, `tikhonov_oversmoothing_log_error_estimate`, `tikhonov_apriori_log_isBigO` |
| Section 2.2, Example 3 (, lines 511–533) | `IsSublinearIndexFunction.of_concaveOn`, `tikhonov_oversmoothing_concave_source_error_estimate`, `exists_tikhonov_oversmoothing_index_bound`, `isConvergentParameterChoice_tikhonov_oversmoothing_of_no_smoothness`, `tendsto_tikhonov_oversmoothing_zero_of_no_smoothness` |
| Section 3 intro (lines 553–570) | `worstCaseError`, `IsConvergentParameterChoice`, `IsUniformlyConvergentOnClass` |
| Section 3.1, Def. 2 (, lines 630–647) & Prop. 1 (, lines 655–681) | `oracleInf`, `oracleInfOn`, `IsQuasiOptimal`, `quasiOptimal_rate_guarantee`, `quasiOptimal_tendsto_zero` |
| Section 3.2, Lemma 1 (, lines 719–771) | `oracle_bound_of_two_sided` |
| Section 3.2 setup (, , , , , , , , lines 774–929) | `geomGrid`, `exists_geomGrid_bounds`, `oracleSet`, `oracleSet_max'_oracle_bound`, `balancingSetFirst`, `balancingSetStd`, `balancingSetThird`, `balancingParamFirst`, `balancingParamStd`, `balancingParamThird`, `balancingSetThird_subset_balancingSetFirst`, `balancingSetThird_subset_balancingSetStd` |
| Section 3.2, Lemma 2 (, lines 969–1017) | `oracleSet_subset_balancingSetThird`, `oracleSet_subset_balancingSetFirst`, `oracleSet_subset_balancingSetStd` |
| Section 3.2, Theorem 2 (, , lines 1028–1206) & Remark 3 (, lines 1224–1233) | `balancingParamFirst_error_le`, `balancingParamStd_error_le`, `balancingParamThird_error_le`, `balancingFirst_le_oracleInf`, `balancingStd_le_oracleInf`, `balancingThird_le_oracleInf`, `isQuasiOptimal_balancingParamFirst`, `isQuasiOptimal_balancingParamStd`, `isQuasiOptimal_balancingParamThird` |
| Section 3.3, Corollary 1 (, lines 1310–1365) | `balancingParamFirst_le_oracleInfOn`, `balancingParamStd_le_oracleInfOn`, `balancingParamThird_le_oracleInfOn` |
| Section 3.3, Proposition 2 (, lines 1380–1501) & Remark 4 (, lines 1505–1532) | `exists_small_noise_balancingFirst_bounds`, `exists_small_noise_balancingStd_bounds`, `exists_small_noise_balancingThird_bounds`, `first_balancing_optimal_choice`, `std_balancing_error_const_at_one`, `tendsto_std_balancing_opt_const_six`, `std_balancing_lepskii_four`, `exists_balance_point`, `isQuasiOptimal_noiseLambda_iff_forall_balance_point`, `balancingParamFirst_le_balance_point`, `balancingParamStd_le_balance_point`, `balancingParamThird_le_balance_point` |
| Section 3.4, Corollary 2 (, lines 1535–1590) | `oversmoothing_balancingFirst_quasiOptimal`, `oversmoothing_balancingStd_quasiOptimal`, `oversmoothing_balancingThird_quasiOptimal`, `oversmoothing_balancingFirst_holder_rate`, `oversmoothing_balancingStd_holder_rate`, `oversmoothing_balancingThird_holder_rate`, `oversmoothing_balancingFirst_log_rate`, `oversmoothing_balancingStd_log_rate`, `oversmoothing_balancingThird_log_rate`, `oversmoothing_balancingFirst_no_smoothness_convergent`, `oversmoothing_balancingStd_no_smoothness_convergent`, `oversmoothing_balancingThird_no_smoothness_convergent`, `oversmoothing_balancingFirst_holder_isBigO_of_mem_Icc`, `oversmoothing_balancingFirst_log_isBigO_of_mem_Icc` |
| Section 4.1 (, , , , , lines 1612–1652) | `UnitL2`, `volterraJ`, `isCompactOperator_volterraJ`, `expGrowthF`, `expGrowthF_injective`, `tendsto_toWeakSpace_expGrowthF_of_tendsto_toWeakSpace`, `expGrowthDeriv`, `hasFDerivAt_expGrowthF`, `isCompactOperator_fderiv_expGrowthF` |
| Section 4.1, Lemma 3 (, , , , lines 1662–1701) | `abs_exp_sub_one_sub_le`, `expGrowthF_tangential_cone`, `expGrowthF_left_tcc`, `expGrowthF_right_tcc` |
| Section 4.1 (, lines 1704–1753) & Proposition 3 (, lines 1755–1766) | `volterraNormalOp`, `volterraSqrtJJ`, `volterraB`, `isHilbertScaleGenerator_volterraB`, `volterraB_domain_eq_range_adjoint`, `scaleNorm_neg_one_volterraB`, `obeysTwoSidedCondition_expGrowthF` |
| Section 4.1, Proposition 4 (, lines 1770–1791) & Remark 5 (lines 1798–1832) | `IsLocallyIllPosedAt`, `IsStablySolvableAt`, `isLocallyIllPosedAt_expGrowthF`, `not_isStablySolvableAt_expGrowthF`, `not_exists_local_lower_bound_expGrowthF`, `scaleNorm_neg_one_le_norm_expGrowthF_sub`, `not_exists_global_scaleNorm_neg_one_lower_bound_expGrowthF` |
| Section 4.1, Proposition 5 (, , , lines 1837–1864) | `constOne`, `etasinPerturbation`, `norm_expGrowthF_etasinPerturbation_sub_le`, `tendsto_norm_etasinPerturbation_atTop`, `not_isBounded_preimage_closedBall_constOne` |
| Section 4.2 (, lines 1866–1908, 2067–2076) | `cosHalfBasisSeq`, `constOne_mem_scaleSubmodule_of_lt_half`, `constOne_notMem_scaleSubmodule_of_half_le`, `parabolicTarget_mem_volterraB_domain`, `parabolicTarget_mem_scaleSubmodule_of_lt_three_halves`, `balancingSetMod`, `balancingParamMod`, `balancingParamMod_eq_balancingParamFirst`, `expGrowth_halfConstOne_balancing_pipeline`, `expGrowth_constOne_balancing_pipeline`, `expGrowth_balancingParamMod_holder_isBigO` |
