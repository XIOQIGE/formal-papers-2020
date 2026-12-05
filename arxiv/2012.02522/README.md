# Accelerating Inexact Successive Quadratic Approximation for Regularized Optimization Through Manifold Identification — Lean 4 Formalization

## Source & Attribution

- **Title**: *Accelerating Inexact Successive Quadratic Approximation for Regularized Optimization Through Manifold Identification*
- **Author(s)**: Ching-pei Lee
- **Copyright**: Copyright © 2020 Ching-pei Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02522 (`arXiv:2012.02522v5`); DOI: https://doi.org/10.1007/s10107-022-01916-2; *Mathematical Programming*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article (`arXiv:2012.02522v5`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the composite regularized optimization theory of Ching-pei Lee (`arXiv:2012.02522v5`, `vmmanifold-arxiv.tex`) in Lean 4 (`v4.36.0`, `module` system) on top of `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2012_02522`:

- **Section 1 & Examples**: composite objective `F = f + Ψ` (`Ψ ∈ Γ₀`), variable-metric proximal subproblems `Q_H(p; x)`, Armijo line search, `ℓ₁`-regularized logistic regression (`LogisticRegressionExample.lean`), and Example 1 (`Examples.lean`).
- **Section 2–3 (Manifold Identification)**: proximal-gradient mapping bounds (`eq:PG`, `eq:EB`), Lemmas 1–2 (`lemma_identify0`, `lemma_identify`), Theorems 1–2 (`thm_identify1`, `thm_identify2`), and inexact subproblem-solver verifications (`p̄_τ`, inner PG, inner APG, and outer PG).
- **Section 3.3 (Global Convergence of ISQA)**: Theorem 4 across all three sharpness regimes (`thm_rate_part1`, `thm_rate_part2`, repaired `thm_rate_part3`), Lemma 6 (`lemma_p`), and Theorem 3 (`thm_iterate`, strong convergence in arbitrary real Hilbert spaces).
- **Section 4.1 (Two-Stage Algorithm ISQA+)**: Lemma 3 (`lemma_Hbound_variant1`, `lemma_Hbound_variant2` via `Nat.ceil`) and Theorem 5 (`thm_rate2_part1`, `thm_rate2_part2`, `thm_rate2_part3`).
- **Section 4.2 (Stage-2 Manifold Newton)**: active-manifold stationarity (`manifoldGrad_eq_zero_of_stationary`), local convexity and gradient lower bounds (`convexOn_of_isGeneralizedHessianPSD`, `convexOn_of_hessian_psd`, `norm_grad_ge_of_sharpness`), the quadratic Taylor / locally Lipschitz Hessian bridge (`exists_hessian_quad_approx_of_lipschitzOnWith`, `exists_lipschitzOnWith_of_hessian_quad_approx`, `clarkeJacobian_eq_singleton_of_hessian_quad_approx`), Lemma 4 (`tssn_step_error_bound`, `tssn_step_norm_bound`, `tssn_step_error_bound_of_hessian_quad_approx`), Lemma 5 (`lemma_yt_part1`, `lemma_yt_part2`), local bi-Lipschitz immersion (`eq:equiv`), Stage-2 PG bounds and identification (`norm_pgStep_sub_le`, `eventually_pgStep_mem_manifold`), Stage-2 iterate predicates (`IsLocalParam`, `IsStage2Step`, `IsStage2Iterates` — where the `y = yStar` branch in `IsStage2Step` captures stationary points at which `g^t = 0` so Algorithm 3 takes `q = 0` or exits with `x^{t+1} = x^*`), Theorem 6 (`thm_super_part1`, `thm_super_part2`), and Remark 1 (`pcg_newton_exact_in_dim_steps`).
- **Scope Disclosure**: Every theorem, lemma, definition, example, and Remark 1 in `vmmanifold-arxiv.tex` (`arXiv:2012.02522v5`) is formalized under standard Lean axioms, together with genuine-carrier counterexamples and sharp repairs for four minor algebraic/boundary discrepancies noted below.
- **Figures**: The sole figure environment (, `vmmanifold-arxiv.tex:2279-2322`) consists of empirical runtime benchmark plots for LIBSVM datasets; no mathematical definitions or theorems depend on it.

## Formalization Notes

1. **Example 1 (`ex:conv`, `eq:subnorm`, `vmmanifold-arxiv.tex:236-265`)**:
   When `H_t = 2I` (the true Hessian of `f`), `p^{t*} = x̂ - x^t` (`ex1_conv_twoId`). Under `H_t = I` as written in the example text, `p^{t*} = (-2a_t, -a_t) ≠ x̂ - x^t` for all `a_t ∈ (0, 8/5]`, and along `x^t = (2 + a_t, a_t)` with `p^t = x^{t+1} - x^t` the subdifferential `∂_p Q_I(p^t; x^t)` is `{(a_t + a_{t+1}, a_t + a_{t+1} + 2/5)}`, whose norm converges to `2/5 ≠ 1` (`counterexample_ex1_subproblem_minimizer_ne`, `counterexample_ex1_subdiff_norm_tendsto_two_fifths`). Both `H_t = 2I` and `H_t = I` trajectories converge to `x̂ = (2, 0)` (`ex1_conv_twoId`, `ex1_conv_id`).
2. **Right-Hand Inequality of `eq:PG` (`vmmanifold-arxiv.tex:631-635`)**:
   Because `τ ≤ 1 / M` implies `M / 2 ≤ 1 / (2 τ)` rather than `1 / (2 M) ≤ 1 / (2 τ)` when `M < 1`, the printed factor `m / M` fails for `H = (1/4) I`, `τ = 4` (`counterexample_eq12_gradMapping`). We formalize the sharp inequality `m M G^τ_H(p; x)² ≤ 2 m (Q_H(p; x) - Q_H*(x))` for all `M > 0` (`mul_gradMappingNorm_sq_le_two_mul`) and recover `m / M` whenever `M ≥ 1` (`div_mul_gradMappingNorm_sq_le_two_mul_of_one_le`).
3. **Theorem 4, Part 3 (`thm:rate`, `eq:sublinear`, `vmmanifold-arxiv.tex:1283-1296`)**:
   In `arXiv:2012.02522v5`, `eq:sublinear` already anchors at `t₀`, `δ_{t₀}`, and `∑_{i=t₀}^{t-1} α_i`, but omits the descent constant `c₀ = (1 - η) γ ζ² / (2 M)`, divides `δ_t` by `δ_{t₀}` on the left instead of scaling the `t₀`-anchored denominator by `δ_{t₀}^{1 - 2θ}`, and states the `1 +`-free unanchored bound for all `t ≥ t₀` (where the sum vanishes at `t = t₀`). On `ℝ` with `θ = 0`, `H_t = I`, `η = 0`, `α_t = 1`, the printed inequality fails at `t = 2 > t₀ = 0` (`counterexample_thm4_part3`). We prove the sharp anchored bound `δ_t ≤ δ_{t₀} (1 + (1 - 2θ) c₀ δ_{t₀}^{1 - 2θ} ∑_{i=t₀}^{t-1} α_i)^{-1/(1-2θ)}` for `t ≥ t₀` and unanchored bound with `c₀` and `((t - t₀ : ℕ) : ℝ)` for `t > t₀` (`thm_rate_part3`).
4. **Lemma 3 (`lemma:Hbound`, `vmmanifold-arxiv.tex:1589-1621`)**:
   When `L < β m` (`eq:enlarge1`) or `L < β²` (`eq:enlarge2`), the printed real ceilings `⌈log_{β⁻¹}(L / m)⌉` and `1 + ⌈log_{β⁻¹}(L)⌉` are strictly negative (`counterexample_lemma3_variant1_neg_ceil`, `counterexample_lemma3_variant2_neg_ceil`). Using `Nat.ceil` (`max 0 ...`) gives the exact non-negative round upper bounds (`lemma_Hbound_variant1`, `lemma_Hbound_variant2`).

## Module Architecture

- `Papers/arxiv_2012_02522.lean` — Top-level umbrella re-exporting all 17 modules.
- `Papers/arxiv_2012_02522/Defs.lean` — Composite objectives, `Γ₀`, variable-metric proximal maps, `Q_H`, `gradMappingNorm`, `unitProxStep`.
- `Papers/arxiv_2012_02522/CompositeProperties.lean` — `Γ₀` calculus, solution-set convexity/closedness, Armijo and sharpness predicates.
- `Papers/arxiv_2012_02522/SubproblemMinimization.lean` — Optimality conditions and uniqueness of `quadApproxMinimizer`.
- `Papers/arxiv_2012_02522/SubproblemBounds.lean` — Strong convexity of `Q_H`, repaired `eq:PG`, Drusvyatskiy–Lewis Cor. 3.6, `eq:EB`.
- `Papers/arxiv_2012_02522/DescentBounds.lean` — Local minimizer bounds, Armijo lower bounds, Lee–Wright Lemmas 5 & 7, sharpness distance bounds.
- `Papers/arxiv_2012_02522/DescentRecurrence.lean` — Abstract convergence recurrences for `θ ∈ (1/2, 1]`, `θ = 1/2`, and `θ ∈ [0, 1/2)`.
- `Papers/arxiv_2012_02522/IdentificationCriteria.lean` — Nondegeneracy and Lemmas 1–2 (`lemma_identify0`, `lemma_identify`).
- `Papers/arxiv_2012_02522/ManifoldIdentification.lean` — Theorems 1–2 (`thm_identify1`, `thm_identify2`).
- `Papers/arxiv_2012_02522/SubproblemSolvers.lean` — Armijo summability and solver verifications (`p̄_τ`, PG, APG, outer PG).
- `Papers/arxiv_2012_02522/GlobalConvergence.lean` — Theorem 4 (`thm_rate_part1/2/3`), Lemma 6 (`lemma_p`), Theorem 3 (`thm_iterate`).
- `Papers/arxiv_2012_02522/TwoStageConvergence.lean` — Lemma 3 (`lemma_Hbound_variant1/2`) and Theorem 5 (`thm_rate2_part1/2/3`).
- `Papers/arxiv_2012_02522/TSSNBounds.lean` — Stage-2 Newton bounds, stationarity, convexity, sharpness gradient bound, quadratic Hessian approximation bridge (`eq:semismoothp`), Lemma 4 (`lemma:qt`), and Lemma 5 (`lemma:yt`).
- `Papers/arxiv_2012_02522/SuperlinearConvergence.lean` — Local immersion equivalence (`eq:equiv`), Stage-2 PG bounds/identification, `IsLocalParam`, `IsStage2Step`, `IsStage2Iterates`, Theorem 6 (`thm_super_part1/2`), and Remark 1.
- `Papers/arxiv_2012_02522/LogisticRegressionExample.lean` — `ℓ₁` partial smoothness and convex `L`-smooth logistic regression on `ℝ^d`.
- `Papers/arxiv_2012_02522/Examples.lean` — Example 1 (`H_t = 2I` and `H_t = I`).
- `Papers/arxiv_2012_02522/NonVacuity.lean` — Joint non-vacuity witnesses on Euclidean carriers for Theorems 1–6, Lemmas 4–5, Stage 2, and Remark 1.
- `Papers/arxiv_2012_02522/SourceCounterexamples.lean` — Counterexamples to minor printed discrepancies (Example 1, `eq:PG`, Theorem 4 Part 3, Lemma 3).

## Correspondence Table

| Paper Item | Location (`vmmanifold-arxiv.tex`) | Lean Declaration(s) | Status |
|---|---|---|---|
| Problem `(1)`, `Γ₀`, subproblem `Q_H` | Sec. 1–2, `eq:f`–`eq:Qdef`, L168–193 | `IsGammaZero`, `quadApprox`, `quadApproxMinimizer` (`Defs.lean`) | Formalized |
| Example 1 | `ex:conv`, `eq:subnorm`, L236–265 | `ex1_conv_twoId`, `ex1_conv_id` (`Examples.lean`), `counterexample_ex1_*` (`SourceCounterexamples.lean`) | Formalized + note |
| `eq:PG` & `eq:EB` | `eq:PG`, `eq:EB`, L631–640 | `two_mul_quadApproxReal_sub_minVal_le_norm_sq`, `mul_gradMappingNorm_sq_le_two_mul`, `gradMappingNorm_sq_ge_of_proxGradPoint` (`SubproblemBounds.lean`) | Repaired `eq:PG` |
| Lemma 1 | `lemma:identify0`, L694–714 | `lemma_identify0` (`IdentificationCriteria.lean`) | Formalized |
| Lemma 2 | `lemma:identify`, L753–764 | `lemma_identify` (`IdentificationCriteria.lean`) | Formalized |
| Theorem 1 | `thm:identify1`, L788–800 | `thm_identify1` (`ManifoldIdentification.lean`) | Formalized |
| Theorem 2 | `thm:identify2`, L913–939 | `thm_identify2`, `proxGradPoint_satisfies_identify2_hyp`, `pg_inner_*`, `apg_inner_*` (`ManifoldIdentification.lean`, `SubproblemSolvers.lean`) | Formalized |
| Theorem 3 | `thm:iterate`, L1221–1232 | `thm_iterate` (`GlobalConvergence.lean`) | Formalized |
| Theorem 4 | `thm:rate`, `eq:sublinear`, L1244–1299 | `thm_rate_part1`, `thm_rate_part2`, `thm_rate_part3` (`GlobalConvergence.lean`) | Repaired Part 3 |
| Lemma 6 | `lemma:p`, L2446–2464 | `lemma_p` (`GlobalConvergence.lean`) | Formalized |
| Lemma 3 | `lemma:Hbound`, L1589–1621 | `lemma_Hbound_variant1`, `lemma_Hbound_variant2` (`TwoStageConvergence.lean`) | Repaired bounds |
| Theorem 5 | `thm:rate2`, L1629–1696 | `nonMOIndex_le_two_mul`, `thm_rate2_part1`, `thm_rate2_part2`, `thm_rate2_part3` (`TwoStageConvergence.lean`) | Formalized |
| Lemma 4 | `lemma:qt`, L1763–1778 | `tssn_step_error_bound`, `tssn_step_norm_bound`, `tssn_step_error_bound_of_hessian_quad_approx` (`TSSNBounds.lean`) | Formalized |
| Lemma 5 | `lemma:yt`, L1811–1836 | `lemma_yt_part1`, `lemma_yt_part2` (`TSSNBounds.lean`) | Formalized |
| Theorem 6 | `thm:super`, L1920–1945 | `thm_super_part1`, `thm_super_part2` (`SuperlinearConvergence.lean`) | Formalized |
| Remark 1 | Remark 1, L2044–2056 | `pcg_newton_exact_in_dim_steps` (`SuperlinearConvergence.lean`) | Formalized |
| `ℓ₁`-Logistic Regression | Sec. 5, `eq:l1lr`, L2111–2115 | `isEmbeddedPartlySmoothAt_l1NormReg`, `convexOn_logisticLoss`, `hasLipschitzGrad_logisticLoss` (`LogisticRegressionExample.lean`) | Formalized |
| Joint Non-Vacuity | Standing + local hyps (Thms. 1–6, Lems. 4–5, Stage 2, Rem. 1) | `nonvacuity_thm_*`, `nonvacuity_lemma4_and_stage2`, `nonvacuity_lemma5_and_thm_super` (`NonVacuity.lean`) | Formalized |
