# Continuation Newton Methods with the Residual Trust-Region Time-Stepping Scheme for Nonlinear Equations

Lean 4 formalization of the definitions, algorithm, and convergence theory in Xin-long Luo, Hang Xiao, and Jia-hui Lv, *Continuation Newton methods with the residual trust-region time-stepping scheme for nonlinear equations* (`arXiv:2006.02634`).

## Source & Attribution

- **Title**: *Continuation Newton methods with the residual trust-region time-stepping scheme for nonlinear equations*
- **Author(s)**: Xin-long Luo, Hang Xiao, Jia-hui Lv
- **Copyright**: Copyright © 2020 Xin-long Luo, Hang Xiao, Jia-hui Lv (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.02634 (`arXiv:2006.02634`); arXiv math.NA (2020; updated 2021-03-26)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All theorems, lemmas, properties, examples, and algorithmic invariants in Sections 1–3 of `ptctrnle.tex` are formalized and proven unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 4 reports empirical MATLAB/Fortran benchmark timings and iteration counts across 26 numerical test problems rather than mathematical theorems, and lies outside the mathematical scope of this formalization.

## Module Map

- `Papers/arxiv_2006_02634/Defs.lean`: continuous Newton flow (`IsContinuousNewtonFlow`, `IsContinuousNewtonFlowOn`), linear conservation invariant (`HasLinearConservationLaw`, `orthogonalComplementLine`), regularization switching rule (`regParam`), residual trust-region ratio and adaptive time-step update (`trustRegionRatio`, `updateStepSize`, `TrustRegionSchedule`, `defaultSchedule`), regularized continuation Newton linear system (`shiftedNegJacobian`, `regNewtonStepP`, `regNewtonStep`), and Algorithm CNMTr state transitions (`ContinuationIterate`, `cnmtrInit`, `cnmtrStep`, `cnmtrSeq`, `cnmtrBoundedRun`).
- `Papers/arxiv_2006_02634/FlowAndConservation.lean`: ill-conditioned gradient-stop example (Section 1, eq. (5)), exponential residual decay, limit-point zero property, and absence of finite-time convergence for the continuous Newton flow (Property 1), linear test flow (eqs. (12)–(13)), linear conservation laws and Jacobian singularity (eqs. (17)–(19)), invariance of `⟪c, x_k⟫` along Algorithm CNMTr (eq. (24)), and second-order Taylor remainder bounds (eqs. (37), (71)).
- `Papers/arxiv_2006_02634/NonsingularConvergence.lean`: predicted reduction lower bound (Lemma 1), uniform positive time-step lower bound (Lemma 2), global residual convergence (Theorem 1), and local invariance, linear contraction, `Δt_k → ∞`, and local Q-superlinear convergence (Theorem 2) in the uniformly nonsingular Jacobian regime.
- `Papers/arxiv_2006_02634/SingularConvergence.lean`: one-sided Lipschitz condition on `S_c = {y | ⟪c, y⟫ = 0}` (`HasOneSidedLipschitzOnSubspace`, eq. (60)), invertibility of `μ I - J(x)` and step orthogonality `⟪c, s_k⟫ = 0` (Property 2), predicted reduction lower bound (Lemma 3), uniform positive time-step lower bound (Lemma 4), global residual convergence (Theorem 3), and local linear and Q-superlinear convergence to a cluster point `x*` (Theorem 4) in the singular Jacobian regime.

## Summary of Formalized Results

| Paper Item (`ptctrnle.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Ill-conditioned gradient-stop example (Section 1, eq. (5)) | `illConditioned_gradient_stop_example` |
| Continuous Newton flow (Section 1, eq. (7); Section 2.1, eq. (9)) | `IsContinuousNewtonFlow`, `IsContinuousNewtonFlowOn` |
| Property 1 (Section 2.1, eqs. (10)–(11)) | `continuousNewtonFlow_hasDerivAt_exp_smul_F`, `continuousNewtonFlow_F_eq`, `continuousNewtonFlow_F_eq_zero_init`, `continuousNewtonFlow_tendsto_zero`, `continuousNewtonFlow_limit_point_eq_zero`, `continuousNewtonFlow_no_finite_time_convergence` |
| Linear test equation (Section 2.1, eqs. (12)–(13)) | `linear_continuousNewtonFlow_sol` |
| Linear conservation law & invariance (Section 2.2, eqs. (17)–(19), (24)) | `HasLinearConservationLaw`, `hasLinearConservationLaw_fderiv`, `hasLinearConservationLaw_not_surjective`, `ode_preserves_linearConservationLaw`, `regNewtonStep_orthogonal`, `cnmtrStep_preserves_linearConservationLaw`, `cnmtrSeq_preserves_linearConservationLaw` |
| Regularized CNMTr step & adaptive time-stepping (Section 2.2, eqs. (20)–(23); Section 2.3, eqs. (25)–(26), Algorithm 1) | `regParam`, `trustRegionRatio`, `updateStepSize`, `TrustRegionSchedule`, `defaultSchedule`, `shiftedNegJacobian`, `regNewtonStepP`, `regNewtonStep`, `ContinuationIterate`, `cnmtrInit`, `cnmtrStep`, `cnmtrSeq`, `cnmtrBoundedRun` |
| Lemma 1 (Section 3, eqs. (27)–(34)) | `shiftedNegJacobian_bijective`, `fderiv_step_norm_le`, `predicted_reduction_lower_bound` |
| Lemma 2 (Section 3, eqs. (35)–(42)) | `cnmtrSeq_stepSize_lower_bound_on_convex`, `cnmtrSeq_stepSize_lower_bound` |
| Theorem 1 (Section 3, eqs. (43)–(47)) | `cnmtrSeq_residual_norm_tendsto_zero` |
| Theorem 2 (Section 3, eqs. (48)–(59)) | `cnmtrSeq_local_superlinear_convergence`, `cnmtrSeq_local_convergesQSuperlinearlyTo` |
| One-sided Lipschitz condition & Property 2 (Section 3, eqs. (60)–(64)) | `HasOneSidedLipschitzOnSubspace`, `shiftedNegJacobian_bijective_of_oneSidedLipschitz`, `regNewtonStep_mem_orthogonalComplementLine`, `singular_shiftedNegJacobian_nonsingular_and_orthogonal` |
| Lemma 3 (Section 3, eqs. (65)–(69)) | `regNewtonStep_norm_le_of_oneSidedLipschitz`, `singular_predicted_reduction_lower_bound` |
| Lemma 4 (Section 3, eqs. (70)–(74)) | `singular_trustRegionRatio_accuracy`, `singular_stepSize_lower_bound` |
| Theorem 3 (Section 3, eq. (75)) | `singular_residual_norm_tendsto_zero` |
| Theorem 4 (Section 3, eqs. (76)–(86)) | `singular_local_limit_and_orthogonal`, `singular_local_stepSize_tendsto_atTop`, `singular_local_linear_convergence`, `singular_local_superlinear_convergence`, `singular_local_superlinear_convergence_full`, `singular_local_convergesQSuperlinearlyTo` |

## Formalization Notes

- **Non-finite-termination guard on step-size lower bounds and divergence (Lemma 2, Lemma 4, Theorem 2, Theorem 4)**:
  In `cnmtrSeq_stepSize_lower_bound` and `cnmtrSeq_stepSize_lower_bound_on_convex` (Lemma 2), `singular_stepSize_lower_bound` (Lemma 4), and the `Δt_k → ∞` assertions of Theorem 2 (`cnmtrSeq_local_superlinear_convergence`) and Theorem 4 (`singular_local_stepSize_tendsto_atTop`, `singular_local_superlinear_convergence_full`), we make explicit the non-finite-termination hypothesis `∀ k, F (x_k) ≠ 0`. When an iterate hits an exact root `F(x_k) = 0`, the predicted and actual reductions both vanish so the ratio `ρ_k` in eq. (25) takes the indeterminate form `0 / 0` (and the threshold denominators in eqs. (42) and (74) vanish if `F(x_0) = 0`). Under Lean's totalized real division (`0 / 0 = 0`), an exact root yields `ρ_k = 0 < η_a`, causing repeated step rejections and geometric collapse `Δt_k = γ_2^k Δt_0 → 0` (for example, on `F(x) = -2x` initialized at `x_0 = 0` under `defaultSchedule`). In Algorithm 1 (line 11), execution terminates once `‖F(x_k)‖_∞ < ε`, so this guard captures the intended non-terminating regime. The global residual convergence theorems (Theorem 1, Theorem 3) and the local linear and Q-superlinear convergence statements (`cnmtrSeq_local_convergesQSuperlinearlyTo`, `singular_local_linear_convergence`, `singular_local_superlinear_convergence`, `singular_local_convergesQSuperlinearlyTo`) hold unconditionally without this guard.
- **Step-size lower-bound constant and `L = 0` generality (Lemma 2, Lemma 4)**:
  The paper's proofs of Lemma 2 (eqs. (36), (42)) and Lemma 4 (eqs. (70), (74)) define `δ_{Δt} = min{Δt_K, δ̄_{Δt}}` and `δ_s = min{Δt_K, δ̄_s}` using the first index `K` with `Δt_K ≤ δ̄`. Because a subsequent step with `Δt_k > δ̄` may still be reduced by `γ_2` into `[γ_2 δ̄, δ̄]`, the formalization proves the uniform positive lower bound `min(Δt_0, γ_2 δ̄)` for all `k ≥ 0`, and handles the linear case `L = 0` (where `|1 - ρ_k| = 0 ≤ η_1` at every step) uniformly alongside `L > 0`.
- **Explicit continuity at limit points (Property 1)**:
  `continuousNewtonFlow_limit_point_eq_zero` and `continuousNewtonFlow_no_finite_time_convergence` state `ContinuousAt F x*` explicitly, making precise the manuscript's standing smoothness convention needed to pass from `F(x(t)) = e^{-(t - t_0)} F(x(t_0)) → 0` to `F(x*) = 0` at a limit point `x*` (and generalizing `t_0 = 0` to arbitrary `t_0 ∈ ℝ`, with `continuousNewtonFlow_F_eq_zero_init` specializing to `t_0 = 0`).
- **Trust-region schedule compatibility and predictor reuse (Section 2.3, Algorithm 1)**:
  `TrustRegionSchedule` records the parameter inequality `η_a ≤ 1 - η_2` (satisfied by the default values `η_a = 10⁻⁶`, `η_2 = 0.75`), which ensures that any step with `|1 - ρ_k| < η_2` is accepted (`ρ_k ≥ η_a`). `ContinuationIterate` retains both `predictorStep` (`s_k^P`) and `activeMu` (`μ_k`) across rejected trial steps (`accepted = false`), matching Algorithm 1's reuse of `s_{k+1}^P = s_k^P` when `flag_success_trialstep = 0`.
- **Eventual Q-linear contraction (Theorem 2) and singular-regime proof refinements (Theorem 4)**:
  In Theorem 2 (`cnmtrSeq_local_superlinear_convergence`), because a finite number of early trial steps can be rejected while `Δt_k` adjusts, the strict contraction `‖x_{k+1} - x*‖ ≤ q ‖x_k - x*‖` is proved for all trial steps and eventually for all iterates `k ≥ K₁`, alongside global ball invariance, monotone error decay `‖x_{k+1} - x*‖ ≤ ‖x_k - x*‖`, and unconditional Q-superlinear convergence (`cnmtrSeq_local_convergesQSuperlinearlyTo`). In Theorem 4, the proof uses the exact coefficient `1 / (1 + Δt_k)` (rather than `1 / Δt_k`) on `-J(x_k) e_k` in eq. (81), and selects the starting index `K` directly along the convergent subsequence (`K = φ(i₀)`) so both `Δt_K` and `‖e_K‖` satisfy the required thresholds simultaneously.
- **Ill-conditioned gradient-stop example (Section 1, eq. (5))**:
  `illConditioned_gradient_stop_example` specifies the range `1 ≤ c < 10^6` for `x = (0, c)` to formalize both the paper's phrase "far away from `x*`" (`‖x - 0‖ ≥ 1`) and the implicit positive sign in `c < 10^6` giving `‖A^T A x‖ < 10^{-6}`.
