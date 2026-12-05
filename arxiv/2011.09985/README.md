# Formalization of `arXiv:2011.09985v1` (Chen & Ghattas, 2020)

## Source & Attribution

- **Title**: *Taylor approximation for chance constrained optimization problems governed by partial differential equations with high-dimensional random parameters*
- **Author(s)**: Peng Chen, Omar Ghattas
- **Copyright**: Copyright © 2020 Peng Chen, Omar Ghattas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09985 (`arXiv:2011.09985v1`, formalized version `arXiv:2011.09985v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, constructions, theorems, lemmas, and counterexamples are formalized in
Lean 4 (`v4.36.0`) strictly inside `namespace Papers.arxiv_2011_09985` and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical upstream
definitions from `Mathlib`, `TauCeti`, and `PaperLib` (including
`ChanceConstrained.IsMeasureJCCFeasible`, `ProbabilityTheory.hilbertGaussian`,
`centeredCovarianceOperator`, `operatorTrace`, `Matrix.rangeProjector`, `complRangeProjector`,
`measureReal_frobenius_complRangeProjector_mul_gt_le_hmt`, `TauCeti.W1p`, `TauCeti.W1p0`, and
`TauCeti.PDE.IsWeakSolutionDirichlet`).

### Formalized Scope

- **Sections 2–3.3 (`Defs.lean`)**: Abstract PDE weak residuals, reduced maps, chance-constrained
  optimization feasibility (bridged to `ChanceConstrained.IsMeasureJCCFeasible`), Sample Average
  Approximation (SAA) unbiasedness and `O(n⁻¹)` variance decay, `K`-th order Fréchet Taylor
  polynomials `T_K`, Gaussian expectations for `K = 0, 1, 2, 3` under `hilbertGaussian mBar C`,
  and generalized `(H, C⁻¹)` eigenpairs with Hilbert-space equivalence to `C^{1/2} H C^{1/2}`.
- **Section 3.3 & 4.4.2 Eigenvalues and Solve Counts (`RandomizedEigen.lean`)**: Generalized spectral
  decomposition and truncation error bounds, double-pass randomized eigensolver (Algorithm 1)
  including `C⁻¹`-orthonormal `QR`, Ritz projection error bounds, Halko–Martinsson–Tropp tail
  bound, and linearized PDE solve counts for SAA and Algorithm 3.
- **Section 3.4 (`AdjointDerivatives.lean`)**: Banach-space Implicit Function Theorem for `R(u, m) = 0`,
  first-order adjoint gradient, meta-Lagrangian formalism, incremental state/adjoint equations, and
  Hessian-action symmetry, tested on a concrete nonlinear PDE witness.
- **Sections 4.1–4.3 (`SmoothingPenalty.lean`)**: Smooth logistic indicator `ℓ_β`, dominated
  convergence, distributional convergence of `ℓ'_β` to `δ₀`, `C¹` convex exterior quadratic penalty
  `S_γ`, cluster-point optimality as `γ → ∞`, super-geometric continuation schedules, and bounded
  continuation BFGS (Algorithm 2).
- **Section 4.4.1 (`CostGradient.lean`)**: Triple-product `C³` Fréchet derivative calculus and the
  SAA penalized cost gradient theorem.
- **Section 4.4.2 (`TaylorLagrangian.lean`, `TaylorFBlock.lean`, `TaylorBlockGrads.lean`, `TaylorGradient.lean`, `Alg3Gradient.lean`)**:
  Low-rank quadratic Taylor cost functional `E(z)`, the full 23-argument Lagrangian `L_2`, exact
  variations with respect to all primal and dual variables, `eq:vStar`, `eq:gradient_z` (both under
  full stationarity and under Algorithm 3's proportional multipliers with the explicit `ψ_n^f`
  sensitivity remainder), `λ_n^f = 0` / linear (`K = 1`) specializations, and Algorithm 3 summary.
- **Section 5 (`DarcyFlow.lean`, `DarcyBenchmark.lean`)**: Steady-state Darcy groundwater flow on
  `D = (0, 1)²` (`H¹₀(D)`), mixed velocity/elimination equivalence, Lax–Milgram well-posedness,
  Fréchet derivatives, target extraction objective, Tikhonov regularization, aquifer pressure
  constraint on `D_o = (1/4, 3/4)²`, compact injective self-adjoint positive `L²(D)` elliptic
  Matérn covariance `C = (-η Δ + δ I)⁻²` (built from `TauCeti.PDE.neumannResolventL2` and
  Rellich–Kondrachov compactness on `D`), continuation parameter schedules, concrete and abstract
  exterior-penalty convergence, and nominal (`56`) vs. actual (`86`) PDE solve speedup bounds.

### Boundaries & Statement Notes

- `arXiv:2011.09985v1` contains numerical FEniCS experiments (`Section 5`, Figures 1–8 and Table 1)
  reporting empirical simulation outputs and plots; those empirical run artifacts are outside formal
  proof scope, while the underlying PDEs, function spaces, covariance operator, parameter schedules,
  and complexity ratios are formalized mathematically.
- Five discrepancies in the compiled preprint source (penalty sign in `eq:CostApproxSAA`/`eq:CostApprox`,
  Algorithm 2 loop guard `or` vs. `and`, Algorithm 3 cost solve count `56` vs. `86`, `∂_{uu} q̄` vs.
  `∂_{uu} f̄` in the `û_n^f` variation, and the omitted `ψ_n^f` eigenvector-sensitivity variation
  in Section 4.4.2) are documented with compiling counterexamples and repaired statements in
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2011_09985.lean` | Umbrella export | Re-exports all 12 submodules |
| `Papers/arxiv_2011_09985/Defs.lean` | Sections 2–3.3 | `weakResidual`, `exceedanceProb`, `IsPDEChanceOptMinimizer`, `saaMean`, `taylorPoly`, `integral_taylorPoly_two_hilbertGaussian`, `IsGenEigenpair`, `taylorLowRankQuad` |
| `Papers/arxiv_2011_09985/AdjointDerivatives.lean` | Section 3.4 | `innerLagrangian`, `exists_contDiffAt_stateMap`, `adjoint_gradient_eq`, `metaLagrangian`, `hessian_action_eq` |
| `Papers/arxiv_2011_09985/SmoothingPenalty.lean` | Sections 4.1–4.3 | `logisticSmooth`, `tendsto_integral_logisticSmooth_eq_measureReal`, `quadPenalty`, `limit_isMinOn_of_penalty_minimizers`, `continuationBFGSRun_terminates_and_schedule` |
| `Papers/arxiv_2011_09985/CostGradient.lean` | Section 4.4.1 | `partial3U`, `partial3M`, `partial3Z`, `secondDir`, `thirdDir`, `saaCostApprox`, `saaLagrangian`, `saaCostApprox_gradient_eq` |
| `Papers/arxiv_2011_09985/RandomizedEigen.lean` | Section 3.3 (Alg. 1), Alg. 3 | `precondHessian`, `exists_covInv_qr`, `exists_doublePassRitz`, `measureReal_frobenius_doublePass_ritz_gt_le_hmt`, `taylorCostLinearizedPDESolvesActual` |
| `Papers/arxiv_2011_09985/TaylorLagrangian.lean` | Section 4.4.2 (`L_2`, `q`-block) | `taylorCostApprox`, `EigenBlockPrimal`, `EigenBlockDual`, `taylorLagrangian`, `taylorLagrangian_eq_taylorCostApprox`, `fderiv_taylorLagrangian_vQ_eq_zero_iff` |
| `Papers/arxiv_2011_09985/TaylorFBlock.lean` | Section 4.4.2 (`f`-block) | `taylorEigenWeightF`, `taylorSampleDirectionF`, `taylorMeanWeightF`, `taylorPsiFCostGrad`, `fderiv_taylorLagrangian_uHatF_eq_zero_iff`, `psiF_proportional_ansatz_nonstationary_counterexample` |
| `Papers/arxiv_2011_09985/TaylorBlockGrads.lean` | Section 4.4.2 (chain rules) | `d2Slice`, `d2SliceR`, `eigenBlockUGrad`, `eigenBlockZGrad`, `hasFDerivAt_eigenBlockPairing_along`, `hasFDerivAt_taylorSmoothPenalty_along` |
| `Papers/arxiv_2011_09985/TaylorGradient.lean` | Section 4.4.2 (`eq:vStar`, `eq:gradient_z`) | `taylorLagrangianGradU`, `taylorLagrangianGradZ`, `taylorCostApprox_gradient_eq_of_stationary`, `taylorCostApprox_gradient_eq_of_alg3_weights` |
| `Papers/arxiv_2011_09985/Alg3Gradient.lean` | Section 4.4.2 (Alg. 3 specializations) | `taylorCostApprox_gradient_eq_of_lamF_eq_zero`, `linearTaylorCostApprox_gradient_eq`, `alg3_gradient_eigenvector_sensitivity_counterexample`, `alg3_single_step_summary` |
| `Papers/arxiv_2011_09985/DarcyFlow.lean` | Section 5 (Darcy PDE) | `darcyDomain`, `darcyROI`, `darcyWeakSolution`, `darcyVelocity`, `darcyVelocity_weak_div_iff_isWeakSolutionDirichlet`, `isInvertible_darcyStiffnessBilin` |
| `Papers/arxiv_2011_09985/DarcyBenchmark.lean` | Section 5 (benchmark & prior) | `darcyObjective`, `darcyConstraint`, `maternInverseW1p`, `maternInverseOp`, `maternCovOp`, `matern_sample_iff`, `darcyPaperBenchmark_wellPosed`, `darcyPaperExteriorPenalty_concrete_convergence` |

## Formalization Notes

This note documents five mathematical statement discrepancies identified while formalizing the
compiled source `article.tex` (`arXiv:2011.09985v1`, strictly up
to `\end{document}` at line 1167). Each item states the exact compiled location, summarizes why the
printed statement fails under the paper's standing assumptions, cites the compiling counterexample in
Lean 4, and records the verified repair.

### 1. Reversed Penalty Sign in `eq:CostApproxSAA` and `eq:CostApprox`

- **Compiled location**: `article.tex`, Section 4.4.1 (`eq:CostApproxSAA`, line 657) and
  Section 4.4.2 (`eq:CostApprox`, line 755).
- **Discrepancy**: Both equations write `S_γ(α - E[ℓ_β(f(·, z))])` on the left-hand side while
  writing `S_γ(E[ℓ_β(f(·, z))] - α)` on the right-hand side (and on line 599 in `eq:OptUnC`). For
  `γ > 0` and `E[ℓ_β(f(·, z))] ≠ α`, `S_γ(α - p) ≠ S_γ(p - α)` because `S_γ(x) = (γ / 2) max{0, x}²`;
  specifically, whenever the smoothed constraint probability exceeds the risk level (`p > α`), the
  left-hand side evaluates to `0` while the exterior violation penalty `S_γ(p - α)` is strictly
  positive.
- **Counterexamples**:
  - `Papers.arxiv_2011_09985.quadPenalty_sub_ne_reverse` (`SmoothingPenalty.lean`)
  - `Papers.arxiv_2011_09985.quadPenalty_smoothChance_sub_eq_zero_and_pos` (`SmoothingPenalty.lean`)
  - `Papers.arxiv_2011_09985.quadPenalty_smoothChance_counterexample` (`SmoothingPenalty.lean`,
    using `μ = Measure.dirac 0`, `g = 1`, `β = 1`, `γ = 1`, `α = 1 / 20`)
- **Verified repair**: Use `E[ℓ_β(g)] - α` consistently as the penalty argument, implemented in
  `saaSmoothChanceGap` (`CostGradient.lean`) and `taylorSmoothChanceGap` (`TaylorLagrangian.lean`).

### 2. Outer-Loop Termination Guard in Algorithm 2 (`alg:adaptiveBFGS`)

- **Compiled location**: `article.tex`, Section 4.3, `alg:adaptiveBFGS` Line 4 (line 617).
- **Discrepancy**: Line 4 prints `\WHILE{$l \leq l_{\text{max}}$ or $|\hat{f} - \alpha| \geq \varepsilon_{\text{out}}$}`,
  whereas the prose on line 607 states *"We stop the outer loop if the maximum number of iterations
  is reached or the difference between the critical chance α and the approximate chance ... is
  smaller than a tolerance"*. By De Morgan's law, stopping when `l_max < l ∨ |fHat - α| < ε_out`
  corresponds to continuing `while l ≤ l_max ∧ |fHat - α| ≥ ε_out` (`and`, not `or`). Under the
  printed `or` guard, the loop does not terminate when `l > l_max` and `|fHat - α| ≥ ε_out`.
- **Counterexample**: `Papers.arxiv_2011_09985.outer_while_or_counterexample`
  (`SmoothingPenalty.lean`, with `l = 2 > l_max = 1`, `fHat = 1 / 2`, `α = 1 / 20`,
  `ε_out = 1 / 10`).
- **Verified repair**: `Papers.arxiv_2011_09985.not_outer_stop_iff` and
  `Papers.arxiv_2011_09985.continuationBFGSRun_terminates_and_schedule` (`SmoothingPenalty.lean`)
  replace the `or` loop guard with `l ≤ l_max ∧ ε_out ≤ |fHat z - α|`.

### 3. Linearized PDE Solve Count for Evaluating `E(z)` in Algorithm 3 (`alg:BFGS4CCOUU`)

- **Compiled location**: `article.tex`, Section 4.4.2 (line 973 and `alg:BFGS4CCOUU` Lines 5–6,
  lines 985–986) and Section 5 (line 1105).
- **Discrepancy**: Line 973 and Algorithm 3 Lines 5–6 count `2(N_q + c)` linearized PDE solves for
  `eq:GenEigen_q` and `2(N_f + c)` linearized PDE solves for `eq:GenEigen_f` (giving total
  `2(N_q + c) + 2(N_f + c) + 2` linearized solves for `E(z)` and `55` linearized solves in the
  Section 5 benchmark with `N_q = 0`, `N_f = 10`, `c = 5`). However, Algorithm 1 (`alg:RandomizedSVD`,
  lines 386–398) performs `2(N + c)` Hessian-vector actions (`N + c` for `Y = H Ω` and `N + c` for
  `T = H Q`), and by Section 3.4 (`eq:Hessian_q`, `eq:Hessian_f`) each Hessian-vector action
  requires `2` linearized PDE solves (one incremental forward solve `eq:incfwd_q/f` and one
  incremental adjoint solve `eq:incadj_q/f`). Hence each eigensolver uses `4(N + c)` linearized PDE
  solves, giving `4(N_q + c) + 4(N_f + c) + 2` linearized solves for `E(z)` (`85` linearized solves
  in Section 5 rather than `55`).
- **Proof and numerical check**: `Papers.arxiv_2011_09985.taylorCostLinearizedPDESolvesActual_eq`,
  `Papers.arxiv_2011_09985.taylorCostLinearizedPDESolvesActual_eq_stated_add`, and
  `Papers.arxiv_2011_09985.taylorCost_stated_lt_actual_example` (`RandomizedEigen.lean`).
- **Verified repair**: Count `2` linearized PDE solves per Hessian-vector action via
  `doublePassLinearizedPDESolves N c = 4 * (N + c)` and
  `taylorCostLinearizedPDESolvesActual Nq Nf c = 4 * (Nq + c) + 4 * (Nf + c) + 2`.

### 4. Objective vs. Constraint Second Derivative in the `û_n^f` Variation Equation

- **Compiled location**: `article.tex`, Section 4.4.2, unnumbered display before `eq:IncAdjointStar_f`
  (line 852).
- **Discrepancy**: When setting the variation of `L_2` with respect to `û_n^f` to zero, the second
  term on the right-hand side is printed as `∂_{uu} q̄ (û_n^f)^*`, whereas in `L_2` (`eq:LagGradz`,
  line 788) the `(û_n^f)^*` pairing contains `∂_{uu} f̄ û_n^f` and not `∂_{uu} q̄ û_n^f`.
- **Counterexample**: `Papers.arxiv_2011_09985.uHatF_variation_stated_typo_counterexample`
  (`TaylorFBlock.lean`), constructing `C²` functionals `q`, `f`, `R` on `ℝ × ℝ × ℝ` satisfying all
  state, adjoint, eigenpair, `C⁻¹`-orthonormality, incremental, and proportional multiplier
  equations for which the exact variation `fderiv ℝ (fun uHat' ↦ taylorLagrangian ...)` vanishes
  while substituting `secondDir q` for `secondDir f` fails equality.
- **Verified repair**: `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_uHatF_eq_zero_iff` and
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_uHatF_eq_zero_of_weight` (`TaylorFBlock.lean`)
  use `secondDir f` (`∂_{uu} f̄ (û_n^f)^*`).

### 5. Omitted `ψ_n^f` Variation in `L_2` and Cost Gradient `∇_z E(z)` (`eq:gradient_z`)

- **Compiled location**: `article.tex`, Section 4.4.2, lines 832–970 (`eq:PhiStar_f` through
  `eq:gradient_z`).
- **Discrepancy**: The low-rank quadratic Taylor approximation `T_2^{LR} f(m_i, z)` (`eq:TaylorLR`)
  entering the constraint-block penalty `S_γ(g_{β,M_f}(T_2^{LR} f))` depends explicitly on the
  constraint eigenvectors `ψ_n^f` via `⟨m_i - m̄, C⁻¹ ψ_n^f⟩²`. Consequently:
  1. Setting `(ψ_n^f, û_n^f, v̂_n^f)^* = c_n^f (ψ_n^f, û_n^f, v̂_n^f)` does not make `∂_{ψ_n^f} L_2 = 0`
     in general for any choice of `(λ_{nn'}^f)^*` (whenever `λ_n^f ≠ 0` and sample deviations carry
     components `C⁻¹`-orthogonal to `{ψ_k^f}`).
  2. Evaluating the total derivative `∇_z E(z)` along differentiable state, adjoint, eigenpair, and
     incremental trajectories yields `taylorLagrangianGradZ` **plus** the eigenvector-sensitivity
     remainder `∑ n, (taylorPsiFCostGrad ... n).comp (DpsiF n)` (`hasFDerivAt_taylorLagrangian_z`
     already vanishes on `DpsiF` only when `taylorPsiFCostGrad ... n + eigenBlockPsiGrad ... n = 0`).
     The printed identity `eq:gradient_z` (line 928) holds when `λ_n^f = 0` (`K = 1`) or under full
     stationarity `∂_{ψ_n^f} L_2 = 0`, but fails under Algorithm 3's proportional multipliers in
     general.
- **Counterexamples**:
  - `Papers.arxiv_2011_09985.psiF_proportional_ansatz_nonstationary_counterexample`
    (`TaylorFBlock.lean`): `∂_{ψ_0^f} L_2 ≠ 0` under `(ψ_0^f, û_0^f, v̂_0^f)^* = c_0^f (ψ_0^f, û_0^f, v̂_0^f)`
    for every `λ^*`.
  - `Papers.arxiv_2011_09985.alg3_gradient_eigenvector_sensitivity_counterexample`
    (`Alg3Gradient.lean`): explicit `C³` functionals on `U = V = Z = ℝ`,
    `M = EuclideanSpace ℝ (Fin 2)` with `Nq = 0, Nf = 1, Mf = 1` where all state, adjoint,
    eigenpair, `C⁻¹`-orthonormality, incremental, proportional-multiplier, and `eq:vStar` equations
    hold near `z = 0`, yet `fderiv ℝ (fun z' ↦ taylorCostApprox ...) 0 ≠ taylorLagrangianGradZ ...`.
- **Verified repairs**:
  - Exact general sensitivity decomposition under full stationarity:
    `Papers.arxiv_2011_09985.taylorCostApprox_gradient_eq_of_stationary` (`TaylorGradient.lean`).
  - Exact Algorithm 3 gradient formula with explicit remainder:
    `Papers.arxiv_2011_09985.taylorCostApprox_gradient_eq_of_alg3_weights` (`TaylorGradient.lean`),
    specializing to `taylorLagrangianGradZ` when `λ_n^f = 0` or `Nq = Nf = 0`
    (`taylorCostApprox_gradient_eq_of_lamF_eq_zero` and `linearTaylorCostApprox_gradient_eq` in
    `Alg3Gradient.lean`).
