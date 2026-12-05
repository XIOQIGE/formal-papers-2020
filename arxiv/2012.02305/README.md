# Lean 4 Formalization of Huang and Kramer (`arXiv:2012.02305v1`)

This directory formalizes the mathematical definitions, algorithms, complexity bounds, model reduction theory, and semi-discretized Burgers ROM equations of Yizhe Huang and Boris Kramer, *"Balanced Reduced-Order Models for Iterative Nonlinear Control of Large-Scale Systems"* (`arXiv:2012.02305v1`).

**Status and scope notice**: All formalized theorems and refutations in `Papers.arxiv_2012_02305` are proved in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems. Proposition 3 (Section II.D, claiming $l \ge N$ iLQR iterations for quadratic-in-state systems with $Q=0, x_0=0, u^{(0)}=0$) is **refuted** under all standing hypotheses (see `## Refuted Key Results` below and [Formalization Notes](#formalization-notes)); local discrepancies in Algorithm 1, Algorithm 2, and Section III.B line 283 are resolved with counterexamples in [Formalization Notes](#formalization-notes); and Sections IV.C–V numerical simulation plots, empirical table values, and future-work discussion are numerical/prose rather than formal mathematical theorems.

## Source & Attribution

- **Title**: *Balanced Reduced-Order Models for Iterative Nonlinear Control of Large-Scale Systems*
- **Author(s)**: Yizhe Huang, Boris Kramer
- **Copyright**: Copyright © 2020 Yizhe Huang, Boris Kramer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.02305 (`arXiv:2012.02305v1`); DOI: https://doi.org/10.1109/LCSYS.2020.3042835; IEEE Control Systems Letters, Vol. 5, No. 5, pp. 1699-1704, Nov. 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Proposition 3 (Yuang-Kramer-balanced-model-reduction-iterative-linear-quadratic-regulator-2020.tex:209, arXiv:2012.02305v1)** (Section II.D): Claims that for $x_{k+1} = G(x_k \otimes x_k) + B u_k$ with $Q = 0$, $x_0 = 0$, and $u^{(0)} = 0$, Algorithm 1 requires at least $N$ iterations to converge. Refuted universally under **standard Lean axioms** by `Papers.arxiv_2012_02305.prop3_quad_ilqr_universal_refutation` (showing $x^{(1)}_k = 0$ for all $k < N$, $A^{(1)}_k = 0$ for all $k < N$, $u^{(l)} = u^{(1)}$ stationary for all $l \ge 1$, $u^{(l)}_0 = u^{(l)}_{N-2} = 0$, and Algorithm 1 termination by $l = 2 < N$ for every $N \ge 3$ and $\mathrm{tol} \ge 0$) and witnessed non-vacuously by `Papers.arxiv_2012_02305.prop3_quad_ilqr_nonvacuous_witness`. See [Formalization Notes](#formalization-notes) for the mathematical analysis.

Downstream results not formalized (depend on refuted Proposition 3): none of the paper's numbered theorems, propositions, or algorithms strictly depend on Proposition 3; only the informal Section II.D narrative remarks (lines 224–227) regarding an $O(N^2)$ total cost heuristic and coarse-to-fine warm-starting depend on the refuted $l \ge N$ bound.

## Module Overview

- [`Papers/arxiv_2012_02305.lean`](Papers/arxiv_2012_02305/): root export importing all five formalization modules.
- [`NonlinearControl.lean`](Papers/arxiv_2012_02305/NonlinearControl.lean) (Section II.A–B): discrete-time nonlinear trajectories, quadratic target-state cost, Fréchet Jacobians, backward Riccati/costate and forward iLQR recursions, bridges to canonical `PaperLib` LQR / LQT / DDP carriers, and the Algorithm 1 index-shift counterexample (`alg1Literal_index_shift_counterexample`).
- [`ILQRComplexityAndLTI.lean`](Papers/arxiv_2012_02305/ILQRComplexityAndLTI.lean) (Section II.C): exact operation-count models and Proposition 1 complexity bounds $\mathcal{O}(N(n^\omega + m^\omega))$ for $\omega \ge 2$ ($\omega = 2.4$ and $\omega = 3$), plus Proposition 2 one-iteration DT-LTI convergence, DT-LQR optimality, and a `Fin 2` non-vacuity witness.
- [`QuadraticILQRErratum.lean`](Papers/arxiv_2012_02305/QuadraticILQRErratum.lean) (Section II.D): quadratic dynamics `quadDynamics` via `Matrix.vecKron`, Kronecker Jacobian `G(x \otimes I_n + I_n \otimes x)`, stationarity of `ilqrIter` for $Q=0, x_0=0, u^{(0)}=0$, and the universal + `Fin 2` concrete refutations of the Section II.D Proposition.
- [`ModelReduction.lean`](Papers/arxiv_2012_02305/ModelReduction.lean) (Section III): bilinear Tustin C2D/D2C transform with exact Hurwitz $\leftrightarrow$ Schur equivalence, continuous Lyapunov Gramians and state-space balancing, corrected Algorithm 2 square-root BT + line 275 counterexample (`alg2Literal_slice_before_svd_counterexample`), LQG-BT ARE existence/uniqueness/positive-definiteness theorems, and line 283 sharpness witness (`lqgARE_stabilizable_detectable_not_posDef_witness`).
- [`BurgersROM.lean`](Papers/arxiv_2012_02305/BurgersROM.lean) (Section IV): 1D periodic Burgers initial data and distributed actuator indicators, `Matrix.gramMass` inversion for eq. (6), Petrov–Galerkin ROM eq. (7) with BT/LQG-BT integration, explicit Jacobians, Section IV experimental parameters, Backward Euler residual, and concrete `Fin 2` FEM/BT ROM witnesses.

## Source Correspondence Summary

| Source item (`Yuang-Kramer-...tex`) | Status | Primary Lean declaration(s) |
| :--- | :--- | :--- |
| Sec II.A, eqs `(1)`–`(2)` (L104–118) | Formalized | `nlTrajectory`, `ilqrCost`, `ilqrCost_nonneg`, `ilqrCost_linear_zero_eq_lqrFiniteCost` |
| Sec II.B, eqs `(3)`–`(4)`, Alg 1 (L123–178) | Formalized (Alg 1 index repaired; see [Formalization Notes](#formalization-notes)) | `jacX`, `jacU`, `ilqrBackwardS`, `ilqrBackwardV`, `ilqrGain`, `ilqrForwardTrajectory`, `ilqrStep`, `ilqrIter`, `ilqrWhileConvergesAt`, `ilqrStep_eq_lqtDdpControl_of_linear`, `alg1Literal_index_shift_counterexample` |
| Sec II.C, Prop 1 (L183–192) | Formalized | `ilqrAnalyticJacCalls`, `ilqrFiniteDiffTotalDynCalls_eq`, `ilqrIterationCost`, `ilqrBackForwardCost_le`, `ilqrBackForwardCost_le_coppersmithWinograd`, `ilqrIterationCost_isBigO_coppersmithWinograd` |
| Sec II.C, Prop 2 DT-LTI (L196–198) | Formalized | `ilqrIter_linear_one_zero_eq_lqrOptimalControl`, `ilqrIter_linear_succ_eq_one`, `ilqrDeltaU_linear_iter_one_eq_zero`, `ilqrCost_linear_iter_one_le`, `ilqrWhileConvergesAt_linear_two`, `dtLtiFinTwoNonvacuityWitness` |
| Sec II.D, eq `(5)` (L202–207) | Formalized | `quadDynamics`, `kronLeftId`, `kronRightId`, `jacX_quadDynamics`, `jacU_quadDynamics` |
| Sec II.D, Prop 3 (L209–220) | **Refuted** (see [Formalization Notes](#formalization-notes)) | `ilqrIter_quad_zero_stationary`, `prop3_quad_ilqr_universal_refutation`, `prop3_quad_ilqr_nonvacuous_witness` |
| Sec III intro Tustin C2D/D2C (L234–245) | Formalized | `tustinC2DA`, `tustinD2CA`, `tustinD2CA_tustinC2DA`, `tustinC2DA_tustinD2CA`, `isHurwitzStable_tustinD2CA`, `isSchurStable_tustinC2DA` |
| Sec III.A BT & Alg 2 (L248–279) | Formalized (L275 repaired; see [Formalization Notes](#formalization-notes)) | `controllabilityGramian_lyapunov_existsUnique`, `observabilityGramian_lyapunov_existsUnique`, `transformedGramian_mul_eq_conj`, `btTruncLeftProj`, `btTruncRightProj`, `btTrunc_biorthogonal_and_balanced`, `btTrunc_preserves_stability_and_gramians`, `alg2Literal_slice_before_svd_counterexample` |
| Sec III.B LQG-BT (L282–288) | Formalized (L283 sharpened; see [Formalization Notes](#formalization-notes)) | `IsLQGFilterARE`, `IsLQGControlARE`, `existsUnique_stabilizing_lqgControlARE`, `existsUnique_stabilizing_lqgFilterARE`, `existsUnique_posDef_lqgControlARE_of_isObservable`, `existsUnique_posDef_lqgFilterARE_of_isControllable`, `lqgARE_stabilizable_detectable_not_posDef_witness`, `existsUnique_lqgBalancedTruncation` |
| Sec IV.A–C Burgers PDE/FEM/ROM (eqs. `(6)`–`(7)`, L294–337) | Formalized | `burgersInitialCond`, `burgersActuatorField`, `burgersOdeRhs`, `galerkin_weakForm_iff_burgersOdeRhs`, `isHurwitzStable_galerkinDiffusion`, `petrovGalerkin_burgersOdeRhs`, `jacX_burgersOdeRhs`, `jacU_burgersOdeRhs`, `secIV_params_properties`, `backwardEulerResidual_eq_zero_iff`, `burgersFEM_rom_fin_two_witness`, `burgersBT_rom_fin_two_witness` |
| Sec IV.C Figs 1–6, Table 1, Sec V (L338–420) | Empirical simulation outputs and conclusions | Not formalized as theorems |

## Formalization Notes

This section records mathematical discrepancies identified during formalization of:

> Yizhe Huang and Boris Kramer, *"Balanced Reduced-Order Models for Iterative Nonlinear Control of Large-Scale Systems"*, `arXiv:2012.02305v1` (`Yuang-Kramer-balanced-model-reduction-iterative-linear-quadratic-regulator-2020.tex`).

All refutations and counterexamples below are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

---

### 1. Refuted Key Proposition: Section II.D Proposition 3 (Quadratic-in-State iLQR Iteration Lower Bound)

- **Source location**: Section II.D Proposition 3 (`Yuang-Kramer-balanced-model-reduction-iterative-linear-quadratic-regulator-2020.tex:209-220`, `arXiv:2012.02305v1`).
- **Source statement**: For the quadratic-in-state system $x_{k+1} = G(x_k \otimes x_k) + B u_k$ with $Q = 0$, $x_0 = 0$, and initial control sequence $u^{(0)} = 0$, Proposition 3 claims that Algorithm 1 takes at least $N$ iterations to converge, arguing that only $u_{N-1}$ is updated in iteration $1$, only $u_{N-2}$ and $u_{N-1}$ in iteration $2$, and so on until $u_0$ is updated at iteration $N$.
- **Discrepancy**: In iteration $1$, indeed $u^{(1)}_k = 0$ for all $k < N - 1$ and $u^{(1)}_{N-1} = (B^\top Q_f B + R)^{-1} B^\top Q_f x^*$. However, propagating the forward dynamics $x_{k+1} = G(x_k \otimes x_k) + B u_k$ from $x_0 = 0$ with $u^{(1)}_k = 0$ ($k < N - 1$) keeps $x^{(1)}_k = 0$ for **all** $k < N$ (including $x^{(1)}_{N-1} = 0$; only the terminal state $x^{(1)}_N = B u^{(1)}_{N-1}$ can be nonzero). Because the state Jacobian $A^{(1)}_k = G(x^{(1)}_k \otimes I_n + I_n \otimes x^{(1)}_k)$ is evaluated only at stages $0 \le k < N$, **every** Jacobian $A^{(1)}_k = 0$ remains zero in iteration $2$ as well. Consequently $S^{(1)}_k = 0$ and $K^{(1)}_k = 0$ for all $k < N$, $v^{(1)}_k = 0$ for all $k < N$, $u^{(2)}_k = 0$ for all $k < N - 1$, and at $k = N - 1$ the quadratic-hessian cancellation yields $u^{(2)}_{N-1} = u^{(1)}_{N-1}$. Thus $u^{(l)} = u^{(1)}$ is completely stationary for all $l \ge 1$: none of $u_0, \dots, u_{N-2}$ are ever updated, $J_2 = J_1$, and Algorithm 1's stopping criterion $|J_{\mathrm{old}} - J| / J_{\mathrm{old}} \le \mathrm{tol}$ holds by $l = 2 < N$ for every horizon $N \ge 3$ and every $\mathrm{tol} \ge 0$.
- **Formalized refutation and witness**:
  - Universal refutation (`Papers/arxiv_2012_02305/QuadraticILQRErratum.lean`): `Papers.arxiv_2012_02305.prop3_quad_ilqr_universal_refutation` (alongside `ilqrIter_quad_zero_stationary`, `nlTrajectory_ilqrIter_quad_zero_eq_zero`, and `ilqrLinA_ilqrIter_quad_zero_eq_zero`).
  - Concrete standing-hypothesis witness (`Fin 2`, $N = 3$, nonzero $G, B$, $Q_f = I_2$, $R = I_2$, $x^* = [1, 0]^\top$, $\mathrm{tol} = 1/10$, standard Lean axioms): `Papers.arxiv_2012_02305.prop3_quad_ilqr_nonvacuous_witness`.
- **Dependent remarks**: No downstream numbered theorem, proposition, or algorithm in `arXiv:2012.02305v1` depends on this Proposition; only the subsequent Section II.D narrative remarks (lines 224–227) discussing an $O(N^2)$ total cost heuristic and coarse-to-fine time-step warm-starting rely on the refuted $l \ge N$ bound and are omitted as formal claims.

---

### 2. Algorithm 1 Forward-Pass Indexing and Cost Terms (Repaired)

- **Source location**: Algorithm 1 (`Yuang-Kramer-balanced-model-reduction-iterative-linear-quadratic-regulator-2020.tex:171-178`, `arXiv:2012.02305v1`).
- **Discrepancy**: Within the forward loop (`for k = 0 to N-1`), line 172 writes $u_{k+1} = u_k + \delta u_k$ (leaving $u_0$ un-updated and writing past $u_{N-1}$ to $u_N$), line 174 writes $\delta x_{k+1} = x_{k+1}^{\mathrm{old}} - x_{k+1}$ (sign opposite to $\delta x_k = x_k^{\mathrm{new}} - x_k^{\mathrm{old}}$ assumed by eq. `(4)`), line 175 sums stage cost at $(x_{k+1}, u_{k+1})$, and line 177 writes terminal penalty $x_N^\top Q_f x_N$ omitting $x^*$.
- **Resolution and counterexample**: `Papers/arxiv_2012_02305/NonlinearControl.lean` formalizes the canonical iLQR step `Papers.arxiv_2012_02305.ilqrStep` matching eq. `(2)`, eq. `(4)`, and Proposition 2 (`u_k^{\mathrm{new}} = u_k + \delta u_k`, $\delta x_k = x_k^{\mathrm{new}} - x_k^{\mathrm{nom}}$), and proves the counterexample `Papers.arxiv_2012_02305.alg1Literal_index_shift_counterexample` showing that literal `alg1LiteralStep` fails to update $u_0$ on a 1D DT-LTI LQR problem where canonical `ilqrStep` achieves the exact optimal control $-1/2$.

---

### 3. Algorithm 2 Step 4 Pre-SVD Column Slicing (Repaired)

- **Source location**: Algorithm 2, Step 4 (`Yuang-Kramer-balanced-model-reduction-iterative-linear-quadratic-regulator-2020.tex:275`, `arXiv:2012.02305v1`).
- **Discrepancy**: Line 275 writes `U, \Sigma, V = svd(L[:, 1:r]^\top R[:, 1:r])`, slicing the Cholesky/square-root factors $L, R$ to their first $r$ columns before computing the SVD rather than computing the SVD of the full cross-product $L^\top R$ and truncating $(U, \Sigma, V)$ to the leading $r$ singular triplets (`U[:, 1:r]`, `\Sigma_{1:r}`, `V[:, 1:r]`).
- **Resolution and counterexample**: `Papers/arxiv_2012_02305/ModelReduction.lean` bridges the canonical full-SVD truncation projectors `Papers.arxiv_2012_02305.btTruncLeftProj` / `btTruncRightProj` (backed by `Matrix.btLeftProj` / `Matrix.btRightProj` and `CompactSVD.IsCompactSVD.submatrix_truncation`) and exhibits the `Fin 2` ($r = 1$) counterexample `Papers.arxiv_2012_02305.alg2Literal_slice_before_svd_counterexample` with Hurwitz-stable $A = -I_2$ and positive-definite Gramians $P, Q$, where literal `alg2LiteralSVDProduct` vanishes identically while `btHankelSingularValues L R 0 = 2 > 0` yields valid biorthogonal projections $T_l T_r = I_1$.

---

### 4. Section III.B LQG Algebraic Riccati Equations: Stabilizable/Detectable vs. Controllable/Observable

- **Source location**: Section III.B (`Yuang-Kramer-balanced-model-reduction-iterative-linear-quadratic-regulator-2020.tex:283-287`, `arXiv:2012.02305v1`).
- **Discrepancy**: Line 283 states that for stabilizable $(A, B)$ and detectable $(A, C)$, LQG-BT balances the "unique positive definite solutions $P, Q$ of the LQG algebraic Riccati equations". Continuous stabilizability and detectability guarantee unique stabilizing **positive semidefinite** solutions $P, Q \succeq 0$, whereas strict positive definiteness ($P, Q \succ 0$, needed in Step 5–6 scaling $\Sigma^{-1/2}$) requires controllability of $(A, B)$ and observability of $(A, C)$.
- **Resolution and witness**: `Papers/arxiv_2012_02305/ModelReduction.lean` proves both sharp statements—existence/uniqueness of stabilizing positive semidefinite solutions under stabilizability + detectability (`existsUnique_stabilizing_lqgControlARE`, `existsUnique_stabilizing_lqgFilterARE`) and strict positive definiteness under controllability/observability (`existsUnique_posDef_lqgControlARE_of_isObservable`, `existsUnique_posDef_lqgFilterARE_of_isControllable`, `existsUnique_lqgBalancedTruncation`)—together with the `Fin 2` sharpness witness `Papers.arxiv_2012_02305.lqgARE_stabilizable_detectable_not_posDef_witness` showing a stabilizable/detectable pair whose unique stabilizing LQG ARE solutions are singular (`P = diag(1/2, 0)`, `Q = diag(0, 1/4)`).
