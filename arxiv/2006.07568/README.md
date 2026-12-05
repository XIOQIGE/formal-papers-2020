# Primal-Dual Path-Following Methods and the Trust-Region Updating Strategy for Linear Programming with Noisy Data (`arXiv:2006.07568`)

Lean 4 formalization of the continuous Newton flow analysis, rank-revealing column-pivoted QR preprocessing, primal–dual path-following trust-region algorithm (`PFMTRLP`), and global convergence theory from Xin-long Luo and Yi-yan Yao, *"Primal-dual path-following methods and the trust-region updating strategy for linear programming with noisy data"* (`arXiv:2006.07568`).

## Formalization Notes

Source inspected: `ptctrlp_jcm.tex` (Xin-long Luo and Yi-yan Yao, *"Primal-dual path-following methods and the trust-region updating strategy for linear programming with noisy data"*, `arXiv:2006.07568`, submitted `2020-06-13`, updated `2021-02-22`).

### 1. Unclamped Step-Size Threshold in Lemma 3.1

- **Source location**: Section 3, Lemma 3.1 (`ptctrlp_jcm.tex`, lines 834–920), equations (54)–(56).
- **Source statement**: For $(x_k, y_k, s_k) \in \mathbb{N}_{-\infty}(\gamma)$ and continuation Newton direction $(\Delta x_k, \Delta y_k, \Delta s_k)$, Lemma 3.1 defines
  $$\delta_k = \frac{(1 - \gamma)\sigma_k \mu_k}{(\beta_{\max}^k)^2}, \qquad \beta_{\max}^k = \max_{1 \le i \le n} \{|\Delta x_k^i|, |\Delta s_k^i|\},$$
  and concludes that $(x_k(\alpha), y_k(\alpha), s_k(\alpha)) \in \mathbb{N}_{-\infty}(\gamma)$ whenever $0 < \alpha \le \delta_k$.
- **Note**: Equation (54) bounds $(1 - \alpha) x_k^i s_k^i$ below by $(1 - \alpha)\gamma \mu_k$, which requires $1 - \alpha \ge 0$ (i.e., $\alpha \le 1$). When $\delta_k > 1$, values $\alpha \in (1, \delta_k]$ can make $1 - \alpha < 0$, causing coordinates of $x_k(\alpha)$ or $s_k(\alpha)$ to become negative and violating $X_k(\alpha)S_k(\alpha)e \ge \gamma \mu_k(\alpha)e$.
- **Compiling counterexample**: `Papers.arxiv_2006_07568.lemma_3_1_unclamped_delta_counterexample` in [NeighborhoodBounds.lean](Papers/arxiv_2006_07568/NeighborhoodBounds.lean). On the $1 \times 2$ full-row-rank strictly feasible system
  $$A = \begin{bmatrix} 1 & 1 \end{bmatrix}, \quad b = [101], \quad c = \begin{bmatrix} 100 \\ 1 \end{bmatrix}, \quad \gamma = \frac{1}{1000}, \quad z = \left(\begin{bmatrix} 1 \\ 100 \end{bmatrix}, [0], \begin{bmatrix} 100 \\ 1 \end{bmatrix}\right) \in \mathbb{N}_{-\infty}(\gamma),$$
  the unclamped threshold satisfies $\delta = \mathrm{unclampedDelta} > 2$, whereas at $\alpha = 2$ we have $(z + 2 \cdot \Delta z)_x^0 = -8809 / 10001 < 0$, $(z + 2 \cdot \Delta z)_x^0 (z + 2 \cdot \Delta z)_s^0 < \gamma \mu(z + 2 \cdot \Delta z)$, and $z + 2 \cdot \Delta z \notin \mathbb{N}_{-\infty}(\gamma)$.
- **Formalized statement**: Clamping the threshold at $1$,
  $$\tilde{\delta}_k = \min\left(1, \frac{(1 - \gamma)\sigma_k \mu_k}{(\beta_{\max}^k)^2}\right)$$
  (formalized as `repairedDelta`, and $1$ when $\beta_{\max}^k = 0$), guarantees $(x_k(\alpha), y_k(\alpha), s_k(\alpha)) \in \mathbb{N}_{-\infty}(\gamma)$ for all $0 < \alpha \le \tilde{\delta}_k$ (`mem_oneSidedNbhd_of_le_repairedDelta` and `exists_pos_delta_mem_oneSidedNbhd`).

### 2. Per-Step Contraction on Rejected Steps in Theorem 3.1 (and Trial Positivity in Lemma 3.4)

- **Source location**: Section 3, proof of Theorem 3.1 (`ptctrlp_jcm.tex`, lines 1248–1256), equation (76), and proof of Lemma 3.4 (`ptctrlp_jcm.tex`, lines 1196–1223), equation (73).
- **Source statement**: In the proof of Theorem 3.1, equation (76) writes
  $$\mu_{k+1} = \mu_k(\alpha_k) = (1 - (1 - \sigma_k)\alpha_k)\mu_k \le \left(1 - 0.95 \frac{C_{\Delta t}}{1 + C_{\Delta t}}\right) \mu_k$$
  for every $k = 0, 1, 2, \dots$. Similarly, in Lemma 3.4, equation (73) checks only $|\rho_k - 1| \le \eta_1 = 0.25$ for $\Delta t_k \le \frac{0.95 C_\mu \eta_1}{C_{\Delta x} C_{\Delta s}}$ when invoking the doubling branch of equation (32).
- **Note**: In Algorithm 1 (`ptctrlp_jcm.tex`, lines 797–803; equation (34)), if a trial step fails either $\rho_k \ge \eta_a$ or $(x_{k+1}^{\mathrm{trial}}, s_{k+1}^{\mathrm{trial}}) > 0$, the step is rejected and $(x_{k+1}, y_{k+1}, s_{k+1}) = (x_k, y_k, s_k)$, so $\mu_{k+1} = \mu_k$ rather than $\mu_k(\alpha_k)$. Likewise, the doubling rule in equation (32) requires $(x_{k+1}^{\mathrm{trial}}, s_{k+1}^{\mathrm{trial}}) > 0$ in addition to $|\rho_k - 1| \le \eta_1$.
- **Compiling counterexample**: `Papers.arxiv_2006_07568.theorem_3_1_single_step_contraction_counterexample` in [GlobalConvergence.lean](Papers/arxiv_2006_07568/GlobalConvergence.lean). On the $1 \times 3$ full-row-rank system
  $$A = \begin{bmatrix} 1 & 1 & 1 \end{bmatrix}, \quad b = [3], \quad c = \begin{bmatrix} 1 \\ 10 \\ 10 \end{bmatrix}, \quad \gamma = \frac{1}{1000}, \quad z_0 = \left(\begin{bmatrix} 1 \\ 1 \\ 1 \end{bmatrix}, [0], \begin{bmatrix} 1 \\ 10 \\ 10 \end{bmatrix}\right) \in \mathbb{N}_{-\infty}(\gamma), \quad \Delta t_0 = \frac{9}{10},$$
  the initial trial slack satisfies $(s_0^{\mathrm{trial}})_0 = -7 / 380 < 0$. Hence Algorithm 1 rejects the $k = 0$ trial step, sets $z_1 = z_0$ and $\Delta t_1 = 9 / 20$, and yields $\mu_1 = \mu_0 = 7$, giving a counterexample to $\mu_1 \le \bigl(1 - 0.95 \frac{C_{\Delta t}}{1 + C_{\Delta t}}\bigr) \mu_0$ for every $C_{\Delta t} > 0$.
- **Amended proof**: Both Lemma 3.4 and Theorem 3.1 remain true as stated:
  - In `exists_timeStep_lower_bound` (Lemma 3.4), defining $C_{\mathrm{thr}} = \min\bigl(\frac{0.95 C_\mu \eta_1}{C_{\Delta x} C_{\Delta s}}, \frac{C_{\min}}{\max(C_{\Delta x}, C_{\Delta s})}\bigr)$ and $C_{\Delta t} = \min(\Delta t_0, \frac{1}{2} C_{\mathrm{thr}}) > 0$ ensures that whenever $\Delta t_k < C_{\mathrm{thr}}$, both $|\rho_k - 1| \le 0.25$ and $(x_{k+1}^{\mathrm{trial}}, s_{k+1}^{\mathrm{trial}}) > 0$ hold, so $\Delta t_{k+1} = 2\Delta t_k$.
  - In `tendsto_compMeasure_zero` and `tendsto_compVecNorm_zero` (Theorem 3.1), $\mu_k$ is monotonically non-increasing across all iterations (`compMeasure_pfmtrlpSeq_antitone`) and every rejected step halves $\Delta t_k$, so $\Delta t_k \ge C_{\Delta t} > 0$ forces infinitely many accepted steps, each contracting $\mu_k$ by at least $1 - 0.95 \frac{C_{\Delta t}}{1 + C_{\Delta t}}$, driving $\mu_k \to 0$ and $\|X_k s_k\|_2 \to 0$.

## Source & Attribution

- **Title**: *Primal-dual path-following methods and the trust-region updating strategy for linear programming with noisy data*
- **Author(s)**: Xin-long Luo, Yi-yan Yao
- **Copyright**: Copyright © 2020 Xin-long Luo, Yi-yan Yao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.07568 (`arXiv:2006.07568`); arXiv math.OC (submitted 2020-06-13, updated 2021-02-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Coverage**: Formalizes all mathematical definitions, properties, algorithms, lemmas, and theorems in Sections 1–3 of `ptctrlp_jcm.tex` (Section 4 reports numerical experiments in MATLAB and Section 5 states conclusions).
- **Statement Discrepancies & Repairs**: Two intermediate steps in Section 3 require refinement as written in the preprint (see `## Formalization Notes` for exact citations, compiling counterexamples, and repaired proofs):
  1. **Lemma 3.1 (equations (54)–(56))**: The step-size threshold $\delta_k$ must be clamped at $1$ (`repairedDelta`) so that $1 - \alpha \ge 0$ preserves positivity and neighborhood membership when $\delta_k > 1$.
  2. **Theorem 3.1 (equation (76)) & Lemma 3.4 (equation (73))**: Rejected trial steps in Algorithm 1 leave $(x_{k+1}, y_{k+1}, s_{k+1}) = (x_k, y_k, s_k)$ and $\mu_{k+1} = \mu_k$ unchanged rather than contracting in a single step; global convergence $\mu_k \to 0$ holds unconditionally because every rejected step halves $\Delta t_k$, forcing infinitely many accepted steps under the lower bound $\Delta t_k \ge C_{\Delta t} > 0$ (whose threshold $C_{\mathrm{thr}}$ also guards trial positivity alongside $|\rho_k - 1| \le \eta_1$).

## Section-to-Module Mapping

| Source Section (`ptctrlp_jcm.tex`) | Lean Module | Main Declarations (`Papers.arxiv_2006_07568`) |
|:--- |:--- |:--- |
| Section 1 & Subsection 2.1 (KKT, central-path duality, continuous Newton flow, Property 2.1) | [ContinuousNewtonFlow.lean](Papers/arxiv_2006_07568/ContinuousNewtonFlow.lean) | `PrimalDualSpace`, `ResidualSpace`, `kktResidual`, `perturbedKktResidual`, `kktJacobianCLM`, `hasFDerivAt_perturbedKktResidual`, `StrictlyFeasible`, `IsKktOptimal`, `isKktOptimal_iff_lpOptimal`, `centralPath_dualityGap_and_suboptimality`, `IsContinuousNewtonFlowOn`, `IsContinuousNewtonFlow`, `perturbedKktResidual_along_flow`, `tendsto_norm_perturbedKktResidual_zero`, `perturbedKktResidual_eq_zero_of_mapClusterPt`, `not_tendsto_perturbedKktResidual_sol_finite_interval`, `exists_continuousNewtonFlow_solution` |
| Subsection 2.4 (Rank-revealing column-pivoted QR, least-squares reduction, KKT recovery) | [RankDeficientQR.lean](Papers/arxiv_2006_07568/RankDeficientQR.lean) | `QRColumnPivot`, `exists_qrColumnPivot`, `norm_sq_mulVec_sub_eq_reduced`, `exists_reduced_leastSquares_sol`, `isLeastSquares_iff_exists_reduced_sol`, `mulVec_eq_iff_reduced_of_consistent`, `reducedLP_isPrimalFeasible_iff`, `reducedLP_isPrimalOptimal_iff`, `recoverKkt_general`, `recoverKkt_of_consistent`, `exists_qrColumnPivot_rank_deficient_witness` |
| Subsections 2.2–2.3 & Algorithm 1 (`PFMTRLP` step, normal/QR subsystems, trust-region ratio, stateful loop) | [AlgorithmAndStep.lean](Papers/arxiv_2006_07568/AlgorithmAndStep.lean) | `PrimalDualPoint`, `StrictlyFeasiblePoint`, `avgResidualMu`, `centeringSigma`, `IsContinuationNewtonStep`, `existsUnique_isContinuationNewtonStep`, `continuationNewtonDir`, `normalSubsystems_of_qr`, `perturbedResidualNorm`, `linearizedResidualNorm_eq_of_isContinuationNewtonStep`, `trustRegionRatio`, `abs_trustRegionRatio_sub_one_le`, `nextTimeStep`, `PfmtrlpIterate`, `pfmtrlpNext`, `pfmtrlpSeq`, `pfmtrlpSeq_strictlyFeasible`, `PfmtrlpLoopState`, `pfmtrlpLoopIter`, `pfmtrlpLoopIter_point_dt_eq` |
| Section 3, Lemmas 3.1–3.3 (One-sided neighborhood $\mathbb{N}_{-\infty}(\gamma)$, iterate bounds, Newton step bounds) | [NeighborhoodBounds.lean](Papers/arxiv_2006_07568/NeighborhoodBounds.lean) | `OneSidedNbhd`, `mem_oneSidedNbhd_iff`, `betaMax`, `unclampedDelta`, `repairedDelta`, `mem_oneSidedNbhd_of_le_repairedDelta`, `exists_pos_delta_mem_oneSidedNbhd`, `lemma_3_1_unclamped_delta_counterexample`, `compMeasure_pfmtrlpSeq_antitone`, `exists_coord_bounds_of_oneSidedNbhd`, `exists_singularValue_bounds_of_hasFullRowRank`, `normalMatrix_quadratic_bounds`, `exists_newtonDir_norm_bounds` |
| Section 3, Lemma 3.4 & Theorem 3.1 (Step-size lower bound, global convergence, end-to-end QR + PFMTRLP pipeline) | [GlobalConvergence.lean](Papers/arxiv_2006_07568/GlobalConvergence.lean) | `exists_timeStep_lower_bound`, `tendsto_compMeasure_zero`, `tendsto_compVecNorm_zero`, `tendsto_kktResidual_zero_of_oneSidedNbhd`, `theorem_3_1_single_step_contraction_counterexample`, `rankDeficientNoisyLP_pfmtrlp_convergence`, `intended_domain_rankDeficient_noisy_witness` |
