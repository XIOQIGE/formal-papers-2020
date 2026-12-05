# Trust-Region Non-Conforming Dual Reduced Basis PDE Optimization (`arXiv:2012.11653v1`)

## Source & Attribution

- **Title**: *An adaptive projected Newton non-conforming dual approach for trust-region reduced basis approximation of PDE-constrained parameter optimization*
- **Author(s)**: Stefan Banholzer, Tim Keil, Luca Mechelli, Mario Ohlberger, Felix Schindler, Stefan Volkwein
- **Copyright**: Copyright © 2020 Stefan Banholzer, Tim Keil, Luca Mechelli, Mario Ohlberger, Felix Schindler, Stefan Volkwein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11653 (`arXiv:2012.11653v1`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, and analytical remarks (Remarks 1.1, 1.6, 1.9, 2.1, and 2.3; Remarks 2.8 and 3.9 are computational/discussion prose) in Sections 1–4 and Appendix A of `paper_2.tex` (`arXiv:2012.11653v1`) inside `namespace Papers.arxiv_2012_11653`, together with an end-to-end Robin elliptic PDE optimization and TR-RB global convergence witness on the unit disk $B(0, 1) \subset \mathbb{R}^2$ in $W^{1,2}(B(0, 1))$. Sections 4.3–4.4 (`Experiment 1` and `Experiment 2`) report numerical simulations and timing plots from a Python/pyMOR finite-element implementation rather than mathematical theorems and are not reproduced numerically; all mathematical ingredients from Sections 4.1–4.2 (energy inner product, min-/max-$\theta$ bounds, Robin diffusion coercivity on $W^{1,2}(\Omega)$, and the weighted $L^2(D)$-misfit functional satisfying Assumption IV) are formalized directly.
- **Statement discrepancies**: Five compiled claims in `arXiv:2012.11653v1` require side conditions, scaling/constant fixes, or index corrections (Corollary 3.2, Theorem 3.6 Eq. (3.14), Appendix A (iii)–(iv), Proposition 2.7 Eqs. (2.14)–(2.15), and Section 4.2 $\Theta(\mu)$); see [Formalization Notes](#formalization-notes) for the exact repairs and compiling counterexamples.

## Module Architecture

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| [`ProblemFormulation.lean`](Papers/arxiv_2012_11653/ProblemFormulation.lean) | Sec. 1.1–1.2, Remark 1.1, Assump. I–II, Props. 1.2 & 1.4 | `quadCost`, `primalResidual`, `dualResidual`, `lagrangian`, `IsParamSeparableBilin`, `IsParamSeparableLinear`, `primalSol`, `dualSol`, `reducedCost`, `exists_globalMin_stateConstrained`, `hasFDerivAt_primalSol`, `hasFDerivAt_dualSol` |
| [`OptimalityConditions.lean`](Papers/arxiv_2012_11653/OptimalityConditions.lean) | Sec. 1.2, Props. 1.3, 1.5, 1.7, 1.8, Remarks 1.6 & 1.9 | `reducedGradVec`, `hasGradientAt_reducedCost`, `reducedGradVec_eq_lagrangian_partial`, `first_order_optimality_conditions`, `reducedHessianCLM`, `reducedHessianMatrix`, `hasFDerivAt_reducedGradVec`, `criticalCone`, `strictLocalMinOn_of_second_order`, `pos_on_criticalCone_of_small_residual`, `strictLocalMinOn_of_small_residual` |
| [`ReducedOrderModel.lean`](Papers/arxiv_2012_11653/ReducedOrderModel.lean) | Sec. 2.1–2.2, 3.3, Remarks 2.1 & 2.3, Assump. III, Props. 2.2 & 2.4 | `fomPrimalSol`, `fomDualSol`, `fomReducedCost`, `SatisfiesTruthDiscretization`, `ncdPrimalSol`, `ncdDualSol`, `ncdReducedCost`, `ncdAuxZ`, `ncdAuxW`, `ncdSensU`, `ncdSensP`, `ncdSensZ`, `ncdSensW`, `hasGradientAt_ncdReducedCost`, `hasFDerivAt_ncdGradVec`, enrichment exactness (`*_of_mem`) |
| [`APosterioriError.lean`](Papers/arxiv_2012_11653/APosterioriError.lean) | Sec. 2.3, App. A, Eqs. (2.12)–(2.13), Props. 2.5, 2.6, 2.7 | `sensResidualPr`, `sensResidualDu`, `estDeltaPr`, `estDeltaDu`, `estDeltaCost`, `estDeltaSensPr`, `estDeltaSensDu`, `norm_fom_sub_rom_*`, `norm_ncdAuxZ_le`, `norm_ncdAuxW_le`, `norm_ncdSensZ_le`, `norm_ncdSensW_le`, `estDeltaHessianEntry` (23 terms), `spectralNorm_fom_sub_ncdHessianMatrix_le`, `argminResidualZeta`, `norm_optParam_sub_le`, counterexamples |
| [`TrustRegionDefs.lean`](Papers/arxiv_2012_11653/TrustRegionDefs.lean) | Sec. 3.1–3.2, Def. 3.1, Alg. 1, Cor. 3.2, Lemmas 3.3, 3.4, 3.5, 3.7 | `trBox`, `boxProj`, `epsActiveSet`, `projNewtonMatrix`, `posDef_projNewtonMatrix`, `agcPoint`, `SkipEnrichmentFlag`, `IsTRRBAcceptedStep`, `IsTRRBRun`, `IsTRRBRun.finite_termination_foc`, `bound_grad_of_trrbRun`, `norm_sub_boxProj_smul_ge`, `norm_sub_boxProj_pow_smul_sq_le`, `both_rb_errors_smaller`, `easdc_fulfilled` |
| [`TrustRegionConvergence.lean`](Papers/arxiv_2012_11653/TrustRegionConvergence.lean) | Sec. 3.2, Assump. VII, Thms. 3.6 & 3.8 | `uniformEquicontinuousOn_iff_metric`, `uniformEquicontinuousOn_of_eventually_eq`, `agc_linesearch_sufficient`, `agc_index_upper_bound_repaired`, `tendsto_focResidual_zero`, `focResidual_eq_zero_of_mapClusterPt`, `variational_ineq_of_mapClusterPt`, `exists_clusterPt_critical_of_trrbRun`, `trrb_fin2_nondegenerate_witness`, `agc_upper_bound_source_discrepancy_counterexample` |
| [`ModelProblem.lean`](Papers/arxiv_2012_11653/ModelProblem.lean) | Sec. 4.1–4.2, Eq. (4.1) | `energyInner`, `energyNorm`, `minThetaBound`, `minTheta_norm_coercive`, `maxThetaBound`, `maxTheta_energy_continuity`, `weightedRobinFirstEig_pos_of_pos`, `robinDiffusionBilin`, `isCoercive_robinDiffusionBilin`, `robinSourceLinear`, `modelTheta`, `modelQuadCost_eq_misfit`, `one_le_modelReducedCost`, `modelTheta_printed_counterexample`, `unitDisk_robinPDE_optimization_witness` |
| [`../arxiv_2012_11653.lean`](Papers/arxiv_2012_11653/) | Root module | Re-exports all seven modules above |

## Verification

Built and checked on a single frozen `HEAD` commit (using only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2012_11653
lake exe axioms --module Papers.arxiv_2012_11653
```

## Formalization Notes

The items below document compiled statements in `paper_2.tex` (`arXiv:2012.11653v1`) that do not hold verbatim under the stated standing assumptions alone, together with the repaired hypotheses formalized in Lean 4 and compiling counterexamples satisfying all standing assumptions of the paper.

### 1. Corollary 3.2 (`paper_2.tex:958–964`)

- **Compiled statement**: Corollary 3.2 deduces from Assumption VI (uniform Lipschitz continuity of $\nabla_\mu \hat{\mathcal{J}}_r^{(k)}$ on $\mathcal{P}$ with constant $C_L > 0$ independent of $k$) that there exists $C > 0$ such that $\|\nabla_\mu \hat{\mathcal{J}}_r^{(k)}(\mu^{(k)})\|_2 \le C$ for all $k \in \mathbb{N}$.
- **Discrepancy**: Uniform Lipschitz continuity of the gradients $\nabla_\mu \hat{\mathcal{J}}_r^{(k)}$ on $\mathcal{P}$ is invariant under adding arbitrary $k$-dependent linear terms $\langle v_k, \mu \rangle$ to $\hat{\mathcal{J}}_r^{(k)}$, which shifts $\nabla_\mu \hat{\mathcal{J}}_r^{(k)}(\mu^{(k)})$ by $v_k$ without affecting $C_L$.
- **Counterexample**: [`bound_grad_lip_only_counterexample`](Papers/arxiv_2012_11653/TrustRegionDefs.lean) constructs an explicit sequence of smooth surrogate models on $[0, 1]$ (in `Fin 1`) satisfying Assumption VI uniformly ($C_L = 1$) whose gradients grow linearly as $\|\nabla_\mu \hat{\mathcal{J}}_r^{(k)}(\mu^{(k)})\|_2 = k + 1$.
- **Repair**: [`bound_grad_of_trrbRun`](Papers/arxiv_2012_11653/TrustRegionDefs.lean) proves the uniform gradient bound $C = \sup_{\mu \in \mathcal{P}} \|\nabla_\mu \hat{\mathcal{J}}_h(\mu)\|_2 + C_L \operatorname{diam}(\mathcal{P})$ for every Algorithm 1 run (`IsTRRBRun`), using exactness of each surrogate gradient $\nabla_\mu \hat{\mathcal{J}}_r^{(k)}$ with the continuous full-order gradient $\nabla_\mu \hat{\mathcal{J}}_h$ at its enrichment anchor $\mu^{(\mathrm{ref})} \in \mathcal{P}$.

### 2. Theorem 3.6 Upper Backtracking Bound (Eq. (3.14), `paper_2.tex:1084–1087`)

- **Compiled statement**: Equation (3.14) states
  $$j_c^{(k)} \le \log_\kappa\!\left(\min\!\left\{\frac{2(1 - \kappa_{\mathrm{arm}})\kappa}{C_L},\, \frac{\eta((1 - \beta_3)\tau_{\mathrm{mac}})\kappa}{C}\right\}\right) = \log_\kappa(\theta \kappa)$$
  for the smallest index $j_c^{(k)} \in \mathbb{N}$ satisfying Eq. (3.4) (the Armijo and trust-region radius conditions (3.4a)–(3.4b)).
- **Discrepancy**: Because $\kappa \in (0, 1)$ and $j_c^{(k)} \in \mathbb{N}$ has $j_c^{(k)} \ge 0$, whenever the argument $\theta \kappa > 1$ (e.g., for small Lipschitz constant $C_L$ and gradient bound $C$ with large modulus $\eta$), we have $\log_\kappa(\theta \kappa) < 0 \le j_c^{(k)}$, so the unguarded bound fails.
- **Counterexample**: [`agc_upper_bound_source_discrepancy_counterexample`](Papers/arxiv_2012_11653/TrustRegionConvergence.lean) gives an explicit parameter choice and full `IsTRRBRun` satisfying Assumptions IV–VII and all standing hypotheses of Theorem 3.6 with $\theta \kappa > 1$, so $j_c^{(k)} = 0 > \log_\kappa(\theta \kappa)$.
- **Repair**: [`agc_index_upper_bound_repaired`](Papers/arxiv_2012_11653/TrustRegionConvergence.lean) proves the sharp bound $j_c^{(k)} \le \max(0, \log_\kappa(\theta \kappa))$ (and [`agc_index_upper_bound_of_le_inv`](Papers/arxiv_2012_11653/TrustRegionConvergence.lean) establishes the printed inequality under the side condition $\theta \kappa \le 1$), which yields $\kappa^{j_c^{(k)}} \ge \min(1, \theta \kappa)$ in [`rpow_agcIndex_ge_min`](Papers/arxiv_2012_11653/TrustRegionConvergence.lean). (In the subsequent proof of Theorem 3.8 at `paper_2.tex:1179`, $\widetilde{\kappa}$ likewise omits both the factor $\kappa$ from Eq. (3.14) and the cap $\min(1, \cdot)$; [`tendsto_focResidual_zero`](Papers/arxiv_2012_11653/TrustRegionConvergence.lean) uses $\widetilde{\kappa} = \min\{1, 2(1 - \kappa_{\mathrm{arm}})\kappa / C_L, \eta\kappa / C\}$ directly via [`rpow_agcIndex_ge_min`](Papers/arxiv_2012_11653/TrustRegionConvergence.lean).)

### 3. Appendix A Auxiliary Sensitivity Bounds (iii)–(iv) (`paper_2.tex:2203–2207`, `2280–2295`)

- **Compiled statement**: Appendix A (iii) writes the sensitivity residual at component index $i$ on the right-hand side of the bound for direction $\nu = e_l$:
  $$\|d_{\mu_l} z_{r,\mu}\| \le \underline{a_\mu}^{-1}\!\left(\|r_\mu^{\mathrm{pr}, d_{\mu_i}}(u_{r,\mu}, d_{\mu_i} u_{r,\mu})\| + \gamma_{\partial_{\mu_l} a_\mu} \|z_{r,\mu}\|\right),$$
  and Appendix A (iv) similarly writes $\|r_\mu^{\mathrm{du}, d_{\mu_i}}(u_{r,\mu}, p_{r,\mu}, d_{\mu_i} u_{r,\mu}, d_{\mu_i} p_{r,\mu})\|$ together with $\partial_\mu k_\mu, \partial_\mu a_\mu$ (without direction subscript $l$).
- **Discrepancy**: When the parameter dimension satisfies $P \ge 2$ and $i \ne l$, the $i$-th sensitivity residual can vanish identically (for example when $a_\mu$ is constant and $l_\mu$ depends only on $\mu_l$) while $z_{r,\mu} = 0$ and $\|d_{\mu_l} z_{r,\mu}\| > 0$.
- **Counterexample**: [`ncdSensZ_printed_index_counterexample`](Papers/arxiv_2012_11653/APosterioriError.lean) constructs a parameter-separable problem on $H = \mathbb{R}$, $P = 2$, $V_r^{\mathrm{pr}} = \{0\}$, $V_r^{\mathrm{du}} = \mathbb{R}$, $a_\mu(u, v) = u v$ ($\underline{a_\mu} = 1$), $l_\mu(v) = \mu_1 v$ at $\mu = 0$ with $i = 0, l = 1$, where the printed right-hand side is $0$ while $\|d_{\mu_1} z_{r,0}\| = 1$.
- **Repair**: [`norm_ncdSensZ_le`](Papers/arxiv_2012_11653/APosterioriError.lean) and [`norm_ncdSensW_le`](Papers/arxiv_2012_11653/APosterioriError.lean) establish the sharp bounds with directional index $l$ on both the sensitivity residuals and the parameter derivatives $\partial_{\mu_l} k_\mu$, $\partial_{\mu_l} a_\mu$.

### 4. Proposition 2.7 Optimal Parameter Error Bound (Eqs. (2.14)–(2.15), `paper_2.tex:703–726`)

- **Compiled statement**: Equation (2.14) assumes coercivity of $\hat{\mathcal{H}}_{h,\mu}(\bar\mu_h)$ only on the critical cone $\mathcal{C}(\bar\mu_h) \setminus \{0\}$, yet defines $\lambda_{\min}$ as the smallest eigenvalue of $\hat{\mathcal{H}}_{h,\mu}(\bar\mu_h)$ and invokes [KTV13, Theorem 3.4] on $\mathcal{B}(\bar\mu_h, r(\lambda_{\min}/2))$ to obtain Eq. (2.15): $\|\bar\mu_h - \bar\mu_r\|_2 \le \frac{2}{\lambda_{\min}} \|\zeta\|_2$.
- **Discrepancy**: If $\hat{\mathcal{H}}_{h,\mu}(\bar\mu_h)$ is positive definite on $\mathcal{C}(\bar\mu_h) \setminus \{0\}$ (so $\bar\mu_h$ is a strict local minimizer) but indefinite outside $\mathcal{C}(\bar\mu_h)$ with smallest unrestricted eigenvalue $\lambda_{\min} < 0$, then Eq. (2.14) holds with a positive critical-cone constant $\lambda_{\mathcal{C}} > 0$ even though $\bar\mu_r \in \mathcal{B}(\bar\mu_h, r) \cap \mathcal{P}$ can be a strict global minimizer of $\tilde{\mathcal{J}}_r$ arbitrarily close to $\bar\mu_h$ at which $\nabla_\mu \hat{\mathcal{J}}_h(\bar\mu_r) = 0$ (hence $\zeta = 0$ while $\|\bar\mu_h - \bar\mu_r\|_2 > 0$).
- **Counterexample**: [`argmin_criticalCone_only_counterexample`](Papers/arxiv_2012_11653/APosterioriError.lean) constructs an explicit smooth parameter-separable problem with $V = V_h = \mathbb{R}$, $P = 2$, $\mathcal{P} = [0, 1]^2$, and exact truth discretization (`SatisfiesTruthDiscretization ... 0 0 0 0`) where $\bar\mu_h = (0, 0)$ is a strict local FOM minimizer satisfying Eq. (2.14) globally on $\mathcal{C}(\bar\mu_h)$ with constant $1$, $\lambda_{\min} = -1 < 0$, and for every $r > 0$ there is a strict global ROM minimizer $\bar\mu_r = (0, \varepsilon) \in \mathcal{B}(\bar\mu_h, r) \cap \mathcal{P}$ with $\zeta = 0$ and $\|\bar\mu_h - \bar\mu_r\|_2 = \varepsilon > 0$.
- **Repair**: [`norm_optParam_sub_le`](Papers/arxiv_2012_11653/APosterioriError.lean) proves Eq. (2.15) whenever the FOM Hessian satisfies uniform directional coercivity $(\lambda_{\min}/2)\|\bar\mu_r - \bar\mu_h\|_2^2 \le \langle \bar\mu_r - \bar\mu_h, \hat{\mathcal{H}}_{h,\mu}(\mu)(\bar\mu_r - \bar\mu_h)\rangle$ along the segment $[\bar\mu_h, \bar\mu_r]$, and [`norm_optParam_sub_le_of_ball_coercive`](Papers/arxiv_2012_11653/APosterioriError.lean) deduces it from positive unrestricted coercivity of $\hat{\mathcal{H}}_{h,\mu}$ on $\mathcal{B}(\bar\mu_h, r)$ (matching the hypothesis of [KTV13, Theorem 3.4]).

### 5. Section 4.2 Scalar Objective Term $\Theta(\mu)$ (`paper_2.tex:1289, 1294, 1298`)

- **Compiled statement**: In Section 4.2, line `1289` defines $\mathcal{J}(v, \mu) = \frac{\sigma_d}{2}\int_D (v - u^{\mathrm{d}})^2 + \frac{1}{2}\sum_{i=1}^M \sigma_i(\mu_i - \mu_i^{\mathrm{d}})^2 + 1$, whereas lines `1294–1295` write
  $$\Theta(\mu) = \frac{\sigma_d}{2} \sum_{i=1}^M \sigma_i(\mu_i - \mu_i^{\mathrm{d}})^2 + \frac{\sigma_d}{2}\int_D u^{\mathrm{d}} u^{\mathrm{d}}.$$
- **Discrepancy**: Relative to line `1289` and Assumption IV (line `1298`), line `1294` multiplies the Tikhonov sum by $\sigma_d$ and omits the constant offset $+ 1$. At $v = u^{\mathrm{d}}, \mu = \mu^{\mathrm{d}}$, line `1294` gives $\mathcal{J}(u^{\mathrm{d}}, \mu^{\mathrm{d}}) = 0$ (violating Assumption IV $\mathcal{J}(v, \mu) > 0$), and for $\sigma_d \ne 1$ the parameter regularization term disagrees with line `1289`.
- **Counterexample**: [`modelTheta_printed_counterexample`](Papers/arxiv_2012_11653/ModelProblem.lean) instantiates the Section 4.2 functional on $\Omega = B(0, 1) \subset \mathbb{R}^2$ in $W^{1,2}(\Omega)$ ($D = \Omega$, $\sigma_d = 2$, $\sigma_1 = 1$, $u^{\mathrm{d}} = 0$, $\mu^{\mathrm{d}} = 0$) and proves both `quadCost Θp j k 0 0 ≤ 0` and disagreement with line `1289` at $\mu = (1)$.
- **Repair**: [`modelTheta`](Papers/arxiv_2012_11653/ModelProblem.lean) implements $\frac{1}{2}\sum_{i=1}^P \sigma_i(\mu_i - \mu_i^{\mathrm{d}})^2 + \frac{\sigma_d}{2}\int_{D \cap \Omega} (u^{\mathrm{d}})^2 + 1$ from lines `1289, 1298`, proved equivalent to the misfit + Tikhonov + $1$ form in [`modelQuadCost_eq_misfit`](Papers/arxiv_2012_11653/ModelProblem.lean) and uniformly lower-bounded by $1$ in [`one_le_modelReducedCost`](Papers/arxiv_2012_11653/ModelProblem.lean).
