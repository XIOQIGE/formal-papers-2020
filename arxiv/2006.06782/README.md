# Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition (`arXiv:2006.06782v4`)

Lean 4 (`v4.36.0`) formalization of `arXiv:2006.06782v4` (*Mathematics of Operations Research*, 2024), covering all numbered definitions, lemmas, propositions, theorems, and corollaries inside `namespace Papers.arxiv_2006_06782`.

## Source & Attribution

- **Title**: *Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition*
- **Author(s)**: You-Lin Chen, Sen Na, Mladen Kolar
- **Copyright**: Copyright © 2020 You-Lin Chen, Sen Na, Mladen Kolar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.06782v4 (`arXiv:2006.06782v4`); DOI: https://doi.org/10.1287/moor.2021.0293; *Mathematics of Operations Research* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from `arXiv:2006.06782v4`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All definitions, intermediate constructions, main theorems, corollaries, and supporting examples are formally verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s. Every numbered mathematical result in `arXiv:2006.06782v4` (Definition 1.1, Lemmas 2.1–2.3, Theorems 3.1–3.2, Corollaries 3.1–3.2, Lemmas 4.1–4.2, Proposition 4.1, Theorems 4.1–4.2, Corollaries 4.1–4.2, Proposition 5.1, Theorems 5.1–5.2, Lemma 8.1, and Lemma 9.1) is formalized, together with the Section 1.1 motivation examples (randomized coordinate descent, least-squares regression, and Gaussian least-squares regression) and the Section 2.1 SGD analysis. The prose-only Introduction remarks, Numerical Experiments (Section 6), and Conclusion (Section 7) contain no numbered theorems beyond the formalized results below.

## Module Architecture

All Lean modules live in `Papers/arxiv_2006_06782/` under `namespace Papers.arxiv_2006_06782`:

- [ConvexConjugate.lean](Papers/arxiv_2006_06782/ConvexConjugate.lean) — strong convexity and smoothness characterizations (Lemmas 2.1–2.2), Bregman divergence and Fenchel conjugate duality (Lemma 2.3), and quadratic regularizers.
- [Dissipativity.lean](Papers/arxiv_2006_06782/Dissipativity.lean) — dissipativity inequalities, tilted integral quadratic constraint (Lemma 8.1), and the RMM linear matrix equality.
- [Robustness.lean](Papers/arxiv_2006_06782/Robustness.lean) — filtered zero-mean noise, $L^2$ martingale-difference orthogonality, robustness recursion helper, and Section 2.1 SGD convergence under the growth condition.
- [GrowthConvergence.lean](Papers/arxiv_2006_06782/GrowthConvergence.lean) — adapted growth condition, Tonelli bridge for independent random-field oracles, contraction lemmas, and weighted iterate averaging (`weightedIterateAvg`).
- [LeastSquares.lean](Papers/arxiv_2006_06782/LeastSquares.lean) — growth condition and weak growth condition (Definition 1.1), randomized coordinate descent, interpolation, and least-squares regression fourth-moment bounds.
- [GaussianLeastSquares.lean](Papers/arxiv_2006_06782/GaussianLeastSquares.lean) — Tracy–Sultan Gaussian fourth-moment identity and isotropic/anisotropic Gaussian least-squares growth conditions ($\delta > 1$).
- [Recurrence.lean](Papers/arxiv_2006_06782/Recurrence.lean) — exponential contraction helpers and constant-stepsize geometric neighborhood bounds (eq. (5.4)).
- [NesterovAcceleration.lean](Papers/arxiv_2006_06782/NesterovAcceleration.lean) — Nesterov's accelerated method (NAM): dissipativity identity, potential recursion (Theorem 3.1), iterate unrolling, accelerated growth-condition convergence for $\delta \in [0, 1)$ (Corollary 3.1), and non-vacuity witness.
- [RobustMomentum.lean](Papers/arxiv_2006_06782/RobustMomentum.lean) — SNV / RMM reparametrization and parameter positivity window.
- [RobustMomentumConvergence.lean](Papers/arxiv_2006_06782/RobustMomentumConvergence.lean) — Robust Momentum Method (RMM): potential recursion on the closed regime $\theta \in (0, 1]$ and $\rho \in [1 - 1/\sqrt{\tilde\kappa}, \sqrt{1 - 1/\tilde\kappa}]$ (Theorem 3.2), sharp $\mathcal{O}(\rho^{2k} + \sigma^2)$ iterate unrolling, and both Case (a) ($\delta = 0$) and Case (b) ($\delta \in (0, 1/4)$) rates (Corollary 3.2).
- [DualAveraging.lean](Papers/arxiv_2006_06782/DualAveraging.lean) — DAM+ quadratic regularizer schedule, explicit/implicit step equivalence, lower bound (Lemma 4.1), online/dual-averaging equivalence (Proposition 4.1), upper/lower bound recursions (Lemma 4.2), and $L^2$ measurability/integrability propagation.
- [DualAveragingRobustness.lean](Papers/arxiv_2006_06782/DualAveragingRobustness.lean) — DAM+ expected gap recursion (Theorem 4.1), deterministic acceleration, and growth-condition convergence for any $\delta \ge 0$ (Corollary 4.1).
- [ImplicitDualAveraging.lean](Papers/arxiv_2006_06782/ImplicitDualAveraging.lean) — iDAM+ pathwise lower-bound step inequality (Lemma 9.1), expected gap recursion (Theorem 4.2), growth-condition convergence for $\delta \in [0, 1)$ (Corollary 4.2), and horizon-free tail averaging (Theorem 5.2).
- [SuffixAveraging.lean](Papers/arxiv_2006_06782/SuffixAveraging.lean) — horizon-free two-phase diminishing stepsize and tail-averaging scheme eq. (5.5) (Proposition 5.1), both non-asymptotic and big-$\mathcal{O}$ forms plus the noiseless $\alpha = 0$ case.
- [OptimalAveraging.lean](Papers/arxiv_2006_06782/OptimalAveraging.lean) — horizon-free tail averaging for DAM+ under any $\delta \ge 0$ (Theorem 5.1) and non-vacuity witness.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2006.06782v4`) | Lean Declaration(s) (`Papers.arxiv_2006_06782.*`) |
| :--- | :--- |
| Definition 1.1 (Growth condition) | `SatisfiesGrowthCondition`, `SatisfiesWeakGrowthCondition` (`LeastSquares`), `SatisfiesAdaptedGrowthCondition` (`GrowthConvergence`) |
| Section 1.1 examples (RCD, LSR, Gaussian LSR) | `satisfiesGrowthCondition_rcdErr`, `satisfiesGrowthCondition_lsr` (`LeastSquares`), `satisfiesGrowthCondition_gaussian_lsr` (`GaussianLeastSquares`) |
| Section 2.1 (SGD under growth condition) | `sgdStep`, `sgd_condExp_norm_sub_sq_le`, `sgd_hasRobustConvergence` (`Robustness`) |
| Lemma 2.1 (Strong convexity equivalences) | `strongConvexOn_quad_grad_upper_bound`, `strongConvexOn_inner_grad_sub_ge`, `strongConvexOn_norm_grad_sub_ge`, `sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn` (`ConvexConjugate`) |
| Lemma 2.2 (Smoothness equivalences) | `convex_lipschitzGrad_tfae`, `div_two_mul_norm_grad_sub_sq_le_bregman`, `nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad` (`ConvexConjugate`) |
| Lemma 2.3 (Fenchel conjugate & Bregman duality) | `isMaxOn_inner_sub_gradient_convexConj`, `isMaxOn_inner_sub_convexConj_grad`, `gradient_convexConj_apply_grad`, `grad_apply_gradient_convexConj`, `bregmanDivergence_eq_bregmanDivergence_convexConj`, `convexConj_le_convexConj_of_le` (`ConvexConjugate`) |
| Theorem 3.1 (NAM potential recursion) | `namPotential`, `nam_dissipativity_identity`, `nam_expected_potential_step_le` (`NesterovAcceleration`) |
| Corollary 3.1 (NAM growth-condition convergence) | `nam_cor_potential_step_le`, `nam_cor_iterate_sq_le_nonasymptotic`, `nam_cor_growth_rate`, `nam_cor_growth_rate_of_init_step`, `exists_nontrivial_nam_cor_witness` (`NesterovAcceleration`) |
| Theorem 3.2 (RMM potential recursion) | `rmmV4Potential`, `rmm_v4_potential_step_le`, `rmm_v4_noise_le_three_sq_add_one` (`RobustMomentumConvergence`) |
| Corollary 3.2 (RMM growth-condition convergence) | `rmm_expected_norm_sub_sq_le_rho_sq`, `rmm_cor_case_a`, `rmm_cor_case_b` (`RobustMomentumConvergence`) |
| Lemma 4.1 (DAM+ lower bound) | `adaLowerBound_eq_primal_ciInf`, `adaLowerBound_le`, `gradient_convexConj_adaReg`, `convexConj_adaReg_eq_inner_sub` (`DualAveraging`) |
| Proposition 4.1 (DAM+ online equivalence) | `prop_adam_other_equiv` (`DualAveraging`) |
| Lemma 4.2 (DAM+ upper/lower recursions) | `adaUpperBound_step_le`, `mul_adaLowerBound_sub_pred`, `mul_adaLowerBound_one` (`DualAveraging`) |
| Theorem 4.1 (DAM+ expected gap recursion) | `ada_expected_gap_step_le`, `ada_expected_gap_one_le`, `ada_hasRobustConvergence`, `ada_growth_step_coupled` (`DualAveragingRobustness`) |
| Corollary 4.1 (DAM+ growth-condition convergence) | `ada_cor_growth_rate` (`DualAveragingRobustness`) |
| Theorem 4.2 (iDAM+ expected gap recursion) | `iada_expected_gap_step_le_general`, `iada_hasRobustConvergence`, `exists_nontrivial_iada_hasRobustConvergence` (`ImplicitDualAveraging`) |
| Corollary 4.2 (iDAM+ growth-condition convergence) | `iada_cor_growth_rate` (`ImplicitDualAveraging`) |
| Proposition 5.1 (Horizon-free tail averaging) | `horizonFreeStep`, `horizonFreeWeight`, `horizonFreeWeightSum`, `horizonFree_averaging_nonasymptotic`, `horizonFree_averaging_bound`, `horizonFree_averaging_noiseless` (`SuffixAveraging`) |
| Theorem 5.1 (Horizon-free tail averaging for DAM+) | `adaScheduleWeight_coupled_all`, `ada_tail_averaging_nonasymptotic`, `ada_tail_averaging`, `ada_tail_averaging_noiseless`, `exists_nontrivial_ada_tail_averaging` (`OptimalAveraging`) |
| Theorem 5.2 (Horizon-free tail averaging for iDAM+) | `iadaScheduleWeight_horizonFree`, `iada_v4_recurrence`, `iada_tail_averaging_nonasymptotic`, `iada_tail_averaging`, `iada_tail_averaging_noiseless` (`ImplicitDualAveraging`) |
| Lemma 8.1 (Tilted integral quadratic constraint) | `iqcResidual_nonneg`, `iqc_pointwise_lower_bound`, `iqc_two_point_lower_bound` (`Dissipativity`) |
| Lemma 9.1 (iDAM+ lower-bound step inequality) | `iadaLowerBound_step_ge`, `iadaGap_step_le` (`ImplicitDualAveraging`) |

## Formalization Notes

The Lean formalization faithfully captures every statement and proof of `arXiv:2006.06782v4`, while making a small number of standard regularity and boundary hypotheses explicit:

- **Hilbert-space generality and regularizer parameter $m_0$**: All results are proved over general real inner product / Hilbert spaces $E$ (specializing immediately to $\mathbb{R}^d$), and the DAM+ and iDAM+ gap analyses in `DualAveraging.lean`, `DualAveragingRobustness.lean`, and `ImplicitDualAveraging.lean` support general initial regularization $m_0 \ge 0$, recovering the paper's $m_0 = 0$ convention as a special case.
- **Boundary condition-number guards in Corollaries 3.1, 3.2(a), 4.1, 4.2 and Theorem 5.2**:
  - In **Corollary 3.1** (`NesterovAcceleration.lean`), for arbitrary $(y_0, y_1)$ the big-$\mathcal{O}$ iterate bound `nam_cor_growth_rate` assumes $(1 - \delta) m < (1 + \delta) L$ so that $q = 1 - \sqrt{(1 - \delta)/((1 + \delta)\kappa)} > 0$. Under standard one-step initialization $x_0 = y_0$ and $y_1 = y_0 - \eta(\nabla f(y_0) + \varepsilon_0)$, `nam_cor_growth_rate_of_init_step` removes this guard and covers every $0 < m \le L$ and $\delta \in [0, 1)$, including the degenerate boundary $m = L, \delta = 0$ ($q = 0$).
  - In **Corollary 3.2(a)** (`RobustMomentumConvergence.lean`, `rmm_cor_case_a`), we assume $m < L$ ($\kappa > 1$) so that $\rho = 1 - 1/\sqrt{\kappa} \in (0, 1)$ and the RMM Lyapunov weight $\lambda > 0$, consistent with the standing parameter regime $\theta m < L$. In **Corollary 3.2(b)** (`rmm_cor_case_b`), $\delta \in (0, 1/4)$ automatically implies $\theta = 1/2 - \sqrt{\delta} \in (0, 1/2)$ and $\theta m < L$ for all $0 < m \le L$.
  - In **Corollary 4.1** (`DualAveragingRobustness.lean`, `ada_cor_growth_rate`), we make explicit $m < L(1 + \delta)^2$ so that $a_k / A_k = 1 / ((1 + \delta)\sqrt{\kappa}) < 1$ is realizable by positive weights $a_k > 0$.
  - In **Corollary 4.2** and **Theorem 5.2** (`ImplicitDualAveraging.lean`, `iada_cor_growth_rate` and `iada_tail_averaging`), we make explicit $m(1 - \delta) < L(1 + \delta)$ so that $\gamma_4 = \sqrt{(1 + \delta)\kappa / (1 - \delta)} > 1$ and $a_k / A_k \le 1/\gamma_4 < 1$ is realizable by positive weights.
- **Horizon-free schedule parameter $\alpha$ and noiseless regime in Section 5**:
  - In **Proposition 5.1** (`SuffixAveraging.lean`), we avoid assuming $\gamma_4 / \alpha \in \mathbb{Z}$ by using the ceiling phase-switch index $k_0 = \lceil \gamma_4 / \alpha \rceil$ in both `horizonFree_averaging_nonasymptotic` and `horizonFree_averaging_bound`.
  - The big-$\mathcal{O}$ statements `horizonFree_averaging_bound`, `ada_tail_averaging`, and `iada_tail_averaging` assume $\sigma^2 > 0$ ($\gamma_3 > 0$) when $\alpha > 0$, because a positive Phase-2 switch incurs an $\mathcal{O}(1/k)$ initial-bias term that is absorbed by $(\sigma^2 \log k)/k$ when $\sigma^2 > 0$. In the noiseless regime $\sigma^2 = 0$, following the paper's remark in Section 5 to choose $\alpha = 0$, the companion theorems `horizonFree_averaging_noiseless`, `ada_tail_averaging_noiseless`, and `iada_tail_averaging_noiseless` recover pure exponential decay for all $k \ge 1$.
  - In **Theorems 5.1 and 5.2**, we restrict the tuning parameter to $0 < \alpha \le \gamma_1$ (covering the paper's natural choice $\alpha = \gamma_1$), which is the exact condition guaranteeing the standing stepsize cap $r_k \le 1/\gamma_4$ of eq. (5.2) across the phase transition (`exists_alpha_gt_gamma1_violates_step_cap`).
