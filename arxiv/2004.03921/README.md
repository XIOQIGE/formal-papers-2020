# Differentially Private Optimal Power Flow for Distribution Grids (`arXiv:2004.03921v2`)

## Source & Attribution

- **Title**: *Differentially Private Optimal Power Flow for Distribution Grids*
- **Author(s)**: Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck, Pierre Pinson, Jalal Kazempour
- **Copyright**: Copyright © 2020 Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck, Pierre Pinson, Jalal Kazempour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.03921 (`arXiv:2004.03921v2`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory formalizes the mathematical models, definitions, algorithms, lemmas, and theorems of
Dvorkin, Fioretto, Van Hentenryck, Pinson, and Kazempour (`arXiv:2004.03921v2`) in Lean 4 inside
`namespace Papers.arxiv_2004_03921` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms or open-conjecture assumptions.

- **Formalized content**: Sections I–V, Section VI-E (Algorithm 2 output-perturbation comparison),
  Appendix A, and Appendix B of `root.tex` (`arXiv:2004.03921v2`).
  Two general reusable mathematical modules developed for this work reside in `PaperLib`:
  - `PaperLib.InformationTheory.DifferentialPrivacy.WeightedGaussianMechanism`: product and
    diagonal Euclidean Gaussian measures, pure $(\varepsilon, 0)$-privacy impossibility, and
    coordinate-weighted differential privacy Gaussian mechanisms (extending Dwork and Roth 2014,
    Theorem A.1 and Chatzikokolakis et al. 2013).
  - `PaperLib.Optimization.Stochastic.GaussianConic`: second-order cone reformulation,
    convexity, and sharpness for linear Gaussian chance constraints (Boyd and Vandenberghe 2004,
    §4.4.2) together with closed-form Gaussian Expected Shortfall ($\mathrm{CVaR}$) and its conic
    epigraph (Rockafellar and Uryasev 2000; Shapiro, Dentcheva, and Ruszczyński 2009).
- **Empirical scope boundary & statement refinements**: Numerical simulation plots and benchmark
  tables on the 15-bus test feeder in Sections VI-A through VI-D are empirical illustrations and
  are not re-tabulated; the analytical properties they demonstrate (leaf-only perturbation variance
  reduction, mean–$\mathrm{CVaR}$ optimality-loss trade-offs, and $\ge 1 / 2$ boundary
  infeasibility of output perturbation) are proved directly. Four statement refinements — covering
  downstream voltage-leverage flow sensitivity in Lemma 2, multi-line joint covariance rank in
  Theorem 2, epigraph slack in `TaV-CC-OPF`, and heterogeneous power factors at the root bus — are
  paired with compiling counterexamples and sharp repaired theorems under
  `## Formalization Notes` below.

## Section-to-Module Mapping

| Paper Section (`arXiv:2004.03921v2`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §I Def. 1, §II-B Def. 2, Thm. 1 | `Papers/arxiv_2004_03921/PrivacyGuarantees.lean` | `ProtectsCustomerPrivacy`, `IsWeightedDifferentiallyPrivateOn`, `ProtectsCustomerPrivacyOn`, `isWeightedDifferentiallyPrivateOn_iff_measureReal_le`, `weightedL2Sensitivity`, `weightedL2SensitivityOn`, `isWeightedDifferentiallyPrivate_gaussianMechanism_of_sSup`, `isWeightedDifferentiallyPrivateOn_gaussianMechanism_of_sSup` |
| §II-A Deterministic `LinDistFlow` OPF, §IV-A Affine DER Policies, App. A | `Papers/arxiv_2004_03921/RadialGrid.lean` | `DistributionFeeder`, `OPFDispatch`, `IsDOPFFeasible`, `IsDOPFOptimal`, `isDOPFFeasible_iff_isLinDistFlowFeasible`, `IsBalancedPolicy`, `randDispatch`, `flowResponseVec_rhoP_self`, `localPolicy`, `substationPolicy` |
| §IV-B Chance-Constrained OPF, §IV-C Alg. 1 | `Papers/arxiv_2004_03921/ChanceConstrainedOPF.lean` | `integral_dopfCost_randGenP`, `FlowPolygon`, `diamondFlowPolygon`, `IsProbCCOPFFeasible`, `IsCCOPFFeasible`, `isProbCCOPFFeasible_iff_isCCOPFFeasible`, `convex_isCCOPFFeasible`, `IsCCOPFFeasible.isDOPFFeasible`, `privacyNoiseScale`, `randActiveFlowLaw`, `randLineFlowLaw` |
| App. B Lemma 1, Remark 1, Lemma 2, reactive root balance | `Papers/arxiv_2004_03921/FlowSensitivity.lean` | `sigma_le_std_randFlowP_of_isBalancedPolicy`, `sigma_le_std_randFlowP_of_isCCOPFOptimal`, `lemma2_voltage_leverage_counterexample`, `abs_sub_fP_le_of_fixed_nonSlack_gen`, `abs_sub_fP_le_of_meritOrder_dopfOptimal`, `isDOPFBalanced_randDispatch_iff_sum_rhoQ_eq_zero`, `nonuniform_tanPhi_reactive_root_counterexample` |
| §IV-C & App. B Thm. 2, §VI-E Alg. 2 | `Papers/arxiv_2004_03921/PrivacyGuarantees.lean` | `theorem2_joint_flow_rank_counterexample`, `isApproxIndistinguishable_randLineFlowLaw`, `measureReal_randLineFlowLaw_le`, `isApproxIndistinguishable_twoBus_ccopf`, `isWeightedDifferentiallyPrivateOn_twoBus_ccopf`, `twoBus_ccopf_privacy_nonvacuous`, `isWeightedDifferentiallyPrivate_localPolicy_spherical`, `isWeightedDifferentiallyPrivateOn_localPolicy_spherical`, `half_le_infeasible_outputPerturbation_of_tight_flow` |
| §V-A `ToV-CC-OPF`, `TaV-CC-OPF`, §V-B `CVaR-CC-OPF` | `Papers/arxiv_2004_03921/MechanismExtensions.lean` | `IsToVCCOPFFeasible`, `isToVCCOPFOptimal_iff_min_std`, `IsTaVCCOPFFeasible`, `tav_epigraph_slack_counterexample`, `t_and_tau_eq_of_isTaVCCOPFOptimal_of_actual_std_ge`, `leafPerturbation_variance_reduction`, `rvExpectedShortfall_dopfCost_randGenP`, `isCVaRCCOPFOptimal_iff_min_mean_cvar`, `branchingFourBus_all_models_nonvacuous` |

## Formalization Notes

All notes below refer to the compiled source `root.tex` of
`arXiv:2004.03921v2`. Each item pairs a compiling Lean 4 counterexample (proved under standard
Lean axioms) on genuine radial distribution grid carriers with the corresponding sharp repaired
statement.

### 1. Downstream Voltage-Leverage Sensitivity in Appendix B, Lemma 2 (, `root.tex:854–904`, `arXiv:2004.03921v2`)

- **Discrepancy**: Lemma 2 states that for any two $\beta$-adjacent active load datasets $D$ and
  $D'$ differing at customer $i$ by at most $\beta_i > 0$, the optimal deterministic `LinDistFlow`
  OPF active branch flows satisfy
  $\max_{\ell \in \mathcal{L}} \lvert \mathcal{M}(D)_{|f_\ell^p} - \mathcal{M}(D')_{|f_\ell^p}
  \rvert \le \beta_i$. The proof in Eq. differentiates $f_\ell^{p\star}$
  and notes $\partial f_\ell^{p\star} / \partial d_i^p = 1 - \sum_{k \in \{\ell\} \cup
  \mathcal{D}_\ell} \partial g_k^{p\star} / \partial d_i^p \le 1$ when the generator sensitivities
  are nonnegative, without bounding the derivative from below by $-1$. On a 3-bus radial feeder
  $0 \to 1 \to 2$ with lateral resistance $r_2 > r_1 > 0$, a binding lower voltage limit at bus $2$
  ($u_2 \ge \underline{v}_2^2$) with bus-$2$ generation at its upper bound forces bus-$1$
  generation to ramp at rate $(r_1 + r_2) / r_1 = 1 + r_2 / r_1 > 2$ per unit increase in $d_2^p$,
  so $\lvert \Delta f_1^{p\star} \rvert = (r_2 / r_1)\,\beta_2 > \beta_2$.
- **Counterexample**: `Papers.arxiv_2004_03921.lemma2_voltage_leverage_counterexample`
  (`Papers/arxiv_2004_03921/FlowSensitivity.lean`) constructs a 3-bus `pathFeeder` with strictly
  positive impedances ($r_1 = 1/20$, $r_2 = 1/10$, $x_1 = x_2 = 1/20$), strict generation and
  voltage bounds ($\underline{g}_i^p < \overline{g}_i^p$, $\underline{g}_i^q < \overline{g}_i^q$,
  $0 < \underline{v}_i < 1 < \overline{v}_i$), positive costs ($c_i > 0$), $\beta_2 = 1/10$, and
  unique global `D-OPF` minimizers on $D \sim_\beta D'$ satisfying
  $\lvert f_1^{p\star}(D) - f_1^{p\star}(D') \rvert = 2/10 = 2\beta_2 > \beta_2$.
- **Sharp repair**: `Papers.arxiv_2004_03921.abs_sub_fP_iff_subtree_gen_response` gives the exact
  characterization in terms of subtree active generation response, specialized unconditionally to
  fixed/saturated non-slack DER outputs (`abs_sub_fP_le_of_fixed_nonSlack_gen`, matching Eq.
  ) and to unconstrained-voltage/flow economic merit-order `D-OPF` dispatch with
  injective nodal costs (`abs_sub_fP_le_of_meritOrder_dopfOptimal`).

### 2. Joint Vector vs. Per-Line Marginal Privacy in Section IV-C, Theorem 2 (, `root.tex:331–335`, `482–495`, `907–925`, `arXiv:2004.03921v2`)

- **Discrepancy**: Section III (`root.tex:331–335`) and Theorem 2 state
  $(\varepsilon, \delta)$-differential privacy for the joint active branch-flow vector release in
  $\mathbb{R}^{\lvert\mathcal{L}\rvert}$ under componentwise calibration $\sigma_i \ge \beta_i
  \sqrt{2\ln(1.25/\delta)} / \varepsilon$, whereas the proof in Appendix B (`root.tex:907–925`, and
  the prose at `root.tex:480–481`) establishes the one-dimensional Gaussian calibration on each
  individual line flow $\tilde{f}_i^p$ separately. On multi-line radial trees ($\lvert\mathcal{L}\rvert
  \ge 2$), whenever an intermediate bus $1$ operates with zero active recourse flexibility at
  `CC-OPF` optimality (for example, a passive bus with $\underline{g}_1^p = \overline{g}_1^p = 0$,
  or even with strict capacity $0 = \underline{g}_1^p < \overline{g}_1^p$ when higher marginal
  cost $c_1 > c_0 = c_2$ forces $g_1^{p\star} = \underline{g}_1^p = 0$), chance constraints
  (–) force $\rho_1^p = 0$, so Kirchhoff's
  flow balance gives $\tilde{f}_1^p(\xi) - \tilde{f}_2^p(\xi) = d_1^p$ deterministically for all
  $\xi \in \mathbb{R}^2$. The joint covariance on $\mathbb{R}^2$ is then rank-deficient and
  separates $\beta$-adjacent datasets with probability $1$ versus $0$ on an affine hyperplane.
- **Counterexample**: `Papers.arxiv_2004_03921.theorem2_joint_flow_rank_counterexample`
  (`Papers/arxiv_2004_03921/PrivacyGuarantees.lean`) constructs a 3-bus radial feeder for arbitrary
  $\varepsilon, \delta \in (0, 1)$ satisfying all strict capacity, voltage-bound, and positive-cost
  standing assumptions on which every pair of `CC-OPF` optimal solutions satisfies both Lemma 1 and
  $\lvert \Delta f_\ell^{p\star} \rvert \le \beta_1$, yet the measurable hyperplane $\{f \in
  \mathbb{R}^2 : f_1 - f_2 = 1\}$ has probability $1$ under $D$ and $0$ under $D'$, refuting joint
  $(\varepsilon, \delta)$-indistinguishability.
- **Sharp repairs**: `Papers/arxiv_2004_03921/PrivacyGuarantees.lean` proves (i) per-line marginal
  $(\varepsilon, \delta)$-indistinguishability on arbitrary radial trees under dataset-independent
  balanced recourse (`isApproxIndistinguishable_randLineFlowLaw` and `measureReal_randLineFlowLaw_le`,
  matching the Appendix B proof), (ii) pairwise (`isApproxIndistinguishable_twoBus_ccopf`) and
  feasible-load-domain $(\varepsilon, \delta)$-differential privacy
  (`isWeightedDifferentiallyPrivateOn_twoBus_ccopf`, `protectsCustomerPrivacyOn_twoBus_ccopf`, and
  its non-vacuous compact-interval witness `twoBus_ccopf_privacy_nonvacuous`) on 2-bus feeders
  where `(2b)` uniquely fixes $\alpha$ (`eq_of_isBalancedPolicy_fin_one`), and (iii) unrestricted and
  feasible-domain joint $\mathbb{R}^n$ $(\varepsilon, \delta)$-differential privacy on arbitrary
  radial trees under `localPolicy` where the flow response matrix equals $-I_n$
  (`isWeightedDifferentiallyPrivate_localPolicy_spherical`,
  `isWeightedDifferentiallyPrivateOn_localPolicy_spherical`,
  `isWeightedDifferentiallyPrivate_localPolicy_spherical_of_line_bound`,
  `isWeightedDifferentiallyPrivateOn_localPolicy_spherical_of_line_bound`, and
  `isApproxIndistinguishable_localPolicy_single`).

### 3. Epigraph Slack in Section V-A2 `TaV-CC-OPF` (, `root.tex:543–553`, `arXiv:2004.03921v2`)

- **Discrepancy**: In `TaV-CC-OPF`, the auxiliary variable
  $t_\ell$ enters via the upper-bound second-order cone inequality $\lVert [\rho_\ell^p + \sum_{i \in
  \mathcal{D}_\ell} \rho_i^p]\hat{\sigma} \rVert_2 \le t_\ell$,
  while $\lvert t_\ell - \sigma_\ell \rvert \le \tau_\ell$
  penalizes the distance from $t_\ell$ to the target $\sigma_\ell$, and `root.tex:552–553` notes an
  a posteriori check $t_\ell \ge \sigma_\ell$. Whenever the actual flow standard deviation under
  $\hat{\sigma}$ is strictly below $\sigma_\ell$ (including under strictly positive perturbation
  noise such as $\hat{\sigma}_1 = 1/2 < 1 = \sigma_1$), choosing $t_\ell = \sigma_\ell$ and
  $\tau_\ell = 0$ is feasible and globally optimal while satisfying $t_\ell \ge \sigma_\ell$ despite
  insufficient actual flow variance.
- **Counterexample**: `Papers.arxiv_2004_03921.tav_epigraph_slack_counterexample`
  (`Papers/arxiv_2004_03921/MechanismExtensions.lean`) exhibits a non-degenerate 2-bus radial feeder
  with $\sigma_1 = 1 > 0$, strictly positive perturbation noise $\hat{\sigma}_1 = 1/2 > 0$
  ($\hat{\sigma}_1^2 < \sigma_1^2$), and $\psi_1 = 1$ having an `IsTaVCCOPFOptimal` solution with
  $t_1 = \sigma_1 \ge \sigma_1$ and $\tau_1 = 0$ whose actual active-flow standard deviation is
  $1/2$ ($0 < 1/2 < \sigma_1$).
- **Sharp repair**: `Papers.arxiv_2004_03921.t_and_tau_eq_of_isTaVCCOPFOptimal_of_actual_std_ge`
  proves that verifying the lower bound directly on the actual standard deviation
  $\sqrt{\mathrm{Var}[\tilde{f}_\ell^p]} \ge \sigma_\ell$ (or enforcing equality for $t_\ell$ in
  `tau_eq_abs_std_sub_of_isTaVCCOPFOptimal_of_t_eq`) forces $t_\ell =
  \sqrt{\mathrm{Var}[\tilde{f}_\ell^p]}$ and $\tau_\ell = \sqrt{\mathrm{Var}[\tilde{f}_\ell^p]} -
  \sigma_\ell$ at every optimum with $\psi_\ell > 0$, while `leafPerturbation_variance_reduction`
  constructively proves the Section V-A2 leaf-only perturbation variance-reduction guarantee.

### 4. Perturbed Substation Reactive Balance under Heterogeneous Power Factors ( and , `root.tex:224`, `384`, `388`, `arXiv:2004.03921v2`)

- **Discrepancy**: Section IV-A defines reactive generator recourse via nodal constant power factors
  $\rho_i^q = \rho_i^p \tan\phi_i$ (`root.tex:384`). While active policy balance
  guarantees $\sum_{i \in \mathcal{N}} \rho_{i\ell}^p = 0$ (and Appendix A equations
   hold for all $\tan\phi_i$), perturbed substation reactive balance
  $\tilde{g}_0^q(\xi) = \sum_{i \in \mathcal{D}_0}(d_i^q - \tilde{g}_i^q(\xi))$ in
   holds across all $\xi \in \mathbb{R}^{\lvert\mathcal{L}\rvert}$ if and
  only if $\sum_{i \in \mathcal{N}} \rho_{i\ell}^q = 0$ for every $\ell \in \mathcal{L}$ (satisfied
  in particular when $\tan\phi_i$ is uniform across buses, as in Section VI where $\tan\phi_i = 0.5$
  at `root.tex:585`).
- **Counterexample**: `Papers.arxiv_2004_03921.nonuniform_tanPhi_reactive_root_counterexample`
  (`Papers/arxiv_2004_03921/FlowSensitivity.lean`) gives a 2-bus radial feeder with
  $\tan\phi = (0, 1/2)$ where nominal `D-OPF` feasibility and `IsBalancedPolicy` hold, yet
  $\xi = (1)$ violates perturbed substation reactive balance.
- **Sharp repair**: `Papers.arxiv_2004_03921.isDOPFBalanced_randDispatch_iff_sum_rhoQ_eq_zero`
  proves the exact column-sum characterization, and `isDOPFBalanced_randDispatch`
  (`Papers/arxiv_2004_03921/RadialGrid.lean`) establishes sufficiency under uniform $\tan\phi_i$.
