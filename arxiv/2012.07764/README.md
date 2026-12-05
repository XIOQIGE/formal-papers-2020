# Concerning Iterative Graph Normalization and Maximum Weight Independent Sets (`arXiv:2012.07764v1`)

Lean 4 formalization of Laurent Guigues, *Concerning Iterative Graph Normalization and Maximum Weight Independent Sets* (`arXiv:2012.07764v1`, compiled LaTeX source `IterativeGraphNormalization.tex`).

## Source & Attribution

- **Title**: *Concerning Iterative Graph Normalization and Maximum Weight Independent Sets*
- **Author(s)**: Laurent Guigues
- **Copyright**: Copyright © 2020 Laurent Guigues (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.07764 (`arXiv:2012.07764v1`); arXiv cs.DM (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Verification Summary

- **Axioms**: Every declaration across `Papers.arxiv_2012_07764` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero conjecture axioms.
- **Open conjectures formalized as explicit `Prop` predicates**:
  - `Papers.arxiv_2012_07764.conjConvergence` (Conjecture 1.1): general convergence of activated graph normalization.
  - `Papers.arxiv_2012_07764.conjConvergenceToMIS` (Conjecture 1.2): convergence to maximal independent sets for distinct positive node weights.
  - `Papers.arxiv_2012_07764.conjQL1` (Conjecture 8.1): quadratic $L_1$ inequality $y^T (A + I) y \le \|y\|_1$ for $y = \mathcal{N}(x)$, passed as an explicit hypothesis `(hQL1 : conjQL1)` to `norm1_graphNormIter_mono_of_conjQL1`.
- **Discrepancies and statement repairs**: Ten statement discrepancies in the compiled preprint (automorphism equivariance for nonlinear activations, endpoint left-continuity and zero-off-maximum ties on $K_n$, Theorem 5.1's disconnected hypersurface / affine-line / unique-polynomial-zero-set claims, the strict positivity requirement in §5.3.1's fixed-cluster LP feasibility, one-/two-step quadratic convergence rates, boundary orbits and trace divergence for non-maximal independent sets, non-monotonicity on $S$ in the basin of attraction, the Softassign entropy regularizer sign, initial-step $L_1$ decrease, and 2D DFT scaling prefactors) are formally refuted by explicit counterexample theorems and repaired in full; see [Formalization Notes](#formalization-notes).
- **Non-theorem empirical & geometric sections**:
  - Sections 6 and 7 (numerical Softassign / ICN benchmarks) and Section 5.3.1's Read–Wilson 7-vertex atlas enumeration (Figure 6) report empirical experiments and plots on random graphs/matrices; all underlying mathematical definitions and claims in those sections (relative weighted degree and ranking equivalence, AP–MWIS line-dual equivalence, Birkhoff–von Neumann, cross-normalization specializations, Softassign variational uniqueness, $O(\tau)$ optimality gap, deterministic and almost-sure zero-temperature limits, and invalid row-argmax clean-up) are formalized.
  - For Theorem 5.1 (`L704-712`), `graphNorm_ray_injective` and `taco_ray_unique` prove uniqueness along every line through the origin, `taco_eq_zero_of_graphNorm_pathGraph3` / `mem_Ioo_taco_iff` / `tacoPoly` characterize the $P_3$ Taco surface, and `finrank_range_fderiv_graphNorm` / `finrank_range_fderiv_graphNorm_of_connected` / `ker_fderiv_graphNorm_eq_span_of_connected` (bridged to `actGraphNormJacobian` by `toLin'_actGraphNormJacobian_ones_eq_fderiv`) establish differential rank $|V| - |G.\mathrm{ConnectedComponent}|$ ($|V| - 1$, codimension $1$ when $G$ is connected). Explicit counterexamples (`edgeless2_graphNorm_eq_ones`, `k2DisjointK2_graphNorm_codim2`, `pathGraph3_affine_segment_in_image`, `pathGraph3_interior_affine_line_intersects_twice`, `taco_zeroSet_not_subset_image`, `tacoPoly_nonunique`) witness all overstated claims of Theorem 5.1; see [Formalization Notes](#formalization-notes).

---

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2012_07764.lean`](Papers/arxiv_2012_07764/) | Root module importing all 9 formalization leaves |
| [`Defs.lean`](Papers/arxiv_2012_07764/Defs.lean) | Support, indicators, Hadamard ops, `graphNorm`, `IsNormalizable`, `subsetDensity`, `IsActivationFun`, power/sigmoid activations, `actGraphNorm`, BLP/BQP MWIS, open conjectures |
| [`Basic.lean`](Papers/arxiv_2012_07764/Basic.lean) | Activation regularity, normalizability–density equivalence, Basic Properties 1–8, nonlinear equivariance repair & $K_2$ witness, relative weighted degree (§6), Rayleigh/Hadamard characterizations (§8.2) |
| [`CompleteAndGeometry.lean`](Papers/arxiv_2012_07764/CompleteAndGeometry.lean) | Complete-graph convergence (`K_n`, single & multiple maxima), discontinuous-activation counterexample, `P_3` & Taco surface, projective ray injectivity, differential codimension theorem & Theorem 5.1 counterexamples, positive-weight injectivity for connected graphs and trees |
| [`FixedPointsAndBasins.lean`](Papers/arxiv_2012_07764/FixedPointsAndBasins.lean) | Binary fixed points ($\leftrightarrow$ MIS), fixed clusters, regularity classification, degree-1/tree/dangling-triangle obstructions, LP feasibility, 1D/coupled dynamics, repaired basin convergence & 21-vertex counterexample |
| [`Stability.lean`](Papers/arxiv_2012_07764/Stability.lean) | Jacobian & weighted Laplacian identity, Fréchet derivative bridge, MIS spectrum & spectral radius, local attractivity, repaired quadratic convergence & $K_2$ counterexamples, non-maximal instability/repulsion & $P_3$ boundary/trace counterexamples |
| [`CrossNorm.lean`](Papers/arxiv_2012_07764/CrossNorm.lean) | Softmax zero-temperature limit, bipartite AP via line graph & Birkhoff–von Neumann, row/column/cross normalization, Kronecker vectorization on $L(K_{n,n})$, 4 AP specializations & $10 \times 10$ counterexample |
| [`Softassign.lean`](Papers/arxiv_2012_07764/Softassign.lean) | Sinkhorn–Knopp convergence, Softassign, entropy & quadratic regularizers, variational uniqueness (sign repair), $O(\tau)$ gap, deterministic & almost-sure $\tau \to 0^+$ convergence, row-argmax witness |
| [`FourierCrossNorm.lean`](Papers/arxiv_2012_07764/FourierCrossNorm.lean) | Cross-neighborhood kernel $\Gamma$, 2D circular convolution, 2D DFT convolution laws, scaling impossibility (`n ≥ 2`), spectral fixed-point equivalences (`dft2`, `normDft2`, `unitaryDft2`) |
| [`Extensions.lean`](Papers/arxiv_2012_07764/Extensions.lean) | Conditional $L_1$-norm monotonicity under `conjQL1` & $K_2$ counterexample, §8.2 variants, complex weights, continuous-time ODE `C^1` existence/uniqueness, edge-weighted graphs, integral normalization |

---

## Correspondence with `IterativeGraphNormalization.tex`

| Source section / label | Key Lean declarations |
| :--- | :--- |
| §1, Conjectures 1.1, 1.2 | `conjConvergence`, `conjConvergenceToMIS` |
| §2, BLP/BQP, Definitions 2.2, 2.3, `graphNorm`, `actGraphNorm` | `IsNormalizable`, `graphNorm`, `subsetDensity`, `IsActivationFun`, `powerActivation`, `sigmoidActivation`, `actGraphNorm`, `actGraphNormIter`, `mwisValue`, `mwisValue_eq_sup_BLP`, `mwisValue_eq_sup_BQP`, `isActivationFun_powerActivation`, `isActivationFun_sigmoidActivation`, `isNormalizable_iff_subsetDensity_pos` |
| §3, Basic Properties 1–8 | `IsNormalizable.graphNorm_mem_Icc`, `IsNormalizable.supp_graphNorm`, `graphNorm_smul`, `actGraphNorm_smul`, `graphNorm_comp_symm`, `actGraphNorm_comp_symm`, `actGraphNorm_nonlinear_aut_counterexample`, `isNormalizable_indVec_iff_maximal_isIndepSet`, `graphNorm_induce_supp`, `IsNormalizable.isFixedPt_graphNorm_iff` |
| §4, Theorem 4.1, multi-maxima & Softmax parallel | `graphNorm_top_apply`, `graphNorm_top_idempotent`, `complete_graph_convergence`, `complete_graph_argmax_convergence`, `complete_graph_argmax_strictMono`, `complete_graph_argmax_eq_of_zero_outside`, `complete_graph_discontinuous_counterexample`, `softmax`, `tendsto_softmax_zero_of_unique_max` |
| §5.1–5.2, `P_3`, Taco, Theorems 5.1, 5.2 | `graphNorm_pathGraph3_apply`, `pathGraph3_nonNormalizable_indepSets`, `pathGraph3_maximal_indepSets`, `taco_eq_zero_of_graphNorm_pathGraph3`, `mem_Ioo_taco_iff`, `tacoPoly`, `taco_ray_unique`, `graphNorm_ray_injective`, `mem_ker_fderiv_graphNorm_iff`, `finrank_range_fderiv_graphNorm`, `ker_fderiv_graphNorm_eq_span_of_connected`, `finrank_range_fderiv_graphNorm_of_connected`, `edgeless2_graphNorm_eq_ones`, `k2DisjointK2_graphNorm_codim2`, `pathGraph3_affine_segment_in_image`, `pathGraph3_interior_affine_line_intersects_twice`, `taco_zeroSet_not_subset_image`, `tacoPoly_nonunique`, `graphNorm_injOn_pos_of_connected`, `graphNorm_injOn_pos_of_isTree` |
| §5.3.1, Proposition 5.1, clusters, Propositions 5.2–5.4, LP (Eq. 9) | `isFixedPt_actGraphNorm_of_isBinaryVec_iff`, `IsCluster`, `IsFixedCluster`, `isFixedPt_graphNorm_iff_clusters`, `complete_cluster_isFixedCluster`, `P3_fixed_cluster_segment`, `isFixedCluster_of_isRegular`, `cycleGraph6_isFixedCluster`, `isRegularOfDegree_of_isFixedCluster_const`, `card_eq_two_of_isFixedCluster_of_degree_one`, `card_le_two_of_isFixedCluster_of_isTree`, `not_isFixedCluster_of_dangling_triangle`, `IsClusterLPFeasible`, `sum_pos_of_isClusterLPFeasible_of_not_isFixedCluster` |
| §5.3.2, Jacobian, Theorem 5.3, Corollary 5.3.1, Theorem 5.4 | `actGraphNormJacobian`, `hasFDerivAt_actGraphNorm`, `toLin'_actGraphNormJacobian_ones_eq_fderiv`, `actGraphNormJacobian_ones`, `actGraphNormJacobian_spectralRadius_of_mis`, `mis_attractive_of_deriv_zero_lt_density`, `mis_attractive_of_deriv_zero_lt_one`, `P3_mis_spectral_stability`, `mis_off_support_quadratic_and_two_step_quadratic`, `not_one_step_quadratic_K2_sq`, `not_two_step_quadratic_K2_rpow`, `non_maximal_isIndepSet_unstable`, `not_tendsto_non_maximal_isIndepSet`, `P3_boundary_converges_to_non_maximal`, `P3_jacobian_trace_bounded_along_curve` |
| §5.3.3, 1D dynamics, coupled interpolation, Theorem 5.5 | `step1D`, `step1D_antitone_of_one_le`, `tendsto_step1D_zero_of_one_le`, `tendsto_step1D_one_sub_of_lt_one`, `compWeight`, `localTarget`, `graphNorm_eq_convex_comb_localTarget`, `basin_convergence_repaired`, `P3_taco_basin_monotone`, `basin_monotone_counterexample` |
| §6, Kako relative weighted degree | `relWeightedDegree`, `inv_graphNorm_eq_one_add_relWeightedDegree`, `relWeightedDegree_le_iff_graphNorm_le` |
| §7, AP, Birkhoff–von Neumann, cross norm, Softassign | `lineDualGraph`, `lineDualGraph_iso_lineGraph`, `assignmentValue_eq_mwisValue`, `birkhoff_von_neumann_eq_convexHull`, `rowNorm`, `colNorm`, `crossNorm`, `actCrossNorm`, `adjMatrix_lineDualGraph_eq_kronecker`, `matVec_crossNorm_eq_graphNorm`, `crossNorm_permMatrix_mul`, `isCrossNormalizable_matching_iff_permMatrix`, `subsetDensity_lineDualGraph_perm`, `crossNorm_permMatrix_spectralRadius`, `crossNorm_permMatrix_attractive`, `crossNorm_basin_convergence_repaired`, `crossNorm_basin_monotone_counterexample`, `skStep`, `tendsto_skStep_sinkhorn`, `softassign`, `softassign_eq_unique_maximizer`, `softassign_wrong_entropy_sign_counterexample`, `softassign_optimality_gap_le`, `tendsto_softassign_zero_of_unique_opt`, `ae_unique_maxPermWeight_and_tendsto_softassign_zero`, `row_argmax_invalid_cleanup_counterexample` |
| §8.1, Conjecture 8.1, Theorem 8.1 | `conjQL1`, `sum_graphNorm_sub_identity`, `norm1_graphNormIter_strictly_increasing_counterexample`, `norm1_graphNormIter_mono_of_conjQL1` |
| §8.2, Rayleigh quotients & variant normalizations | `isIndepSet_iff_rayleigh_eq_one`, `rayleighQuotient_toEuclideanCLM_shiftedAdjMatrix`, `isIndepSet_iff_hadamardMul_adjMatrix_eq_zero`, `numActGraphNorm`, `altActGraphNorm`, `hadamardMul_smul_indVec_shifted_eq_smul_iff`, `squaredNumGraphNorm` |
| §8.3, Fourier-domain cross normalization | `gammaKernel`, `conv2D`, `crossSum_eq_realConv2D`, `dft2_conv2D`, `dft2_hadamardMulMat`, `no_dft2_scaling_both_unit_factors`, `unitaryDft2_hadamardMulMat_conv2D`, `crossNorm_eq_self_iff_dft2`, `crossNorm_eq_self_iff_normDft2`, `crossNorm_eq_self_iff_unitaryDft2`, `crossMul_eq_self_iff_unitaryDft2` |
| §8.4, Complex, ODE, edge-weighted, and integral extensions | `graphNormℂ`, `splitComplexAct`, `actGraphNormℂ`, `gnVectorField`, `contDiffAt_gnVectorField`, `exists_unique_gnODE_solution`, `weightedGraphNorm`, `integralNorm`, `integralNorm_count_eq_graphNorm` |

## Formalization Notes

All discrepancies listed below refer to the compiled LaTeX source `IterativeGraphNormalization.tex` (`arXiv:2012.07764v1`, Laurent Guigues, *Concerning Iterative Graph Normalization and Maximum Weight Independent Sets*). Every discrepancy is witnessed by a public counterexample theorem and accompanied by a sharp repaired statement, both formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Equivariance of Activated Graph Normalization (§3, Property 5)

- **Source location**: `IterativeGraphNormalization.tex:496` (`arXiv:2012.07764v1`).
- **Source statement**: *"$\mathcal{N}$ commutes with the automorphisms of $G$ : for any permutation matrix $M$ such that $MA = AM$ : $\mathcal{N}(Mx) = M\mathcal{N}(x)$. This is not true for $\mathcal{N}_h$ if $h$ is nonlinear."*
- **Discrepancy**: Because $h : \mathbb{R} \to \mathbb{R}$ is applied componentwise, permuting coordinates commutes with applying $h$: $\mathcal{N}_h(Mx) = h(\mathcal{N}(Mx)) = h(M\mathcal{N}(x)) = M h(\mathcal{N}(x)) = M\mathcal{N}_h(x)$ holds for **every** function $h : \mathbb{R} \to \mathbb{R}$ and every permutation matrix $M$ satisfying $MA = AM$.
- **Witness & repair (`Papers/arxiv_2012_07764/Basic.lean`)**:
  - `Papers.arxiv_2012_07764.actGraphNorm_nonlinear_aut_counterexample`: on $G = K_2$ with nonlinear $h = p_{2,0}$, $\sigma = \mathrm{swap}\ 0\ 1$, and $x = (2, 1)$, we have $h(1/2) \ne 1/2$, $MA = AM$, and yet $\mathcal{N}_h(Mx) = M\mathcal{N}_h(x)$.
  - `Papers.arxiv_2012_07764.actGraphNorm_comp_symm` and `Papers.arxiv_2012_07764.permMatrix_mulVec_actGraphNorm_of_comm`: prove automorphism equivariance of `actGraphNorm` for arbitrary $h : \mathbb{R} \to \mathbb{R}$.

---

### 2. Endpoint Left-Continuity and Tie Behavior on Complete Graphs (§4, Theorem 4.1 and Multi-Maximum Remark)

- **Source location**: `IterativeGraphNormalization.tex:546-550, 558-561` (`arXiv:2012.07764v1`).
- **Source statement**: Theorem 4.1 asserts convergence to $\mathrm{ind}(\arg\max x)$ *"for any non-linear activation verifying the conditions of Definition 2.3"*; the remark at `L558-560` asserts that for $m = |\arg\max x| > 1$, *"all the maxima follow the same dynamics, are strictly increasing after the first normalization, and converge to $h(1/m)$"*.
- **Discrepancy**:
  1. Definition 2.3 (`L419-431`) requires $h : [0,1] \to [0,1]$ to satisfy $h(0) = 0$, $h(1) = 1$, and strict convexity on $[0,1]$ (or strict convexity on $[0,1/2]$ and strict concavity on $[1/2,1]$ with $h(1/2) = 1/2$), which guarantees continuity on $(0,1)$ but allows a jump discontinuity at the endpoint $t = 1$. Without left-continuity at $1$ (resp. $1/m$), $\mathcal{N}_h^k(x)$ need not converge to $\mathrm{ind}(\arg\max x)$ (resp. $h(1/m)\,\mathrm{ind}(\arg\max x)$).
  2. When all weights outside $\arg\max x$ are already $0$, every iterate $k \ge 1$ is constant equal to $h(1/m)\,\mathrm{ind}(\arg\max x)$, rather than strictly increasing.
- **Witness & repair (`Papers/arxiv_2012_07764/CompleteAndGeometry.lean`, `Stability.lean`)**:
  - `Papers.arxiv_2012_07764.complete_graph_discontinuous_counterexample`: exhibits $h(t) = t^2/2$ for $t < 1$ and $h(1) = 1$, which satisfies `IsActivationFun h`, yet on $K_2$ with $x = (2, 1)$ converges to $(1/2, 0) \ne \mathrm{ind}(\{0\})$.
  - `Papers.arxiv_2012_07764.complete_graph_convergence` and `Papers.arxiv_2012_07764.complete_graph_argmax_convergence`: prove convergence assuming `ContinuousWithinAt h (Set.Iic (1 / m)) (1 / m)` (left-continuity at $1$ when $m = 1$). The same endpoint left-continuity hypothesis `ContinuousWithinAt h (Set.Iic 1) 1` is explicitly included in `Stability.lean` for `mis_attractive_of_deriv_zero_lt_density`, `mis_attractive_of_deriv_zero_lt_one`, and `non_maximal_isIndepSet_unstable`.
  - `Papers.arxiv_2012_07764.complete_graph_argmax_eq_of_zero_outside` and `Papers.arxiv_2012_07764.complete_graph_argmax_strictMono`: separate the zero-outside constant regime from the strict-increase regime (`∃ j ∉ argmaxSet x, 0 < x j`).

---

### 3. Quadratic Convergence Rate Around Maximal Independent Sets (§5.3.2, Corollary 5.3.1 (3))

- **Source location**: `IterativeGraphNormalization.tex:1010` (`arXiv:2012.07764v1`).
- **Source statement**: *"Furthermore, if $h'(0) = 0$ then $\forall G, \forall x \in \overline{\mathcal{I}}(G)$, the iterations of $\mathcal{N}_h$ converge quadratically to $x$ around $x$."*
- **Discrepancy**:
  1. Single-step quadratic convergence $\| \mathcal{N}_h(x) - x^* \| \le C \|x - x^*\|^2$ fails even for smooth $h(t) = t^2$ ($p_{2,0}$, $h'(0) = 0$) because an on-support coordinate $x_i^* = 1$ receives first-order error from off-support neighbors: on $K_2$ at $(1, \varepsilon)$, $\mathcal{N}_h(1, \varepsilon)_0 = (1+\varepsilon)^{-2} = 1 - 2\varepsilon + O(\varepsilon^2)$, so $\|\mathcal{N}_h(1,\varepsilon) - (1,0)\|_\infty > \varepsilon$.
  2. Even two-step quadratic convergence fails under $h'(0) = 0$ alone when $h$ vanishes more slowly than $t^2$ at $0$: for $h(t) = t^{5/4}$ ($p_{5/4,0}$, continuous on $[0,1]$ with $h'(0) = 0$), along $x = (1, r^4)$ on $K_2$ we have $\|x - (1,0)\|_\infty = r^4$ while $\|\mathcal{N}_h^2(x) - (1,0)\|_\infty \ge \tfrac{1}{8} r^5 \gg r^8$.
- **Witness & repair (`Papers/arxiv_2012_07764/Stability.lean`)**:
  - `Papers.arxiv_2012_07764.not_one_step_quadratic_K2_sq` and `Papers.arxiv_2012_07764.not_two_step_quadratic_K2_rpow`.
  - `Papers.arxiv_2012_07764.mis_off_support_quadratic_and_two_step_quadratic`: proves single-step quadratic decay on off-support coordinates and two-step quadratic convergence of the full vector under $h(t) \le C_2 t^2$ near $0$ and $1 - h(t) \le L(1 - t)$ near $1$.

---

### 4. Non-Maximal Independent Set Repulsion and Trace Divergence Argument (§5.3.2, Theorem 5.4 & Appendix)

- **Source location**: `IterativeGraphNormalization.tex:1031-1034, 2067-2096` (`arXiv:2012.07764v1`).
- **Source statement**: *"If $\forall y \in [0, 1] : h'(y) \ne 0$ then any non maximal independent set $x$ of $G$ is a repulsive point for $\mathcal{N}_h$."* The Appendix proof (`L2069-2096`) claims $\mathrm{Tr}(J(x + \varepsilon)) \to \infty$ as $\varepsilon \to 0$.
- **Discrepancy**:
  1. If an uncovered vertex outside $S$ has initial weight $0$, it remains $0$ along the orbit, so boundary initializations arbitrarily close to $\mathrm{ind}(S)$ can converge *to* $\mathrm{ind}(S)$ even when $h'(y) > 0$ on all of $[0, 1]$ (e.g., $(1, \delta, 0) \to (1, 0, 0)$ on $P_3$ for $h = p_{2,1}$). Repulsion therefore applies to perturbations that are strictly positive at an uncovered vertex (e.g., all $x > 0$, or Lyapunov instability under $x > 0$ perturbations).
  2. In the Appendix proof (`L2081-2083`), the claimed lower bound $J_{ii}(x + \varepsilon) \ge (\min_{[0,1]} h') / \sum_j A_{ij}\varepsilon_j$ commits an algebra error: for $i \notin \mathrm{supp}(x)$, $J_{ii}(x+\varepsilon) = h'(\dots) \frac{\sum_j A_{ij}\varepsilon_j}{(\varepsilon_i + \sum_j A_{ij}\varepsilon_j)^2}$, so dropping $\varepsilon_i > 0$ shrinks the denominator and therefore *reverses* the inequality to $\le$ rather than $\ge$. Consequently, $\mathrm{Tr}(J(x + \varepsilon))$ need not diverge as $\varepsilon \to 0^+$: on $P_3$ around $x = (1, 0, 0)$ along $\varepsilon(\delta) = (0, \delta^2, \delta)$ ($0 < \delta \le 1$), $\sum_j A_{2j}\varepsilon_j = \delta^2$ vanishes faster than $\varepsilon_2 = \delta$, keeping $J_{22}$ and $\mathrm{Tr}(J(x + \varepsilon(\delta)))$ bounded by $4 \sup_{[0,1]} |h'|$.
- **Witness & repair (`Papers/arxiv_2012_07764/Stability.lean`)**:
  - `Papers.arxiv_2012_07764.P3_boundary_converges_to_non_maximal`, `Papers.arxiv_2012_07764.P3_boundary_converges_powerActivation_two_one`, and `Papers.arxiv_2012_07764.P3_jacobian_trace_bounded_along_curve` / `P3_jacobian_trace_bounded_of_continuousOn`.
  - `Papers.arxiv_2012_07764.non_maximal_isIndepSet_unstable` (Lyapunov instability via $x > 0$ perturbations) and `Papers.arxiv_2012_07764.not_tendsto_non_maximal_isIndepSet` / `not_tendsto_non_maximal_isIndepSet_of_pos` (non-convergence whenever $h'(0) > 0$ and $x_{i_0} > 0$ at an uncovered vertex $i_0$).

---

### 5. Non-Monotonicity on Support in the Basin of Attraction (§5.3.3, Theorem 5.5 and §7, Bullet 4)

- **Source location**: `IterativeGraphNormalization.tex:1120-1131, 2099-2112` and `1377-1384` (`arXiv:2012.07764v1`).
- **Source statement**: For $S \in \overline{\mathcal{I}}(G)$ with $\mathrm{dens}_G(S) \ge 2$ and $x = \mathcal{N}(y)$ satisfying $x_i > 1/2$ ($i \in S$) and $x_i < 1/(2 d_S)$ ($i \notin S$), Theorem 5.5 asserts that *"$\mathcal{N}^k(x)$ converges monotonically to $\mathrm{ind}(S)$ (componentwise)"*; §7 Bullet 4 makes the same componentwise monotonicity claim for cross normalization $\mathcal{X}^k(X) \to P$ under $X_{ij} > 1/2$ ($P_{ij} = 1$) and $X_{ij} < 1/(4n - 4)$ ($P_{ij} = 0$).
- **Discrepancy**: In the basin, coordinates outside $S$ decrease monotonically to $0$, coordinates in $S$ remain strictly greater than $1/2$ and converge to $1$, and the basin is forward invariant. However, a coordinate $x_i$ ($i \in S$) can satisfy $1/2 < x_i$ while $x_i + r_i > 1$ (so $x_i > l_i = 1 - r_i$), causing $x_i$ to decrease at the first step even when $x = \mathcal{N}(y)$ (respectively $X = \mathcal{X}(Y)$).
- **Witness & repair (`Papers/arxiv_2012_07764/FixedPointsAndBasins.lean`, `CrossNorm.lean`)**:
  - `Papers.arxiv_2012_07764.basin_monotone_counterexample` (`FixedPointsAndBasins.lean`): explicit $21$-vertex graph ($0$ joined to $1,\dots,10$, each $j$ joined to $j+10$, $S = \{0\} \cup \{11,\dots,20\}$, $d_S = 10$, $\mathrm{dens}_G(S) = 2$) where $x = \mathcal{N}(y)$ satisfies all basin hypotheses yet $\mathcal{N}(x)_0 = 103/114 < 10/11 = x_0$.
  - `Papers.arxiv_2012_07764.crossNorm_basin_monotone_counterexample` (`CrossNorm.lean`): explicit $10 \times 10$ symmetric matrix $Y > 0$ whose cross normalization $X = \mathcal{X}(Y)$ satisfies $X_{ii} > 1/2$ and $X_{ij} < 1/36$ for $j \ne i$, yet $\mathcal{X}(X)_{00} = 44525/77897 < 125/206 = X_{00}$.
  - `Papers.arxiv_2012_07764.basin_convergence_repaired`, `Papers.arxiv_2012_07764.P3_taco_basin_monotone`, and `Papers.arxiv_2012_07764.crossNorm_basin_convergence_repaired`: prove forward invariance, monotone decay outside $S$ to $0$, convergence to $\mathrm{ind}(S)$ (resp. $\sigma$'s permutation matrix and strict AP optimality), and componentwise monotonicity on $S$ under the invariant condition $\forall i \in S,\, x_i + r_i \le 1$ (resp. $\forall i,\, \mathrm{crossSum}(X)_{i,\sigma(i)} \le 1$, which holds automatically on $P_3$'s Taco).

---

### 6. Sign and Temperature Scaling in the Softassign Variational Objective (§7)

- **Source location**: `IterativeGraphNormalization.tex:1406` (`arXiv:2012.07764v1`).
- **Source statement**: With $h(D) = -\sum_{i,j} D_{ij} \log D_{ij} \ge 0$ (`L1403`), the text writes
  $\mathsf{SA}_\tau(X) = \arg\max_{D \in \mathcal{B}} (\mathrm{Tr}(D^T X) - h(D)/\tau)$.
- **Discrepancy**: Since $h(D) \ge 0$ on the Birkhoff polytope $\mathcal{B}_n$ and $h(D) = 0$ iff $D$ is a permutation matrix, subtracting $h(D)/\tau$ penalizes interior doubly stochastic matrices rather than regularizing toward the strictly positive optimizer $\mathsf{SA}_\tau(X)$. The true variational objective for $\tau > 0$ is $\mathrm{Tr}(D^T X) + \tau h(D)$.
- **Witness & repair (`Papers/arxiv_2012_07764/Softassign.lean`)**:
  - `Papers.arxiv_2012_07764.softassign_wrong_entropy_sign_counterexample`: for $n = 2$, $X = I_2$, $\tau = 1$, the doubly stochastic identity matrix $I_2$ strictly beats $\mathsf{SA}_1(X)$ under $\mathrm{Tr}(D^T X) - h(D)/\tau$.
  - `Papers.arxiv_2012_07764.softassign_objective_gap_eq_relEntropy`, `Papers.arxiv_2012_07764.softassign_eq_unique_maximizer`, and `Papers.arxiv_2012_07764.softassign_eq_unique_maximizer_trace`: prove that for $\tau > 0$, $\mathsf{SA}_\tau(X)$ is the unique maximizer of $\mathrm{Tr}(D^T X) + \tau h(D)$ over $\mathcal{B}_n$, with exact optimality gap $\tau \, \mathrm{KL}(D \,\|\, \mathsf{SA}_\tau(X))$.

---

### 7. Initial-Step Decrease of the $L_1$ Norm Under Linear Normalization (§8.1, Theorem 8.1)

- **Source location**: `IterativeGraphNormalization.tex:1639-1643, 2115-2123` (`arXiv:2012.07764v1`).
- **Source statement**: For a connected simple graph $G$ with $x^0 = x > 0$ not a fixed point of $\mathcal{N}$, Theorem 8.1 states that assuming Conjecture 8.1, *"$\|x^k\|_1$ is a strictly increasing sequence with respect to $k$ which converges as $k$ goes to infinity."*
- **Discrepancy**: The proof applies the inequality to $y = \mathcal{N}(x)$ and $z = \mathcal{N}(y)$, which governs steps $k \ge 1$ ($x^1 \to x^2 \to \cdots$) rather than the unnormalized initial vector $x^0$ (whose $L_1$ norm can be arbitrarily large) and can stabilize after one step when $x^1$ is a fixed point even though $x^0$ is not.
- **Witness & repair (`Papers/arxiv_2012_07764/Extensions.lean`)**:
  - `Papers.arxiv_2012_07764.norm1_graphNormIter_strictly_increasing_counterexample`: on $G = K_2$ with $x^0 = (2, 1) > 0$, $x^0$ is not a fixed point of $\mathcal{N}$, yet $\|x^1\|_1 = 1 < 3 = \|x^0\|_1$ and $\|x^{k+1}\|_1 = \|x^k\|_1 = 1$ for all $k \ge 1$.
  - `Papers.arxiv_2012_07764.norm1_graphNormIter_mono_of_conjQL1`: under `conjQL1`, proves $\|x^{k+1}\|_1$ is nondecreasing for $k \ge 1$, converges to a finite limit, and is strictly increasing for all $k \ge 1$ whenever $x^1 = \mathcal{N}(x^0)$ is not a fixed point.

---

### 8. Scaling Factors in the 2D Discrete Fourier Convolution Laws (§8.3)

- **Source location**: `IterativeGraphNormalization.tex:1733-1739` (`arXiv:2012.07764v1`).
- **Source statement**: Writing $F$ for the 2D Discrete Fourier Transform, the derivation states both $F(X \odot (\Gamma * X)) = F(X) * F(\Gamma * X)$ and $F(\Gamma * X) = F(\Gamma) \odot F(X)$ simultaneously with unit prefactors.
- **Discrepancy**: For any $n \ge 2$ and any uniform nonzero scalar normalization $F = c \cdot \mathrm{DFT}_2$ ($c \in \mathbb{C} \setminus \{0\}$), unit prefactors cannot hold simultaneously in both single-step laws ($c = 1$ for convolution vs. $c n^2 = 1$ for Hadamard products). Under the unitary normalization $F = n^{-1} \mathrm{DFT}_2$, the reciprocal factors $n$ and $n^{-1}$ cancel across the two-step composition $F(X \odot (\Gamma * X)) = F(X) * (F(\Gamma) \odot F(X))$.
- **Witness & repair (`Papers/arxiv_2012_07764/FourierCrossNorm.lean`)**:
  - `Papers.arxiv_2012_07764.no_dft2_scaling_both_unit_factors`: proves that for $n \ge 2$ no $c \ne 0$ satisfies both single-step laws with unit prefactors.
  - `Papers.arxiv_2012_07764.dft2_conv2D`, `dft2_hadamardMulMat`, `unitaryDft2_hadamardMulMat_conv2D`, `crossNorm_eq_self_iff_dft2`, `crossNorm_eq_self_iff_normDft2`, `crossNorm_eq_self_iff_unitaryDft2`, and `crossMul_eq_self_iff_unitaryDft2`: establish exact prefactor formulas and valid spectral fixed-point characterizations across all three DFT normalizations.

---

### 9. Hypersurface, Affine-Line, and Polynomial Zero-Set Claims in Theorem 5.1 (§5.2)

- **Source location**: `IterativeGraphNormalization.tex:704-712, 1904-1917` (`arXiv:2012.07764v1`).
- **Source statement**: Theorem 5.1 asserts that *"For any graph $A$ of size $n$, $\mathcal{I}_A$ is a hypersurface of $\mathbb{R}^n$ which intersects each line of $\mathbb{R}^n$ at most once"*, and lines `711-712` conclude that *"$\mathcal{I}_A$ can always be expressed as the zero-set of a unique polynomial equation in $n$ variables."*
- **Discrepancy**:
  1. *Hypersurface dimension / codimension for disconnected graphs*: The Appendix proof establishes uniqueness along lines through the origin ($k \, \mathcal{N}(x) = \mathcal{N}(z) \implies k = 1$). When $G$ has $c > 1$ connected components, $\mathcal{I}_G$ has codimension $c \ge 2$ rather than $1$: on $\overline{K}_2$ (`⊥ : SimpleGraph (Fin 2)`), every normalizable vector maps to the singleton $(1, 1) \in \mathbb{R}^2$ (differential rank $0$, codimension $2$); on $K_2 \sqcup K_2$ (`k2DisjointK2` on `Fin 4`), every normalizable image satisfies the two affine constraints $y_0 + y_1 = 1$ and $y_2 + y_3 = 1$, and the differential on $\{x > 0\}$ has rank $2$ (codimension $2$). In general, on $\{x > 0\}$ the differential has constant rank $|V| - |G.\mathrm{ConnectedComponent}|$, giving smooth codimension-$1$ rank $|V| - 1$ when $G$ is connected.
  2. *Affine lines not passing through the origin*: General affine lines in $\mathbb{R}^n$ can intersect $\mathcal{I}_G$ multiple or infinitely many times even for $G = P_3$: the entire open segment $(1-t)(0,1,0) + t(1,0,0)$ ($t \in (0, 1)$) lies in $\mathcal{I}_{P_3}$, and even on strictly positive weights $\{x > 0\}$, the secant line through $\mathcal{N}(1,1,1) = (1/2, 1/3, 1/2)$ and $\mathcal{N}(1,2,1) = (1/3, 1/2, 1/3)$ intersects the image twice.
  3. *Zero-set equality and polynomial uniqueness*: For $P_3$, the Taco polynomial $p(u,v,w) = uvw + uw - u - v - w + 1$ vanishes at $(1, 1/2, 1) \in (0, 1]^3$ and at $(2, 2, 3/5) \notin (0, 1]^3$, neither of which belongs to $\mathcal{I}_{P_3}$ (nor does $(1, 1/2, 1)$ lie in $\operatorname{range}(\mathcal{N})$ for any vector). Moreover, defining polynomials are never unique since $p$ and $p^2$ have the exact same real zero-set while $p^2 \ne c \, p$ for every $c \in \mathbb{R}$.
- **Witness & repair (`Papers/arxiv_2012_07764/CompleteAndGeometry.lean`, `Stability.lean`)**:
  - `Papers.arxiv_2012_07764.edgeless2_graphNorm_eq_ones` and `Papers.arxiv_2012_07764.k2DisjointK2_graphNorm_codim2`: disconnected codimension $\ge 2$ witnesses on $\overline{K}_2$ and $K_2 \sqcup K_2$.
  - `Papers.arxiv_2012_07764.pathGraph3_affine_segment_in_image` and `Papers.arxiv_2012_07764.pathGraph3_interior_affine_line_intersects_twice`: multiple affine-line intersections on $P_3$ (boundary segment and strictly positive interior secant).
  - `Papers.arxiv_2012_07764.taco_zeroSet_not_subset_image` and `Papers.arxiv_2012_07764.tacoPoly_nonunique`: Taco zero-set strict superset and polynomial non-uniqueness.
  - `Papers.arxiv_2012_07764.graphNorm_ray_injective`, `taco_ray_unique`, `mem_ker_fderiv_graphNorm_iff`, `finrank_range_fderiv_graphNorm`, `ker_fderiv_graphNorm_eq_span_of_connected`, `finrank_range_fderiv_graphNorm_of_connected`, and `toLin'_actGraphNormJacobian_ones_eq_fderiv`: sharp origin-line uniqueness and differential rank $|V| - |G.\mathrm{ConnectedComponent}|$ ($|V| - 1$, codimension $1$ when connected).

---

### 10. Strict Positivity Hypothesis in Fixed-Cluster LP Feasibility (§5.3.1, Eq. 9)

- **Source location**: `IterativeGraphNormalization.tex:828-842` (`arXiv:2012.07764v1`).
- **Source statement**: For the linear program $(A + I)x + y = \mathbf{1}$, $x \ge 0$, $y \ge 0$ minimizing $\mathbf{1}^T y$ (Eq. 9), lines `836-837` assert that if Eq. (8) ($(A + I)x = \mathbf{1}$ with $x > 0$) has no positive solution, *"then the LP (9) only has solutions in which $y$ has at least a strictly positive component."*
- **Discrepancy**: Without requiring $x > 0$, the LP can attain objective $\mathbf{1}^T y = 0$ even when $G$ has no fixed cluster: on $G = P_3$ (a tree of order $3$, which by Proposition 5.4 cannot be a fixed cluster), $x = (0, 1, 0)$ and $y = (0, 0, 0)$ satisfy $(A + I)x + y = (1, 1, 1) = \mathbf{1}$ with $x \ge 0$, $y \ge 0$, and $\mathbf{1}^T y = 0$.
- **Witness & repair (`Papers/arxiv_2012_07764/FixedPointsAndBasins.lean`)**:
  - `Papers.arxiv_2012_07764.isFixedCluster_of_isClusterLPFeasible` and `Papers.arxiv_2012_07764.sum_pos_of_isClusterLPFeasible_of_not_isFixedCluster` explicitly add the strict positivity hypothesis `(hxpos : ∀ i, 0 < x i)` to conclude that no LP-feasible $(x, y)$ can achieve $\sum_i y_i = 0$ when $G$ has no fixed cluster (and hence $\sum_i y_i > 0$).
