# Convex Optimization with an Interpolation-based Projection and its Application to Deep Learning

Lean 4 formalization of **Riad Akrour, Asma Atamna, and Jan Peters**, *Convex Optimization with an
Interpolation-based Projection and its Application to Deep Learning* (`arXiv:2011.07016v1`).

## Formalization Notes

The notes below record two minor formalization discrepancies identified while formalizing **Riad
Akrour, Asma Atamna, and Jan Peters**, *Convex Optimization with an Interpolation-based Projection
and its Application to Deep Learning* (`arXiv:2011.07016v1`, `main_arxiv.tex`).

### 1. Rescaled vs. Unrescaled Step-Size Bound in Lemma 4.1 (Section 4, , `main_arxiv.tex`, lines 233–264)

#### Source Statement

In Section 4, Lemma 4.1 states that for $\beta \le \frac{1}{LH}$ (where $L$ and $H$ are the Lipschitz constants of $f$ and $h$, respectively), every iterate $x_k$ of Algorithm 1 satisfies:
$$\langle \nabla f(g(x_k)), g(x_k) - x_0 \rangle \le 0.$$

#### Note

Algorithm 1 (Line 2) rescales the constraint $h$ to $\tilde{h}(x) = \frac{h(x)}{|h(x_0)|}$ so that $\tilde{h}(x_0) = -1$ and the Lipschitz constant of $\tilde{h}$ is $H_0 = \frac{H}{|h(x_0)|}$ (as used in Theorem 4.2, ). The proof of Lemma 4.1 (`main_arxiv.tex`, lines 253–263) applies the Lipschitz bound to the normalized constraint $\tilde{h}$ (where $\tilde{h}(x_0) = -1$), which requires $\beta \le \frac{1}{L H_0} = \frac{|h(x_0)|}{LH}$ rather than $\beta \le \frac{1}{LH}$. Whenever $|h(x_0)| < 1$, we have $\frac{|h(x_0)|}{LH} < \frac{1}{LH}$, and step sizes in $\left(\frac{|h(x_0)|}{LH}, \frac{1}{LH}\right]$ can violate the conclusion of Lemma 4.1.

#### Concrete Counterexample (`Benchmark / Disproof`)

In [`Papers/arxiv_2011_07016/BenchmarkProblems.lean`](Papers/arxiv_2011_07016/BenchmarkProblems.lean), `Papers.arxiv_2011_07016.lemma_neg_unrescaled_bound_counterexample` constructs a $C^1$ convex $1$-Lipschitz constraint $h : \mathbb{R} \to \mathbb{R}$ on `EuclideanSpace ℝ (Fin 1)` with $c = -e_0$ ($L = 1$), $H = 1$, $x_0 = 0$ ($h(x_0) = -\frac{1}{20} < 0$, so $H_0 = 20$), and $\beta = 1 = \frac{1}{LH} > \frac{1}{L H_0} = \frac{1}{20}$:
- At $k = 0$: $x_0 = 0$, $h(x_0) = -\frac{1}{20} \le 0$, so $x_1 = x_0 - \beta c = e_0$.
- At $k = 1$: $h(x_1) = \frac{1}{20} > 0$, $\nabla h(x_1) = e_0$, $\eta_{x_1} = \frac{1}{2}$, $\alpha_1 = 2$, and the composite gradient is $\eta_{x_1}\!\left(c + \frac{\langle c, \frac{1}{2} e_0 \rangle}{-1/20} e_0\right) = \frac{9}{2} e_0$, giving $x_2 = e_0 - 2\!\left(\frac{9}{2} e_0\right) = -8 e_0$.
- At $k = 2$: $h(x_2) = -\frac{1}{20} \le 0$, so $g(x_2) = x_2 = -8 e_0$ and $\langle \nabla f(g(x_2)), g(x_2) - x_0 \rangle = \langle -e_0, -8 e_0 \rangle = 8 > 0$.

#### Formalization Repair

In [`Papers/arxiv_2011_07016/ConvergenceAnalysis.lean`](Papers/arxiv_2011_07016/ConvergenceAnalysis.lean), Lemma 4.1 (`lemma_neg`, `lemma_neg_euclidean`, `lemma_neg_differentiable`, and `lemma_neg_euclidean_differentiable`) is formalized with the exact rescaled step-size condition $\beta \le \frac{1}{L H_0}$ where $H_0 = H / |h(x_0)|$ (equivalently $\beta \le \frac{|h(x_0)|}{LH}$), aligning Lemma 4.1 with Algorithm 1 (Line 2) and Theorem 4.2.

### 2. Multi-Constraint Interpolation Weight Range (Section 4.1, `main_arxiv.tex`, line 386)

#### Source Statement

In Section 4.1, given $M$ convex constraint functions $h_1, \dots, h_M : \mathbb{R}^d \to \mathbb{R}$, an anchor $x_0$ with $h(x_0) = \max_{i \in \{1\dots M\}} h_i(x_0) < 0$, and an aggregated constraint $h(x) = \max_{i \in \{1\dots M\}} h_i(x)$, the text writes:

> *"Indeed, $h$ being convex, the projection is still valid and will be given with interpolation weight $\eta_x = \min_{i \in \{1\dots M\}}\frac{h(x_0)}{h(x_0)-h_i(x)}$, selecting the smallest interpolation weight given by the constraint $h_i$ with the highest violation."*

#### Note

Taking the minimum over **all** $i \in \{1, \dots, M\}$ rather than only over violated indices $\{i \in \{1, \dots, M\} \mid h_i(x) > 0\}$ (or $\{i \mid h(x_0) - h_i(x) < 0\}$) does not agree with $\eta_x = \frac{h(x_0)}{h(x_0) - h(x)}$ whenever $x$ is infeasible ($h(x) > 0$) while some inactive constraint satisfies $h_i(x) \le h(x_0) < 0$:

- If $h_i(x) = h(x_0)$, the denominator $h(x_0) - h_i(x)$ vanishes (evaluating to $0$ under totalized real division, which is strictly smaller than $\eta_x \in (0, 1)$).
- Even when every denominator is nonzero, if $h_i(x) < h(x_0) < 0$, then $h(x_0) - h_i(x) > 0$ and $h(x_0) < 0$, so $\frac{h(x_0)}{h(x_0) - h_i(x)} < 0 < \eta_x$.

Consequently, the unrestricted minimum over $\{1, \dots, M\}$ yields $\eta \le 0$ instead of $\eta_x \in (0, 1)$, collapsing the convex combination $\eta x + (1 - \eta) x_0$ to $x_0$ (or pushing it past $x_0$).

#### Concrete Counterexample (`Benchmark / Disproof`)

In [`Papers/arxiv_2011_07016/SubgradientExtensions.lean`](Papers/arxiv_2011_07016/SubgradientExtensions.lean), `Papers.arxiv_2011_07016.interpWeight_maxConstraint_min_counterexample` constructs two affine constraints $h_i(y) = y_i - 1$ ($i \in \{0, 1\}$) on `EuclideanSpace ℝ (Fin 2)` with $x_0 = (0, 0)$ ($h(x_0) = -1 < 0$) and $x = (2, -3)$ ($h_0(x) = 1 > 0$, $h_1(x) = -4 < h(x_0)$), showing that $h(x) = 1 > 0$ and $\eta_x = \frac{1}{2}$, whereas
$$\min_{i \in \{0, 1\}} \frac{h(x_0)}{h(x_0) - h_i(x)} = \min\!\left(\frac{1}{2}, -\frac{1}{3}\right) = -\frac{1}{3} \ne \frac{1}{2}.$$

#### Formalization Repair

Restricting the minimum to violated constraints $I_+(x) = \{i \in I \mid h_i(x) > 0\}$ (which is nonempty whenever $h(x) > 0$) makes every denominator $h(x_0) - h_i(x) < h(x_0) < 0$ strictly negative and monotonically minimized at the constraint achieving $\max_{i \in I} h_i(x)$. This exact equivalence is proved under standard Lean axioms in [`Papers/arxiv_2011_07016/SubgradientExtensions.lean`](Papers/arxiv_2011_07016/SubgradientExtensions.lean) as:

- `Papers.arxiv_2011_07016.interpWeight_maxConstraint_eq_inf_of_pos`: for $h(x) > 0$,
  $$\eta_x = \inf_{i \in I,\; h_i(x) > 0} \frac{h(x_0)}{h(x_0) - h_i(x)}.$$
- `Papers.arxiv_2011_07016.interpWeight_maxConstraint_eq_inf'`: proves the unfiltered minimum over all $i \in I$ under the uniform guard $\forall i \in I,\, h_i(x) > h(x_0)$.

## Source & Attribution

- **Title**: *Convex Optimization with an Interpolation-based Projection and its Application to Deep Learning*
- **Author(s)**: Riad Akrour, Asma Atamna, Jan Peters
- **Copyright**: Copyright © 2020 Riad Akrour, Asma Atamna, Jan Peters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.07016 (`arXiv:2011.07016v1`); arXiv cs.LG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All compiled definitions, propositions, lemmas, algorithms, convergence theorems, subgradient/multi-constraint/affine/epigraph extensions, application models (diagonal Gaussian RL policy KL constraints and rigid-body dynamics shape constraints), and Appendix A convex problem classes (`Norm`, `Lin`, `SOC`, `SDP`, `Exp`) in `arXiv:2011.07016v1` (`main_arxiv.tex`) are formalized. Empirical neural-network training runs, Box2D physics simulations, and CVXPY numerical solver experiments in Section 5 and Appendix A are empirical evaluations rather than mathematical theorems and are not part of the formal proof development.
- **Statement notes**: Two minor discrepancies—the rescaled vs. unrescaled step-size condition $\beta \le 1/(LH_0)$ vs. $\beta \le 1/(LH)$ in Section 4 (Lemma 4.1, ) and the violated-index range in Section 4.1's multi-constraint interpolation weight formula—are documented, shown not to hold as stated via counterexample, and repaired in `## Formalization Notes`.

## Module Inventory

1. **[`Papers/arxiv_2011_07016/InterpolationProjection.lean`](Papers/arxiv_2011_07016/InterpolationProjection.lean)** — *Sections 2–3*
   - Feasible sublevel set `feasibleSet h = {x | h x ≤ 0}` and convexity `convex_feasibleSet`.
   - General set projections `IsSetProjection` and `IsProjectionTo`.
   - Interpolation weight `interpWeight`, effective weight `effInterpWeight`, and projection operator `interpProj` (`g(x)`).
   - Feasibility and projection theorems `interpProj_apply_le_zero`, `isProjectionTo_interpProj`, `isSetProjection_interpProj_euclidean`, and strict interiority under strict convexity `interpProj_apply_lt_zero_of_strictConvexOn`.
   - Analysis of Projected Gradient Descent (`pgdStep`, `pgdTrajectory`, `\eqref{eq:pgd}`) on the sphere objective $f(x) = \frac{1}{2}\|x\|^2$ (`hasGradientAt_half_norm_sq`) with a linear constraint: ray invariance `pgdTrajectory_sphere_mem_span_anchor` and permanent boundary stalling `pgdStep_sphere_fixed_at_ray_boundary` / `pgdTrajectory_sphere_fixed_at_ray_boundary` (Figure 1, ).
   - Composition gradient formulas `compGradJacobianForm` and `compGradMixingForm`, their equivalence `compGradJacobianForm_eq_compGradMixingForm`, Fréchet differentiability `hasFDerivAt_interpProj`, and chain rule `hasGradientAt_comp_interpProj` (`\eqref{eq:simpleform}`, `\eqref{eq:grad}`).
   - Constraint normalization `rescaledConstraint`, step-size schedule `algStepSize`, iterate sequence `algIter`, literal Mathlib `gradient` step execution `algStep_eq_sub_beta_smul_gradient` and `algStep_eq_sub_stepSize_smul_gradient_comp`, optimal step size `algOptimalBeta`, and ergodic average `algReturnedAverage` with feasibility `algReturnedAverage_mem_feasibleSet` (Algorithm 1, ).

2. **[`Papers/arxiv_2011_07016/ConvergenceAnalysis.lean`](Papers/arxiv_2011_07016/ConvergenceAnalysis.lean)** — *Section 4 & Appendix A Best-Iterate Guarantee*
   - First-order convexity inequality `convexOn_add_inner_sub_le` and gradient Lipschitz bound `norm_grad_le_of_lipschitz` derived from Assumption A2.
   - Inductive step expansions and Lemma 4.1: `lemma_neg`, `lemma_neg_euclidean`, `lemma_neg_differentiable`, and `lemma_neg_euclidean_differentiable`, proving $\langle \nabla f(g(x_k)), g(x_k) - x_0 \rangle \le 0$ for all $k \ge 0$ when $\beta \le 1/(LH_0)$.
   - Intermediate quadratic distance identities and bounds `\eqref{eq:1th1}`–`\eqref{eq:condK}` (`norm_algStep_sub_sq_eq_1th1`, `norm_algStep_sub_sq_eq_1th2`, `norm_algIter_succ_sub_sq_le_1th3`, `norm_algStepSize_smul_compGrad_sq_le_1th_norm`, `norm_algIter_succ_sub_sq_le_1th_out`, `norm_algIter_succ_sub_sq_le_1th4`, `algOptimalBeta_le_inv_iff_condK`).
   - Theorem 4.2: `algReturnedAverage_convergence_bound`, `algReturnedAverage_convergence_bound_euclidean`, `algReturnedAverage_convergence_bound_differentiable`, and `algReturnedAverage_convergence_bound_euclidean_differentiable`, establishing the $\mathcal{O}(1/\sqrt{K})$ rate
     $$f\!\left(\frac{1}{K}\sum_{k=0}^{K-1} g(x_k)\right) - f(x^*) \le \frac{R L (1 + H_0 R)}{\sqrt{K}}$$
     for $K \ge \frac{R^2 H_0^2}{(1 + H_0 R)^2}$ and $\beta = \frac{R}{L (1 + H_0 R)\sqrt{K}}$.
   - Appendix A best-iterate criterion `algBestIterateValue` ($\min_{0 \le k < K} f(g(x_k))$) and matching convergence bound `algBestIterateValue_convergence_bound`.

3. **[`Papers/arxiv_2011_07016/SubgradientExtensions.lean`](Papers/arxiv_2011_07016/SubgradientExtensions.lean)** — *Section 4.1*
   - Hilbert-space convex subdifferential calculus on `Optimization.hilbertSubdiff` (`hasGradientAt_mem_hilbertSubdiff`, `norm_mem_hilbertSubdiff_le_of_lipschitz`, `mem_hilbertSubdiff_rescaledConstraint`) for Assumption A5.
   - Interpolation projection invariance and feasibility on general convex sets (`interpProj_mem_of_convex`, `interpProj_apply_le_zero_of_convexOn`).
   - Aggregation of $M$ convex constraints via $h(x) = \max_{i \in I} h_i(x)$ (`maxConstraint`, `feasibleSet_maxConstraint`, `convexOn_maxConstraint`, `lipschitz_maxConstraint`, `isSubdifferentiableOn_maxConstraint`), violated-index weight formula `interpWeight_maxConstraint_eq_inf_of_pos` / `interpWeight_maxConstraint_eq_inf'`, and counterexample `interpWeight_maxConstraint_min_counterexample`.
   - Algorithm 1' convergence under subdifferentiable constraints (`algIter_subgradient_inner_le_zero`, `algReturnedAverage_subgradient_convergence_bound`, `algBestIterateValue_subgradient_convergence_bound`) and multiple constraints for any subgradient oracle (`algReturnedAverage_maxConstraint_convergence_bound`).
   - Affine equality elimination $x = F z + x_0$ (`affineParam`, `affine_eq_iff_exists_param`, `affine_constrained_optimal_iff`, and end-to-end convergence `affine_elimination_convergence_bound`).
   - Epigraph reformulation of nonlinear convex objectives $\min_{h(x) \le 0} f_0(x)$ on `WithLp 2 (E × ℝ)` (`epigraphObjective`, `epigraphConstraint`, `epigraph_optimal_iff`, `epigraph_convergence_bound`).

4. **[`Papers/arxiv_2011_07016/ApplicationsAndExamples.lean`](Papers/arxiv_2011_07016/ApplicationsAndExamples.lean)** — *Sections 5.2–5.3 (, Figure 4 )*
   - Section 5.2 reinforcement learning mini-batch KL constraint `rlBatchKLConstraint` using `InformationTheory.klDiv` on product diagonal Gaussian measures `Measure.pi fun j ↦ ProbabilityTheory.gaussianReal ...`, closed-form expansion `rlBatchKLConstraint_eq_sum`, joint convexity `convexOn_rlBatchKLConstraint` on `rlPosVarDomain`, and projection guarantee `interpProj_rlBatchKLConstraint_mem_and_le`.
   - Linear-in-features policy parameterization `linearFeatureMean`, interpolation commutativity `linearFeatureMean_interp_eq` / `interpProj_linearFeatureParam_eq`, and parameter-space convexity `convexOn_linearFeatureParam` / `convexOn_linearFeatureParam_rlKL`.
   - Section 5.3 supervised dynamics string-length shape constraint `stringShapeConstraint`, convexity `convexOn_stringShapeConstraint`, centroid anchor `centroidAnchor`, Euclidean distance guarantee `interpProj_stringShapeConstraint_dist_le`, and the three 7-body configurations from Figure 4 (`chainEdges` with 6 strings, `chainedTriEdges` with 9 strings, `starEdges` with 12 strings).

5. **[`Papers/arxiv_2011_07016/BenchmarkProblems.lean`](Papers/arxiv_2011_07016/BenchmarkProblems.lean)** — *Appendix A Convex Problem Classes, Non-Vacuity & Lemma 4.1 Counterexample*
   - `Norm`: `normConstraint`, subdifferentiability `isSubdifferentiableOn_normConstraint`, and global optimality `normConstraint_opt_min` at $x^* = -c$.
   - `Lin`: polyhedral constraint `linConstraint`, Lipschitz bound `lipschitz_linConstraint`, subdifferentiability `isSubdifferentiableOn_linConstraint`, optimality at $0$ (`linConstraint_zero_optimal`), and sign-flipping generation `linFlipSigns` (`linConstraint_c_mem_and_zero_optimal`).
   - `SOC`: second-order cone constraint `socConstraint`, boundary calibration `socConstraint_boundary_zero` / `socConstraint_lt_zero_of_gt`, convexity `convexOn_socConstraint`, Lipschitz bound `lipschitz_socConstraint`, and subdifferentiability `isSubdifferentiableOn_socConstraint`.
   - `SDP`: matrix symmetrization `isSymm_symmetrize`, semidefinite constraint `sdpConstraint` via canonical `Matrix.IsHermitian.minEigenvalue` on `Matrix.SymmFrobenius n`, conic equivalence with `ProperCone.psdCone n` and `Matrix.spectrahedron` (`sdpConstraint_le_zero_iff_mem_psdCone`, `sdpLmiConstraint_le_zero_iff_mem_spectrahedron`), explicit subgradient $-v v^\top \in \partial (-\lambda_{\min})(A)$ (`neg_outerSelf_mem_hilbertSubdiff_sdpConstraint`), and Assumption A5 properties for `sdpLmiConstraint` (`convexOn_sdpLmiConstraint`, `isSubdifferentiableOn_sdpLmiConstraint_euclidean`, `lipschitz_sdpLmiConstraint_euclidean`).
   - `Exp`: exponential constraint `expConstraint`, canonical Lambert $W(1)$ (`Real.lambertW 1`) properties (`exists_lambertW_one`, `expConstraint_min_at_zero_lambertW`, `expConstraint_zero_lt_zero_lambertW`), and convexity `convexOn_expConstraint`.
   - Joint non-vacuity checks `joint_assumptions_inhabited_euclidean` and `sdp_joint_assumptions_inhabited`, plus the Lemma 4.1 unrescaled step-size bound counterexample `lemma_neg_unrescaled_bound_counterexample`.

6. **[`Papers/arxiv_2011_07016.lean`](Papers/arxiv_2011_07016/)** — Top-level module re-exporting all five components.
