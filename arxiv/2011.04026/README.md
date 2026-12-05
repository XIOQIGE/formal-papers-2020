# Pathwise Conditioning of Gaussian Processes (JMLR 2021; `arXiv:2011.04026v1`)

Lean 4 formalization of the mathematical theory of pathwise Gaussian process conditioning,
weight-space and spectral prior approximations, pathwise update rules, $2$-Wasserstein and RKHS
contraction error bounds, and dynamical-system / optimization formulations developed in:

> James T. Wilson, Viacheslav Borovitskiy, Alexander Terenin, Peter Mostowsky, and Marc Peter
> Deisenroth, *Pathwise Conditioning of Gaussian Processes*, *Journal of Machine Learning Research*,
> 22(105):1–47, 2021 (`arXiv:2011.04026v1`, source `20-1260.tex`, updated 2021-07-30).

## Source & Attribution

- **Title**: *Pathwise Conditioning of Gaussian Processes*
- **Author(s)**: James T. Wilson, Viacheslav Borovitskiy, Alexander Terenin, Peter Mostowsky, Marc Peter Deisenroth
- **Copyright**: Copyright © 2021 James T. Wilson, Viacheslav Borovitskiy, Alexander Terenin, Peter Mostowsky, Marc Peter Deisenroth (retained under CC BY 4.0).
- **Source**: *Journal of Machine Learning Research*, 22(105):1–47, 2021 (http://jmlr.org/papers/v22/20-1260.html); https://arxiv.org/abs/2011.04026 (`arXiv:2011.04026v1`, updated 2021-07-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record three minor statement discrepancies identified while formalizing the compiled
JMLR 2021 LaTeX source (`20-1260.tex`, `arXiv:2011.04026v1`) of James T. Wilson, Viacheslav
Borovitskiy, Alexander Terenin, Peter Mostowsky, and Marc Peter Deisenroth, *Pathwise Conditioning
of Gaussian Processes*.

*Numbering note*: In `20-1260.tex`, Theorem 1 is restated in Section 2.3 (lines 318–319) using a
second `theorem` environment whose printed label is overridden to `1`, which advances `jmlr2e`'s
shared theorem counter from 2 to 3. Accordingly, all theorem-counter citations below and in the Lean
module docstrings follow the compiled numbering: Theorem 1, Lemma 2, restated Theorem 1 (counter 3),
Corollary 4, Proposition 5, Proposition 6, Proposition 7, Corollary 8, and Corollary 9.

### 1. Marginal vs. Joint Equality in Law in Lemma 2 (Section 2.3, Eq. (6))

- **Source location**: Section 2.3, Lemma 2, Eq. (6) (`20-1260.tex`, lines 228–276).
- **Note**: Lemma 2 writes marginal equality in distribution
  $$\mathbf{a} \overset{\mathrm{d}}{=} f(\mathbf{b}) + \mathbf{c}$$
  for measurable $f$ and $\mathbf{b} \perp \mathbf{c}$, and concludes that
  $(\mathbf{a} \mid \mathbf{b} = \boldsymbol{\beta}) \overset{\mathrm{d}}{=} f(\boldsymbol{\beta}) + \mathbf{c}$.
  In line 271 of the proof, however, the step
  $\mathbb{P}(f(\mathbf{b}) + \mathbf{c} \in A, \mathbf{b} \in B) = \mathbb{P}(\mathbf{a} \in A, \mathbf{b} \in B)$
  uses **joint** equality in distribution
  $(\mathbf{a}, \mathbf{b}) \overset{\mathrm{d}}{=} (f(\mathbf{b}) + \mathbf{c}, \mathbf{b})$
  (in particular, the pathwise decomposition $\mathbf{a} = f(\mathbf{b}) + \mathbf{c}$ applied in
  Theorem 1). Marginal equality in law alone does not determine the conditional law given
  $\mathbf{b}$: for independent standard normal variables $b, c \sim \mathcal{N}(0, 1)$, $f(x) = x$,
  and $a = -b + c$, $(a, b)$ is centered jointly Gaussian with $b \perp c$ and
  $a \sim \mathcal{N}(0, 2) \overset{\mathrm{d}}{=} f(b) + c$, yet
  $(a \mid b = \beta) \sim \mathcal{N}(-\beta, 1) \neq \mathcal{N}(\beta, 1)$ for every
  $\beta \neq 0$.
- **Counterexample & Amended Statements**:
  - In [`Papers/arxiv_2011_04026/FiniteConditioning.lean`](Papers/arxiv_2011_04026/FiniteConditioning.lean),
    `Papers.arxiv_2011_04026.erratum_eq6_lemma2_marginal_law_counterexample` constructs this
    centered jointly Gaussian counterexample on `stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))`
    with positive-semidefinite joint covariance $\begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix}$ and
    proves `¬ (condDistrib a b P =ᵐ[P.map b] fun β ↦ (P.map c).map (fun y ↦ f β + y))`.
  - `Papers.arxiv_2011_04026.disintegration_of_add_indepFun_of_map_prod_eq` and
    `Papers.arxiv_2011_04026.condDistrib_eq_of_add_indepFun_of_map_prod_eq` prove Lemma 2 under
    the sharp joint-law hypothesis
    `P.map (fun ω ↦ (a ω, b ω)) = P.map (fun ω ↦ (f (b ω) + c ω, b ω))`, from which the almost-sure
    pathwise corollaries `disintegration_of_add_indepFun` and `condDistrib_eq_of_add_indepFun` follow
    immediately.

### 2. Missing Inverse on $\mathbf{\Lambda}$ in the Gaussian Pseudo-Data Covariance (Section 5.3, Eq. (31))

- **Source location**: Section 5.3, Eq. (31) (`20-1260.tex`, line 733; cf. Eq. (33), line 748).
- **Note**: For inducing pseudo-observations $\tilde{\mathbf{y}} \in \mathbb{R}^m$ and
  diagonal noise variance matrix $\mathbf{\Lambda} = \mathrm{diag}(\tilde{\boldsymbol{\sigma}}^2)$
  ($\tilde{\sigma}_i > 0$), Eq. (31) writes the variational inducing covariance as
  $$\mathbf{\Sigma}_{\mathbf{u}} = (\mathbf{K}_{m,m}^{-1} + \mathbf{\Lambda})^{-1}$$
  while immediately afterward defining the inducing random vector via
  $$\mathbf{u} \overset{\mathrm{d}}{=} \mathbf{f}_m + \mathbf{K}_{m,m}(\mathbf{K}_{m,m} + \mathbf{\Lambda})^{-1}(\tilde{\mathbf{y}} - \mathbf{f}_m - \tilde{\boldsymbol{\varepsilon}}), \qquad \tilde{\boldsymbol{\varepsilon}} \sim \mathcal{N}(\mathbf{0}, \mathbf{\Lambda}).$$
  Because $\mathbf{\Lambda}$ is a covariance matrix rather than a precision matrix, the covariance
  of $\mathbf{u}$ is
  $$\mathrm{Cov}(\mathbf{u}) = \mathbf{K}_{m,m}(\mathbf{K}_{m,m} + \mathbf{\Lambda})^{-1}\mathbf{\Lambda} = (\mathbf{K}_{m,m}^{-1} + \mathbf{\Lambda}^{-1})^{-1},$$
  with $\mathbf{\Lambda}^{-1}$ in place of $\mathbf{\Lambda}$.
- **Counterexample & Amended Statement**:
  - In [`Papers/arxiv_2011_04026/PriorsAndUpdates.lean`](Papers/arxiv_2011_04026/PriorsAndUpdates.lean),
    `Papers.arxiv_2011_04026.erratum_eq31_pseudodata_cov_counterexample` exhibits the $1 \times 1$
    positive-definite system $\mathbf{K}_{1,1} = [1]$ and $\tilde{\sigma}_1 = 2$
    ($\mathbf{\Lambda} = [4]$), where $(\mathbf{K}_{1,1}^{-1} + \mathbf{\Lambda})^{-1} = [1/5]$
    whereas the true inducing covariance is
    $(\mathbf{K}_{1,1}^{-1} + \mathbf{\Lambda}^{-1})^{-1} = [4/5]$.
  - `Papers.arxiv_2011_04026.pseudoDataInducing_hasLaw` establishes the exact Gaussian law of
    $\mathbf{u}$ with mean $\mathbf{K}_{m,m}(\mathbf{K}_{m,m} + \mathbf{\Lambda})^{-1}\tilde{\mathbf{y}}$
    and covariance $(\mathbf{K}_{m,m}^{-1} + \mathbf{\Lambda}^{-1})^{-1} = \mathbf{K}_{m,m}(\mathbf{K}_{m,m} + \mathbf{\Lambda})^{-1}\mathbf{\Lambda}$,
    which also reconciles the simplified sparse pathwise update in Section 5.3, Eq. (33).

### 3. Matrix Norm Subscript and $n \ge 1$ Guard in Proposition 6 (Section 6.1)

- **Source location**: Section 6.1, Proposition 6 (`20-1260.tex`, lines 974–989; proof lines 1042–1088).
- **Note**: Two minor local adjustments are reflected in the formalization of Proposition 6:
  1. In the statement of Proposition 6 (line 976), the constant $C_2$ attaches the function-space
     subscript $\|\mathbf{K}_{n,n}^{-1}\|_{\mathcal{C}(\mathcal{X}^2)}$ to the $n \times n$ matrix
     $\mathbf{K}_{n,n}^{-1}$, whereas the proof (lines 1042–1088) defines and uses the induced
     matrix operator norm $\|\mathbf{K}_{n,n}^{-1}\|_{L(\ell^\infty; \ell^1)}$.
  2. Because the leading factor $n$ in $C_2 = n(1 + \|\mathbf{K}_{n,n}^{-1}\|_{L(\ell^\infty; \ell^1)} \|k\|_{\mathcal{C}(\mathcal{X}^2)})^2$
     vanishes at $n = 0$ while the posterior covariance update operator $M_k$ reduces to the
     identity map (so $\|M_k(\mathbf{1})\| = 1 > 0 = C_2$), the bound requires at least one
     observation ($n \ge 1$).
- **Amended Statements**:
  - In [`Papers/arxiv_2011_04026/ErrorAnalysis.lean`](Papers/arxiv_2011_04026/ErrorAnalysis.lean),
    `Papers.arxiv_2011_04026.covUpdateConst` uses the matrix operator norm
    `Papers.arxiv_2011_04026.linfToL1OpNorm`, and `norm_covUpdateLinearMap_apply_le`,
    `norm_covUpdateOp_apply_le`, `integral_norm_covUpdateOp_sub_le`, and
    `exists_rff_posterior_cov_error_bound` include the explicit domain guard `hn : 1 ≤ n`.

## Scope

- All definitions, lemmas, and theorems are formalized in Lean 4 inside
  `namespace Papers.arxiv_2011_04026` and verified under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, or custom axioms.
- The formalization covers all formal mathematical definitions, propositions, theorems,
  corollaries, counterexamples, and mathematical application formulations across Sections 2–7 of
  the JMLR 2021 manuscript (`20-1260.tex`, `arXiv:2011.04026v1`), including a self-contained proof
  of the uniform $O(\ell^{-1/2})$ random Fourier feature convergence bound cited from Sutherland
  and Schneider (2015). Empirical wall-clock timings, gradient-descent training heuristics, and
  numerical simulation plots in Sections 5.4 and 7 are experimental benchmarks rather than formal
  theorem statements and are not formalized.

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Conditioning Gaussian distributions and random vectors) | [`Papers/arxiv_2011_04026/FiniteConditioning.lean`](Papers/arxiv_2011_04026/FiniteConditioning.lean) | `map_locationScale_stdGaussian`, `multivariateGaussian_density_eq`, `condGaussianMeanInv`, `condGaussianCovInv`, `disintegration_of_add_indepFun_of_map_prod_eq` & `condDistrib_eq_of_add_indepFun_of_map_prod_eq` (Lemma 2), `erratum_eq6_lemma2_marginal_law_counterexample`, `indepFun_gaussianResidual_obs`, `regression_minimizes_sq_error`, `matheronUpdateFinite`, `matheron_update_law` (Theorem 1), `matheron_update_condDistrib` |
| Section 3 (Conditioning Gaussian processes and random functions) | [`Papers/arxiv_2011_04026/ProcessConditioning.lean`](Papers/arxiv_2011_04026/ProcessConditioning.lean) | `gramMatrix`, `meanVec`, `IsGPWithMeanCov`, `gpCondMean`, `gpCondKernel`, `posSemidef_gpCondKernel`, `matheronGPUpdate`, `canonicalBasisWeights`, `matheronGPUpdate_eq_sum_canonicalBasis`, `matheron_gp_update_isGP` (Corollary 4), `matheron_gp_update_condDistrib` |
| Section 4 & Section 5 (Sampling priors & pathwise updates) | [`Papers/arxiv_2011_04026/PriorsAndUpdates.lean`](Papers/arxiv_2011_04026/PriorsAndUpdates.lean) | `bayesianLinearModel`, `bayesianLinearKernel`, `bayesianLinearModel_hasLaw_eval`, `galerkin_fem_weights_hasLaw`, `weightSpaceUpdate`, `weightSpaceUpdate_hasLaw_condKernel`, `gaussianObsPathwiseUpdate`, `gaussianObsPathwiseUpdate_hasLaw_condKernel`, `sparsePathwiseUpdate`, `sparsePathwiseUpdate_hasLaw`, `pseudoDataInducing`, `pseudoDataInducing_uncorrelated_sum`, `pseudoDataInducing_hasLaw`, `sparsePathwiseUpdate_pseudoDataInducing_eq`, `erratum_eq31_pseudodata_cov_counterexample` |
| Section 4.2 & Section 6.1 (RFF unbiasedness & Bernstein finite-max bound) | [`Papers/arxiv_2011_04026/RFFBernstein.lean`](Papers/arxiv_2011_04026/RFFBernstein.lean) | `rffFeature`, `rffKernel`, `uniformPhase`, `spectralKernel`, `rffLaw`, `integral_rffKernel_eq_stationaryKernel`, `bernstein_finset_sup_expectation_le` |
| Section 6.1 (RFF dyadic chaining concentration) | [`Papers/arxiv_2011_04026/RFFConcentration.lean`](Papers/arxiv_2011_04026/RFFConcentration.lean) | `exists_rff_uniform_error_bound` |
| Section 6.1 (Decoupled posterior error bounds) | [`Papers/arxiv_2011_04026/ErrorAnalysis.lean`](Papers/arxiv_2011_04026/ErrorAnalysis.lean) | `weightFun`, `linfToL1OpNorm`, `pathwiseCondContinuousMap`, `continuousToLp`, `wassersteinLipschitzConst`, `wasserstein_L2_posterior_le` (Proposition 5), `covUpdateOp`, `covUpdateConst`, `norm_covUpdateOp_apply_le`, `integral_norm_covUpdateOp_sub_le`, `exists_rff_posterior_cov_error_bound` (Proposition 6) |
| Section 6.2 (RKHS posterior contraction) | [`Papers/arxiv_2011_04026/PosteriorContraction.lean`](Papers/arxiv_2011_04026/PosteriorContraction.lean) | `rkhsLocalSqNormInf`, `approxPosteriorKernel`, `cov_decoupledUpdate_bayesianLinearModel_eq_approxPosteriorKernel`, `mean_decoupledUpdate_bayesianLinearModel_eq_gpCondMean`, `posterior_var_contraction_le` (Proposition 7), `tendsto_posterior_cov_uniform` (Corollary 8), `wassersteinEDist_continuousToLp_dirac_zero_eq`, `tendsto_wasserstein_L2_posterior` (Corollary 9) |
| Section 6.2 & Section 6.3 (Misspecified prior & sparse error bounds) | [`Papers/arxiv_2011_04026/SparseErrorAnalysis.lean`](Papers/arxiv_2011_04026/SparseErrorAnalysis.lean) | `kroneckerDelta`, `kronecker_delta_posterior_cov_eq`, `kronecker_delta_posterior_var_ge_one`, `sparsePosteriorLpLaw`, `sparse_wasserstein_L2_prior_le`, `sparse_wasserstein_L2_error_le`, `sparsePosteriorCovKernel`, `cov_sparseUpdate_eq_sparsePosteriorCovKernel`, `sparsePosteriorCovKernel_sub_eq_covUpdateOp`, `sparse_posterior_cov_error_le`, `exists_rff_sparse_posterior_cov_error_bound` |
| Section 7 (Applications & intended-domain witnesses) | [`Papers/arxiv_2011_04026/Applications.lean`](Papers/arxiv_2011_04026/Applications.lean) | `pathwiseMinimizerSet`, `nonempty_pathwiseMinimizerSet_matheronGPUpdate`, `maternKLVariance`, `maternKLTruncation`, `maternKLTruncation_eq_bayesianLinearModel`, `maternKLTruncation_isGP`, `eulerMaruyamaStep`, `eulerMaruyamaRollout`, `ialongo_conditional_step_law_eq`, `fitzhughNagumoDrift`, `expectedCumulativeReward_eq_sum_integral`, `deepGPCompose`, `intended_domain_joint_witness`, `intended_domain_error_analysis_witness` |
