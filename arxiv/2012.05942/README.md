# Convex Potential Flows: Universal Probability Distributions with Optimal Transport and Convex Optimization (`arXiv:2012.05942v2`)

## Formalization Notes

All citations below refer to compiled source lines in `main.tex`
and its `\input` appendices (`arXiv:2012.05942v2`, submitted 2020-12-10, updated 2021-02-23) by Chin-Wei Huang,
Ricky T. Q. Chen, Christos Tsirigotis, and Aaron Courville.

---

### 1. Twice Differentiability of ReLU-Convolved Densities (`appendix/softplus.tex`)

- **Source location**: Appendix B, Proposition 1 (lines 19–23) and proof (line 48) of
  `appendix/softplus.tex` (`arXiv:2012.05942v2`).
- **Note**: Proposition 1 states for an arbitrary probability density function $p$
  of a random variable with mean zero that $s := p * r$ is "at least twice differentiable", arguing
  on line 48 that "Twice differentiability follows from the differentiability of $F_p$." All
  softplus-type properties (`IsSoftplusType (softplusConv p)`), the integral representation
  $s(x) = \int_{-\infty}^x F_p(y)\,dy$, and continuous first differentiability ($s \in C^1(\mathbb{R})$
  with $s' = F_p$) hold unconditionally for every mean-zero $L^1$ probability density $p$.
  However, without a continuity hypothesis on $p$ (satisfied by all smooth densities and every entry
  of Table 4 in `appendix/softplus.tex`), the distribution function $F_p$ can have corner points
  where $s' = F_p$ is not differentiable: for the symmetric uniform density
  $p(y) = \frac{1}{2}\mathbf{1}_{[-1, 1]}(y)$, $p$ is a valid mean-zero $L^1$ probability density, yet
  $F_p$ has left derivative $1/2$ and right derivative $0$ at $x = 1$.
- **Lean counterexample**:
  - `Papers.arxiv_2012_05942.isMeanZeroPdf_uniformSymPdf`,
    `Papers.arxiv_2012_05942.not_differentiableAt_deriv_softplusConv_uniformSymPdf_one`,
    `Papers.arxiv_2012_05942.not_contDiff_two_softplusConv_uniformSymPdf`
    (`Papers/arxiv_2012_05942/Softplus.lean`).
- **Sharp repaired Lean theorems**:
  - Pointwise second derivative at continuity points of $p$:
    `Papers.arxiv_2012_05942.hasDerivAt_deriv_softplusConv_of_continuousAt`,
    `Papers.arxiv_2012_05942.differentiableAt_deriv_softplusConv_of_continuousAt`
    (`Papers/arxiv_2012_05942/Softplus.lean`).
  - Global $C^2(\mathbb{R})$ regularity under `Continuous p`:
    `Papers.arxiv_2012_05942.contDiff_two_softplusConv`,
    `Papers.arxiv_2012_05942.differentiable_deriv_softplusConv`
    (`Papers/arxiv_2012_05942/Softplus.lean`).

---

### 2. Unbounded-Target Brenier Potential in the Proof of Theorem 3 (`appendix/universal_proof.tex`)

- **Source location**: Appendix C, proof of Theorem 3,
  `appendix/universal_proof.tex` lines 117–124 (`arXiv:2012.05942v2`).
- **Proof-step discrepancy**: In the first paragraph of the proof of Theorem 3, for probability
  measures $\mu, \nu$ with finite second moments and $\mu \ll \mathrm{Leb}$, the proof asserts that
  Brenier's theorem produces a convex function $G : \mathbb{R}^d \to \mathbb{R}$ and applies
  Proposition 3 (`prop:icnn_density_convex`) on compact cubes $[-n, n]^d$ to obtain ICNN potentials
  converging pointwise everywhere on $\mathbb{R}^d$ to $G$. When $\nu$ has unbounded support (for
  example, $\mu = \mathrm{Unif}([0, 1])$ and $\nu = \mathcal{N}(0, 1)$ on $\mathbb{R}$), both
  measures have finite second moments and $\mu \ll \mathrm{Leb}$, yet no globally finite
  real-valued convex function $G : \mathbb{R} \to \mathbb{R}$ can push $\mu$ to $\nu$: any such $G$
  is locally Lipschitz on $[0, 1]$, so its gradient is bounded on $[0, 1]$ and cannot push $\mu$
  onto a distribution with unbounded support. In general, Brenier's potential is extended-real
  valued ($G : \mathbb{R}^d \to (-\infty, +\infty]$) and takes $+\infty$ outside the source
  support (here $G(x) = +\infty$ outside $[0, 1]$).
- **Resolution**: In the second paragraph of the proof (`appendix/universal_proof.tex` lines
  125–140), the paper truncates and redistributes $\mu, \nu$ onto bounded balls $B_k$. For any
  compactly supported target $\nu_k$ (contained in a ball of radius $R$), a globally finite
  $R$-Lipschitz convex Brenier potential $G_k : \mathbb{R}^d \to \mathbb{R}$ does exist via
  inf-convolution extension (`exists_convexOn_univ_brenier_of_bounded_target`). Applying the
  bounded-target ICNN approximation to the truncated pairs $(\mu_k, \nu_k)$ yields Theorem 3 in
  full generality without extra hypotheses.
- **Lean counterexample**:
  - `Papers.arxiv_2012_05942.not_exists_convexOn_univ_gradient_hasLaw_gaussian`
    (`Papers/arxiv_2012_05942/Universality.lean`).
- **Sharp repaired Lean theorems**:
  - Bounded-target globally finite Brenier potential and bounded-target ICNN universality:
    `Papers.arxiv_2012_05942.exists_convexOn_univ_brenier_of_bounded_target`,
    `Papers.arxiv_2012_05942.exists_seq_icnnPotential_tendstoInDistribution_of_bounded`
    (`Papers/arxiv_2012_05942/Universality.lean`).
  - Full Theorem 3 and strongly convex CP-Flow universality:
    `Papers.arxiv_2012_05942.thm_cpflow_universal`,
    `Papers.arxiv_2012_05942.thm_cpflow_universal_cpFlow`
    (`Papers/arxiv_2012_05942/Universality.lean`).

## Source & Attribution

- **Title**: *Convex Potential Flows: Universal Probability Distributions with Optimal Transport and Convex Optimization*
- **Author(s)**: Chin-Wei Huang, Ricky T. Q. Chen, Christos Tsirigotis, Aaron Courville
- **Copyright**: Copyright © 2020 Chin-Wei Huang, Ricky T. Q. Chen, Christos Tsirigotis, Aaron Courville (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.05942 (`arXiv:2012.05942v2`, submitted 2020-12-10, updated 2021-02-23); arXiv cs.LG / math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Theoretical scope**: Every mathematical definition, proposition, theorem, corollary, algorithm
  identity, and proof argument across Sections 2–5 and Appendices A–D of `arXiv:2012.05942v2` is
  formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`,
  `Optimization.Ficnn`, `Real.softplus`, `Real.relu`, `TauCeti.IsMongeMinimizer`,
  `TauCeti.IsKantorovichOptimalTransportMap`, `MeasureTheory.TendstoInDistribution`,
  `MeasureTheory.levyProkhorovDist`, `ProbabilityTheory.hutchinsonEst`, and `Matrix.cgIterate`).
  In particular, `Modeling.lean` formalizes Appendix A (`appendix/invertibility.tex`), establishing
  positive-definite Hessian and invertibility under strong convexity $\alpha > 0$.
  Section 5's input-augmented ICNN architecture (`AugIcnn`, `main.tex:534–546`) and its convexity
  (`AugIcnn.convexOn_evalPotential`) are formalized, whereas empirical neural-network training
  experiments, benchmark tables, and Appendices E–F PyTorch implementation variants and training
  heuristics (reparameterized activation offsets/weights, hyperparameter choices, tabular/image NLL
  evaluations, GPU runtime/memory plots, and VAE ELBO benchmarks) are outside the scope of
  mathematical theorem proving.
- **Discrepancies documented in `## Formalization Notes`**: Two source discrepancies (continuity of `p` for
  global $C^2$ regularity in Proposition 1, and the unbounded-target real-valued Brenier step in the
  proof of Theorem 3) are recorded with compiling genuine-carrier counterexamples and sharp
  amended theorems in `## Formalization Notes`.

---

## Module Structure

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2012_05942/Defs.lean` | Softplus-type predicate (`IsSoftplusType`), ReLU scaling approximation, `ficnnPotential`, `IsIcnnPotential`, `AugIcnn`, `cpPotential`, `cpFlow`, `cpConjugateLoss`, and `quadraticCost` Monge bridge |
| `Papers/arxiv_2012_05942/Softplus.lean` | Appendix B (`app:softplus`): `IsMeanZeroPdf`, `softplusConv`, `densityCdf`, Proposition 1 (`isSoftplusType_softplusConv`, CDF integral, sharp `ContDiff ℝ 2` + `uniformSymPdf` counterexample), Logistic/Laplace/Gaussian softplus formulas (Table 4, `tab:softplus`) |
| `Papers/arxiv_2012_05942/Modeling.lean` | Sections 2–3 & Appendix A (`eq:cov`, `sec:modeling`, `app:invertibility`, `alg:invert`, `sec:grad_estimator`, `eq:ldj_grad_estimator`, `eq:quad_opt`, `alg:logdet_grad`, `sec:connection`): strong monotonicity, coercivity, bijectivity, Fenchel conjugate inverse, positive-definite Hessian and invertibility under strong convexity $\alpha > 0$, Jacobian change-of-variables, Jacobi/adjugate/Rademacher Hutchinson gradient estimator, CG exactness & exponential convergence, Sylvester & 1D sigmoidal flow equivalences |
| `Papers/arxiv_2012_05942/Approximation.lean` | Appendix C & Section 4: `prop:maxout` uniform approximation on cubes, width-1 ReLU-ICNN maxout ladder & `prop:icnn_density_convex`, compact cube exhaustion on `ℝ^d`, Theorem 2 (`thm:diff_convex_converge`) pointwise & a.e. gradient convergence, and `EReal` proper-convex counterexample |
| `Papers/arxiv_2012_05942/Universality.lean` | Sections 2 & 4, Appendix C: Brenier's theorem (Theorem 1, `thm_brenier`), bounded-target real-valued Brenier potential (+ unbounded Gaussian counterexample), ball-truncation & uniform redistribution (`truncateRedistributeLaw`, `truncateRedistributeRV`), Lemma 1 of Huang et al., Theorem 3 (`thm_cpflow_universal`), and strongly convex bijective `cpFlow` corollary |
| `Papers/arxiv_2012_05942/Optimality.lean` | Section 4 & Appendix D: Rüschendorf–Rachev Fenchel–Young covariance maximization & uniqueness, pointwise convex limit, Lévy–Prokhorov identification, Theorem 4 (`thm_optimal` & `thm_optimal_ereal`), non-convex sharpness counterexample, and `d = 2` anisotropic Gaussian joint witness |
| `Papers/arxiv_2012_05942.lean` | Root module re-exporting all submodules |

---

## Source-to-Lean Traceability

| Source Item (`arXiv:2012.05942v2`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| §2 Change of Variables (`main.tex:146–151`, Eq. (1)) | `cpFlowDensity`, `cpFlowDensity_apply_cpFlow`, `cpFlowDensity_eq_det_fderiv_inv`, `map_cpFlow_withDensity_eq` | Formalized |
| §2 Monge Problem & Brenier's Theorem (Theorem 1, `main.tex:196–205`, Eq. (2)) | `quadraticCost`, `mongeCost_quadraticCost_eq`, `isMongeMinimizer_quadraticCost_iff`, `thm_brenier`, `thm_brenier_withDensity` | Formalized |
| §3.1 ICNN & Input-Augmented ICNN (`main.tex:263–270`, §5 lines 534–546) | `ficnnPotential`, `IsIcnnPotential`, `convexOn_ficnnPotential`, `AugIcnn`, `AugIcnn.toFicnn`, `AugIcnn.convexOn_evalPotential` | Formalized |
| §3.1 Invertibility, Fenchel Conjugate & Batch Inversion (`main.tex:293–308`, Algorithm 1, Footnote 1) | `cpPotential`, `cpFlow`, `cpConjugateLoss`, `strongConvexOn_cpPotential`, `inner_cpFlow_sub_ge`, `injective_cpFlow`, `existsUnique_isMinOn_cpConjugateLoss`, `surjective_cpFlow`, `bijective_cpFlow`, `cpFlowInv`, `cpFlowEquiv`, `cpFlowInv_eq_gradient_fenchelConjugate`, `isMinOn_sum_cpConjugateLoss_iff`, `fderiv_cpFlow_loewner_ge`, `det_fderiv_cpFlow_pos` | Formalized |
| App. A Invertibility & Positive-Definite Hessian (`appendix/invertibility.tex`, `app:invertibility`) | `strongConvexOn_cpPotential`, `bijective_cpFlow`, `cpFlowInv_eq_gradient_fenchelConjugate`, `fderiv_cpFlow_loewner_ge`, `det_fderiv_cpFlow_pos` | Formalized (established under strong convexity $\alpha > 0$) |
| §3.2 Unbiased `∇ log det H` Estimator & CG Surrogate (`main.tex:344–404`, Eq. (3)–(4), Algorithm 2) | `hasDerivAt_log_det`, `deriv_log_det_eq_inv_det_mul_deriv_det`, `inv_det_mul_deriv_det_eq_adjugate_trace`, `adjugate_trace_eq_inv_trace`, `trace_inv_mul_eq_integral_hutchinsonEst_rademacher`, `deriv_log_det_eq_integral_rademacher`, `cgQuadObj`, `isMinOn_cgQuadObj_iff`, `existsUnique_isMinOn_cgQuadObj`, `cgIterate_eq_inv_mulVec`, `energyNorm_cgIterate_rate`, `cgSurrogateObj`, `hasDerivAt_cgSurrogateObj`, `integral_deriv_cgSurrogateObj_eq_deriv_log_det` | Formalized |
| §3.3 Sylvester & 1D Sigmoidal Flow Connections (`main.tex:412–440`, Eq. (5)–(6)) | `cpFlow_one_ficnnPotential_sylvester`, `softplusPotential1D`, `deriv_softplusPotential1D`, `deriv_softplusPotential1D_eq_abs_sign`, `monotone_deriv_softplusPotential1D` | Formalized |
| §4 Theorem 2 & App. C (`main.tex:483–490`, `appendix/universal_proof.tex:76–109`, `thm:diff_convex_converge`) | `tendsto_gradient_of_convexOn_differentiableAt`, `thm_diff_convex_converge`, `ae_tendsto_gradient_of_convexOn_tendsto`, `ae_tendsto_gradient_toReal_of_mem_interior`; `exists_proper_ereal_convex_not_ae_differentiable` | Formalized |
| App. C Proposition 2 (`appendix/universal_proof.tex:16–40`, `prop:maxout`) | `closedCube`, `unitCube`, `convexContOn`, `IsMaxout`, `prop_maxout_closedCube`, `prop_maxout` | Formalized |
| App. C Proposition 3 (`appendix/universal_proof.tex:46–73`, `prop:icnn_density_convex`) | `IsMaxout.isIcnnPotential_relu`, `rescaleFicnn`, `exists_isIcnnPotential_approx_relu_global`, `prop_icnn_density_convex_closedCube`, `prop_icnn_density_convex`, `prop_icnn_density_convex_relu`, `exists_seq_icnnPotential_tendsto` | Formalized |
| §4 Theorem 3 & App. C (`main.tex:495–503`, `appendix/universal_proof.tex:115–146`, `thm:cpflow_universal`) | `exists_convexOn_univ_brenier_of_bounded_target`, `not_exists_convexOn_univ_gradient_hasLaw_gaussian`, `ballUniformMeasure`, `truncateRedistributeLaw`, `truncateRedistributeLaw_eq_withDensity`, `truncateRedistributeRV`, `ae_tendsto_truncateRedistributeRV`, `tendsto_truncateRedistributeLaw`, `tendstoInDistribution_of_ae_norm_sub_tendsto_zero`, `norm_map_truncateRedistributeRV_sub_gt_subset`, `measure_limsup_norm_map_truncateRedistributeRV_eq_zero`, `thm_cpflow_universal`, `thm_cpflow_universal_cpFlow` | Formalized (unbounded-target proof step noted in `## Formalization Notes` §2) |
| §4 Theorem 4 & App. D (`main.tex:507–511`, `appendix/optimality_proof.tex:3–37`, `thm:optimal`) | `integral_norm_sub_sq_eq_moments_sub_two_inner`, `fenchelYoung_eq_of_convexOn_differentiableAt`, `integral_inner_le_via_fenchelConjugate`, `integral_inner_le_of_convex_gradient_hasLaw`, `ruschendorf_rachev_ae_eq_ereal`, `ruschendorf_rachev_ae_eq`, `convexOn_univ_of_tendsto`, `levyProkhorovDist_map_le_add`, `hasLaw_limit_of_ae_tendsto_and_tendstoInDistribution`, `thm_optimal_ereal`, `thm_optimal`, `exists_not_ae_eq_without_convex`, `exists_d2_cpflow_joint_witness` | Formalized |
| App. B Definition 1 & ReLU rescaling (`appendix/softplus.tex:4–16`) | `IsSoftplusType`, `IsSoftplusType.continuous`, `IsSoftplusType.monotone`, `IsSoftplusType.tendstoUniformly_div_relu`, `isSoftplusType_softplus`, `isSoftplusType_relu` | Formalized |
| App. B Proposition 1 (`appendix/softplus.tex:19–61`) | `IsMeanZeroPdf`, `softplusConv`, `densityCdf`, `tendsto_mul_densityCdf_atBot`, `tendsto_mul_one_sub_densityCdf_atTop`, `softplusConv_eq_integral_max`, `softplusConv_eq_mul_densityCdf_add_integral_Ioi`, `hasDerivAt_softplusConv`, `softplusConv_eq_integral_Iic_densityCdf`, `isSoftplusType_softplusConv`, `contDiff_two_softplusConv`, `differentiable_deriv_softplusConv`; counterexample `not_differentiableAt_deriv_softplusConv_uniformSymPdf_one` | Repaired (see `## Formalization Notes` §1) |
| App. B Table 4 (`appendix/softplus.tex:64–84`, `tab:softplus`) | `logisticPdf`, `softplusConv_logisticPdf`, `laplacePdf`, `softplusConv_laplacePdf`, `gaussianPdf`, `softplusConv_gaussianPdf_eq_erf`, `softplusConv_gaussianPdf_eq_intervalIntegral` | Formalized |
