# Derivative-Informed Projected Neural Networks for High-Dimensional Parametric Maps Governed by PDEs

Lean 4 formalization of **Thomas O'Leary-Roseberry, Umberto Villa, Peng Chen, and Omar Ghattas**,
*Derivative-Informed Projected Neural Networks for High-Dimensional Parametric Maps Governed by
PDEs* (`arXiv:2011.15110v2`), verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

**Source**: Thomas O'Leary-Roseberry, Umberto Villa, Peng Chen, and Omar Ghattas,
*Derivative-Informed Projected Neural Networks for High-Dimensional Parametric Maps Governed by
PDEs*, `arXiv:2011.15110v2` (<https://arxiv.org/abs/2011.15110>).

During formalization in Lean 4, three adjustments were made relative to compiled displays of
`dim_reduced_nn.tex` (`arXiv:2011.15110v2`). None affects the main error bounds in Propositions
2.1 and 2.2 or the randomized subspace bounds in Appendix A.1. Each is documented below alongside
compiling counterexamples (where applicable) and the formalized theorems proved under standard Lean
axioms.

---

### 1. Squared vs. Linear Covariance Eigenvalues in the KLE Projection Identity (Section 2.1, Eq. 2.3)

- **Compiled location**: Section 2.1, Eq. (2.3) (`dim_reduced_nn.tex`, lines 397–399,
  `arXiv:2011.15110v2`).
- **Printed statement**: For $\nu = \mathcal{N}(m_0, C)$ on $\mathbb{R}^{d_M}$ with covariance
  eigendecomposition $C = \Psi \mathrm{diag}(c) \Psi^{\mathsf{T}}$ and ordered eigenvalues
  $c_1 \ge c_2 \ge \dots \ge c_{d_M} \ge 0$, Eq. (2.3) writes
  $$\min_{V_r \in \mathbb{R}^{d_M \times r}} \mathbb{E}_{m_i \sim \nu}\!\left[\lVert (I_d - V_r V_r^{\mathsf{T}})(m_i - m_0) \rVert_2^2\right] = \sum_{i = r+1}^{d_M} c_i^2.$$
- **Mathematical analysis**: Because $c_i$ are already the eigenvalues of the covariance matrix $C$
  (rather than singular values of a square-root factor $C^{1/2}$), for every $V_r \in
  \mathbb{R}^{d_M \times r}$ one has
  $$\mathbb{E}_{m \sim \mathcal{N}(m_0, C)}\!\left[\lVert (I_{d_M} - V_r V_r^{\mathsf{T}})(m - m_0) \rVert_2^2\right] = \mathrm{tr}\!\left((I_{d_M} - V_r V_r^{\mathsf{T}})^{\mathsf{T}} (I_{d_M} - V_r V_r^{\mathsf{T}}) C\right),$$
  whose minimum over $V_r \in \mathbb{R}^{d_M \times r}$ (both over orthonormal-column matrices
  $V_r^{\mathsf{T}} V_r = I_r$ and over arbitrary unconstrained $V_r \in \mathbb{R}^{d_M \times r}$)
  is the linear tail sum $\sum_{i = r+1}^{d_M} c_i$, attained at the rank-$r$ KLE prefix
  $\Psi_r$. Subsequent displays in Section 2.1 (Eqs. (2.10)–(2.11), `dim_reduced_nn.tex`, lines
  437–443) and Proposition 2.2 (Eq. (2.18), lines 550–552; within Proposition 2.2 at lines 535–562)
  already use the linear tail $\sum_{i = r+1}^{d_M} c_i$.
- **Lean counterexample and amended theorems**:
  - Counterexample: `Papers.arxiv_2011_15110.erratum_kle_eigenvalue_sq_counterexample` in
    `Papers/arxiv_2011_15110/InputOutputBounds.lean` ($d_M = 2$, $r = 1$, $m_0 = 0$,
    $C = \mathrm{diag}(4, 2) \succ 0$, $\Psi = I_2$, where the exact minimum error is
    $c_2 = 2 \ne 4 = c_2^2$).
  - Amended theorems: `Papers.arxiv_2011_15110.kle_projection_error_eq_tail_sum`,
    `Papers.arxiv_2011_15110.kle_projection_error_isLeast`, and
    `Papers.arxiv_2011_15110.kle_projection_error_unconstrained_isLeast` in
    `Papers/arxiv_2011_15110/InputOutputBounds.lean`.

---

### 2. Sign in the Adjoint Parameter-to-Output Jacobian and Its Actions (Appendix A.2, Eqs. A.10–A.13)

- **Compiled location**: Appendix A.2, Eqs. (A.10)–(A.13) (`dim_reduced_nn.tex`, lines 1249–1263,
  `arXiv:2011.15110v2`).
- **Printed statements**: With state residual $R(u, m) = 0$, output map $q(u)$, linearized matrices
  $A = \partial R / \partial u$, $B = \partial q / \partial u$, $C = \partial R / \partial m$,
  Lagrangian $\mathcal{L}(u, m, V) = q(u) + V^{\mathsf{T}} R(u, m)$ (Eq. (A.6)), and adjoint
  solution $B + V^{\mathsf{T}} A = 0 \implies V^{\mathsf{T}} = -B A^{-1}$ (Eqs. (A.8)–(A.9), within
  Appendix A.2 at lines 1233–1263), Eqs. (A.10)–(A.13) write
  $$\nabla_m q + V^{\mathsf{T}} C = 0, \qquad \nabla_m q(u(m)) = B A^{-1} C, \qquad \nabla_m q(u(m_i)) \widehat{m} = B A^{-1} C \widehat{m}, \qquad \nabla_m q(u(m))^{\mathsf{T}} = C^{\mathsf{T}} A^{-\mathsf{T}} B^{\mathsf{T}} \widehat{q}.$$
- **Mathematical analysis**: Differentiating the implicit state constraint $R(u(m), m) = 0$ with
  respect to $m$ gives $A (\nabla_m u) + C = 0$, so $\nabla_m u(m) = -A^{-1} C$. Applying the chain
  rule to $m \mapsto q(u(m))$ and substituting $V^{\mathsf{T}} = -B A^{-1}$ yields
  $$\nabla_m q(u(m)) = B (\nabla_m u(m)) = -B A^{-1} C = V^{\mathsf{T}} C,$$
  agreeing with the partial parameter derivative $\partial_m \mathcal{L}(u, m, V) = V^{\mathsf{T}} C$
  at fixed $(u, V)$ (`fderiv_pdeLagrangian_param`), so Eq. (A.10) should read
  $\nabla_m q - V^{\mathsf{T}} C = 0$ (i.e., $\nabla_m q = V^{\mathsf{T}} C$), and Eqs. (A.11)–(A.13)
  carry a minus sign:
  $$\nabla_m q(u(m)) = -B A^{-1} C, \qquad \nabla_m q(u(m_i)) \widehat{m} = -B A^{-1} C \widehat{m}, \qquad \nabla_m q(u(m))^{\mathsf{T}} \widehat{q} = -C^{\mathsf{T}} A^{-\mathsf{T}} B^{\mathsf{T}} \widehat{q}$$
  (also restoring the direction vector $\widehat{q}$ on the left-hand side of Eq. (A.13)). Because
  $(-B A^{-1} C)^{\mathsf{T}} (-B A^{-1} C) = C^{\mathsf{T}} A^{-\mathsf{T}} B^{\mathsf{T}} B
  A^{-1} C$, the minus sign cancels identically in the Gauss-Newton matrix, leaving all averaged and
  empirical Gauss-Newton operators in Section 2.1 and Appendix A.0 unchanged.
- **Lean counterexample and amended theorems**:
  - Counterexample: `Papers.arxiv_2011_15110.erratum_adjoint_jacobian_sign_counterexample` in
    `Papers/arxiv_2011_15110/AdjointJacobian.lean` ($d_M = d_U = d_Q = 2$, smooth residual
    $R(u, m) = A_0 u - m$ with symmetric positive-definite elliptic stiffness matrix
    $A_0 = \bigl(\begin{smallmatrix} 2 & -1 \\ -1 & 2 \end{smallmatrix}\bigr)$, implicit state
    $u(m) = A_0^{-1} m$, and $q(u) = u$, where $\nabla_m q(u(m)) = A_0^{-1} \ne -A_0^{-1} =
    B A^{-1} C$).
  - Amended theorems: `Papers.arxiv_2011_15110.fderiv_pdeLagrangian_param`,
    `Papers.arxiv_2011_15110.clmMatrix_fderiv_implicit_state`,
    `Papers.arxiv_2011_15110.clmMatrix_fderiv_parametricOutputMap_eq_transpose_mul`,
    `Papers.arxiv_2011_15110.clmMatrix_fderiv_parametricOutputMap`,
    `Papers.arxiv_2011_15110.fderiv_parametricOutputMap_apply`,
    `Papers.arxiv_2011_15110.transpose_fderiv_parametricOutputMap_apply`,
    `Papers.arxiv_2011_15110.gaussNewtonMatrix_parametricOutputMap`, and
    `Papers.arxiv_2011_15110.exists_local_implicit_pde_solution_adjoint_jacobian` in
    `Papers/arxiv_2011_15110/AdjointJacobian.lean`.

---

### 3. Single-Pass Randomized Spectral Bounds and Two-Sided Compression (Appendix A.1, Eqs. A.3–A.4)

- **Compiled location**: Appendix A.1, Eqs. (A.3)–(A.4) (`dim_reduced_nn.tex`, lines 1200–1232,
  `arXiv:2011.15110v2`).
- **Printed statement and adjustments**: Appendix A.1 invokes Halko–Martinsson–Tropp (2011) for
  single-pass randomized spectral approximation of a symmetric positive semi-definite matrix
  $A \in \mathbb{R}^{n \times n}$, writing the Gaussian test matrix dimension as
  $\Omega \in \mathbb{R}^{n+(k+p)}$ and presenting the expected spectral-norm bound alongside the
  symmetric two-sided compression $P_{A\Omega} A P_{A\Omega}$.
- **Mathematical analysis**:
  1. *Test matrix dimensions*: $\Omega$ is an $n \times (k+p)$ Gaussian test matrix
     ($\Omega \in \mathbb{R}^{n \times (k+p)}$, correcting the typographic `+` to `×`).
  2. *Explicit hypotheses*: The Halko–Martinsson–Tropp expected spectral-norm bound requires the
     oversampling guard $p \ge 2$ and positive semi-definiteness (`A.PosSemidef`), under which
     singular values coincide with eigenvalues
     (`IsOrderedOrthonormalEigenbasis.singularValues_eq_of_posSemidef`).
  3. *One-sided range-finder vs. two-sided symmetric compression*: The exact Halko–Martinsson–Tropp
     constant
     $$\left(1 + \sqrt{\frac{k}{p - 1}}\right) \sigma_{k+1} + \frac{e\sqrt{k+p}}{p} \left(\sum_{j > k} \sigma_j^2\right)^{1/2}$$
     bounds the one-sided range-finder error $\lVert A - P_{A\Omega} A \rVert_2$
     (`randomized_psd_range_finder_error_le`, with tolerance form
     `randomized_psd_range_finder_error_le_of_tol` for Eq. (A.4)). By subadditivity and symmetry of
     $P_{A\Omega}$, the symmetric two-sided compression $P_{A\Omega} A P_{A\Omega}$ of rank
     $\le k + p$ satisfies $\lVert A - P_{A\Omega} A P_{A\Omega} \rVert_2 \le 2 \lVert A - P_{A\Omega} A \rVert_2$,
     yielding a factor-of-$2$ bound (`randomized_psd_two_sided_compression_error_le`).
- **Lean declarations**: `Papers.arxiv_2011_15110.IsOrderedOrthonormalEigenbasis.singularValues_eq_of_posSemidef`,
  `Papers.arxiv_2011_15110.randomized_psd_range_finder_error_le`,
  `Papers.arxiv_2011_15110.randomized_psd_range_finder_error_le_of_tol`, and
  `Papers.arxiv_2011_15110.randomized_psd_two_sided_compression_error_le` in
  `Papers/arxiv_2011_15110/ProjectedNetwork.lean`.

## Source & Attribution

- **Title**: *Derivative-Informed Projected Neural Networks for High-Dimensional Parametric Maps Governed by PDEs*
- **Author(s)**: Thomas O'Leary-Roseberry, Umberto Villa, Peng Chen, Omar Ghattas
- **Copyright**: Copyright © 2020 Thomas O'Leary-Roseberry, Umberto Villa, Peng Chen, Omar Ghattas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.15110 (`arXiv:2011.15110v2`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Paper Modules (`namespace Papers.arxiv_2011_15110`)

- `Papers/arxiv_2011_15110.lean`: top-level umbrella re-exporting all four paper modules.
- `Papers/arxiv_2011_15110/AdjointJacobian.lean` (Section 1, Eq. (1.1) & Appendix A.2, Eqs. (A.5)–(A.13), lines 1233–1263):
  - Implicit PDE solution relation `IsImplicitPDESolution` ($R(u(m), m) = 0$) and parameter-to-output map `parametricOutputMap` ($m \mapsto q(u(m))$).
  - Componentwise and matrix PDE Lagrangians `componentLagrangian` and `pdeLagrangian`, variation with respect to $(V, u, m)$ (`fderiv_pdeLagrangian_adjoint_eq_zero_iff`, `fderiv_pdeLagrangian_state`, `fderiv_pdeLagrangian_param`), and state-adjoint system `IsAdjointMatrix` ($B + V^{\mathsf{T}} A = 0 \iff V^{\mathsf{T}} = -B A^{-1}$).
  - Implicit state derivative (`clmMatrix_fderiv_implicit_state`), repaired parameter-to-output Jacobian (`clmMatrix_fderiv_parametricOutputMap`, `clmMatrix_fderiv_parametricOutputMap_eq_transpose_mul`), forward and transpose matrix-free actions (`fderiv_parametricOutputMap_apply`, `transpose_fderiv_parametricOutputMap_apply`), Gauss-Newton sign cancellation (`gaussNewtonMatrix_parametricOutputMap`), local implicit-function-theorem existence (`exists_local_implicit_pde_solution_adjoint_jacobian`), and smooth elliptic counterexample (`erratum_adjoint_jacobian_sign_counterexample`).
- `Papers/arxiv_2011_15110/Defs.lean` (Section 1 & Section 2):
  - Expected $L^2(\nu)$ surrogate error `expectedL2ErrorSq`, input-output projected ridge surrogates `projectedRidgeSurrogate` and `precondProjectedRidgeSurrogate`, and three-stage encoder-ridge-decoder factorization (`inputEncoder`, `outputDecoder`, `projectedRidgeSurrogate_eq_stages`).
  - Ordered orthonormal eigenbases `IsOrderedOrthonormalEigenbasis`, rank-$r$ column prefixes `basisPrefix`, Karhunen-Loève projectors `kleProjector` (with bridge `kleProjector_eq_qOrthProj` to `Matrix.qOrthProj`), averaged Gauss-Newton Hessians `gaussNewtonHessian`, generalized active-subspace eigenbases `IsActiveSubspaceEigenbasis` (`exists_isActiveSubspaceEigenbasis`, `IsActiveSubspaceEigenbasis.isQOrthonormal_inv`), oblique active-subspace projectors `activeSubspaceProjector` (`activeSubspaceProjector_eq_qOrthProj`), conditional-expectation ridge maps `condExpRidge`, and output POD correlation matrices `outputCorrelationMatrix`.
- `Papers/arxiv_2011_15110/InputOutputBounds.lean` (Sections 2.1–2.3, including Eq. (2.3) at lines 397–399, Eqs. (2.10)–(2.11) at lines 437–443, and Proposition 2.2 Eqs. (2.17)–(2.19) at lines 535–562):
  - Ky Fan prefix/tail variational trace bounds (`IsOrderedOrthonormalEigenbasis.trace_transpose_mul_le_sum_prefix`, `sum_tail_le_trace_one_sub_mul`, `sum_tail_le_trace_sq_one_sub_mul`).
  - KLE projection optimality (`kle_projection_error_eq_tail_sum`, `kle_projection_error_isLeast`, `kle_projection_error_unconstrained_isLeast`) and Eq. (2.3) counterexample (`erratum_kle_eigenvalue_sq_counterexample`).
  - Vector-valued Gaussian active-subspace conditional-expectation bound (`activeSubspace_condExp_error_le`), KLE Lipschitz ridge error bound (`kle_lipschitz_ridge_error_le`), and spectral domination of active subspaces over KLE (`activeSubspace_eigenvalue_le_lipschitz_sq_mul_cov`, `sum_tail_activeSubspace_eigenvalues_le_kle`).
  - Proposition 2.1 POD projection optimality (`pod_projection_error_isLeast`, `pod_projection_error_eq_tail_sum`), Proposition 2.2 combined input-output ridge error bounds (Eq. (2.17) AS+POD `input_output_ridge_error_bound`, full-POD `input_output_ridge_error_bound_fullPOD`, Eq. (2.18) Lipschitz AS/KLE+POD `input_output_ridge_error_bound_lipschitz` and `input_output_kle_pod_error_bound_lipschitz`, sharpening the Eq. (2.19) Pythagorean splitting), three-stage architectural realization (`pod_condExpRidge_eq_precondProjectedRidgeSurrogate`), and non-degenerate implicit elliptic PDE witness (`exists_implicit_pde_input_output_bound_witness`).
- `Papers/arxiv_2011_15110/ProjectedNetwork.lean` (Sections 3–4, Tables 1–2 at lines 828–842 and 1028–1042, Appendices A.0–A.1 at lines 1200–1232, and Appendix B.2 at lines 1289–1294):
  - Projected feedforward neural networks `ProjectedNN` on `NeuralNetwork.ANN` (`ProjectedNN.eval`, `ProjectedNN.evalPrecond`), mesh-dimension independence (`coreNet_retargetInput`, `fixedBasisParamCount`, `trainableOutputParamCount`, `fixedInputParamCount`), full-space parameter growth (`fullSpaceANN`, `fullParamCount_strictMono`), and Tables 1–2 parameter comparisons (`table1_convection_diffusion_param_comparison`, `table2_helmholtz_param_comparison`).
  - Empirical least-squares risk `empiricalLeastSquaresRisk`, Monte Carlo unbiasedness (`integral_empiricalLeastSquaresRisk_eq_expectedL2ErrorSq`), $L^2(\nu)$ orthogonal risk decompositions (`expectedL2ErrorSq_eq_add_representationError`, `expectedL2ErrorSq_eq_three_way_orthogonal_decomp`), optimization excess risk (`optimizationError`, `optimizationError_eq_sub_of_isMinOn`), and Section 4 metrics (`normalizedProjectionError`, `normalizedProjectionError_le_of_norm_ge`, `halfEmpiricalRisk`, `relativeTestError`, `percentageAccuracy`).
  - Empirical snapshot POD (`snapshotPODMatrix`, `toEuclideanLin_snapshotPODMatrix_apply`, `integral_snapshotPODMatrix_eq_outputCorrelationMatrix`), matrix-free adjoint Gauss-Newton actions (`empiricalGaussNewtonAction`, `integral_empiricalGaussNewtonAction_eq_gaussNewtonHessian`, `empiricalGaussNewtonAction_parametricOutputMap`), single-pass Gaussian randomized PSD spectral bounds (`randomized_psd_range_finder_error_le`, `randomized_psd_range_finder_error_le_of_tol`, `randomized_psd_two_sided_compression_error_le`), and discrete fractional elliptic Matérn covariance operators (`discreteMaternCovariance`, `posDef_discreteMaternCovariance`, `posDef_discreteMaternCovariance_ellipticStiffness2`).

### Supporting `PaperLib` Modules

- `PaperLib/NumericalAnalysis/ModelReduction/GaussianSubspace.lean` (`namespace ActiveSubspace`): covariance-orthogonal projectors, marginal/complement Gaussian factorization, conditional expectation $L^2(\nu)$ projection optimality, and vector-valued Gaussian subspace Poincaré inequalities.
- `PaperLib/NumericalAnalysis/LinearAlgebra/SpectralRangeFinder.lean` (`namespace Matrix`): complementary orthogonal range projectors, two-sided range-compression subadditivity, and Halko–Martinsson–Tropp expected and high-probability spectral-norm Gaussian range-finder bounds.

## Axioms, Scope, and Limitations

- **Axioms**: All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms.
- **Empirical Section 4 boundary**: All mathematical definitions, propositions, operator identities, randomized subspace bounds, parameter-count scaling laws (Tables 1–2), evaluation metrics (Eqs. (4.1)–(4.4)), and discrete Matérn covariance operators (Eq. (B.1)) in `arXiv:2011.15110v2` are formalized. The numerical finite-element PDE curves, eigenvalue decay plots, and stochastic-gradient training accuracy tables in Section 4 and Appendix B report empirical computational experiments rather than mathematical theorems.
- **Formalization notes**: See `## Formalization Notes` for details on the linear-vs-squared KLE eigenvalue tail in Eq. (2.3), the minus sign in the adjoint Jacobian formulas of Appendix A.2 (Eqs. (A.10)–(A.13)), and the Appendix A.1 (Eqs. (A.3)–(A.4)) randomized range-finder and two-sided compression bounds.
