# New Bounds on the Condition Number of the Hessian of the Preconditioned Variational Data Assimilation Problem (`arXiv:2010.08416`)

Formalization in Lean 4 of Jemima M. Tabeart, Sarah L. Dance, Amos S. Lawless, Nancy K. Nichols, and Joanne A. Waller, *New bounds on the condition number of the Hessian of the preconditioned variational data assimilation problem* (`arXiv:2010.08416`, `Tabeart20PreconditioningResubCleanCopy.tex`).

## Source & Attribution

- **Title**: *New bounds on the condition number of the Hessian of the preconditioned variational data assimilation problem*
- **Author(s)**: Jemima M. Tabeart, Sarah L. Dance, Amos S. Lawless, Nancy K. Nichols, Joanne A. Waller
- **Copyright**: Copyright © 2020 Jemima M. Tabeart, Sarah L. Dance, Amos S. Lawless, Nancy K. Nichols, Joanne A. Waller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.08416 (`arXiv:2010.08416`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- Every compiled definition, assumption, lemma, proposition, theorem, corollary, and analytical property of the numerical framework in `Tabeart20PreconditioningResubCleanCopy.tex` (`arXiv:2010.08416`) is formalized and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.
- Empirical MATLAB plots and floating-point timing/iteration figures in Section 5 (`fig:6:heatmap`, `fig:6:Hbounds`, `fig:6:CGconvergence`, `fig:6:Sevals`, `fig:6:Sevals0.5`) are empirical numerical experiments rather than analytical theorems; all analytical statements proven or established in Sections 4–5 (strict positive definiteness of SOAR correlation matrices on the unit circle, direct-observation Gram eigenvalues via `directObsOp` covering general direct observation operators including Figure 1 `fig:6:H4` plus the concrete `2 × 4` clustered witness `obsOpH4Example`, circulant preservation for $\mathbf{H}_2$ and $\mathbf{H}_3$, exact $\kappa(\widehat{\mathbf{S}}) = 2$ when $L_R = L_B$ and universal optimality $2 \le \kappa(\widehat{\mathbf{S}})$ over all correlation matrices and direct observations, and conjugate gradient convergence / finite-step clustering bounds) are formalized and proved.

## Formalization Notes

None.

## Module Structure

All paper-level declarations reside in `namespace Papers.arxiv_2010_08416` and are re-exported by [`Papers/arxiv_2010_08416.lean`](Papers/arxiv_2010_08416/):

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2010_08416/Defs.lean) | Section 2.1, Definition 1 | `IsCorrelationMatrix`, `covFromCorr`, `corrStdDev`, `corrPart`, `covFromCorr_corrPart`, `forecastOrbit`, `costFn4DVar`, `forwardModel`, `genObsOp`, `genObsCov`, `stackedVec`, `incCostFn`, `unprecondHessian`, `precondCostFn`, `precondHessian`, `precondCostFn_eq_incCostFn`, `unprecondHessian_posDef`, `precondHessian_posDef`, `precondHessian_threeDVar`, `condNumber`, `condNumber_eq_maxEigenvalue_div_minEigenvalue` |
| [`BackgroundTheory.lean`](Papers/arxiv_2010_08416/BackgroundTheory.lean) | Section 2.2, Key Assumption, Lemma 1, Theorem 3 | `eigDesc`, `wangZhang_lidskii_sum_le_RCLike` (Theorem 1), `wangZhang_wangsum_ge_RCLike` (Theorem 2), `UnderdeterminedObsAssm`, `whitenedObsCov`, `condNumber_precondHessian_eq_one_add_B_mul`, `condNumber_precondHessian_eq_one_add_Rinv_mul` (Lemma 1), `eigenvalues₀_precondHessian_castLE`, `eigenvalues₀_precondHessian_eq_one_of_le`, `haben_condNumber_bound`, `haben_condNumber_bound_threeDVar` (Theorem 3) |
| [`GeneralAndCirculantBounds.lean`](Papers/arxiv_2010_08416/GeneralAndCirculantBounds.lean) | Section 3.1, Section 3.2 | `KeyAssumption`, `general_condNumber_bounds`, `general_condNumber_bounds_threeDVar` (Theorem 4), `factorised_condNumber_bounds`, `factorised_condNumber_bounds_threeDVar` (Corollary 1), `IsCirculantMatrix`, `circulantOfFirstRow` (Definition 2), `circulantEigenvalue`, `circulantEigenvector`, `circulantOfFirstRow_mulVec_eigenvector`, `circulant_spectral_decomposition` (Theorem 5), `circulant_haben_bounds_eq_and_exact` (Corollary 2), `isRowCirculant_mul_mul_transpose_of_shift_equiv` |
| [`NumericalFramework.lean`](Papers/arxiv_2010_08416/NumericalFramework.lean) | Section 4, Section 5 | `gridChordalStep`, `soarChordalDist`, `soarMatrix`, `soarMatrix_isRowCirculant`, `soarMatrix_posDef`, `isCorrelationMatrix_soarMatrix` (Definition 3), `directObsOp`, `obsOpH1`, `obsOpH2`, `obsOpH3`, `obsOpH4Example` (Definition 4), `directObsOp_mul_transpose_eq_one`, `directObsOp_factorised_lower_first_ge_second`, `obsOpH2_mul_circulant_mul_transpose`, `obsOpH3_mul_circulant_mul_transpose`, `obsOpH2_mul_soarMatrix_mul_transpose_eq`, `condNumber_precondHessian_soar_equal_lengthscale`, `two_le_condNumber_precondHessian_of_directObsOp`, `two_le_condNumber_precondHessian_soar_directObsOp`, `cgIterate_precondHessian_energyNorm_bound`, `cgIterate_precondHessian_finrank_termination`, `exists_threeDVar_soar_nonvacuous_witness` |

## Upstream Reusable Mathematical Foundations

- `PaperLib.Analysis.Matrix.Perturbation`: 2-norm matrix condition number `Matrix.l2CondNumber` and `Matrix.one_le_l2CondNumber`.
- `PaperLib.Analysis.Matrix.HermitianInverse`: extreme Hermitian eigenvalues (`minEigenvalue`, `maxEigenvalue`), positive-definite inverse eigenvalue reciprocals, and `κ₂(A) = λ_max(A) / λ_min(A)`.
- `PaperLib.Analysis.Matrix.SkewHermitianSpectral`: identity-shift spectral translation for Hermitian matrices.
- `PaperLib.Analysis.Matrix.WielandtMinimax` & `PaperLib.Analysis.Matrix.WangZhangMajorization`: Wielandt minimax subspace selection, Hermitian-sandwich characteristic-polynomial and symmetry bridges, and Wang–Zhang (1992) Theorems 3 and 4 for products of positive semidefinite Hermitian matrices.
- `PaperLib.Analysis.Matrix.CirculantHermitian`: row-circulant algebra, unitary DFT diagonalization, functional-calculus closure under inversion and square roots, Haben's row-sum / `ℓ_∞` sandwich, and rectangular Gram eigenvalue equalities.
- `PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky`: positive-definite continuous functional calculus square-root identities.
- `PaperLib.Analysis.Fourier.MaternKernel`: Matérn-`3/2` correlation kernel and positive spectral density on Euclidean space.
- `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient`: conjugate gradient iterates, energy norm, condition-number convergence rate, and Krylov-subspace finite termination.
