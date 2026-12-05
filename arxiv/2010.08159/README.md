# Formalization of `arXiv:2010.08159v1`: Boundary Penalization in Isogeometric Analysis

Lean 4 formalization of the mathematical definitions, constructions, theorems, and spectral
dispersion analyses in Quanling Deng and Victor M. Calo, *"A boundary penalization technique to
remove outliers from isogeometric analysis on tensor-product meshes"*.

## Source & Attribution

- **Title**: *A boundary penalization technique to remove outliers from isogeometric analysis on tensor-product meshes*
- **Author(s)**: Quanling Deng, Victor Calo
- **Copyright**: Copyright © 2020 Quanling Deng, Victor Calo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.08159 (`arXiv:2010.08159v1`); DOI: https://doi.org/10.1016/j.cma.2021.113907
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint (`or4IGArev.tex`, `arXiv:2010.08159v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Canonical carriers**: Basis functions use `BSpline.clampedBasis`, `BSpline.clampedUniformKnot`,
  `BSpline.tensorBasis`, and `BSpline.basisPoly` (`PaperLib.NumericalAnalysis.Approximation`);
  eigenproblems and congruence condensations use `FiniteElement.IsGeneralizedEigenpair` and
  `FiniteElement.congruenceMatrix` (`PaperLib.NumericalAnalysis.FiniteElement.ConstrainedGalerkin`);
  Toeplitz and spectral transforms use `Matrix.toeplitz`, `Matrix.IsToeplitz`, `Matrix.IsBanded`,
  `Matrix.dstOneMatrix`, `Matrix.dctTwoMatrix`, and `MeasureTheory.dirichletSineFun` /
  `MeasureTheory.dirichletEigenvalue`.
- **Mathematical coverage vs. numerical experiments**: All mathematical definitions, continuous
  eigenmode identities, B-spline Galerkin equivalences, discrete-correction boundary penalizations,
  Toeplitz-plus-boundary eigenpair theorems, Bloch-wave dispersion equations, Taylor error
  asymptotics, 1D/2D/3D Kronecker analytical eigenpairs, and algebraic error/condition-number
  definitions and identities from Sections 2–6 of `arXiv:2010.08159v1` are formalized. The
  floating-point numerical experiments, plotted error curves (Figures 2–8), and benchmark tables
  (Tables 1–2) in Section 6 are empirical simulations and are not executed in Lean. Five localized
  statement discrepancies in `arXiv:2010.08159v1` are documented with compiling counterexamples and
  repaired theorems under `## Formalization Notes` below.

## Formalization Notes

All references below are to `or4IGArev.tex` (`arXiv:2010.08159v1`).

1. **Unpenalized right-hand side printed in  (`or4IGArev.tex:269`) and  (`or4IGArev.tex:356`):**
   Both variational equations print the unpenalized $L^2$ form $b(w^h, u^h)$ on the right-hand side,
   while  (line 277) and  (line 364) immediately define
   the penalized mass forms $\tilde b$ and $\hat b$, and  (line 295) assembles
   $\tilde M_{kl} = \tilde b(\theta_p^k, \theta_p^l)$ with default $\eta_{b,\ell} = 1$ (lines 282,
   369). Because boundary basis functions in $V^h_3$ (Dirichlet) and $V^h_2$ (Neumann) have nonzero
   second or first boundary derivatives, $\tilde M \neq M$ and $\hat M \neq M$ whenever
   $\eta_{b,1} > 0$, as witnessed by `Papers.arxiv_2010_08159.dcIgaDirichletM1D_ne_igaDirichletMass1D_three`
   ($N = 3, p = 3, \eta_{b,1} = 1$) and `Papers.arxiv_2010_08159.dcIgaNeumannM1D_ne_igaNeumannMass1D_two`
   ($N = 2, p = 2, \hat\eta_{b,1} = 1$). The repaired formalizations
   `dirichletPenalized_cubic_variational_iff_eigenpair`,
   `neumannPenalized_quad_variational_iff_eigenpair`, `cubicReduced_variational_eigenpair`,
   `quadReduced_variational_eigenpair`, and `dirichletBoundaryPenalizedA2D_dirichletEigenfun2D_right`
   consistently pair $\tilde a$ with $\tilde b$, $\hat a$ with $\hat b$, and 2D $\tilde a$ with 2D
   $\tilde b$.

2. **Bandwidth non-overlap bounds in Theorems 1 and 2 ( at `or4IGArev.tex:376-399`,  at `or4IGArev.tex:409-432`):**
   The matrix definitions  (line 384) and  (line 416) do not state an
   upper bound on the bandwidth $m$ relative to the matrix dimension $n$. When $m$ is too large,
   the top-left and bottom-right boundary blocks overlap and the reflection formulas break down, as
   witnessed by `Papers.arxiv_2010_08159.not_case1_eigenpair_literal_overlap` ($n = 2, m = 3$),
   `Papers.arxiv_2010_08159.not_case1_eigenpair_additive_overlap` ($n = 1, m = 4$),
   `Papers.arxiv_2010_08159.not_case2_eigenpair_literal_overlap` ($n = 2, m = 2$), and
   `Papers.arxiv_2010_08159.not_case2_eigenpair_additive_overlap` ($n = 2, m = 3$). The repaired
   theorems `case1_analytical_eigenpairs` ($m \le n$), `case1_analytical_eigenpairs_additive`
   ($m \le n + 2$), `case2_analytical_eigenpairs` ($m < n$), and
   `case2_analytical_eigenpairs_additive` ($m \le n$) restore exactness; all applications in
   Subsections 5.1 ($m = 3, n = N - 1$ for $N \ge 4$) and 5.2 ($m = 2, n = N$ for $N \ge 2$)
   satisfy these bounds.

3. **Constant term in the fourth boundary dispersion asymptotic (, line 4 at `or4IGArev.tex:513`):**
   The preprint prints $\Lambda^h = \frac{14}{13439} + \mathcal{O}(\Lambda)$, whereas cancelling
   $\sin\theta$ in the fourth row of  /  (lines 448, 463, 502)
   yields the constant $-42 + \frac{2016 \cdot 840}{40319} = \frac{42}{40319}$ at $\theta = 0$
   (with $3 \times 13439 = 40317 \ne 40319$). This discrepancy is witnessed by
   `Papers.arxiv_2010_08159.cubicBoundaryRow4_const_ne_printed`,
   `Papers.arxiv_2010_08159.not_cubicBoundaryDispersionRow4_printed_isBigO`,
   `Papers.arxiv_2010_08159.not_cubicBoundaryDispersionRow4Sin_printed_isBigO`, and
   `Papers.arxiv_2010_08159.not_cubicBoundaryDispersionRow4_printed_lambda_isBigO`, and the
   repaired asymptotics are proved in `cubicBoundaryDispersionRow4_isBigO`,
   `cubicBoundaryDispersionRow4Sin_isBigO`, and `cubicBoundaryDispersionRow4_lambda_isBigO`.

4. **Mode index shift on eigenvectors in Theorem 4 ( at `or4IGArev.tex:683-693`,  at `or4IGArev.tex:688`):**
   Theorem 4 writes $(\lambda_j^h, U_j)$ in the statement (line 685) and pairs $\lambda_{j+1}^h$
   with $U_{j,k} = c\cos(j\pi(k - \frac12)h)$ for $j = 0, \dots, N - 1$ (line 688), omitting the
   $+1$ subscript on $U$ relative to  (line 427). Pairing the 0-based eigenvalue
   $\lambda_0^h = 0$ with $U_1$ ($j = 1$) fails the generalized eigenvalue equation, as witnessed by
   `Papers.arxiv_2010_08159.not_quadReduced_eigenpair_shifted_index` ($N = 3, c = 1$). The repaired
   formalizations `quadReduced_analytical_eigenpairs`, `quadReduced_igaNeumann_eigenpairs`, and
   `quadReduced_variational_eigenpair` uniformly index both `quadReducedEigenvalue N j` and
   `case2Eigenvector N c j` by 0-based `j : Fin N`.

5. **Swapped ordering of the first two boundary dispersion relations ( at `or4IGArev.tex:631-636`,  at `or4IGArev.tex:640-645`):**
   The preprint lists $\frac{40\sin^2(\omega_j h)}{15 + 24\cos(\omega_j h) + \cos(2\omega_j h)}$
   ($\Lambda + \frac{1}{60}\Lambda^2 + \mathcal{O}(\Lambda^3)$) first and
   $-20 + \frac{200}{9 + \cos(\omega_j h)}$ ($\Lambda - \frac{1}{30}\Lambda^2 + \mathcal{O}(\Lambda^3)$)
   second, whereas evaluating  on `quadBlochWave` yields $-20 + \frac{200}{9 + \cos\theta}$
   on row 1 (0-based row `0`, and symmetrically row `N + 1`) and
   $\frac{40\sin^2\theta}{15 + 24\cos\theta + \cos(2\theta)}$ on row 2 (0-based row `1`, and
   symmetrically row `N`). This row swap is witnessed by
   `Papers.arxiv_2010_08159.not_quadBoundaryDispersionFirst_row0` ($N = 3, \theta = \pi / 3$), and
   the exact row matches are proved in `quadBoundaryDispersionSecond_row` and
   `quadBoundaryDispersionFirst_row`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2010_08159.lean](Papers/arxiv_2010_08159/) | Root export importing all eight submodules |
| [Defs.lean](Papers/arxiv_2010_08159/Defs.lean) | 1D/2D variational forms, exact modes, uniform open B-splines, Galerkin assembly, penalized forms, Kronecker operators, error/conditioning definitions |
| [DispersionDefs.lean](Papers/arxiv_2010_08159/DispersionDefs.lean) | Banded Toeplitz + boundary reflection matrices, cubic/quadratic stencils, prolongation matrices, condensed systems, dispersion functions |
| [BoundaryPenalization.lean](Papers/arxiv_2010_08159/BoundaryPenalization.lean) | Continuous 1D/2D eigenmode proofs, partition of unity, abstract Galerkin equivalence, penalization consistency, mass positivity, Kronecker eigenpairs |
| [ToeplitzEigenpairs.lean](Papers/arxiv_2010_08159/ToeplitzEigenpairs.lean) | Symmetry, persymmetry, DST-I and DCT-II diagonalizations, Theorems 1–2 (Case 1 and Case 2), and bandwidth-overlap counterexamples |
| [DispersionAsymptotics.lean](Papers/arxiv_2010_08159/DispersionAsymptotics.lean) | Bloch-wave row dispersion identities, Taylor asymptotics as `θ → 0` and `Λ → 0⁺`, and row-4 `42 / 40319` vs `14 / 13439` proof/refutation |
| [CubicDirichletSplines.lean](Papers/arxiv_2010_08159/CubicDirichletSplines.lean) | $C^2$ cubic B-spline elementwise formulas, boundary second-derivative constraint, exact $K/M$ entries, congruence reduction, Theorem 3 & Remark 3 |
| [QuadraticNeumannSplines.lean](Papers/arxiv_2010_08159/QuadraticNeumannSplines.lean) | $C^1$ quadratic B-spline elementwise formulas, boundary first-derivative constraint, exact $K/M$ entries, congruence reduction, Theorem 4 |
| [GalerkinApplications.lean](Papers/arxiv_2010_08159/GalerkinApplications.lean) | B-spline linear independence and `PosDef` mass matrices, concrete variational-to-matrix equivalences, constrained infinite-penalty variational eigenpairs, 2D consistency, 2D/3D Kronecker eigenpairs, Neumann row-swap counterexample, joint non-vacuity witness |

## Paper-to-Lean Correspondence (`arXiv:2010.08159v1`)

| Source section / label | Lean declarations |
| :--- | :--- |
| Sec. 2 | `energyBilin1D`, `l2Bilin1D`, `energyBilin2D`, `l2Bilin2D`, `energyBilin1D_dirichletSineFun_right`, `dirichletSineFun_orthogonality`, `energyBilin2D_dirichletEigenfun2D_right`, `dirichletEigenfun2D_orthogonality` |
| Sec. 2.1 | `uniformOpenKnot`, `igaBasis1D`, `igaDirichletBasis1D`, `igaBasis2D`, `igaBasis3D`, `galerkinMatrix`, `sum_igaBasis1D_eq_one`, `igaBasis1D_linearIndependent`, `igaDirichletBasis1D_linearIndependent`, `igaDirichlet_variational_iff_eigenpair` |
| Sec. 3 (, , , , –) | `dirichletPenaltyOrder`, `boundaryDerivForm`, `dirichletPenalizedA`, `dirichletPenalizedB`, `dirichletBoundaryPenalizedA2D`, `dirichletBoundaryPenalizedB2D`, `kroneckerStiffness2D`, `kroneckerMass2D`, `kroneckerStiffness3D`, `kroneckerMass3D`, `dirichletPenalty_scaling_exponents`, `dirichletPenalized_eq_of_le_two`, `dirichletPenalizedA_dirichletSineFun_right`, `dirichletBoundaryPenalizedA2D_dirichletEigenfun2D_right`, `isGeneralizedEigenpair_kronecker2D`, `isGeneralizedEigenpair_kronecker3D`, `dirichletPenalized_cubic_variational_iff_eigenpair`, `dcIgaDirichletM1D_posDef`, `dcIgaDirichletM1D_ne_igaDirichletMass1D_three` |
| Sec. 4 | `neumannPenaltyOrder`, `neumannEigenvalue`, `neumannCosineFun`, `neumannPenalizedA`, `neumannPenalizedB`, `energyBilin1D_neumannCosineFun_right`, `neumannCosineFun_orthogonality`, `neumannPenalized_eq_of_le_one`, `neumannPenalizedA_neumannCosineFun_right`, `igaNeumann_variational_iff_eigenpair`, `neumannPenalized_quad_variational_iff_eigenpair`, `dcIgaNeumannM1D_posDef`, `dcIgaNeumannM1D_ne_igaNeumannMass1D_two` |
| Sec. 5, Thm. 1 | `bandedToeplitz`, `dirichletBoundaryMatrix`, `dirichletBoundaryAdditive`, `case1Eigenvalue`, `case1Eigenvector`, `dstOneMatrix_mul_bandedToeplitz_sub_dirichlet`, `case1_analytical_eigenpairs_additive`, `case1_analytical_eigenpairs`, `not_case1_eigenpair_literal_overlap`, `not_case1_eigenpair_additive_overlap` |
| Sec. 5, Thm. 2 | `neumannBoundaryMatrix`, `neumannBoundaryAdditive`, `case2Eigenvalue`, `case2Eigenvector`, `dctTwoMatrix_transpose_mul_bandedToeplitz_add_neumann`, `case2_analytical_eigenpairs_additive`, `case2_analytical_eigenpairs`, `not_case2_eigenpair_literal_overlap`, `not_case2_eigenpair_additive_overlap` |
| Sec. 5.1 (, –, Thm. 3, Remark 3) | `igaDirichletStiffness1D_cubic_eq`, `igaDirichletMass1D_cubic_eq`, `cubicInternalDispersion_row`, `cubicBoundaryDispersionRow1_row`–`Row4Sin_row`, `cubicInternalDispersion_lambda_isBigO`, `cubicBoundaryDispersionRow1_lambda_isBigO`–`Row4_lambda_isBigO`, `boundaryDerivForm_two_basisExpansion_cubic_eq_zero_iff`, `congruenceMatrix_igaDirichletStiffness1D_cubic`, `congruenceMatrix_igaDirichletMass1D_cubic`, `cubicReduced_analytical_eigenpairs`, `cubicReduced_igaDirichlet_eigenpairs`, `cubicReduced_variational_eigenpair`, `cubicReduced_all_rows_consistent`, `cubicReduced2D_analytical_eigenpairs`, `cubicReduced3D_analytical_eigenpairs` |
| Sec. 5.2 (, –, Thm. 4) | `igaNeumannStiffness1D_quad_eq`, `igaNeumannMass1D_quad_eq`, `quadInternalDispersion_row`, `quadBoundaryDispersionFirst_row`, `quadBoundaryDispersionSecond_row`, `quadInternalDispersion_lambda_isBigO`, `quadBoundaryDispersionFirst_lambda_isBigO`, `quadBoundaryDispersionSecond_lambda_isBigO`, `boundaryDerivForm_one_basisExpansion_quad_eq_zero_iff`, `congruenceMatrix_igaNeumannStiffness1D_quad`, `congruenceMatrix_igaNeumannMass1D_quad`, `quadReduced_analytical_eigenpairs`, `quadReduced_igaNeumann_eigenpairs`, `quadReduced_variational_eigenpair`, `quadReduced_all_rows_consistent`, `quadReduced2D_analytical_eigenpairs`, `quadReduced3D_analytical_eigenpairs`, `not_quadBoundaryDispersionFirst_row0`, `not_quadReduced_eigenpair_shifted_index` |
| Sec. 6 | `relativeEigenvalueError`, `scaledEigenfunctionError1D`, `spectralConditionRatio`, `conditionReductionRatio`, `conditionReductionPercent`, `relativeEigenvalueError_pos_iff`, `conditionReductionRatio_spectralConditionRatio`, `conditionReductionPercent_eq_inv_ratio` |
| Joint framework non-vacuity | `joint_dcIga_nonvacuity_witness` |
