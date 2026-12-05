# Efficient High-Order Accurate Fresnel Diffraction via Areal Quadrature and the Nonuniform FFT

Lean 4 formalization of **Alex H. Barnett**, *"Efficient high-order accurate Fresnel diffraction via areal quadrature and the nonuniform FFT"*, `arXiv:2010.05978v2` (`paper_resub.tex`).

## Module Map

All declarations live in `namespace Papers.arxiv_2010_05978` across the nine modules under `Papers/arxiv_2010_05978/`:

- [`Papers/arxiv_2010_05978/FresnelKernel.lean`](Papers/arxiv_2010_05978/FresnelKernel.lean) (**Section 1**): Scalar Fresnel diffraction potential (`fresnelPotential`, Eq. `(1)`), occulter potential and Babinet's principle (`fresnelOcculterPotential`, `babinet_principle`, Eq. `(3)`), Fresnel number (`fresnelNumber`, Eq. `(2)`), geometric shadow indicator (`geometricShadow`, Eq. `(19)`), integrability, boundedness, continuity, exact circular-aperture evaluation (`fresnelPotential_ball`), Gaussian-damped unimpeded wave limit (`tendsto_dampedFresnelPotential_univ`), and Fresnel phase error bound (`fresnelPhaseError_bound`).
- [`Papers/arxiv_2010_05978/NUFFT.lean`](Papers/arxiv_2010_05978/NUFFT.lean) (**Section 2**): Discrete quadrature evaluation via Type-3 nonuniform FFT (`fresnelDirectSum`, `nufftPrephaseStrength`, `nufftType3Sum`, `fresnelType3Eval`, Eqs. `(4)`–`(5)` and `(7)`–`(9)`), exact factorization (`fresnelType3Eval_eq_direct`), tolerance propagation (`norm_fresnelType3Approx_sub_direct_le`), target-grid reduction to Type-1 NUFFT (`nufftType1Sum`, `fresnelType1Eval_eq_direct`), principal-angle modular folding (`principalAngle`, `nufftType1Sum_fold`), non-folding resolution criterion, and translated-grid pre-phasing (`nufftType1_translatedGrid_eq`).
- [`Papers/arxiv_2010_05978/DilationQuadrature.lean`](Papers/arxiv_2010_05978/DilationQuadrature.lean) (**Section 3.1**): Planar radial dilation divergence identity (`planarDiv_radialDilation`), Green–Stokes reduction of interior integrals on `TauCeti.filledHull` to boundary line integrals (`integral_filledHull_sdiff_eq_dilationBoundary`, `fresnelPotential_filledHull_sdiff_eq_dilationBoundary`), Gauss–Legendre × periodic trapezoid areal dilation quadrature (`vectorLineQuad`, `dilationArealNode`, `dilationArealWeight`, `dilationArealQuad`, Eqs. `(10)`–`(14)`), polynomial and trigonometric-polynomial exactness (`dilationArealQuadR_monomial_exact`), and analysis of the non-convex kite domain (`kiteCurve`, smoothness, injectivity, `signedArea = π/2`, maximum radius, negative-weight witness, and `dilationArealQuadR_kiteCurve_monomial_exact`).
- [`Papers/arxiv_2010_05978/Starshade.lean`](Papers/arxiv_2010_05978/Starshade.lean) (**Section 3.2**): Starshade aperture domain (`starshadeDomain`, Eq. `(15)`), petal map Jacobian determinant `r A(r)` (`det_fderivPetalMap`, `hasFDerivAt_equivRealProd_petalMap`), exact decomposition into inner disc plus `N_p` petal integrals (`integral_starshadeDomain_eq`, `fresnelPotential_starshadeDomain_eq`), corrected Gauss–Legendre petal quadrature (`petalQuadWeight`, `petalQuad_area_exact`), counterexample witness for the printed `A(r_i)` weight formula (`printedPetalQuadWeight_area_ne_exact`), and offset hyper-Gaussian apodization profile (`hgApodization`, `measurable_hgApodization`, `fresnelPotential_hgStarshade_eq`).
- [`Papers/arxiv_2010_05978/TriangleQuadrature.lean`](Papers/arxiv_2010_05978/TriangleQuadrature.lean) (**Section 3.3**): Planar triangle simplex carrier (`triangleSet`), Lebesgue area formula `volume_real_triangleSet`, ball containment (`triangleSet_sub_ball`), and product Gauss–Legendre triangle dilation quadrature (`triangleDilationNode`, `triangleDilationWeight`, `triangleDilationQuad`, `triangleDilationQuadR_const_one`, `triangleDilationQuadR_monomial_exact`, `fresnelDirectSum_triangleDilation_eq`).
- [`Papers/arxiv_2010_05978/KochSnowflake.lean`](Papers/arxiv_2010_05978/KochSnowflake.lean) (**Section 3.3**): Nested pre-fractal Koch snowflake domains (`kochDomain`, `kochLimit`), triangle count `4^L` (`4^13 = 67,108,864` at level `13`), exact pre-fractal area `(6√3 / 5) - (9√3 / 20)(4 / 9)^L`, geometric `O((4/9)^L)` Fresnel potential convergence bound (`norm_fresnelPotential_kochLimit_sub_le`), and the `4/5` Richardson extrapolation factor (`richardson_koch_ratio`).
- [`Papers/arxiv_2010_05978/EdgeIntegrals.lean`](Papers/arxiv_2010_05978/EdgeIntegrals.lean) (**Appendix A.1**): Dauger's polar ray formulas (`daugerStarPotential`, `daugerEntryExitPotential`, Eq. `(16)`), Cash's vector field (`fresnelVecReX`–`fresnelVecImY`, Eq. `(17)`), divergence identity (`planarDiv_fresnelVec_eq`, Eq. `(18)`), punctured-circle flux limit (`tendsto_cashBoundaryIntegrand_circleMap`), Cash's line integral (`cashLineIntegral`, `fresnelPotential_eq_cashLineIntegral`, `fresnelPotential_ball_eq_cashLineIntegral`, Eq. `(19)`), and Cash–Dauger equivalence (`cashLineIntegral_polar_add_one`).
- [`Papers/arxiv_2010_05978/BoundaryDiffractionWave.lean`](Papers/arxiv_2010_05978/BoundaryDiffractionWave.lean) (**Appendix A.1**): Miyamoto–Wolf boundary diffraction wave formulation (`bdwIntegrand`, `bdwLineIntegral`, Eq. `(20)`), exact 3D geometric factor (`vec3Dot_vec3Cross_targetToSourceUnit`, `bdwGeometricFactor_eq`, `bdwIntegrand_eq_factor_mul_cash`), finite-`z` small-angle error bounds (`norm_bdwIntegrand_sub_cashBoundaryIntegrand_le`, `norm_bdwLineIntegral_sub_cashLineIntegral_le`, `norm_bdwPotential_sub_fresnelPotential_le`), and small-angle sign discrepancy witness (`bdwPrintedSmallAngleIntegrand_witness`).
- [`Papers/arxiv_2010_05978/NonSingularLineIntegral.lean`](Papers/arxiv_2010_05978/NonSingularLineIntegral.lean) (**Appendix A.2**): Geometric shadow winding representation (`nsliGeomIntegral_eq_geometricShadow`, Eq. `(21)`), removable-singularity desingularized NSLI radial factor via `dslope` (`nsliRadialFactor`), global planar divergence identity everywhere on `ℂ` (`planarDiv_nsliVec_eq`), global NSLI identity (`fresnelPotential_eq_nsliLineIntegral`, `fresnelPotential_ball_boundary_eq_nsli`, Eq. `(22)`) valid across all target points including `∂Ω`, discrete `r² = 0` zero-guard equivalence (`nsliDiscreteQuadZeroGuard_eq`), IEEE-754 floating-point `O(ε_mach^(3/4))` forward error analysis (`nsli_imag_part_forward_error_le`, `nsli_real_part_uniform_error_le`, `nsli_real_part_binary64_uniform_error_le`, `abs_cross2D_sub_le_norm_mul_norm`, `nsli_node_imag_part_forward_error_le`, `nsli_node_real_part_uniform_error_le`, `nsli_node_binary64_forward_error_le`), and deep-shadow stabilization (`occulter_cash_vs_nsli_shadow_error`, `hybridLineIntegral_eq_nsliLineIntegral`, Remark `7`).

## Scope

- All mathematical definitions, identities, convergence estimates, quadrature exactness theorems, and floating-point error bounds in `paper_resub.tex` (`arXiv:2010.05978v2`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
- Empirical runtime benchmarks, timing figures, and numerical convergence plots reported in Section 3 are experimental measurements rather than mathematical claims and are outside the formal theorem scope.
- Two minor typographic discrepancies noted in `paper_resub.tex` (lines 920 and 1452) are documented with formal counterexample witnesses and repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Efficient high-order accurate Fresnel diffraction via areal quadrature and the nonuniform FFT*
- **Author**: Alex H. Barnett
- **Source**: `arXiv:2010.05978v2` (<https://arxiv.org/abs/2010.05978>)
- **Copyright**: Copyright © 2020 Alex H. Barnett
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: As provided in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>), the licensed material is offered as-is and as-available without warranties of any kind.
- **Adaptation Notice**: This repository contains an adapted work (an AI-generated Lean 4 formalization and accompanying documentation) created from the original preprint by translating its mathematical definitions, theorems, and proofs into Lean 4.
- **Non-Endorsement Notice**: No endorsement of this formalization by Alex H. Barnett or any affiliated institution is implied.

## Formalization Notes

Minor typographic discrepancies identified in the compiled LaTeX source
`paper_resub.tex` (`arXiv:2010.05978v2`) during formalization:

### 1. Petal Quadrature Weight Apodization Index (`Section 3.2`, `paper_resub.tex:920`)

- **Compiled statement**: In the displayed starshade petal quadrature weight formula
  $$w_{l+(i-1)m} = r_l \hat{w}_l A(r_i) \hat{\omega}_i,$$
  the apodization profile $A$ is evaluated at $r_i$ (indexed by the angular quadrature index
  $i \in \{1,\dots,n_p\}$) rather than at the radial quadrature node $r_l$ ($l \in \{1,\dots,m\}$).
- **Why it fails**: When $n_p > m$, $r_i$ is out of bounds of the $m$-point radial Gauss–Legendre
  node vector; even when $n_p = m$, evaluating $A(r_i)$ instead of $A(r_l)$ fails to integrate
  the radial Jacobian factor $r A(r)$ accurately for non-constant apodization profiles $A$.
- **Counterexample witness**:
  [`Papers.arxiv_2010_05978.printedPetalQuadWeight_area_ne_exact`](Papers/arxiv_2010_05978/Starshade.lean) proves that for
  $a = 1$, $R = 3$, $N_p = 4$, $m = n_p = 2$ ($M = P = 1$), and linear apodization
  $A(r) = (3 - r)/2$, the printed weight sum is $\pi$, whereas the exact petal area
  $\frac{2\pi}{N_p}\int_a^R r A(r)\,dr$ is $\frac{5\pi}{6} \ne \pi$.
- **Repair**: Replace $A(r_i)$ by $A(r_l)$ (`petalQuadWeight` in
  [`Papers/arxiv_2010_05978/Starshade.lean`](Papers/arxiv_2010_05978/Starshade.lean)), which is proved in
  `petalQuad_area_exact` to reproduce the exact petal area whenever $A$ is a polynomial of degree
  at most $2(m - 1)$.

### 2. Sign in Small-Angle BDW Cross-Product Approximation (`Appendix A.1`, `paper_resub.tex:1452`)

- **Compiled statement**: In the small-angle reduction of the Miyamoto–Wolf boundary diffraction
  wave (BDW) integral (Eq. `(20)`) to Cash's line integral (Eq. `(19)`),
  `paper_resub.tex:1452` states
  $$\hat{\bm{\rho}}\times \mathbf{p} \cdot d\mathbf{s} \approx \frac{\mathbf{r} \times d\mathbf{s}}{z}$$
  with a positive sign, where $\hat{\bm{\rho}}$ points from the target to the source,
  $\mathbf{p} = (0, 0, 1)$ is the unit incident propagation vector (`paper_resub.tex:1448`), and
  $\mathbf{a} \times \mathbf{b} = a_1 b_2 - a_2 b_1$.
- **Why it fails**: With $\bm{\rho} = (\mathbf{r}, -z)$ pointing from target $(\xi, \eta, z)$ to
  source $(x, y, 0)$ (`paper_resub.tex:1444`) and $\mathbf{p} = (0, 0, 1)$, the right-handed 3D cross
  product gives $\bm{\rho} \times \mathbf{p} = (r_y, -r_x, 0)$, so
  $(\hat{\bm{\rho}} \times \mathbf{p}) \cdot (ds_x, ds_y, 0) = -(r_x\,ds_y - r_y\,ds_x)/\rho = -(\mathbf{r} \times d\mathbf{s})/\rho \approx -(\mathbf{r} \times d\mathbf{s})/z$.
  (With the negative sign and $1 + \hat{\bm{\rho}} \cdot \mathbf{p} = 1 - z/\rho \approx r^2/(2z^2)$,
  the enclosing Eq. `(20)` reduces correctly to Cash's Eq. `(19)`.)
- **Counterexample witness**:
  [`Papers.arxiv_2010_05978.bdwPrintedSmallAngleIntegrand_witness`](Papers/arxiv_2010_05978/BoundaryDiffractionWave.lean)
  proves that substituting $+(\mathbf{r} \times d\mathbf{s})/z$ into Eq. `(20)` negates Cash's
  boundary integrand (`bdwPrintedSmallAngleIntegrand = -cashBoundaryIntegrand`), producing boundary
  integral $-1$ instead of $+1$ around the unit circle `circleMap 0 1` at $w = 0$ with
  $\lambda = z = 1$.
- **Repair**: Include the minus sign $\hat{\bm{\rho}}\times \mathbf{p} \cdot d\mathbf{s} \approx -(\mathbf{r} \times d\mathbf{s})/z$
  (`vec3Dot_vec3Cross_targetToSourceUnit`, `bdwGeometricFactor_eq`, and
  `bdwIntegrand_eq_factor_mul_cash` in
  [`Papers/arxiv_2010_05978/BoundaryDiffractionWave.lean`](Papers/arxiv_2010_05978/BoundaryDiffractionWave.lean)).
