# Formalization of `arXiv:2011.11021v2`

Lean 4 formalization of Adem Kaya, *Application of adapted-bubbles to the Helmholtz equation with large wave numbers in 2d* (`arXiv:2011.11021v2`, submitted 2020-11-22, revised 2021-05-14; DOI `10.4208/nmtma.OA-2022-0083`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalizing Adem Kaya, *Application of adapted-bubbles to the Helmholtz equation with large wave numbers in 2d* (`arXiv:2011.11021v2`, `manuscript.tex`) identified four minor typographical discrepancies in the source preprint. Each item below is amended in the Lean 4 formalization under standard Lean axioms and accompanied by a compiling counterexample on genuine domain objects.

### 1. Omitted Source-Bubble Term in the 1D Global Condensed Matrix Equation

- **Source location**: `arXiv:2011.11021v2`, Section 3, Eq. (9) (`manuscript.tex:384-387`).
- **Note**: Substituting $u_L = \sum_i d_i^K \psi_i$ (Eq. (7)) and $u_B = \sum_i d_i^K \varphi_i + \varphi_f$ (Eq. (8)) into the condensed variational equation $a(u_L, v_L) + a(u_B, v_L) = (f, v_L)$ (Eq. (4)) produces an additional term $a(\varphi_f, \psi_j)_K = \int_K \varphi_f' \psi_j'\,\mathrm{d}x - c^2 \int_K \varphi_f \psi_j\,\mathrm{d}x = -c^2 (\varphi_f, \psi_j)_K$ (since $\psi_j'' = 0$ on each element $K$ and $\varphi_f|_{\partial K} = 0$). Moving this term to the right-hand side yields
  $$\sum_K \sum_{i=1}^{n_{en}} d_i^K \bigl( (\psi_i', \psi_j') - c^2 (\psi_i, \psi_j) - c^2 (\varphi_i, \psi_j) \bigr) = (f, \psi_j) + \sum_K c^2 (\varphi_f, \psi_j)_K,$$
  whereas Eq. (9) writes only $(f, \psi_j)$ on the right-hand side (which agrees only in the homogeneous case $f = 0$ or when $c = 0$).
- **Lean repair & counterexample**:
  - Repaired element and global equivalences: `Papers.arxiv_2011_11021.repaired_elem_matrix_iff` and `Papers.arxiv_2011_11021.repaired_global_matrix_iff` in [`OneDimRFBExact.lean`](Papers/arxiv_2011_11021/OneDimRFBExact.lean).
  - Compiling counterexample (`uniformMesh1D 1` on $[0, 1]$, $c = 1$, $f \equiv 1$, interior basis function $\psi_1$): `Papers.arxiv_2011_11021.erratum1_matrix_rhs_counterexample` in [`OneDimRFBExact.lean`](Papers/arxiv_2011_11021/OneDimRFBExact.lean).

### 2. Omitted $c^2$ Factor in the 2D Pyramid Pseudo-Bubble Galerkin Equation

- **Source location**: `arXiv:2011.11021v2`, Section 4, Eq. (20) (`manuscript.tex:587-589`).
- **Note**: Projecting the element RFB problem $-\Delta \varphi_i - c^2 \varphi_i = c^2 \psi_i$ (Eq. (18)) onto the one-dimensional span of the centroid pyramid function $b^T$ with $\varphi_i \approx \alpha_2 b^T$ gives
  $$\alpha_2^2 \int_K \nabla b^T \cdot \nabla b^T\,\mathrm{d}S - \alpha_2^2 c^2 \int_K (b^T)^2\,\mathrm{d}S = \alpha_2 c^2 \int_K \psi_i b^T\,\mathrm{d}S,$$
  from which $\int_K \nabla b^T \cdot \nabla b^T\,\mathrm{d}S = 3\sqrt{3}$, $\int_K (b^T)^2\,\mathrm{d}S = \frac{\sqrt{3}}{24} h^2$, and $\int_K \psi_i b^T\,\mathrm{d}S = \frac{\sqrt{3}}{36} h^2$ yield the paper's subsequent formula $\alpha_2 = \frac{2 c^2 h^2}{3(72 - c^2 h^2)}$ (Eq. (21), line 592). Eq. (20) omits the factor $c^2$ on the right-hand side, writing $\alpha_2 \int_K \psi_i b^T\,\mathrm{d}S$ (which would instead yield $\alpha_2 = \frac{2 h^2}{3(72 - c^2 h^2)}$).
- **Lean repair & counterexample**:
  - Repaired Galerkin characterization: `Papers.arxiv_2011_11021.pseudoBubbleAlpha2_galerkin_eq` and `Papers.arxiv_2011_11021.pseudoBubbleAlpha2_galerkin_iff` in [`TwoDimTriangleRFB.lean`](Papers/arxiv_2011_11021/TwoDimTriangleRFB.lean).
  - Compiling counterexample (`stdEquilateralTri (0, 0) (1 / 10)`, $c = 2$, $h = 1/10$): `Papers.arxiv_2011_11021.erratum2_galerkin_rhs_counterexample` in [`TwoDimTriangleRFB.lean`](Papers/arxiv_2011_11021/TwoDimTriangleRFB.lean).

### 3. Missing $h^2$ Factor in the Denominator of the Dimensionless Coefficient $C_2$

- **Source location**: `arXiv:2011.11021v2`, Section 4, Eq. (26) (`manuscript.tex:668-671`).
- **Note**: In Eq. (25) (`manuscript.tex:656-666`), the $\alpha_2$ terms in the plane-wave truncation expansion are
  $$-\frac{c^2 (-80640 \alpha_2 c^2 h^2 \sin\phi + 483840 \alpha_2 \sin\phi)}{322560 \sqrt{3}} = \sin\phi \left( c^6 h^4 \frac{80640 \alpha_2 / (c^2 h^2)}{322560 \sqrt{3}} - c^4 h^2 \frac{483840 \alpha_2 / (c^2 h^2)}{322560 \sqrt{3}} \right),$$
  where $\phi = c x \cos\theta + c y \sin\theta$. In Eq. (26), $C_2$ is printed with $\frac{80640 \alpha_2}{c^2}$ instead of $\frac{80640 \alpha_2}{c^2 h^2}$, omitting $h^2$ in the denominator (which also breaks dimensional homogeneity since $\alpha_2$ scales as $c^2 h^2$).
- **Lean repair & counterexample**:
  - Repaired coefficient and algebraic grouping identity: `Papers.arxiv_2011_11021.pollutionCoeffC2` and `Papers.arxiv_2011_11021.planeWave_lastSixTerms_eq_pollutionCoeffs` in [`TwoDimPollution.lean`](Papers/arxiv_2011_11021/TwoDimPollution.lean).
  - Compiling counterexample (`stdEquilateralTri (0, 0) 1`, centroid $z_0 = (1/2, \sqrt{3}/6)$, $c = 10$, $h = 1/10$, $\theta = \pi/3$): `Papers.arxiv_2011_11021.erratum3_c2_denom_counterexample` in [`TwoDimPollution.lean`](Papers/arxiv_2011_11021/TwoDimPollution.lean).

### 4. Non-Equilateral Vertex Coordinates Printed for the Model Triangular Domain

- **Source location**: `arXiv:2011.11021v2`, Section 4 (`manuscript.tex:557`).
- **Note**: Line 557 specifies "an equilateral triangular shaped domain with vertices $(0,0)$, $(0,1)$ and $(0.5, \sqrt{3}/2)$". While $(0,0)$ is at unit Euclidean distance from both $(0,1)$ and $(1/2, \sqrt{3}/2)$, the squared Euclidean distance between $(0,1)$ and $(1/2, \sqrt{3}/2)$ is $(1/2)^2 + (\sqrt{3}/2 - 1)^2 = 2 - \sqrt{3} \neq 1$, so those coordinates define an isosceles triangle rather than an equilateral triangle (whereas $(0,0)$, $(1,0)$, $(1/2, \sqrt{3}/2)$ has unit side length).
- **Lean repair & counterexample**:
  - Repaired standard equilateral triangle: `Papers.arxiv_2011_11021.stdEquilateralTri` and `Papers.arxiv_2011_11021.isEquilateralTri_stdEquilateralTri` in [`PlanarTriangles.lean`](Papers/arxiv_2011_11021/PlanarTriangles.lean).
  - Compiling counterexample: `Papers.arxiv_2011_11021.not_isEquilateralTri_paperDomainVertices` in [`PlanarTriangles.lean`](Papers/arxiv_2011_11021/PlanarTriangles.lean).

## Source & Attribution

- **Title**: *Application of adapted-bubbles to the Helmholtz equation with large wave numbers in 2d*
- **Author(s)**: Adem Kaya
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2011.11021 (`arXiv:2011.11021v2`, submitted 2020-11-22, revised 2021-05-14); DOI: https://doi.org/10.4208/nmtma.OA-2022-0083; arXiv math.NA (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Content Covered**: All compiled mathematical equations, variational formulations, static condensation identities, exact 1D RFB sub-problem and exactness theorems, 1D and 2D piecewise-linear pseudo-bubble Galerkin projections, 6-triangle hexagonal finite-difference stencil assembly, bivariate Taylor truncation expansions, dimensionless plane-wave pollution coefficients $C_1$ and $C_2$, pseudo-adaptive bubble scaling ($\mu = 1, 27/4, 6.8, 5.4$), hexagonal $\pi/3$ directional symmetry, fourth-order 7-point plane-wave finite-difference scheme ($\alpha_2 = c^2 h^2 / 16$), 2D triangular and rectangular $\mathbb{Q}_1$ adapted-bubble formulations, sub-mesh interior DOF lattice counts, and analytical benchmark PDEs (homogeneous Neumann and complex impedance Robin Helmholtz problems).
- **Empirical / Numerical Plots**: Numerical contour/error figures and empirically tuned lookup tables (Section 6 numerical tests and Section 7.1 Test 1) are non-theorem experimental benchmarks; the analytical benchmark PDEs, sub-mesh lattice cardinalities, piecewise-linear table interpolation, and stencil support counts from those sections are formalized.
- **Source Repairs**: Four minor typographical discrepancies in `arXiv:2011.11021v2` are repaired and accompanied by compiling counterexamples in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2011_11021`:

- [`OneDimRFB.lean`](Papers/arxiv_2011_11021/OneDimRFB.lean) (Section 2): 1D Helmholtz differential operator $\mathcal{L}u = -u'' - c^2 u$, element and unit-interval bilinear forms, integration by parts, exact Dirichlet solution, strict 1D meshes `Mesh1D`, $V_h = V_L \oplus V_B$ direct-sum decomposition, element gradient orthogonality, and static condensation.
- [`OneDimRFBExact.lean`](Papers/arxiv_2011_11021/OneDimRFBExact.lean) (Section 3, Section 3.1): Exact 1D basis bubbles $\varphi_0, \varphi_1$, two-level linear superposition $u_B = \sum_i d_i^K \varphi_i + \varphi_f$, repaired element and global condensed matrix equations (`erratum1_matrix_rhs_counterexample`), sub-mesh wave-number reduction $c h_e < c h$, half-wave ($0 < c h < \pi$) concavity/positivity/symmetry, single-wave ($\pi < c h < 2\pi$) inflection point, and all-wavenumber 1D RFB exactness.
- [`OneDimFEMStencil.lean`](Papers/arxiv_2011_11021/OneDimFEMStencil.lean) (Section 3.3): 3-point 1D linear FEM finite-difference stencil, two-element and global uniform-mesh interior variational assembly, $C^8$ Taylor truncation error expansion (`femStencil1D_sub_helmholtzOp1D_sub_lead_isBigO`), plane-wave $O(h^6)$ remainder bound, pollution blow-up at fixed $c h$, and pollution control under bounded $c^2 h$.
- [`OneDimPseudoBubble.lean`](Papers/arxiv_2011_11021/OneDimPseudoBubble.lean) (Section 3.2 & Section 3.3): Continuous piecewise-linear midpoint tent pseudo-bubble $b_{1,2}^T$, exact element integrals, Galerkin Ritz height $\alpha_1 = \frac{3 c^2 h^2}{4(12 - c^2 h^2)}$, condensed two-element stencil, plane-wave truncation expansion, and sharp threshold equivalences ($c h < \sqrt{15/2}$, $c h = \sqrt{3}$, $c h < \sqrt{57/16}$).
- [`PlanarTriangles.lean`](Papers/arxiv_2011_11021/PlanarTriangles.lean) (Section 4): 2D partial derivatives, gradient, Laplacian, Helmholtz operator $-\Delta u - c^2 u$, smooth plane-wave solutions, planar triangle geometry, change-of-variables 2D Lebesgue integration, $\mathbb{P}_1$ barycentric basis integrals on equilateral triangles, and `not_isEquilateralTri_paperDomainVertices`.
- [`TwoDimTriangleRFB.lean`](Papers/arxiv_2011_11021/TwoDimTriangleRFB.lean) (Section 4): Continuous piecewise-linear centroid pyramid pseudo-bubble $b^T$, exact 2D Lebesgue stiffness/mass/coupling integrals, Galerkin projection formula for $\alpha_2$ (`erratum2_galerkin_rhs_counterexample`), and 6-triangle hexagonal patch assembly of the 7-point difference stencil.
- [`TwoDimTruncation.lean`](Papers/arxiv_2011_11021/TwoDimTruncation.lean) (Section 4): Leading bivariate Taylor differential polynomial of the 7-point hexagonal stencil, reduction along $-\Delta u - c^2 u = 0$, and $O(h^5)$ remainder bounds for $C^7$ functions.
- [`TwoDimPollution.lean`](Papers/arxiv_2011_11021/TwoDimPollution.lean) (Section 4): Plane-wave evaluation of the 2D hexagonal truncation error, repaired dimensionless pollution coefficients $C_1$ and $C_2$ (`erratum3_c2_denom_counterexample`), pseudo-adaptive bubble scaling ($\mu = 1, 27/4, 6.8, 5.4$), hexagonal $\pi/3$ directional symmetry, fourth-order 7-point plane-wave finite-difference scheme ($\alpha_2 = c^2 h^2 / 16$), and joint non-vacuity witness.
- [`AdaptedBubbles2D.lean`](Papers/arxiv_2011_11021/AdaptedBubbles2D.lean) (Sections 5, 6, and 7): 2D triangular adapted-bubble equations and residual defect, equilateral median bound $c m \le 0.57 \implies c h < 0.66$, triangular sub-mesh interior DOF count $(N_s - 2)(N_s - 3)/2$ ($28$ and $78$), piecewise-linear interpolation, Neumann and complex impedance Robin benchmark PDEs ($c = 20$), and rectangular $\mathbb{Q}_1$ adapted-bubble static condensation, sub-grid DOF count $(N_s - 2)^2$ ($36$ and $64$), and 7-point vs 9-point stencil support cardinalities.
