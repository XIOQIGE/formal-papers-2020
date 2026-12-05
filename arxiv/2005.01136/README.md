# Solving Natural Conic Formulations with Hypatia.jl (`arXiv:2005.01136`)

## Formalization Notes

The notes below record four statement discrepancies encountered in the compiled LaTeX source of Chris
Coey, Lea Kapelevich, and Juan Pablo Vielma, *Solving natural conic formulations with Hypatia.jl*
(`arXiv:2005.01136`), together with the corresponding Lean 4 counterexamples and repaired
formulations proved under standard Lean axioms in `namespace Papers.arxiv_2005_01136`.

---

### 1. Lower-Triangular Restriction on $\Theta$ in  and 

- **Source location**: `sections/cones.tex`, Subsection 4.4 (,
  lines 234–248) and Subsection 4.6 (, lines 306–320) of
  `arXiv:2005.01136`.
- **Note**: Both extended formulations introduce an auxiliary vector
  $\theta \in \mathbb{R}^{\mathrm{sd}(d)}$, require the $2d \times 2d$ block matrix
  $$\begin{bmatrix} W & \Theta \\ \Theta^\top & \mathrm{Diag}(\mathrm{diag}(\Theta)) \end{bmatrix} \in \mathbb{S}^{2d}_{\succeq}$$
  together with $(u, \mathrm{diag}(\Theta)) \in \mathcal{K}_{\mathrm{geom}}$ (respectively
  $(u, v, \mathrm{diag}(\Theta)) \in \mathcal{K}_{\log}$), and state on lines 248 and 320 that
  $\Theta \coloneqq \mathrm{mat}(\theta) \in \mathbb{S}^d$ is symmetric. In the determinant
  Schur-complement construction of Ben-Tal and Nemirovski (*Lectures on Modern Convex
  Optimization*, SIAM, 2001, Section 4.2), $\Theta$ is required to be **lower triangular** (also
  parametrized by $\mathrm{sd}(d) = d(d+1)/2$ entries) so that $\det(\Theta) = \prod_{i=1}^d \Theta_{i,i}$.
  When $\Theta$ is taken to be symmetric rather than lower triangular, a singular or small-determinant
  matrix $W \in \mathbb{S}^d_{\succ}$ can dominate $\Theta \, \mathrm{Diag}(\mathrm{diag}(\Theta))^{-1} \Theta^\top$
  even when $\prod_{i=1}^d \Theta_{i,i} > \det(W)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2005_01136.not_rootDetCone_symmEF_d_two` (`GeomAndRootDetCones.lean`): for
    $d = 2$, the symmetric positive-definite matrix
    $W = \begin{bmatrix} 17/8 & 2 \\ 2 & 17/8 \end{bmatrix}$ ($\det W = 33/64 < 1$) and symmetric
    matrix $\Theta = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix} \in \mathbb{S}^2$ satisfy
    $(1, \mathrm{diag}(\Theta)) = (1, (1, 1)) \in \mathcal{K}_{\mathrm{geom}}$ and
    $\begin{bmatrix} W & \Theta \\ \Theta^\top & I_2 \end{bmatrix} \succeq 0$, whereas
    $(1, \mathrm{vec}(W)) \notin \mathcal{K}_{\mathrm{rtdet}}$ because $(\det W)^{1/2} = \sqrt{33}/8 < 1$.
  - `Papers.arxiv_2005_01136.not_logDetCone_symmEF_d_two` (`LogAndDetCones.lean`): for the same
    $2 \times 2$ pair $(W, \Theta)$ at $(u, v) = (0, 1)$, $(0, 1, \mathrm{diag}(\Theta)) \in \mathcal{K}_{\log}$
    and $\begin{bmatrix} W & \Theta \\ \Theta^\top & I_2 \end{bmatrix} \succeq 0$, whereas
    $(0, 1, \mathrm{vec}(W)) \notin \mathcal{K}_{\mathrm{logdet}}$ because $\log\det(W) = \log(33/64) < 0$.
- **Amended formulations**: `Papers.arxiv_2005_01136.rootDetConeEF` (`GeomAndRootDetCones.lean`)
  and `Papers.arxiv_2005_01136.logDetConeEF` (`LogAndDetCones.lean`) unpack
  $\theta \in \mathbb{R}^{\mathrm{sd}(d)}$ as a lower-triangular matrix `lowerTriOfVec θ`,
  preserving the auxiliary dimension $\mathrm{sd}(d)$ and establishing exact cone equivalence for
  all $d \ge 1$.

---

### 2. Perspective Variable $v$ in the Logarithm Cone Extended Formulation 

- **Source location**: `sections/cones.tex`, Subsection 4.5 (,
  lines 273–278) of `arXiv:2005.01136`.
- **Note**: For $(u, v, w) \in \mathbb{R}^{2 + d}$ with $d > 1$, Equation
   writes the extended formulation of $\mathcal{K}_{\log}$ as
  $$\exists \theta \in \mathbb{R}^d, \quad e^\top \theta - u \in \mathcal{K}_{\ge}, \quad (\theta_i, 1, w_i) \in \mathcal{K}_{\log} \;\;\forall i \in \llbracket d \rrbracket,$$
  fixing the middle perspective coordinate to the constant $1$ (as in the $v = 1$ slice used in
  ) rather than passing the perspective variable $v$. With constant $1$,
  the right-hand side defines the non-conic constraint $u \le \sum_{i=1}^d \log w_i$ independent of
  $v$ instead of the conic perspective constraint $u \le \sum_{i=1}^d v \log(w_i / v)$.
- **Formal counterexample**: `Papers.arxiv_2005_01136.not_logCone_ef_const_one_d_two`
  (`LogCones.lean`) proves that for $d = 2$, both directions of  with
  constant $1$ fail:
  1. $z_1 = (1, 2, (2, 2)) \notin \mathcal{K}_{\log}$ (since $2 \log(2/2) + 2 \log(2/2) = 0 < 1$),
     yet $\theta_1 = (1/2, 1/2)$ satisfies $e^\top \theta_1 - 1 = 0 \ge 0$ and
     $(1/2, 1, 2) \in \mathcal{K}_{\log}$ (since $e^{1/2} < 2$).
  2. $z_2 = (0, 1/2, (1/2, 1/2)) \in \mathcal{K}_{\log}$ (since $\frac{1}{2}\log 1 + \frac{1}{2}\log 1 = 0$),
     yet no $\theta \in \mathbb{R}^2$ satisfies $e^\top \theta \ge 0$ and $(\theta_i, 1, 1/2) \in \mathcal{K}_{\log}$
     (which forces $\theta_i \le \log(1/2) < 0$ for each $i$).
- **Formalized statement**: `Papers.arxiv_2005_01136.logConeEF` (`LogCones.lean`) replaces the
  constant $1$ with the perspective coordinate $v$ in $(\theta_i, v, w_i) \in \mathcal{K}_{\log} \cong \mathcal{K}_{\exp}$
  and proves exact equivalence with `logCone d hd` for every $d \ge 1$.

---

### 3. Auxiliary Variable Count $\bar{n}$ for $\mathcal{K}_{\mathrm{logdet}}$ in Table 1

- **Source location**: `sections/cones.tex`, Section 4, Table 1 (,
  line 75), compared with `sections/cones.tex` (, lines 273–278, and
  , lines 306–320) and `tables/expdesign.tex`
  (, line 23) of `arXiv:2005.01136`.
- **Note**: Line 75 of Table 1 lists the extended-formulation auxiliary variable
  dimension for $\mathcal{K}_{\mathrm{logdet}}$ as $\bar{n} = 1 + d + \mathrm{sd}(d)$, matching the
  $\mathcal{K}_{\mathrm{rtdet}}$ row immediately above on line 73 (where composing
   with  contributes $\mathrm{sd}(d)$ entries
  from $\theta$ plus $1 + d$ auxiliary variables $(\theta, \lambda)$ from $\mathcal{K}_{\mathrm{geom}}$).
  For $\mathcal{K}_{\mathrm{logdet}}$, however, composing  ($\mathrm{sd}(d)$
  auxiliary variables) with  ($d$ auxiliary variables, as listed on line 74 of
  Table 1) introduces $d + \mathrm{sd}(d)$ auxiliary variables rather than $1 + d + \mathrm{sd}(d)$.
  The $d + \mathrm{sd}(d)$ count agrees with the paper's own reported formulation statistics in
  `tables/expdesign.tex` (, line 23): for $k = 50$ ($m = 2k = 100$
  experiments and $n = 1 + m = 101$ natural-formulation variables), the total extended-formulation
  variable dimension is $(1 + 2k) + (\mathrm{sd}(k) + k) = 101 + (1275 + 50) = 1426$, whereas
  adding $1 + k + \mathrm{sd}(k)$ would give $1427$.
- **Formal verification**: `Papers.arxiv_2005_01136.logDetConeFullEF`,
  `Papers.arxiv_2005_01136.expDesignLogdet_dims_two_mul`, and
  `Papers.arxiv_2005_01136.logDetConeStats_table1_nAux_discrepancy` (`MatrixApplications.lean`)
  construct the composed extended formulation of auxiliary dimension $\mathrm{sd}(d) + d$ and verify
  both the $1$-variable discrepancy against line 75 of  and the exact match
  $(1 + 2 \cdot 50) + (\mathrm{sd}(50) + 50) = 1426$ at $k = 50$.

---

### 4. Box-Weight Square Root $\sqrt{1 - o_{u, i}^2}$ in Putinar Interpolant Matrices on $[-1, 1]^m$

- **Source location**: `sections/testing/polymin.tex`, Subsection 5.5 (line 13), referenced
  and reused in `sections/testing/densityest.tex`, Subsection 5.6 (line 20) and
  `sections/testing/shapeconregr.tex`, Subsection 5.7 (line 21) of `arXiv:2005.01136`.
- **Note**: To parametrize Putinar weighted sum-of-squares certificates over the
  unit hypercube $\mathcal{D} = [-1, 1]^m$ at $U = \binom{m + 2k}{m}$ unisolvent interpolation
  points $(o_u)_{u=1}^U \subset [-1, 1]^m$ following Papp and Yıldız (*Sum-of-squares optimization
  without semidefinite programming*, SIAM J. Optim. 29(1):822–851, 2019, Section 3), line 13 of
  `polymin.tex` defines the box-factor matrices by
  $$(P_{1 + i})_{u, j} = g_j(o_u)\bigl(1 - o_{u, i}^2\bigr) \qquad \forall i \in \llbracket m \rrbracket, \; u \in \llbracket U \rrbracket, \; j \in \llbracket \tilde{L} \rrbracket.$$
  Because $\mathcal{K}_{\mathrm{SOS}(P)}$ and
  $\mathcal{K}_{\mathrm{matSOS}(P)}$ form diagonal entries of
  $P_l \Theta_l P_l^\top$, each entry of $P_{1 + i}$ enters quadratically. Omitting the square root
  therefore evaluates $(1 - o_{u, i}^2)^2 g_j(o_u) g_{j'}(o_u)$ (corresponding to degree-$2k+2$
  polynomials $\sigma_0(x) + \sum_{i=1}^m (1 - x_i^2)^2 \sigma_i(x)$) at only $U = \binom{m + 2k}{m}$
  degree-$2k$ interpolation nodes, rather than $(1 - o_{u, i}^2) g_j(o_u) g_{j'}(o_u)$ from
  $(P_{1 + i})_{u, j} = g_j(o_u)\sqrt{1 - o_{u, i}^2}$. Consequently, a degree-$2k$ polynomial
  whose node evaluations lie in $\mathcal{K}_{\mathrm{SOS}(P_{\mathrm{raw}})}$ need not be
  nonnegative on $[-1, 1]^m$, and $\mathcal{K}_{\mathrm{SOS}(P_{\mathrm{raw}})}^\ast$ need not yield
  a valid lower bound on $\min_{x \in [-1, 1]^m} f(x)$.
- **Formal counterexamples**:
  - **Polynomial minimization** (`Papers.arxiv_2005_01136.polymin_raw_counterexample_m1_k1`,
    `PolynomialMinimization.lean`): for $m = 1$, $k = 1$ ($U = 3, L = 2, \tilde{L} = 1$), Chebyshev
    zeros $o = (-\sqrt{3}/2, 0, \sqrt{3}/2) \in [-1, 1]^3$, Chebyshev bases $g = (1, x_0)$ and
    $\tilde{g} = (1)$, and $f(x_0) = -x_0^2$, the program  with
    `putinarMatricesRaw` has exact primal optimal value $-4/5$, strictly exceeding
    $\min_{x \in [-1, 1]} f(x) = f(1) = -1$.
  - **Smooth density estimation** (`Papers.arxiv_2005_01136.densityEst_raw_counterexample_m1_k1`,
    `DensityEstimation.lean`): on the same unisolvent Chebyshev setup with exact Lebesgue quadrature
    weights $\mu = (4/9, 10/9, 4/9)$ and observation $z_0 = 0 \in [-1, 1]$,
    $(\psi, \rho) = (\log(6/7), \frac{6}{7}(1/16, 1, 1/16))$ is primal feasible for
     with `putinarMatricesRaw` and integrates to $1$ on $[-1, 1]$, yet its
    degree-$2$ interpolant $f(x_0) = \frac{6}{7} - \frac{15}{14} x_0^2$ satisfies
    $f(1) = -3/14 < 0$.
  - **Shape-constrained regression**
    (`Papers.arxiv_2005_01136.shapeConRegr_raw_counterexample_m2_k2`,
    `ShapeConstrainedRegression.lean`): for $m = 2$, $k = 2$ ($2k = 4, U = 15, \bar{U} = 6$), the
    quartic $f(x_0, x_1) = \frac{1}{2} x_0^2 - \frac{7}{48} x_0^4$ is primal feasible for
     with `putinarMatricesRaw` on unisolvent nodes in $[-1, 1]^2$, yet
    $(\nabla^2 f(1, 0))_{0, 0} = -3/4 < 0$, so $f$ is not convex on $[-1, 1]^2$.
- **Amended formulations**: Using `putinarMatrices` with $(P_{1 + i})_{u, j} = \tilde{g}_j(o_u)\sqrt{1 - o_{u, i}^2}$
  restores soundness across all three applications:
  `polyminNF_repaired_le_eval` and `polymin_repaired_exact_m1_k1` (`PolynomialMinimization.lean`),
  `densityEstNF_repaired_sound` (`DensityEstimation.lean`), and `matPutinar_matWsosCone_posSemidef`
  and `shapeConRegrNF_sound` (`HessianMatrixSOS.lean`, `ShapeConstrainedRegression.lean`).

## Source & Attribution

- **Title**: *Solving natural conic formulations with Hypatia.jl*
- **Author(s)**: Chris Coey, Lea Kapelevich, Juan Pablo Vielma
- **Copyright**: Copyright © 2020 Chris Coey, Lea Kapelevich, Juan Pablo Vielma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.01136 (`arXiv:2005.01136`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes in Lean 4 the mathematical definitions, exotic proper cones, inner dual
cones, standard-cone extended formulations, primal-dual conic optimality theory, formulation-size
identities, and conic application models of `arXiv:2005.01136` inside
`namespace Papers.arxiv_2005_01136`.

- **Mathematical coverage**: Covers Sections 2–5 of `arXiv:2005.01136`, including the symmetric
  and rectangular matrix vectorizations (`vecRect`, `vecSymm`, `sdim`), primitive versus reducible
  proper cones, primal-dual conic programs and certificates (`sections/notation.tex`,
  `sections/form.tex`), all seven exotic cone families and their duals and extended formulations in
  Section 4 (`sections/cones.tex`, Table 1), and all seven natural-versus-extended optimization
  models in Section 5 (`sections/testing/*.tex`, Tables 2–8).
- **Empirical benchmark boundary**: Numerical wall-clock runtimes, interior-point iteration counts,
  solver termination statuses, and performance-profile plots comparing the Julia solver
  `Hypatia.jl` with `MOSEK` (`sections/introduction.tex`, `sections/plots.tex`,
  `sections/conclusion.tex`, and the empirical timing columns of `tables/*.tex`) record
  computational experiments rather than mathematical theorems; every algebraic variable, equality,
  cone-dimension, and barrier-parameter formula in Tables 1–8 is formalized and verified.
- **Formalization notes**: Four statement discrepancies in compiled equations and tables of
  `arXiv:2005.01136` are documented with concrete counterexamples and amended formulations in
  `## Formalization Notes`.

## Module Map

All modules are exported through the umbrella file `Papers/arxiv_2005_01136.lean`:

| Module | Source sections | Mathematical contents |
|:--- |:--- |:--- |
| `Notation.lean` | Sections 2, 3.1 | Rectangular and $\sqrt{2}$-scaled symmetric matrix vectorizations (`vecRect`, `matRect`, `sdim`, `vecSymm`, `matSymm`), trace-preserving inner-product isometries, finite products of proper cones (`piProperCone`), and primitive versus reducible proper cones (`IsReducibleCone`, `IsPrimitiveCone`, `isPrimitiveRegular_innerDual_iff`). |
| `Form.lean` | Section 3 | General primal-dual `ConicProgram`, weak duality (`dualOptVal_le_primalOptVal`), primal/dual improving rays, complementary solutions, Slater strong duality (`slater_strong_duality`), numerical convergence residuals (`convResidual`, `relObjDiff`), the concrete illustrative program `exampleProgram`, and optimal-value-preserving `ExtendedFormulation`. |
| `NormAndSpectralCones.lean` | Section 4, Subsections 4.1–4.2 | Standard cones (`nonnegCone`, `socCone`, `rsocCone`, `psdVecCone`, `expCone3`, `powerCone3`), $\ell_\infty$ and $\ell_1$ cones (`linfCone`, `l1Cone`, `innerDual_linfCone`, `linfConeEF`, `l1ConeEF`), and rectangular spectral and nuclear norm cones (`spectralNormCone`, `nuclearNormCone`, `innerDual_spectralNormCone`, `spectralNormConeEF`, `nuclearNormConeEF`). |
| `GeomAndRootDetCones.lean` | Subsections 4.3–4.4 | Geometric mean hypograph cone and its dual (`geomMeanCone`, `geomMeanDualCone`, `innerDual_geomMeanCone`, `geomMeanConeEF`), root-determinant cone and its dual (`rootDetCone`, `rootDetDualCone`, `innerDual_rootDetCone`), lower-triangular Schur-complement extended formulation (`rootDetConeEF`), and counterexample `not_rootDetCone_symmEF_d_two`. |
| `LogCones.lean` | Subsection 4.5 | Perspective logarithm cone and its dual (`logCone`, `logDualCone`, `innerDual_logCone`), dimension-$1$ identification with the exponential cone (`logCone_one_eq_expCone3`), repaired perspective extended formulation (`logConeEF`), and counterexample `not_logCone_ef_const_one_d_two`. |
| `LogAndDetCones.lean` | Subsection 4.6 | Perspective log-determinant cone and its dual (`logDetCone`, `logDetDualCone`, `innerDual_logDetCone`), lower-triangular block-PSD extended formulation (`logDetConeEF`), and counterexample `not_logDetCone_symmEF_d_two`. |
| `WeightedSOSCones.lean` | Subsection 4.7 | Interpolant-basis scalar and matrix weighted sum-of-squares cones and their duals (`wsosCone`, `wsosDualCone`, `innerDual_wsosCone`, `matWsosCone`, `matWsosDualCone`, `innerDual_matWsosCone`), scalar specialization at $t = 1$, PSD extended formulations (`wsosConeEF`, `wsosDualConeEF`, `matWsosConeEF`, `matWsosDualConeEF`), and regularity on Chebyshev nodes. |
| `MatrixApplications.lean` | Section 4 (Table 1), Subsections 5.1–5.4 | Compositional `ExtendedFormulation.prod`/`.trans`, Table 1 dimension/barrier records `ConeFormStats` (`logDetConeStats_table1_nAux_discrepancy`), portfolio investment (`portfolioNF`/`EF`/`ElimEF`), matrix completion (`matrixCompletionNF`/`EFExp`), matrix regression (`matrixRegressionNF`/`EF`), and D-optimal experimental design (`expDesignRtdetNF`, `expDesignLogdetNF`, optimal-design equivalence). |
| `PolynomialMinimization.lean` | Subsection 5.5 | Unit hypercube `hypercubeSet`, multivariate Lagrange unisolvence (`IsUnisolventLagrangeBasis`, `exists_unisolventLagrangeBasis`), Putinar weight matrices (`putinarMatrices`, `putinarMatricesRaw`), global lower-bound soundness (`polyminNF_repaired_le_eval`), Table 6 dimension checks, and counterexample `polymin_raw_counterexample_m1_k1`. |
| `DensityEstimation.lean` | Subsection 5.6 | Smooth polynomial density estimation (`densityEstNF`, `densityEstEF`), unit-integral nonnegative density soundness (`densityEstNF_repaired_sound`), Table 7 dimension identities and checks, bivariate witness `densityEst_witness_m2_k1`, and counterexample `densityEst_raw_counterexample_m1_k1`. |
| `HessianMatrixSOS.lean` | Subsection 5.7 | Exact characterization of polynomial convexity on `hypercubeSet m` via positive semidefiniteness of `hessianEval`, matrix Putinar WSOS soundness (`matPutinar_matWsosCone_posSemidef`), and the linear Hessian interpolation operator (`hessianCoefOp`, `hessianCoefMatrix`). |
| `ShapeConstrainedRegression.lean` | Subsection 5.7 | Shape-constrained convex polynomial regression (`shapeConRegrNF`, `shapeConRegrNF_sound`), isometric QR second-order cone reduction (`qrSocReduction_iff`, `shapeConRegrQRNF`, `primalOptVal_shapeConRegrQRNF_eq`), PSD extended formulations, Table 8 dimension checks, bivariate witness `shapeConRegr_witness_m2`, and counterexample `shapeConRegr_raw_counterexample_m2_k2`. |
