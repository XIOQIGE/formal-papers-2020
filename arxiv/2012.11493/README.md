# Sparse Spectral Methods for Partial Differential Equations on Spherical Caps (`arXiv:2012.11493v1`)

Lean 4 formalization of Ben Snowball and Sheehan Olver, *"Sparse spectral methods for partial differential equations on spherical caps"* (`arXiv:2012.11493v1`, 2020-12-21), proved inside `namespace Papers.arxiv_2012_11493` and exported through [`Papers/arxiv-2012.11493.lean`](Papers/arxiv_2012_11493/).

## Formalization Notes

**Paper**: Ben Snowball, Sheehan Olver, *Sparse spectral methods for partial differential equations on spherical caps*, `arXiv:2012.11493v1` (`arXiv:2012.11493`, 2020-12-21).

The notes below record eight typographical and normalization discrepancies in the compiled LaTeX source (`spherical-caps.tex`) identified during formalization, together with their compiling counterexamples on canonical spherical-cap carriers in `Papers/arxiv-2012.11493/Errata.lean` and the corresponding amended statements proved under standard Lean axioms.

---

### 1. Missing Weight-Normalization Ratio in Odd-Indexed 3D Recurrence Coefficients (Lemma 2)

- **Compiled location**: Section 2.2, Lemma 2 (3D multiplication recurrences, `spherical-caps.tex:220-230`).
- **Note**: In the three-term multiplication recurrences for $x Q_{n, k, i}^{(a)}$ and $y Q_{n, k, i}^{(a)}$, the odd-indexed coefficients $\alpha_{n, k, 1}^{(a)}$, $\alpha_{n, k, 3}^{(a)}$, $\alpha_{n, k, 5}^{(a)}$ (and hence $\beta_{n, k, i, 1}^{(a)}$, $\beta_{n, k, i, 3}^{(a)}$, $\beta_{n, k, i, 5}^{(a)}$) multiply $Q_{m, k - 1, i'}^{(a)}$ and are written as inner products $\langle R_{n - k}^{(a, 2k)}, R_{m - k + 1}^{(a, 2(k - 1))} \rangle_{w_R^{(a, 2k)}}$ normalized by $\omega_R^{(a, 2k)}$, omitting the weight-norm ratio $\omega_R^{(a, 2k)} / \omega_R^{(a, 2(k - 1))}$ arising from $\|Q_{m, k - 1, i'}^{(a)}\|_{Q^{(a)}}^2 = \pi \omega_R^{(a, 2(k - 1))}$ in the proof (`spherical-caps.tex:246-249`).
- **Counterexample and formalization**: `Papers.arxiv_2012_11493.erratum_lemma2_odd_alpha_normalization` (`Errata.lean`) evaluates the upper hemisphere ($\alpha = 0, a = 0$) at $n = 1, k = 1, i = 0$, showing $\omega_R^{(0, 2)} / \omega_R^{(0, 0)} = 2 / 3 \ne 1$ and giving a counterexample to the unscaled coefficient against $\langle x Q_{1, 1, 0}^{(0)}, Q_{0, 0, 0}^{(0)} \rangle_{Q^{(0)}} / (\pi \omega_R^{(0, 0)})$. The repaired recurrence coefficients `jacAlpha1`, `jacAlpha3`, `jacAlpha5` and `x_mul_capFunQ`, `y_mul_capFunQ` are proved in `JacobiMatrices.lean`.

---

### 2. Sub-Block Bandwidths of Non-Weighted and Weighted Spherical Laplacian Operators for $\tilde a \ge 3$ (Theorem 1)

- **Compiled location**: Section 3, Definition 6 (differential operators, `spherical-caps.tex:581`) and Theorem 1 (sparsity of differential operators, `spherical-caps.tex:594-595`).
- **Note**: For integer shift $\tilde a \ge 2$, Theorem 1 states fixed sub-block bandwidths $(0, 4)$ for $\mathcal{L}^{(a) \to (a + \tilde a)}$ and $(4, 0)$ for $\mathcal{L}_W^{(a) \to (a - \tilde a)}$ (with $a \ge 2$ on line 581). As shown by the degree-$m - k + \tilde a$ polynomial remainder in the authors' proof (`spherical-caps.tex:719-721`), the sharp Fourier-mode sub-block bandwidths are $(0, 2 \tilde a)$ and $(2 \tilde a, 0)$ (requiring $\tilde a \le a$ in the weighted case), which equal $(0, 4)$ and $(4, 0)$ when $\tilde a = 2$ (`opLaplace_sparsity_two`, `opWeightedLaplace_sparsity_two`) but widen for $\tilde a \ge 3$.
- **Counterexample and formalization**: `Papers.arxiv_2012_11493.erratum_theorem1_laplace_bandwidth_at_aTilde_three` (`Errata.lean`) evaluates at $\alpha = 0, \tilde a = 3$, Fourier mode $k = 1$, and truncation $M = N = 4$ (`Fin (modeBlockSize 4 1)`), comparing indices `r1` (`0`, corresponding to $(1, 1, 0)$) and `r4` (`6`, corresponding to $(4, 1, 0)$): both the raw $\mathcal{L}^{(0) \to (3)}$ projection entry `cUnweighted` at $(m = 1, n = 4)$ and the raw $\mathcal{L}_W^{(3) \to (0)}$ projection entry `cWeighted` at $(m = 4, n = 1)$ are strictly nonzero with sub-block index offsets `+6 > 4` and `-6 < -4`, giving a counterexample to `HasBandwidth M 0 4` and `HasBandwidth M 4 0` respectively. The sharp $(0, 2 \tilde a)$ and $(2 \tilde a, 0)$ bounds are proved in `opLaplace_sparsity` and `opWeightedLaplace_sparsity` (`DifferentialOperators.lean`).

---

### 3. Reversed Inequality in the Prose Definition of Block-Bandwidths (Section 2.2)

- **Compiled location**: Section 2.2 (`spherical-caps.tex:314-316`).
- **Note**: The prose definition of block-bandwidths $(L, U)$ writes that blocks $A_{i, j}$ are zero for $-L \le j - i \le U$ rather than zero *outside* $-L \le j - i \le U$ (i.e., $A_{i, j} \ne 0 \implies -L \le j - i \le U$). Under the literal wording, any matrix with block-bandwidths $(1, 1)$ would have vanishing diagonal blocks $A_{n, n}$.
- **Counterexample and formalization**: `Papers.arxiv_2012_11493.erratum_block_bandwidth_inequality_reversed` (`Errata.lean`) shows on the upper hemisphere ($\alpha = 0, a = 0$) that the $(0, 0)$ block of $J_z^{(0)}$ is $\alpha_0^{(0, 0)} = 1 / 2 \ne 0$. `HasBandwidth` and `HasBlockBandwidth` (`CapIndexing.lean`) formalize the standard mathematical support condition $A_{i, j} \ne 0 \implies -L \le j - i \le U$, under which `isBandedBlockBanded_jacMatX`, `isBandedBlockBanded_jacMatY`, and `isBandedBlockBanded_jacMatZ` hold (`JacobiMatrices.lean`).

---

### 4. Row-Index Collision at $n = 1$ in the Clenshaw Left-Inverse Vector $\bm{\eta}_0$ (Section 2.3)

- **Compiled location**: Section 2.3 (`spherical-caps.tex:495-511`).
- **Note**: In 1-based row indexing of the stacked $(3(2n + 1)) \times (2n + 3)$ matrix $A_n^{(a)}$, the formula for the penultimate row $\bm{\eta}_0^\top$ (1-based row $2n + 2$, followed by $\bm{\eta}_1^\top$ in row $2n + 3$) of the left inverse $D_n^\top$ specifies support at $j = 2(2n + 1)$ and $j = 3(2n + 1) - 3$. When $n = 1$, both expressions evaluate to $j = 6$ (0-based index `5`, the last row of $A_{y, 1}^{(a)}$), missing row $j = 2(2n + 1) + 1 = 7$ (0-based index `6`, the first row of $A_{z, 1}^{(a)}$) needed to cancel the $(2, 0, 0)$ column entry (`0`-based column `0`) while producing $\bm{\eta}_0^\top A_1^{(0)} = \bm{e}_4^\top$ (`0`-based column `3`, entry $(2, 2, 0)$).
- **Counterexample and formalization**: `Papers.arxiv_2012_11493.erratum_eta0_index_collision_at_n_one` (`Errata.lean`) proves on the upper hemisphere ($\alpha = 0, a = 0, n = 1$) via `stackedA1Zero` ($\in \mathbb{R}^{9 \times 5}$) that no vector supported solely on row $6$ (0-based index `5`) satisfies $\bm{\eta}^\top A_1^{(0)} = \bm{e}_4^\top$ (`if c = 3 then 1 else 0`), whereas support on rows $6$ and $7$ (0-based indices `5` and `6`) does. The general repaired left inverse `clenshawLeftInv` and identity `clenshawLeftInv_mul_A` are proved for all $n \ge 0$ in `ClenshawAlgorithm.lean`.

---

### 5. Omitted Colatitudinal Term in the Boundary-Lifting Spherical Laplacian Formula (Section 5.2)

- **Compiled location**: Section 5.2 (`spherical-caps.tex:1207-1210`).
- **Note**: While the inhomogeneous Dirichlet boundary-lifting reduction $u = \tilde u + c$ (`helmholtz_boundary_lifting`) is exact, the subsequent display for $\Delta_S c(x, y)$ writes $\Delta_S c(x, y) = -\rho(z)^{-2} \sum_{n=0}^N \sum_{i=0}^1 n^2 c_{n, n, i} Y_{n, i}(\theta)$, omitting both the radial factor $\rho(z)^n$ in $Q_{n, n, i}^{(1)}(x, y, z) = R_0^{(1, 2n)}(z) \rho(z)^n Y_{n, i}(\theta)$ and the colatitudinal derivative $\rho^{-1} \partial_\varphi (\rho \partial_\varphi \sin^n \varphi)$ on the curved sphere ($\Delta_S H_{n, i}(x, y) = -n(n + 1) H_{n, i}(x, y) + \dots$, specifically $-2 x$ for $c(x, y) = x$).
- **Counterexample and formalization**: `Papers.arxiv_2012_11493.erratum_section5_boundary_lifting_laplacian` (`Errata.lean`) evaluates $c(x, y) = x = Q_{1, 1, 0}^{(1)}(x, y, z)$ at the interior hemisphere point $p = (\sqrt{3}/2, 0, 1/2) \in \Omega$ ($\alpha = 0$), proving $\Delta_{\mathbb{S}^2} c(p) = -\sqrt{3}$, whereas $-\rho(1/2)^{-2} \cos 0 = -4/3 \ne -\sqrt{3}$ (and $-\rho(1/2)^{-1} \cos 0 = -2/\sqrt{3} \ne -\sqrt{3}$). Exact spherical Laplacian action on all basis functions is given by `laplaceBeltrami_capFunQ` (`LaplacianFormulas.lean`), and the exact boundary-lifting equivalence using $\Delta_S c$ is proved in `helmholtz_boundary_lifting` (`Helmholtz.lean`).

---

### 6. Radial Exponent Typo $k + 1$ vs. $k + 2$ in the Weighted Spherical Laplacian Equation (Section 3)

- **Compiled location**: Section 3, weighted spherical Laplacian equation (`spherical-caps.tex:699`).
- **Note**: Line 699 writes the zeroth-order second-derivative weight term in $\Delta_S (w_R^{(a, 0)} Q_{n, k, i}^{(a)})$ as $+ a(a - 1) R_{n - k}^{(a, 2k)}(z) \, w_R^{(a - 2, k + 1)}(z)$ instead of $+ a(a - 1) R_{n - k}^{(a, 2k)}(z) \, w_R^{(a - 2, k + 2)}(z)$ (note that line 735 of the authors' subsequent derivation uses the intended factor $w_R^{(a - 2, k + j)} \rho^2 = w_R^{(a - 2, 2k + 2)}$ after multiplying by $\rho^j$ at $j = k$).
- **Counterexample and formalization**: `Papers.arxiv_2012_11493.erratum_eqn_woplaplacian_rho_exponent` (`Errata.lean`) evaluates $\alpha = 0, a = 2, n = k = i = 0$ at $p = (\sqrt{3}/2, 0, 1/2) \in \Omega$, proving $\Delta_{\mathbb{S}^2}(z^2 Q_{0, 0, 0}^{(2)})(p) = Y_0 / 2$, whereas the printed exponent $w_R^{(0, 1)}(1/2)$ yields $Y_0 (\sqrt{3} - 1) \ne Y_0 / 2$ and $w_R^{(0, 2)}(1/2)$ recovers $Y_0 / 2$. The general amended identity for all $a \ge 2$ is proved in `laplaceBeltrami_weight_ge_two_mul_capFunQ` (`LaplacianFormulas.lean`).

---

### 7. Normalization Factor, Radial Weight, and Degree Threshold in Quadrature Coefficient Formula (Section 4.3)

- **Compiled location**: Section 4.3 (`spherical-caps.tex:1018-1021`).
- **Note**: When substituting the Theorem 2 quadrature rule (spherical-cap quadrature rule, `spherical-caps.tex:869-870`) into $f_{n, k, i} = \langle f, Q_{n, k, i}^{(a)} \rangle_{Q^{(a)}} \|Q_{n, k, i}^{(a)}\|_{Q^{(a)}}^{-2}$ with $\|Q_{n, k, i}^{(a)}\|_{Q^{(a)}}^2 = \pi \omega_R^{(a, 2k)}$:
  1. Line 1018 divides the quadrature sum by $2 \pi \omega_R^{(a, 2k)}$ instead of $\pi \omega_R^{(a, 2k)}$ (halving every expansion coefficient).
  2. Line 1019 substitutes $w_{\ell + (j - 1) M_2} = w_j^{(t)} \frac{\pi}{M_2}$ but omits the radial Gaussian weight $w_j^{(t)}$ inside the sum (as well as carrying the factor mismatch).
  3. Line 1021 states node bounds $2 M_1 - 1 \ge N$ and $M_2 - 1 \ge N$ ($M_1 = \lceil (N + 1) / 2 \rceil$, $M_2 = N + 1$) for degree-$N$ expansion recovery; since the inner-product integrand $f \cdot Q_{n, k, i}^{(a)}$ has total degree up to $2 N$ when $\deg f \le N$ and $n \le N$, exactness requires $2 M_1 - 1 \ge 2 N$ and $2 M_2 - 1 \ge 2 N$.
- **Counterexample and formalization**: `Papers.arxiv_2012_11493.erratum_section4_3_quadrature_coeff_normalization_and_degree` (`Errata.lean`) refutes all three formulas on the upper hemisphere ($\alpha = 0, a = 0$): (1) at $N = 0, M_1 = M_2 = 1$ on $f = Q_{0, 0, 0}^{(0)}$, line 1018 gives $1 / 2 \ne 1$; (2) at $N = 0, M_1 = 2, M_2 = 1$ on $f = Q_{0, 0, 0}^{(0)}$, line 1019 gives $2 \ne 1$; and (3) at $N = 1, M_1 = 1, M_2 = 2$ on $f = Q_{1, 0, 0}^{(0)}$, $2 M_1 - 1 \ge 1$ and $M_2 - 1 \ge 1$ hold yet $R_1^{(0, 0)}(t_0) = 0$ so the quadrature coefficient vanishes ($0 \ne 1$), whereas $M_1 = M_2 = 2$ ($2 M_1 - 1 \ge 2, 2 M_2 - 1 \ge 2$) recovers $1$. The exact quadrature projection theorems `capQuadCoeff_eq_exact`, `capQuadCoeff_capFunQ`, and `capPolyQ_quad_expansion` are proved in `Quadrature.lean`.

---

### 8. Ambient Sphere Normal vs. Intrinsic Boundary Outward Conormal in the Biharmonic Neumann Condition (Sections 3.1 & 5.3)

- **Compiled location**: Section 3.1 (further partial differential operators, `spherical-caps.tex:841-843`) and Section 5.3 (biharmonic equation, `spherical-caps.tex:1220-1224`).
- **Note**: For the biharmonic Neumann condition $\frac{\partial u}{\partial n}(x, y, z) = \nabla_S u(x, y, z) \cdot \mathbf{n}(x, y, z) = 0$ on $\partial\Omega = \{z = \alpha\} \cap \mathbb{S}^2$, both sections explicitly define $\mathbf{n}(\mathbf{x}) := \mathbf{x} / \|\mathbf{x}\| = \mathbf{x}$, which is the ambient outward unit normal to $\mathbb{S}^2$ in $\mathbb{R}^3$ rather than the intrinsic outward unit conormal to $\partial\Omega$ in $T_{\mathbf{x}}\mathbb{S}^2$. Since $\nabla_S u(p) \in T_p\mathbb{S}^2$ is orthogonal to $p$ for every differentiable function $u : \mathbb{S}^2 \to \mathbb{R}$, $\nabla_S u(p) \cdot \mathbf{n}(p) = 0$ holds identically for every $u$ (even $a = 1$ functions failing the genuine Neumann condition). The genuine intrinsic outward unit conormal on $\partial\Omega$ inside $T_p\mathbb{S}^2$ is $\bm{\nu}(p) = -\nabla_S z(p) / \rho(\alpha)$ (ambient pushforward $\rho(\alpha)^{-1}(\alpha p - \mathbf{e}_3)$).
- **Counterexample and formalization**: `Papers.arxiv_2012_11493.erratum_biharmonic_normal_vector` (`Errata.lean`) proves that: (1) $\langle \mathrm{d}\iota_p(\nabla_{\mathbb{S}^2} u(p)), p / \|p\| \rangle = 0$ universally for all $u : \mathbb{S}^2 \to \mathbb{R}$ and $p \in \mathbb{S}^2$; (2) for every $-1 < \alpha < 1$, `capOutwardConormal p` is a unit vector in $T_p\mathbb{S}^2$ orthogonal to $\partial\Omega$ and pointing outward ($\langle \mathrm{d}\iota_p(\bm{\nu}(p)), \mathbf{e}_3 \rangle = -\rho(\alpha) < 0$), and the $a = 1$ weighted basis function $u_1(x, y, z) = (z - \alpha) Q_{0, 0, 0}^{(1)}(x, y, z)$ satisfies $u_1 = 0$ and $\nabla_{\mathbb{S}^2} u_1 \cdot \mathbf{n} = 0$ on $\partial\Omega$ yet $\langle \nabla_{\mathbb{S}^2} u_1(p), \bm{\nu}(p) \rangle = -Y_0 \rho(\alpha) \ne 0$; and (3) every $a = 2$ weighted expansion `weightedModeExpansion α 2 N f` vanishes together with its spherical gradient (`mgradient_weightedModeExpansion_eq_zero_on_boundary`) and intrinsic conormal derivative on $\partial\Omega$.

## Source & Attribution

- **Title**: *Sparse spectral methods for partial differential equations on spherical caps*
- **Author(s)**: Ben Snowball, Sheehan Olver
- **Copyright**: Copyright © 2020 Ben Snowball, Sheehan Olver (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11493 (`arXiv:2012.11493`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope, Carriers, and Verification Status

- **Axioms and completeness**: Every compiled mathematical definition, orthogonal-polynomial construction, three-term recurrence, Clenshaw algorithm, differential and conversion operator, sparsity theorem, quadrature rule, and PDE spectral discretization in `spherical-caps.tex` (`arXiv:2012.11493v1`) is formalized and proved with zero `sorry` strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms, megatheorems, or conditional hypotheses.
- **Canonical carriers**: The spherical cap $\Omega = \{(x, y, z) \in \mathbb{S}^2 \mid \alpha < z < 1\}$ (`sphericalCap α`) is defined on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` (`Metric.openSphericalCap` via `sphericalCap_eq_openSphericalCap_diff_northPole`) and integrated with `(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere`. Intrinsic differential operators use `TauCeti.Manifold.laplaceBeltrami (𝓡 2)` and `TauCeti.Manifold.mgradient (𝓡 2)`. Univariate orthogonal polynomials and quadrature use `Polynomial.IsMonicOrthogonalOn`, `Polynomial.gramSchmidtMonicPoly`, `Polynomial.IsThreeTermOrthonormalSystem`, `Polynomial.gaussNode`, `Polynomial.gaussWeight`, `Polynomial.Chebyshev.T`, `Polynomial.Chebyshev.U`, `Polynomial.Chebyshev.measureT`, and `Polynomial.Chebyshev.chebyshevZeroNode`.
- **Source discrepancies repaired**: Eight typographical and normalization discrepancies found in the compiled LaTeX source (`spherical-caps.tex`) are documented in `## Formalization Notes`, refuted on canonical carriers in [`Errata.lean`](Papers/arxiv_2012_11493/Errata.lean), and paired with sharp general theorems across the main modules.
- **Figures and computational plots**: The matrix sparsity structures of Figure 1 (operator spy plots) and the rotational-symmetry mode decoupling underlying Figure 4 (computational complexity for $v(x, y, z) = v(z)$) are proved mathematically (`opLaplaceW1_sparsity`, `opRhoSqLaplace_sparsity`, `opHelmholtzTruncMat_sparsity`, `opBiharmonic_sparsity`, `opHelmholtzTruncMat_radial_sparsity`, `opHelmholtzModeMat_radial_decouples`). Empirical contour plots, block-norm decay graphs, and Julia runtime timings (the Poisson, Helmholtz, complexity, and biharmonic figures) are numerical experiments rather than mathematical theorems; the underlying spectral PDE formulations, inhomogeneous Dirichlet boundary lifting, and non-vacuity witnesses on $\alpha = 0$ and $\alpha = 1/2$ are proved in `SpectralPDE.lean` and `Helmholtz.lean`. The commented-out `%PFEM` appendix (`spherical-caps.tex:1241-1331`) and the uncompiled `spherical-caps copy/` directory lie outside the compiled document.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2012.11493.lean`](Papers/arxiv_2012_11493/) | Umbrella module exporting all 15 formalization modules. |
| [`UnivariateOP.lean`](Papers/arxiv_2012_11493/UnivariateOP.lean) | Radial factor `rho`, semi-classical weights `weightR`, normalizations `omegaR`, orthonormal polynomials `polyR`, recurrences (`recAlphaR`, `recBetaR`), and `IsThreeTermOrthonormalSystem` bridge (`measureR`). |
| [`CapGeometry.lean`](Papers/arxiv_2012_11493/CapGeometry.lean) | Spherical cap domain `sphericalCap`, relation to `Metric.openSphericalCap`, spherical coordinates `capParam`/`capParamZ`, and iterated surface integrals on $\Omega$. |
| [`CapIndexing.lean`](Papers/arxiv_2012_11493/CapIndexing.lean) | Degree-grouped (`CapIdxEq`, `CapIdxLE`, `degIdxEquiv`) and Fourier-mode (`modeBlockSize`, `modeIdxEquiv`) indexings, plus matrix bandwidth predicates `HasBandwidth`, `HasBlockBandwidth`, `HasSubBlockBandwidth`, `IsBandedBlockBanded`, `IsBlockDiagonal`. |
| [`CircularHarmonics.lean`](Papers/arxiv_2012_11493/CircularHarmonics.lean) | Orthonormal circular harmonics `circHarmPoly`/`circHarmAngle`, 2D harmonic lifts `circHarmHomog`, harmonicity (`laplacian_circHarmHomog_eq_zero`), and `innerY` orthonormality. |
| [`SphericalCapOP.lean`](Papers/arxiv_2012_11493/SphericalCapOP.lean) | General multivariate orthogonal basis lifting (`prop_construction`), spherical-cap 3D OPs `capPolyQ`/`capFunQ`, weighted inner product `capInner`, orthogonality and norms `capInner_capFunQ`, and degree-$N$ polynomial span `capPolyQ_basis_expansion`. |
| [`JacobiMatrices.lean`](Papers/arxiv_2012_11493/JacobiMatrices.lean) | Circular-harmonic multiplication integrals (Lemma 1), repaired 3D multiplication recurrences (Lemma 2: `jacAlpha1`–`6`, `jacBeta1`–`6`, `jacGamma1`–`3`), banded-block-banded Jacobi matrices `jacMatX`, `jacMatY`, `jacMatZ`, and matrix-vector actions. |
| [`ClenshawAlgorithm.lean`](Papers/arxiv_2012_11493/ClenshawAlgorithm.lean) | Stacked recurrence matrices `clenshawA`/`B`/`C`/`G`, repaired sparse left inverse `clenshawLeftInv` (`clenshawLeftInv_mul_A`), scalar Clenshaw `clenshawEval_eq_sum`, and ring-valued operator Clenshaw `opClenshawEval_eq_sum`/`opClenshawEval_mulCoordOp`. |
| [`LaplacianFormulas.lean`](Papers/arxiv_2012_11493/LaplacianFormulas.lean) | Intrinsic `laplaceBeltrami` identities for `capFunQ` and weighted bases (`laplaceBeltrami_capFunQ`, `laplaceBeltrami_weight_ge_two_mul_capFunQ`), Sturm–Liouville Lemma 3 (`lemma_Rsecondderivative`), and integration-by-parts bandwidth lemmas. |
| [`DifferentialOperators.lean`](Papers/arxiv_2012_11493/DifferentialOperators.lean) | Fourier-mode expansions (`modeExpansion`, `weightedModeExpansion`), boundary vanishing (`mgradient_weightedModeExpansion_eq_zero_on_boundary`), `opDThetaMat`, `opDPhiMat`, `opWPhiMat`, `opLaplaceMat`, `opWeightedLaplaceMat`, `opLaplaceW1Mat`, `opConvertMat`, and `opWeightedConvertMat` sparsity & exact actions (Theorem 1, Lemma 4). |
| [`Quadrature.lean`](Papers/arxiv_2012_11493/Quadrature.lean) | Tensor-product Gauss / Gauss–Chebyshev quadrature on $\Omega$ (`theorem_quadrule`), quadrature coefficient projections (`capQuadCoeff_eq_exact`, `capPolyQ_quad_expansion`), and witnesses on $\alpha = 0$ and $\alpha = 1/2$. |
| [`OperatorClenshaw.lean`](Papers/arxiv_2012_11493/OperatorClenshaw.lean) | Exact 1D quadrature evaluation of differential/conversion matrix entries (§4.5), degree-grouped finite operator Clenshaw matrix `opClenshawMat` (§4.6), and `opVarCoeffMulVec_action`. |
| [`SpectralPDE.lean`](Papers/arxiv_2012_11493/SpectralPDE.lean) | Quadrature mode vector `quadModeVec`, $\rho^2$-factored Laplacian `opRhoSqLaplaceMat` and biharmonic operator `opBiharmonicMat` (§3.1), Poisson spectral solutions (§5.1), and Biharmonic spectral solutions (§5.3). |
| [`HelmholtzSparsity.lean`](Papers/arxiv_2012_11493/HelmholtzSparsity.lean) | Flattened degree-grouped and mode-grouped Helmholtz matrices `opHelmholtzTruncMat` and `opHelmholtzModeMat`, general sparsity (`opHelmholtzTruncMat_sparsity`), and radial decoupling (`opHelmholtzTruncMat_radial_sparsity`, `opHelmholtzModeMat_radial_decouples`). |
| [`Helmholtz.lean`](Papers/arxiv_2012_11493/Helmholtz.lean) | Degree-grouped quadrature vector `quadDegVec`, exact Helmholtz action `opHelmholtz_action`, spectral solutions (`helmholtz_spectral_solution`, `helmholtz_matrix_spectral_solution`, `helmholtz_mode_spectral_solution`, `helmholtz_quadrature_spectral_solution`), boundary lifting (`helmholtz_boundary_lifting`, `helmholtz_boundary_lifting_spectral`), and non-vacuity witnesses (`helmholtz_nonvacuity_witness`, `spectralPDE_nonvacuity_witness`). |
| [`Errata.lean`](Papers/arxiv_2012_11493/Errata.lean) | Compiling counterexamples and amended statements on canonical spherical-cap carriers for all eight compiled-source discrepancies listed in `## Formalization Notes`. |

## Source-to-Lean Correspondence

| Compiled Source Item (`spherical-caps.tex`) | Lean Formalization | Notes |
|:--- |:--- |:--- |
| §1 Domain $\Omega$ & weight $W^{(a)}$ (L36–59) | `sphericalCap`, `sphericalCap_eq_openSphericalCap_diff_northPole`, `weightR` | `CapGeometry.lean`, `UnivariateOP.lean` |
| §1 Sphere Laplacian $\Delta_S$ (L61–71) | `TauCeti.Manifold.laplaceBeltrami`, `laplaceBeltrami_polyZ_mul_circHarmHomog` | `LaplacianFormulas.lean` |
| §2.1 Def 1 (circular harmonics, L100–111) | `circHarmPoly`, `circHarmAngle`, `innerY_circHarmAngle` | `CircularHarmonics.lean` |
| §2.1 Prop 1 (3D OP construction, L114–127) | `prop_construction`, `integral_sphericalCap_eq_iterated_z_theta` | `CapGeometry.lean`, `SphericalCapOP.lean` |
| §2.1 Def 2 (1D semi-classical OPs, L130–145) | `weightR`, `omegaR`, `innerR`, `polyR`, `innerR_polyR` | `UnivariateOP.lean` |
| §2.1 Def 3 (3D spherical-cap OPs) & norm identity (L148–163) | `capPolyQ`, `capFunQ`, `capInner_capFunQ`, `capPolyQ_basis_expansion` | `SphericalCapOP.lean` |
| §2.2 1D three-term recurrence (L170–173) | `recAlphaR`, `recBetaR`, `x_mul_eval_polyR` | `UnivariateOP.lean` |
| §2.2 Lemma 1 (circular-harmonic integrals, L176–196) | `integral_circHarmAngle_mul_cos`, `integral_circHarmAngle_mul_sin` | `JacobiMatrices.lean` |
| §2.2 Lemma 2 (3D multiplication recurrences, L198–273) | `etaCoeff`, `jacAlpha1`–`6`, `jacBeta1`–`6`, `jacGamma1`–`3`, `{x,y,z}_mul_capFunQ` | Repaired odd-index $\omega_R$ ratios (`## Formalization Notes` §1) |
| §2.2 Def 4 (block-bandwidths) & $J_{x,y,z}^{(a)}$ (L275–438) | `HasBandwidth`, `HasBlockBandwidth`, `IsBandedBlockBanded`, `jacMat{X,Y,Z}`, `isBandedBlockBanded_jacMat{X,Y,Z}` | Amended inequality (`## Formalization Notes` §3) |
| §2.3 Def 5 (Clenshaw recurrence matrices) & left inverse $D_n^\top$ (L439–533) | `clenshaw{A,B,C,G,LeftInv}`, `clenshawLeftInv_mul_A`, `capVecQ_succ_eq` | Repaired $\bm{\eta}_0$ row indices at $n=1$ (`## Formalization Notes` §4) |
| §3 Def 6 (differential operators) & Thm 1 (sparsity) (L537–772) | `opDThetaMat`, `opDPhiMat`, `opWPhiMat`, `opLaplaceMat`, `opWeightedLaplaceMat`, `opLaplaceW1Mat` (`*_sparsity`, `*_action`) | Repaired $(0, 2\tilde a)$ / $(2\tilde a, 0)$ bandwidths & weighted Laplacian identity (`## Formalization Notes` §§2, 6) |
| §3 Lemma 3 (second-derivative expansion, L602–633) | `lemma3Coeff`, `lemma_Rsecondderivative` | `LaplacianFormulas.lean` |
| §3 Def 7 (parameter conversion) & Lemma 4 (conversion sparsity) (L774–801) | `opConvertMat`, `opWeightedConvertMat`, `opConvert_sparsity`, `opWeightedConvert_sparsity`, `*_action` | `DifferentialOperators.lean` |
| §3 Sparsity spy plots (Fig. 1, L803–829) | `opLaplaceW1_sparsity`, `opRhoSqLaplace_sparsity`, `opHelmholtzTruncMat_sparsity`, `opBiharmonic_sparsity` | Exact sparsity structures |
| §3.1 Further differential operators (L832–848) | `opRhoSqLaplaceMat`, `opBiharmonicMat`, `opRhoSqLaplace_action`, `opBiharmonic_action` | Repaired conormal vector (`## Formalization Notes` §8) |
| §4.2 Thm 2 (quadrature rule) & Remark (L863–924) | `theorem_quadrule`, `theorem_quadrule_paper_bounds`, `quadNodeS_eq_cos`, `quadWeightS_def` | `Quadrature.lean` |
| §4.3 Expansion coefficients (L985–1021) | `capQuadCoeff_eq_exact`, `capQuadCoeff_capFunQ`, `capPolyQ_quad_expansion` | Repaired factor/weight/threshold (`## Formalization Notes` §7) |
| §4.4 Clenshaw evaluation (L1025–1052) | `clenshawEval_eq_sum`, `quadDegVec`, `sum_quadDegVec_dot_capVecQ` | `ClenshawAlgorithm.lean`, `Helmholtz.lean` |
| §4.5 Quadrature entries of operators (L1055–1058) | `omegaR_even_eq_quadSum`, `innerR_even_eq_quadSum`, `{dPhi,wPhi,laplace,weightedLaplace,laplaceW1,convert,weightedConvert}Coeff_eq_quadSum` | `OperatorClenshaw.lean` |
| §4.6 Operator Clenshaw (L1060–1075) | `opClenshawEval_eq_sum`, `opClenshawEval_mulCoordOp`, `opClenshawMat_{sparsity,action}`, `opVarCoeffMulVec_action` | `ClenshawAlgorithm.lean`, `OperatorClenshaw.lean` |
| §5.1 Poisson equation (L1145–1165) | `poisson_spectral_solution`, `poisson_quadrature_spectral_solution` | `SpectralPDE.lean`; empirical plots in Fig. 2 |
| §5.2 Helmholtz equation & boundary lifting (L1167–1211) | `opHelmholtz_action`, `helmholtz_{spectral,matrix_spectral,mode_spectral,quadrature_spectral}_solution`, `helmholtz_boundary_lifting{_sphere,_spectral}` | Repaired $\Delta_S c(x,y)$ (`## Formalization Notes` §5); empirical plots in Fig. 3 |
| §5.2 Radial decoupling (Fig. 4, L75, L1120–1126, L1187) | `opHelmholtzTruncMat_radial_sparsity`, `opHelmholtzModeMat_radial_decouples` | Mathematical decoupling proved; Julia runtime plot empirical |
| §5.3 Biharmonic equation (L1214–1225) | `biharmonic_spectral_solution`, `biharmonic_quadrature_spectral_solution`, `capOutwardConormal` | Intrinsic conormal condition (`## Formalization Notes` §8); plots in Fig. 5 |
| §5.1–§5.3 Non-vacuity witnesses | `helmholtz_nonvacuity_witness`, `spectralPDE_nonvacuity_witness`, `quadrule_witness_hemisphere_and_polarCap_012` | Concrete nonzero PDE solutions on $\alpha = 0$ and $\alpha = 1/2$ |

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2012_11493'
```
