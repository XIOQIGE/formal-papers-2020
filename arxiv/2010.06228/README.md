# A Chebyshev–Tau Spectral Method for Underwater Acoustic Normal Modes (`arXiv:2010.06228v1`)

Lean 4 formalization of the mathematical model, Chebyshev spectral discretization, two-layer domain decomposition, weighted-residual weak form, block boundary elimination, and benchmark test profiles from Houwang Tu, Yongxian Wang, Qiang Lan, Wei Liu, Wenbin Xiao, and Shuqing Ma, *"A Chebyshev-Tau spectral method for normal modes of underwater sound propagation with a layered marine environment"*, `arXiv:2010.06228v1` (published in *Journal of Sound and Vibration*, 2021, DOI `10.1016/j.jsv.2020.115784`).

## Formalization Notes

The notes below record verified mathematical adjustments, scope specializations, and minor typographical observations found between `main.tex` (`arXiv:2010.06228v1`) and the Lean 4 formalization under standard Lean axioms.

### 1. Omitted Affine Coordinate Jacobian Factors in Interface Flux Rows (Pre-Eq. `(33)`)

- **Compiled location**: `main.tex`, `arXiv:2010.06228v1`, Section 3.2, unnumbered display equation immediately preceding Eq. `(33)` (line 357).
- **Source statement**: The text defines the interface flux row vectors as
  $$\mathbf{p} = \frac{1}{\rho_w(h)} \mathbf{s} \mathbf{D}, \qquad \mathbf{q} = \frac{1}{\rho_b(h)} \mathbf{t} \mathbf{D},$$
  where $\mathbf{s}$ and $\mathbf{t}$ evaluate Chebyshev expansions at $x = -1$ and $x = +1$, respectively, and $\mathbf{D}$ is the Chebyshev spectral differentiation matrix with respect to the normalized coordinate $x \in [-1, 1]$.
- **Note**: In Eq. `(25)`, the physical depth variable $z$ is mapped to $x_w \in [-1, 1]$ on $[0, h]$ with $\mathrm{d}x_w / \mathrm{d}z = -2/h$, and to $x_b \in [-1, 1]$ on $[h, H]$ with $\mathrm{d}x_b / \mathrm{d}z = -2/(H - h)$. Applying the chain rule to the physical interface particle-velocity continuity condition Eq. `(9)`,
  $$\frac{1}{\rho_w(h)} \frac{\mathrm{d}\psi_w}{\mathrm{d}z}(h^-) = \frac{1}{\rho_b(h)} \frac{\mathrm{d}\psi_b}{\mathrm{d}z}(h^+),$$
  yields
  $$\frac{1}{h\,\rho_w(h)} (\mathbf{s}\mathbf{D}) \cdot \hat{\bm{\psi}}_w - \frac{1}{(H - h)\,\rho_b(h)} (\mathbf{t}\mathbf{D}) \cdot \hat{\bm{\psi}}_b = 0$$
  after canceling the common factor $-2$. Omitting $1/h$ and $1/(H - h)$ agrees with Eq. `(9)` across generic expansions if and only if $H = 2h$ (equal water and sediment thicknesses, as in Examples 1, 2, 5, and 6 of Table 1), and imposes the wrong relative weight between $\psi_w'(h^-)$ and $\psi_b'(h^+)$ whenever $H \neq 2h$ (such as Examples 3, 4, and 7).
- **Formalization & counterexample**:
  - `Papers.arxiv_2010_06228.rowPCorrected`, `Papers.arxiv_2010_06228.rowQCorrected` (`Papers/arxiv_2010_06228/DomainDecomposition.lean`): chain-rule-corrected interface vectors $\mathbf{p}_{\mathrm{corr}} = \frac{1}{h\rho_w(h)}\mathbf{s}\mathbf{D}$ and $\mathbf{q}_{\mathrm{corr}} = \frac{1}{(H - h)\rho_b(h)}\mathbf{t}\mathbf{D}$.
  - `Papers.arxiv_2010_06228.boundary_interface_conditions_iff_spectral`: proves exact equivalence between physical Eqs. `(5)`–`(9)` and the discrete boundary/interface rows Eqs. `(33)`–`(37)` using `rowPCorrected` and `rowQCorrected`.
  - `Papers.arxiv_2010_06228.unscaled_interface_eq_iff_mid_interface`: proves that the unscaled rows `rowPUnscaled`, `rowQUnscaled` agree with physical continuity Eq. `(9)` for all Chebyshev coefficient pairs if and only if $H = 2h$.
  - `Papers.arxiv_2010_06228.unscaled_interface_counterexample`: exhibits the concrete failing witness $h = 100$, $H = 150$, $\rho_w(h) = 1$, $\rho_b(h) = 2$ (matching the geometry and interface densities of Examples 3 and 4 in Table 1) with linear layer modes $\hat{\bm{\psi}}_w = [0, 1]^T$, $\hat{\bm{\psi}}_b = [0, 2]^T$, for which the unscaled pre-Eq. `(33)` condition equals $0$ whereas physical velocity continuity Eq. `(9)` fails.

### 2. Lossless Real-Wavenumber Specialization for Hankel Radial Functions (`Eqs. (2)`, `(11)`)

- **Compiled location**: `main.tex`, `arXiv:2010.06228v1`, Section 2, Eq. `(2)` (lines 79–83) and Eq. `(11)` (lines 150–154).
- **Note**: Because the canonical library function `Complex.hankelH1Int` in `PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel` is defined on real arguments, `Papers.arxiv_2010_06228.hankelH1Zero_solves_radialBessel` and `Papers.arxiv_2010_06228.normalModePressureApprox` are specialized to real horizontal wavenumbers `kr : ℝ` (covering lossless propagating modes with `kr > 0, r > 0`). Complex-argument Hankel evaluation for attenuated modes ($\operatorname{Im}(k_r) \neq 0$) is not covered in `NormalModeModel.lean`; however, `separation_of_variables_helmholtz`, `radialBesselOp`, `depthModalOp`, `IsTwoLayerNormalMode`, `layerSpectralMatrix`, `chebyshevTauWeakForm_iff_interiorRows`, and all block-DAE and Schur-complement theorems hold unconditionally over `ℂ` (including attenuated sediment layers).

### 3. Independent Polynomial Coefficient Formulation in `Eqs. (28)`–`(31)`

- **Compiled location**: `main.tex`, `arXiv:2010.06228v1`, Section 3.2, Eqs. `(28)`–`(31)` (lines 295–337).
- **Note**: Since a non-constant polynomial $\tilde{\rho}(x)$ on $\mathbb{R}$ cannot have a polynomial reciprocal $1/\tilde{\rho}(x)$, the discrete Chebyshev-Tau operator $\frac{4}{\ell^2}\mathbf{C}_\rho \mathbf{D} \mathbf{C}_v \mathbf{D} + \mathbf{C}_{k^2}$ acts on independent finite Chebyshev expansions for $\tilde{\rho}$ and $\tilde{v}$ (the truncated approximation of $1/\rho$). Accordingly, `Papers.arxiv_2010_06228.layerSpectralMatrix_mulVec_exact` and `chebyshevTauWeakForm_iff_interiorRows` are stated for arbitrary independent polynomial profiles $\tilde{\rho}, \tilde{v}, \tilde{q}$ via `rescaledLayerModalOpWithCoeff`, while `layerSpectralMatrix_mulVec_exact_constDensity` and `chebyshevTauWeakForm_iff_interiorRows_constDensity` recover the exact physical operator `rescaledLayerModalOp` (with $\tilde{v} = \tilde{\rho}^{-1}$) for every constant-density layer (covering all seven benchmark configurations in Table 1).

### 4. Printed Unit Label in Eq. `(41)`

- **Compiled location**: `main.tex`, `arXiv:2010.06228v1`, Section 4, Eq. `(41)` (line 443).
- **Note**: `main.tex` line 443 prints the physical units of $b = 4.16 \times 10^{-7}$ in Eq. `(41)` as $\mathrm{s}^2/\mathrm{m}^3$ (matching $a$) rather than $\mathrm{s}^2/\mathrm{m}^2$. Because the Lean formalization defines `pseudolinearSoundSpeed` as a real-valued function of depth without unit tags, the numerical formula itself is unaffected and no mathematical repair is required.

## Source & Attribution

- **Title**: *A Chebyshev-Tau spectral method for normal modes of underwater sound propagation with a layered marine environment*
- **Author(s)**: Houwang Tu, Yongxian Wang, Qiang Lan, Wei Liu, Wenbin Xiao, Shuqing Ma
- **Copyright**: Copyright © 2020 Houwang Tu, Yongxian Wang, Qiang Lan, Wei Liu, Wenbin Xiao, Shuqing Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.06228 (`arXiv:2010.06228v1`); DOI: https://doi.org/10.1016/j.jsv.2020.115784; arXiv physics.comp-ph (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2010_06228` and the supporting paper-independent library module `PaperLib.NumericalAnalysis.Spectral.ChebyshevSpectral.SpectralMatrices` compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and zero conjectures.

Scope notes:
- **Radial Hankel functions (`Eqs. (2)`, `(11)`)**: `hankelH1Zero_solves_radialBessel` and `normalModePressureApprox` use real horizontal wavenumbers `kr : ℝ` (lossless propagating modes); all depth-modal, weak-form, spectral-matrix, and Schur-complement theorems hold over `ℂ` including attenuated media.
- **Section 4 analytical profiles (`Eqs. (41)`–`(46)` and `Table 1`)**: All analytical sound-speed and attenuation profiles with closed-form formulas ($c_1, c_3, c_4, c_5, c_6, \alpha_1$), continuity/kink properties of $c_5$, and the seven waveguide configurations of Table 1 are formalized in `Papers/arxiv_2010_06228/BenchmarkProfiles.lean`.
- **Empirical curve $c_2(z)$**: The surface-duct sound-speed profile $c_2(z)$ in Fig. 2(b) has no closed-form expression in the paper (empirical digitized curve); `example3Env` and `example4Env` are parameterized by an arbitrary function `cw : ℝ → ℝ`.
- **Numerical solver experiments**: Floating-point solver outputs, runtime timings, and transmission-loss plots (`Tables 2–9`, `Figs. 3–8`) are software experiments outside the scope of algebraic/analytic proof and are not tabulated in Lean; instead, `BenchmarkProfiles.lean` verifies joint theorem instantiations (such as invertibility of $\mathbf{L}_{22}$, Schur-complement reduction, and boundary/interface equivalence) on the Table 1 environments.

## Module Architecture

- `PaperLib/NumericalAnalysis/Spectral/ChebyshevSpectral/SpectralMatrices.lean`: paper-independent Chebyshev spectral differentiation matrix $\mathbf{D}$, endpoint evaluation row vectors $\mathbf{t}$ (at $+1$) and $\mathbf{s}$ (at $-1$), product convolution matrix $\mathbf{C}_v$, and exact polynomial identities over any commutative ring.
- `Papers/arxiv_2010_06228/NormalModeModel.lean`: cylindrical Helmholtz operator and separation of variables (`Eqs. (1)`–`(3)`), outgoing Hankel $H_0^{(1)}$ radial Bessel verification (real `kr > 0`), attenuation conversion $\eta$ and complex wavenumber, `LayeredEnvironment` piecewise profiles (`Eq. (4)`), `IsTwoLayerNormalMode` boundary/interface problem (`Eqs. (5)`–`(9)`), modal normalization (`Eq. (10)`), Green's function synthesis (`Eq. (11)`, real `kr`), and transmission loss (`Eq. (12)`).
- `Papers/arxiv_2010_06228/ChebyshevCalculus.lean`: Chebyshev trial functions (`Eq. (13)`), continuous orthogonality and coefficient extraction (`Eqs. (14)`–`(15)`), Gauss–Lobatto nodes, quadrature weights, and exact forward/inverse discrete transforms (`Eqs. (16)`–`(18)`), spectral differentiation and product operators (`Eqs. (19)`–`(23)`), and the Clenshaw–Curtis definite integral formula (`Eq. (24)`).
- `Papers/arxiv_2010_06228/DomainDecomposition.lean`: affine layer coordinate transformations (`Eq. (25)`), chain-rule transformation to the rescaled Sturm–Liouville modal operator (`Eq. (26)`), Chebyshev-Tau weighted-residual weak-form equivalence under `measureT` (`Eq. (27)`), Chebyshev-Tau layer operator matrices $\mathbf{A}, \mathbf{B}$ with exact polynomial-degree correspondence for independent polynomial $\tilde{\rho}, \tilde{v}, \tilde{q}$ and constant-density specialization (`Eqs. (28)`–`(31)`), algebraic boundary/interface equivalence (`Eqs. (33)`–`(37)`), and exact characterization/counterexample for the pre-Eq. `(33)` Jacobian scaling omission.
- `Papers/arxiv_2010_06228/SchurReduction.lean`: interior/boundary block decomposition (`Eq. (32)`), permuted DAE system equivalence (`Eqs. (38)`–`(39)`), end-to-end weak-form plus physical boundary/interface equivalence to the block DAE, closed-form $4 \times 4$ boundary-block determinants proving $\det \mathbf{L}_{22} \neq 0$ for both free and rigid bottoms, Schur-complement elimination (`Eq. (40)`), and DAE matrix-pencil determinant factorization.
- `Papers/arxiv_2010_06228/BenchmarkProfiles.lean`: analytical profiles (`Eqs. (41)`–`(46)`), monotonicity/positivity/kink lemmas, Table 1 two-layer environments, and joint non-vacuity theorems.
