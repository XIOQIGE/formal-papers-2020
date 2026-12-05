# Formalization of `arXiv:2011.12718v1`: Finite Element Method for Two-Parameter Singularly Perturbed Problems on a Bakhvalov-Type Mesh in 2D

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing
Jin Zhang and Yanhui Lv, *"Finite element method for singularly perturbed problems with two
parameters on a Bakhvalov-type mesh in 2D"* (`arXiv:2011.12718v1`,
`V6-11-20.tex`) in Lean 4 under standard
Lean axioms. Each item below provides the exact compiled source location, a formally verified
counterexample satisfying all standing hypotheses of the paper, and the amended formulation used
in the formalization.

---

### 1. Vertical Step Upper Bounds in Lemma 2 Print `p` Instead of `δ`

- **Source location**: Section 3.1, Lemma 2 (`V6-11-20.tex`, lines 305–309).
- **Printed statement**: The displayed vertical mesh-size estimates write
  $$C_1 \sqrt{\varepsilon_1} \le h_{y, \frac{N}{4}-2} \le \frac{\tau}{p}\sqrt{\varepsilon_1}, \qquad C_2 \sqrt{\varepsilon_1} \le h_{y, \frac{N}{4}-1} \le \frac{4\tau}{p} N^{-1},$$
  and symmetrically for `h_{y, 3N/4}` and `h_{y, 3N/4 + 1}`, using the horizontal exponential-layer
  parameter `p` in the denominators instead of the vertical parabolic-layer parameter `\delta`
  from the vertical mesh definition Eq. (15).
- **Why it fails**: Because `\delta` and `p` are independent (`\delta < p` holds in Section 6 where
  `p = 0.5` and `\delta = 0.25`), the `y`-mesh scales inversely with `\delta` rather than `p`, so
  `(\tau / p)\sqrt{\varepsilon_1}` can be strictly smaller than `h_{y, N/4 - 2}`.
- **Formal counterexample**:
  [`counterexample_lemma2_printed_hy_upper`](Papers/arxiv_2011_12718/BakhvalovMesh.lean) exhibits the Section 6
  benchmark coefficients `exampleCoeffs` with `k = 1`, `\tau = 2`, `p = 1/2`, `k_0 = 1/4`,
  `\delta = 1/4`, `\lambda = \beta = \gamma = 1`, `N = 8`, `\varepsilon_1 = 10^{-6}`,
  `\varepsilon_2 = 10^{-3}` (satisfying `InExampleParamRange`, coercivity,
  `IsAssumption1Regime`, `IsBakhvalovMeshParams`, and `\varepsilon_1 \le N^{-2}`), and proves
  `(2 / (1/2)) * Real.sqrt ε₁ < T.hy (8 / 4 - 2)`.
- **Formalized statement**: Replacing `p` with `\delta` yields the sharp upper bounds
  `(\tau / \delta) \sqrt{\varepsilon_1}` and `(4\tau / \delta) N^{-1}`, proved in
  `hy_left_penult_bounds`, `hy_left_trans_bounds`, `hy_right_trans_bounds`, and
  `hy_right_penult_bounds` (`BakhvalovMesh.lean`). Downstream energy and convergence proofs
  are unaffected.

---

### 2. Omitted Fine-Layer Leading Term in Lemma 9 for `E₁₀`

- **Source location**: Section 4, Lemma 9 (`V6-11-20.tex`, lines 1687 and 1718).
- **Printed statement**: The first display of Lemma 9 (repeated on line 1718 at the end of the
  proof) states
  $$\|(E_{10} - E_{10}^I)_x\| \le C \mu_0 N^{-(k+1)}.$$
- **Why it fails**: In the proof, the fine-layer strip estimate (line 1706) bounds the fine-layer
  squared norm by `C \mu_0 N^{-2k}`, yielding `C \mu_0^{1/2} N^{-k}`, while the coarse-region
  estimate (line 1715) bounds the coarse region by `C \mu_0 N^{-\tau} \le C \mu_0 N^{-(k+1)}`.
  Combining both contributions gives `\mu_0^{1/2} N^{-k} + \mu_0 N^{-(k+1)}`, rather than
  `\mu_0 N^{-(k+1)}`. When `\mu_0 = N` (which lies inside the Section 6 parameter range
  `R(\varepsilon_1, \varepsilon_2)` for `\varepsilon_1 = \frac{1}{3} N^{-2}`,
  `\varepsilon_2 = \frac{1}{3} N^{-1}`), `\mu_0^{1/2} N^{-k} = N^{1/2 - k}` strictly dominates
  `\mu_0 N^{-(k+1)} = N^{-k}`.
- **Formal counterexample**:
  [`counterexample_lemma9_printed_e10_bound`](Papers/arxiv_2011_12718/DirectionalError.lean) verifies on `exampleCoeffs`
  (`k = 1`, `\tau = 2`, `p = 1/2`, `k_0 = 1/4`, `\delta = 1/4`, `\lambda = \beta = \gamma = 1`,
  `C_u = 1`) that for every constant `C : ℝ` there exist `N = 8m` and
  `(\varepsilon_1, \varepsilon_2) \in InExampleParamRange` satisfying all standing BVP,
  Assumption 1, and Bakhvalov-mesh hypotheses such that the `E₁₀` component of `exampleDecomp`
  satisfies `C * μ₀ * N ^ (-(k + 1)) < ‖(E₁₀ - E₁₀^I)_x‖`.
- **Amended formulation and downstream effect**:
  [`lemma9_directional_dx_e10`](Papers/arxiv_2011_12718/DirectionalError.lean) proves the amended bound
  `‖(E₁₀ - E₁₀^I)_x‖ ≤ C (μ₀^{1/2} N^{-k} + μ₀ N^{-(k+1)})`. Downstream in the Section 5
  estimate for `III` (`ErrorSplitting.lean`),
  `\varepsilon_2 \mu_0^{1/2} N^{-k} = \varepsilon_2^{1/2} (\varepsilon_2 \mu_0)^{1/2} N^{-k} \le C \varepsilon_2^{1/2} N^{-k} \le C (\varepsilon_1^{1/2} + \varepsilon_2)^{1/2} N^{-k}`,
  so Theorem 2 holds unchanged.

---

### 3. Lemma 10 Statement Prints `N^{-(k+1)}` Instead of `N^{-(k+1/2)}`

- **Source location**: Section 5, Lemma 10 (`V6-11-20.tex`, line 1812 vs. proof line 2039).
- **Printed statement vs. proof**: The lemma statement on line 1812 prints
  $$|IV| \le C\left(\varepsilon_2 N^{-k} + \varepsilon_2^{\frac{1}{2}} N^{-(k+1)}\right)\|\chi\|_E,$$
  whereas the final displayed step of its own proof on line 2039 (unnumbered `equation*` display
  for `IV`) gives
  $$|IV| \le C\left(\varepsilon_2 N^{-k} + \varepsilon_2^{\frac{1}{2}} N^{-(k+\frac{1}{2})}\right)\|\chi\|_E,$$
  because the right-layer transition strip `F_4` contributes
  `\varepsilon_2 \varepsilon_1^{-1/2} \mu_1^{-1/2} N^{-(k+1/2)} \|\chi\|_E \le \varepsilon_2^{1/2} N^{-(k+1/2)} \|\chi\|_E`.
- **Why it fails**: The stronger exponent `-(k+1)` stated on line 1812 does not hold uniformly over
  admissible Assumption 1 solutions and conforming test functions `\chi \in V^N`.
- **Formal counterexample**:
  [`counterexample_lemma10_printed_bound`](Papers/arxiv_2011_12718/ConvectionErratum.lean) (built on
  `RightLayerBump.lean`, `RightLayerDecomp.lean`, and `RightLayerChi.lean`) constructs, for every
  constant `C : ℝ`, a genuine classical BVP solution `u` on `exampleCoeffs` (`k = 1`, `\tau = 2`,
  `p = 1/2`, `k_0 = 1/4`, `\delta = 1/4`, `\lambda = \beta = \gamma = 1`, `C_u = 2`, `N = 8 \cdot 2^K`,
  `\varepsilon_2 = 10^{-4} N^{-2}`, `\varepsilon_1 = 10^{-6} \varepsilon_2^2`) with corner-compatible
  right-hand side `f`, a nine-term decomposition `d` satisfying Assumption 1 and `IsExpRightBounded`,
  and a conforming piecewise-`\mathcal{Q}_1` test function `\chi \in V^N` such that
  `|IV| \ge c (\ln N) \mu_1^{-1} N^{-2}` while the printed RHS scales as `O(\sqrt{\ln N} \mu_1^{-1} N^{-2})`,
  strictly violating the `N^{-(k+1)}` display.
- **Amended formulation and downstream effect**:
  [`lemma10_convection_e11`](Papers/arxiv_2011_12718/ConvectionError.lean) proves the amended bound matching proof line 2039:
  `|IV| ≤ C (ε₂ N^{-k} + ε₂^{1/2} N^{-(k + 1/2)}) ‖χ‖_E`. Because
  `\varepsilon_2^{1/2} N^{-(k+1/2)} \le (\varepsilon_1^{1/2} + \varepsilon_2)^{1/2} N^{-k}`,
  Theorem 2 (`UniformConvergence.lean`) holds unchanged.

---

### 4. Sign Typo in Section 6 Exact Benchmark Solution Exponents

- **Source location**: Section 6, unnumbered `equation*` display for the exact benchmark solution
  (`V6-11-20.tex`, line 2267).
- **Printed formula**: The displayed exact solution writes positive signs in the vertical
  boundary-layer exponents:
  $$u(x, y) = \frac{1}{4}\left(1 - e^{-\mu_0 x}\right)\left(1 - e^{-\mu_1(1-x)}\right)\left(1 - e^{\frac{y}{\sqrt{\varepsilon_1}}}\right)\left(1 - e^{\frac{1-y}{\sqrt{\varepsilon_1}}}\right).$$
- **Why it fails**: With `+y / \sqrt{\varepsilon_1}` and `+(1-y) / \sqrt{\varepsilon_1}`,
  `|u(1/2, 1/2)|` grows exponentially as `\varepsilon_1 \to 0^+` inside the parameter regime
  `R(\varepsilon_1, \varepsilon_2)`, so the printed expression does not admit any uniform Assumption 1
  layer decomposition.
- **Formal counterexample**:
  [`counterexample_exampleExactSolPrinted_unbounded_assumption1`](Papers/arxiv_2011_12718/ExampleProblem.lean) proves
  for every polynomial degree `k` and every constant `C : ℝ` that there exist
  `(\varepsilon_1, \varepsilon_2) \in InExampleParamRange` such that `exampleExactSolPrinted ε₁ ε₂`
  admits no nine-term decomposition satisfying `HasComponentBounds` with constant `C`.
- **Formalized statement**: Restoring negative signs `-y / \sqrt{\varepsilon_1}` and
  `-(1-y) / \sqrt{\varepsilon_1}` in `exampleExactSol` (`ExampleProblem.lean`) yields a smooth
  exact solution with homogeneous Dirichlet boundary conditions, corner-compatible manufactured
  right-hand side `exampleRHS`, and an explicit nine-term decomposition `exampleDecomp` satisfying
  Assumption 1 with uniform constant `C = 1` for every degree `k` (`isAssumption1_exampleDecomp`),
  establishing full Section 6 convergence (`section6_example_uniform_convergence`,
  `section6_example_uniform_convergence_general_degree`).

## Source & Attribution

- **Title**: *Finite element method for singularly perturbed problems with two parameters on a Bakhvalov-type mesh in 2D*
- **Author(s)**: Jin Zhang, Yanhui Lv
- **Copyright**: Copyright © 2020 Jin Zhang, Yanhui Lv (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.12718 (`arXiv:2011.12718v1`, `V6-11-20.tex`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Verification

- **Axioms**: Verified completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars or conjectural hypotheses.
- **Mathematical coverage**: Formalizes every mathematical assumption, construction, lemma, and theorem of Zhang and Lv (`arXiv:2011.12718v1`) inside `namespace Papers.arxiv_2011_12718`:
  - Sections 1–2: continuous two-parameter elliptic BVP on `(0, 1)²`, corner compatibility, characteristic roots `μ₀`, `μ₁`, scaling relations, and the nine-term layer decomposition (`Assumption 1`).
  - Section 3: 2D Bakhvalov-type mesh `\mathcal{T}`, regularity, step-size and grading estimates (Lemmas 1–4), energy-norm coercivity, conforming piecewise-`\mathcal{Q}_k` (`k ≥ 1`) finite element well-posedness (`femSolution`), and Galerkin orthogonality.
  - Section 4: Zhang–Lv modified interpolant `\Pi u = u^I - P + \Theta`, cellwise anisotropic error bounds (Lemma 5), layer `L²` bounds (Lemma 6), boundary- and corner-layer energy bounds (Lemmas 7–8), directional `∂_x` estimates (Lemma 9), and Theorem 1.
  - Section 5: seven-term bilinear error splitting, convective estimates for `E₁₁` (Lemma 10) and `E₃₂, E₃₃` (Lemma 11), and Theorem 2 parameter-uniform `ε₁`-energy convergence.
  - Section 6: benchmark BVP, explicit Assumption 1 proof with `C = 1`, empirical error/rate identities, and end-to-end specialization of Theorem 2 (`section6_example_uniform_convergence`, `section6_example_uniform_convergence_general_degree`).
- **Source discrepancies**: Four typographical/rate discrepancies in `arXiv:2011.12718v1` (Lemma 2 `p` vs. `δ`, Lemma 9 omitted `μ₀^{1/2} N^{-k}` term, Lemma 10 `N^{-(k+1)}` vs. proof `N^{-(k+1/2)}`, and Section 6 positive vertical exponents) are formalized with explicit counterexamples on genuine carriers and adjusted formulations in [Formalization Notes](#formalization-notes).
- **Numerical tables and figures**: Tables 1–3 and Figures 1–6 in Section 6 (`V6-11-20.tex`, lines 2296–2428) report empirical floating-point simulation errors and convergence plots rather than mathematical theorems; the analytical quantities (`exampleEnergyError`, `convergenceRate`) and theoretical convergence bounds on the Section 6 problem are formalized, while the raw numerical table entries and `.eps` plot outputs lie outside theorem scope.

---

## Canonical Shared Carriers

The formalization is built directly on reusable Sobolev and finite-element infrastructure rather than local duplicates:

- **`TauCeti.Analysis.Sobolev.W1p.Zero`**: `TauCeti.W1p0 volume unitSquareOpenBox 2` (`H₀¹((0, 1)²)`), used for the continuous weak formulation `TwoParamCoeffs.IsWeakSolutionW1p0` and conforming embedding `finiteElementToW1p0`.
- **`PaperLib.NumericalAnalysis.AnisotropicLagrange`**:
  - `Domain`: planar domains `unitSquareOpen`, `unitSquareClosed`, `unitSquareBoundary`, partial/iterated derivatives, and `L²`/`H¹`/energy norms on `(0, 1)²` and rectangles.
  - `OneDim`: 1D `\mathbb{P}_k` interpolation, scaled nodal bases, Bramble–Hilbert and Ciarlet 1D estimates.
  - `ApelError`: anisotropic Apel–Dobrowolski `L²` and `H¹` interpolation estimates and 2D Ciarlet inverse bounds on rectangles.
  - `TensorMesh`: general 2D tensor-product meshes, regularity, Bochner cell/strip integral splittings, piecewise `C^0`/`C^1`/`\mathcal{Q}_k` spaces, and `MemFiniteElementSpace` (`V^N`).
  - `GlobalBasis`: 1D/2D cardinal nodal bases `hat1D`, `hat2D` and global Lagrange interpolant `lagrangeInterp` (`v^I`).
  - `PiecewiseIBP`: cellwise and global 2D integration by parts, discrete Green/convective identities, weak derivative identification, conforming `H₀¹((0, 1)²)` embedding, and directional Poincaré inequalities.

---

## Module Map

- [`Papers/arxiv-2011.12718.lean`](Papers/arxiv_2011_12718/): umbrella module re-exporting the full formalization.
- [`Defs.lean`](Papers/arxiv_2011_12718/Defs.lean): continuous BVP, characteristic roots `μ₀`, `μ₁`, coercivity, and `NineTermDecomp` / `IsAssumption1` (§§1–2).
- [`BakhvalovMesh.lean`](Papers/arxiv_2011_12718/BakhvalovMesh.lean): 2D Bakhvalov-type mesh, regularity, Lemmas 1–4, and Note 1 counterexample (§3.1).
- [`FiniteElement.lean`](Papers/arxiv_2011_12718/FiniteElement.lean): bilinear form, coercivity, `femSolution` well-posedness, Zhang–Lv interpolant `zhangLvInterp` (`Π u`), and Lemma 5 (§§3.2, 4).
- [`ExampleProblem.lean`](Papers/arxiv_2011_12718/ExampleProblem.lean): Section 6 test problem, explicit nine-term decomposition, Note 4 counterexample, `exampleEnergyError`, and `convergenceRate` (§6).
- [`LayerBase.lean`](Papers/arxiv_2011_12718/LayerBase.lean): reflection covariance (`reflectX`/`reflectY`), `SymmMeshParams`/`SymmScaling`, and anisotropic cell helpers (§4).
- [`ModifiedInterpolant.lean`](Papers/arxiv_2011_12718/ModifiedInterpolant.lean): energy and `L²` bounds for `projP` and `projTheta` (§4).
- [`LayerError.lean`](Papers/arxiv_2011_12718/LayerError.lean): smooth-component bounds and Lemma 6 (`L²` layer interpolation errors, §4).
- [`LayerEnergy.lean`](Papers/arxiv_2011_12718/LayerEnergy.lean): Lemma 7 (boundary-layer energy) and Lemma 8 (sharp `O(N^{-(k+1)})` corner-layer energy, §4).
- [`DirectionalError.lean`](Papers/arxiv_2011_12718/DirectionalError.lean): Lemma 9 directional `∂_x` estimates and Note 2 counterexample (§4).
- [`Theorem1.lean`](Papers/arxiv_2011_12718/Theorem1.lean): Theorem 1 and shared regularity/scaling helpers (§4).
- [`ConvectionBase.lean`](Papers/arxiv_2011_12718/ConvectionBase.lean): cellwise/strip Cauchy–Schwarz helpers and right-transition-strip bounds (§5).
- [`ConvectionError.lean`](Papers/arxiv_2011_12718/ConvectionError.lean): amended Lemma 10 for `E₁₁` (§5).
- [`CornerConvection.lean`](Papers/arxiv_2011_12718/CornerConvection.lean): Lemma 11 for corner layers `E₃₂` and `E₃₃` (§5).
- [`ErrorSplitting.lean`](Papers/arxiv_2011_12718/ErrorSplitting.lean): seven-term error splitting and bounds on `I`–`III`, `VI`, `VII` (§5).
- [`UniformConvergence.lean`](Papers/arxiv_2011_12718/UniformConvergence.lean): Theorem 2 (`theorem2_uniform_convergence`, `theorem2_uniform_convergence_femSolution`) and Section 6 benchmark convergence (§§5–6).
- [`RightLayerBump.lean`](Papers/arxiv_2011_12718/RightLayerBump.lean), [`RightLayerDecomp.lean`](Papers/arxiv_2011_12718/RightLayerDecomp.lean), [`RightLayerChi.lean`](Papers/arxiv_2011_12718/RightLayerChi.lean), [`ConvectionErratum.lean`](Papers/arxiv_2011_12718/ConvectionErratum.lean): Note 3 classical-solution counterexample refuting Lemma 10's printed `N^{-(k+1)}` display.

---

## Result Correspondence

| Source item (`V6-11-20.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Continuous BVP & `μ₀, μ₁` (§§1–2, Eqs. (1)–(8)) | `TwoParamCoeffs.IsClassicalSolution`, `mu0`, `mu1`, `max_inv_mu0_eps1_mu1_le`, `eps2_mul_mu0_le` (`Defs.lean`) | Faithful |
| Assumption 1 (§2) | `NineTermDecomp`, `NineTermDecomp.IsAssumption1`, `IsAssumption1Regime` (`Defs.lean`) | Faithful |
| Bakhvalov mesh & Lemma 1 (§3.1, Eqs. (13)–(15)) | `bakhvalovMesh`, `isRegular_bakhvalovMesh`, `hx_*_bounds` (`BakhvalovMesh.lean`) | Faithful |
| Lemma 2 (§3.1) | `hy_left_penult_bounds`, `hy_left_trans_bounds`, `hy_right_*`, `counterexample_lemma2_printed_hy_upper` (`BakhvalovMesh.lean`) | Formalization note repaired (`## Formalization Notes` §1) |
| Lemma 3 (§3.1) | `hx_rpow_mul_exp_{left,right}_le`, `hy_rpow_mul_exp_{bottom,top}_le` (`BakhvalovMesh.lean`) | Faithful |
| Lemma 4 (§3.1) | `hx_left_trans_rpow_le`, `hx_right_trans_rpow_le`, `hx_right_trans_sqrt_le` (`BakhvalovMesh.lean`) | Faithful |
| Weak form, coercivity & FEM (§3.2, Eqs. (16)–(19)) | `TwoParamCoeffs.IsWeakSolutionW1p0`, `TwoParamCoeffs.coercivity_bilinearForm`, `TwoParamCoeffs.femSolution` (`FiniteElement.lean`) | Faithful |
| Layer-adapted interpolant `Π u` (§4, Eqs. (20)–(22)) | `projP`, `projTheta`, `piMod`, `zhangLvInterp`, `zhangLvInterp_memFiniteElementSpace` (`FiniteElement.lean`) | Faithful |
| Lemma 5 (§4) | `l2NormSqOn_sub_lagrangeInterp_rect_le`, `l2NormSqOn_partialDeriv{X,Y}_sub_lagrangeInterp_rect_le` (`FiniteElement.lean`) | Faithful |
| Lemma 6 (§4) | `lemma6_layer_l2_interp_error` (`LayerError.lean`) | Faithful |
| Lemma 7 (§4) | `lemma7_boundary_layer_energy` (`LayerEnergy.lean`), `lemma7_8_proj_bounds` (`ModifiedInterpolant.lean`) | Faithful |
| Lemma 8 (§4) | `lemma8_corner_layer_energy` (`LayerEnergy.lean`), `lemma7_8_proj_bounds` (`ModifiedInterpolant.lean`) | Faithful |
| Lemma 9 (§4) | `lemma9_directional_dx_bounds`, `lemma9_directional_dx_e10`, `counterexample_lemma9_printed_e10_bound` (`DirectionalError.lean`) | Formalization note repaired (`## Formalization Notes` §2) |
| Theorem 1 (§4) | `theorem1_interp_error` (`Theorem1.lean`) | Faithful |
| Error splitting & `I`–`III`, `VI`–`VII` (§5) | `bilinearForm_zhangLvInterp_sub_eq_seven_terms`, `bound_I_VI_VII`, `bound_II_III` (`ErrorSplitting.lean`) | Faithful |
| Lemma 10 (§5) | `lemma10_convection_e11` (`ConvectionError.lean`), `counterexample_lemma10_printed_bound` (`ConvectionErratum.lean`) | Formalization note repaired (`## Formalization Notes` §3) |
| Lemma 11 (§5) | `lemma11_convection_e32`, `lemma11_convection_e33`, `lemma11_convection_corner` (`CornerConvection.lean`) | Faithful |
| Theorem 2 (§5) | `theorem2_uniform_convergence`, `theorem2_uniform_convergence_femSolution` (`UniformConvergence.lean`) | Faithful |
| Section 6 test problem (§6) | `exampleCoeffs`, `exampleExactSol`, `isAssumption1_exampleDecomp`, `counterexample_exampleExactSolPrinted_unbounded_assumption1` (`ExampleProblem.lean`); `section6_example_uniform_convergence`, `section6_example_uniform_convergence_general_degree` (`UniformConvergence.lean`) | Formalization note repaired (`## Formalization Notes` §4) |

---

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2011_12718'
lake exe axioms --module 'Papers.arxiv_2011_12718'
```
